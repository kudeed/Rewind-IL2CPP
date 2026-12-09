# v21：闭合 MethodInfo 指名的 ARM64 原生副本

状态：源代码候选；未运行 Rewind、匹配器、编译、测试或恢复。baseline HEAD `c3e615a`。源文件逐一 SHA-256 在 `source-manifest.json`；`closed-named-outline.patch` 的路径以仓库根目录为根，目标在 `src/Rewind.Analysis/`。应用前须按 manifest 比对当前源文件 hash。

## 实际问题及证据

R14 冻结 HIR 中 16 个原 ID 调用匿名入口 `0x20AD614`，携带 `&AsyncUniTaskMethodBuilder<bool>.get_Task`，但回退把返回值当作 long，另以 `unknown_call_return_x1` 留住尚未解释的第二整数返回 lane。该回退保留真实缺口，**本补丁完全不改 UnknownReturns 或删除 x1 标记**。

原 metadata 给出 MethodDef index `76431`、token `UniTask:0x060004F2`；闭合 bool spec `12761` 注册入口是 `0x30DF414`。证据来自 `reviews/v21-extra-bindings.json`，不是按函数名推断。副本及注册体均 340 字节、85 条指令，完整原生 SHA-256 分别为：

- `0x20AD614`：`07a4427180b4a45f90d1adc942227c397e47b717c02531d1f77f81a269bde6cf`
- `0x30DF414`：`123579f1b2d60fd8557e13ea7611ad8c4e4d67e6da3640dba727edd899c2e4ae`

人工逐项对照已观察到：寄存器、payload 内存读写、全部控制流、接口查找、类初始化、间接尾转与两个外部尾目标一致；差异是 PC 相对重定位、各自私有 metadata latch 地址，以及 latch 的 CBNZ 与 TBNZ bit 0。两个体均保存 `x20 = x1` 并从 MethodInfo 访问 RGCTX，不能套用“x1 未读”的旧规则。

当前 `Arm64ManagedOutlineCopies` 的无 descriptor 入口限定非泛型方法，且要求入口 x1 独立未读；它应继续拒绝本组。其 guard reader 还只容许 latch load/test 之间一条保存 move，本组实际有 `x20=x1`、`x21=x0` 两条。

## 改动及证明链

1. `HirBuilder.ProvenNamedFrameCopy` 只处理 ARM64 的直接、会返回的普通 Call。x1 必须已经解析为原始 `SMethod` 的确切 `MethodInst`；callee 必须可访问，返回类型必须闭合且可命名。x0 必须是原 frame 地址，完整 64 位位移不得因 int 截断而误绑定。只读查询全部 frame 范围，要求唯一覆盖、范围不发生 int 溢出；未知 layout 也按既有 helper 的范围算法参加覆盖判断。`ExactNamedFrameField` 仅按 metadata 的 FieldAt / FieldExactly 原选择次序确认整对象或闭合 struct 字段，拒绝 padding、parts、chunks 等近似解释。字段必须完整位于原 frame 对象内；只有真正提交的 BuildCall 才构造其位置。此处不新建 frame type/local、不增加 conflict、不复制 builder、不改字段声明。
2. `ProgramAnalysis.ProvenNamedOutlineCopy` 仅转交独立原生证明，不向全局 Resolve 表安装地址别名，不改 `NamedCopy` 的递归恢复许可。
3. `Arm64ManagedOutlineCopies.ResolveNamed` 校验原 model 数组中的 method/spec/type 对象身份、原注册入口与闭合 class arguments；限定参数为零的闭合泛型值类型实例方法，ARM64 Android，x0 receiver、x1 MethodInfo、已知 9–16 字节双整数寄存器返回。用新的 `Aapcs64Abi` 对照已有 ABI。地址零、将该实例 adjustor 入口当副本、未知 ABI、共享 runtime ABI、x8 return buffer、开放泛型等都拒绝。
4. 对两个完整、无 LSDA、唯一原生范围执行既有 native 描述比较。新的 `preserveHiddenArguments` 模式不删除任何隐藏参数写入，保留全部 payload。只在此模式容许最多两条 x0/x1 到 callee-saved 寄存器的普通保存 move，且 move 不能触碰 latch 的寄存器；它们仍原位进入比较 key。新的 `NamedBodyEntry` 逐路径检查完整保存/恢复 frame，允许全部恢复之后的外部 B、BR 或 RET；要求全部指令可达、内部边合法、无其他 SP/LR 使用、无漏恢复/重复恢复/恢复后改写 callee-saved 寄存器。旧 inline reader 仅接受 RET，该限制不改；新的入口不 inline 任何 payload。
5. metadata latch 差异沿用既有 managed metadata 初始化 lowering 的证明边界：同一 usage slot、同一初始化次序、经验证的 private latch、无进入 cold arm 的旁路、latch 值在 payload 观察前被覆盖。不是宣称任意 native latch 写等价。新路径另显式要求初始化 slot 序列完全相等。
6. 成功后只把该调用送入既有 `BuildCall` / `FinishRegisterStruct`，原 typed frame location 作为 receiver，原返回值在 x0/x1 的字段映射继续由既有 ABI 逻辑处理。getter 与状态机内部仍各自是依赖，native copy 身份不会宣称其 body 已恢复。

缓存只存放当前 ProgramAnalysis/image 中 `(candidate entry, registered entry)` 的完整原生比较结果；每次使用仍校验 closed metadata 和 ABI。失败也缓存，避免 16 个同体调用重复比较；不跨镜像、不按函数名称或统计形状复用。现有 `REWIND_NO_NAMED_COPIES`、`REWIND_NO_PROVEN_OUTLINE_COPIES` 均可关停新路径，另有 `REWIND_NO_PROVEN_NAMED_OUTLINE_COPIES`。

## 边界与验证状态

没有硬编码游戏类、方法名、原 ID、spec index、helper 地址或 bytes hash 到修复规则；这些仅在本说明记录原证据。未放宽原无 descriptor 的 Resolve / EntryInput 证明；未改 return lanes、原字段、constructor、状态机或异常行为。

当前 16 是旧 HIR 的候选调用方数，**新增 restored/reviewed/integrated/runtime 及 batch-300 credit 均为 0**。本次只做源审及原证据静态对照；没有执行该规则，不能宣称它已经匹配或消除 16 个缺口。源审发现旧 `Arm64OutlinedBody` 会拒绝本组 BR/尾出口，故新路径加入独立完整 entry 检查；若 reader、frame 或 metadata guard 任一条件不满足，规则应返回 null，保留原诊断。x8 大聚合返回例 `0x21BB888` 明确不在本增量范围。

追加源审发现并修复了一处具体拒绝路径副作用：补齐 `FramePlace / FrameVar / FrameObjectAt` 实现后确认，FramePlace 对 FieldPlace 的 PUnknown 会增加 FrameConflicts，且会预先分配 HVar。现已完全移除 Try 路径的 MergedPlace / FramePlace 调用，改为只读 metadata 预检，再由原 BuildCall 进行唯一提交。另因 FrameObjectAt 与 FramePlace 的重叠选择顺序不同，本规则直接拒绝多个覆盖范围；范围运算使用 long 并拒绝超过 int 上界，避免真正提交时溢出。对象起点的非整对象投影沿用 AtStart 的原类型、NoFirstFields 开关与 8 层上限；非零位移沿用 FieldPlace 的 Declared 类型与 12 层上限。未部署的旧 Calls hash `201c6105…` 已被本次修订取代，须使用新 manifest 与追加独立审查绑定。

独立审查入口：`HirBuilder.Calls.cs → ProvenNamedFrameCopy`，`ProgramAnalysis.cs → ProvenNamedOutlineCopy`，`Arm64ManagedOutlineCopies.cs → ResolveNamed / Describe / MetadataGuard`。原完整文件保留在 `rewind-source/`，候选源在本目录 `source/`，尚未写入服务器正式工作树。
