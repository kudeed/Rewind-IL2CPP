# v17 R9：闭合泛型调用者的接口字段来源

## 已观察事实及限界

冻结 N8 源为 `68f1c8c68f9e9e74661de49b51e03a4e2f8d2347`。本次只执行已审保存日志 reader，未重跑任何原方法。15 个 selected original 全部 Begin/End 配对，366 callbacks、76 stable sites；索引截断、malformed、producer/observer failures 均为 0，两个 hook 已还原。语句携带 PC 均在原范围内；它们仍是 statement PC，不能当作各 HExpr 的 native operation PC。

Boolean owner `G11333<P2>` 在首个 selected original 0031 中已命中空模板缓存。该日志没有其首次构建原因。唯一可见冷枚举在原方法 1941：requested owner 为 `G11333<D2891>`，原 FieldDef F8，语句携带地址 `0x21747A8`。候选 MethodDef 75558 / UniTask 06000189 实际选中 MethodSpec 26003，class argument 为 P28、method arguments 为空、native `0x32DD618`、45 instructions，然后 `CoreBody` 返回 null，模板未创建。不能把这个结果说成缺实例、超长度，或已到达丢弃返回值消费门。

已核 `Made` 和 `Keep` 均要求 `NothingUnderWay`，嵌套构建既不读取也不保存全局模板列表。`Ask` 恢复深度，并对 Cut/Used 分别缓存。现有证据不支持“暂时重入/深度失败被永久缓存为空”的假设，本补丁不改缓存或重试策略。`CoreBody` 内部首拒绝、缓存 null 原因或被捕获异常仍未观测。

## 可独立证明的必要类型门

真实选中 0189 的原 native 从 `this+0` 读取 source，并从 `this+16` 读取 token；原 metadata 为泛型 Awaiter 的 readonly task 字段及 UniTask<T> 的 source/token 字段。原方法本身无 method generic，返回声明为所属类型的 `!0`。原实例 P28 已由 N8 事件记录，而不是由名字推测。

`HirBuilder.BindParameters` 根据实例化后的 `AbiParam.Type` 创建 `HArg`，值类型 this 则包在 `SRef` 中。但原 `DispatchOperandType` / `DispatchOwnerSourceType` 从 `MethodDef` 取未实例化的 this / parameter 声明。`ExactDispatchFieldType` 又要求来源类型与闭合字段 owner 精确一致。因此，闭合泛型调用者内原生捕获的 `this.nested.source` 在这条必要类型门会被 open/closed 不一致拒绝。这个源码事实不替代 N8 的内部首门日志，也不意味着修完本门即可完成原方法。

## 源码范围

新证明只在真实接口调用构建期间获取依赖。它独立从原 MethodDef、类型参数的 owner/位置和 LiftedMethod 的原 closed class arguments 推导类型；再核对实际 ABI record、原 native Param、Builder 已绑定的 HArg 与 SVal / 值类型 this 的 SRef 对象。未知方法泛型、fully shared 参数、借助注解或外来同位置 `!0`、未证明的间接参数均不获新许可。

证明加入原 closed contract 的 `Unchanged`。后续 Fold/Trim 会重验 caller metadata、class argument 容器和值、ABI、Param/semantic/HArg 身份，以及该次证明使用的嵌套字段定义、owner、布局、字段列表和 HIR 对象。只检查真实依赖，不冻结整个 HIR 语句列表；无关纯 HIR 插入是正例。

没有放宽原搜索、公开抽象接口声明、receiver snapshot、ABI lane、返回值或 discard 合同。没有删除 class-init guard、把 ClassInitSlow 当作不抛异常、改变模板枚举次数、或增加 Code/CoreBody/Recover 调用。

## 集中验证入口

新文件 `tests/TypedInterfaceDispatchSmoke/ClosedIncomingInterfaceArgumentCases.cs` 挂既有 `typed-interface-dispatch` 完整 gate，仅增加 `ClosedIncomingInterfaceArgumentCases.Run();`，不新增测试项目。成功 marker 为 `CLOSED_INCOMING_INTERFACE_ARGUMENT_PASS`。

预期而未执行：5 个正例、4 个真实 Builder 入口拒例、24 个 current 失效拒例。正例覆盖闭合泛型值类型 this 的两层字段、原显式参数、Object/long、Call/TailCall、Phi 前驱反序，以及无关纯 HIR 插入。通路为真实 Builder → typed retained invocation → whole search Fold → DeadCode → fresh Builder。反例保持原 graph 不变，分别篡改 original method/owner、owned type parameter、class/method argument、ABI、原 Param/SRef/HArg、字段及嵌套 owner。该夹具没有声明 CLR 或原 native 方法执行。

完整输入 pins、实际 0189 三条事件、原 native 两份 45-word slices 和缓存推理列在同名 JSON。作者 Build/Test/Model/Recover/Lift 均为 0；新整方法静态候选与运行语义信用均为 0。N8 原产物保持冻结。
