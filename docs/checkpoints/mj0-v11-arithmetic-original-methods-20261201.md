# mj0 v11 arithmetic source: original-method handoff

All identities below are deduplicated original metadata identities, with exact native ranges and hashes pinned in the adjacent JSON. Status for every row: **source changed, unvalidated; repair credit 0**. No Rewind build, test, model export or centralized verification has run.

{"distinct_original_methods": 27, "Assembly_CSharp": 21, "other_dependency_assemblies": 6, "only_targeted_baseline_problems": 20, "game_only_targeted_baseline_problems": 16, "verified_closed_original_methods": 0, "repair_credit": 0, "test_runs": 0, "builds": 0, "exports": 0}

| Original identity | Original method | Source family | Untouched B20 problems |
|---|---|---|---|
| Assembly-CSharp:0x06000407 | ModuleCollections.Guide.Guide_CarRule_GateQueue::IsGateQueueVehicle | nullable_low_byte | 0 |
| Assembly-CSharp:0x06000822 | BusJam.Vehicle::get_Layer | nullable_low_byte | 0 |
| Assembly-CSharp:0x06000A5B | BusJam.TravelTreasure.TravelTreasureRewardLayout::Show | nullable_low_byte | 13 |
| Assembly-CSharp:0x06000ECD | BusJam.Ranking.RankingModel/<>c::<AfterRegister>b__48_0 | nullable_boolean_unsigned_boundary | 0 |
| Assembly-CSharp:0x06000EEA | BusJam.Ranking.RankingModel/<SubmitGlobalScoreIfNeededAsync>d__79::MoveNext | multiply_high_64 | 18 |
| Assembly-CSharp:0x060010E5 | BusJam.Life.LifeModel::HasVipPass | nullable_boolean_unsigned_boundary | 0 |
| Assembly-CSharp:0x060010F9 | BusJam.Life.LifeModel::IsNotCountingDown | nullable_boolean_unsigned_boundary | 0 |
| Assembly-CSharp:0x0600112C | BusJam.Life.MoreLivesPopup::GetCountDown | multiply_high_64 | 0 |
| Assembly-CSharp:0x06001227 | BusJam.FeverPass.FeverPassPanel::ShowCompletedProgress | nullable_low_byte | 0 |
| Assembly-CSharp:0x06001228 | BusJam.FeverPass.FeverPassPanel::ShowStageProgress | nullable_low_byte | 0 |
| Assembly-CSharp:0x060012BB | BusJam.FeverPass.FeverPassRecyclingList::GetScrollPosition | nullable_low_byte | 0 |
| Assembly-CSharp:0x060012E5 | BusJam.FeverPass.FeverPassRewardItem::Bind | nullable_low_byte | 2 |
| Assembly-CSharp:0x060012E6 | BusJam.FeverPass.FeverPassRewardItem::BindTrack | nullable_low_byte | 0 |
| Assembly-CSharp:0x0600131E | BusJam.FeverPass.FeverPassUI::Sample | nullable_low_byte | 0 |
| Assembly-CSharp:0x0600171E | BusJam.GamePlay.GameCacheRequirements::BuildAssetPoolCounts | nullable_low_byte | 17 |
| Assembly-CSharp:0x06001768 | BusJam.GamePlay.StateLoading/<PrewarmAssetsAsync>d__22::MoveNext | nullable_low_byte | 29 |
| Assembly-CSharp:0x060017A2 | BusJam.GamePlay.StatePlay::CheckNoVehicleCanDriveOut | nullable_low_byte | 0 |
| Assembly-CSharp:0x06001D49 | BusJam.DailyMission.DailyMissionProgress::IsDisplayClaimable | nullable_low_byte | 0 |
| Assembly-CSharp:0x06002322 | BusJam.Home.ResourceLife::RefreshLife | multiply_high_64 | 0 |
| Assembly-CSharp:0x06002324 | BusJam.Home.ResourceLife::GetCountDownString | multiply_high_64 | 0 |
| Assembly-CSharp:0x06002326 | BusJam.Home.ResourceLife::GetBuffCountdownString | multiply_high_64 | 0 |
| Foundation.UDB.Runtime:0x06000113 | UDB.Box.LegacyMemoryDump::DrawGUI | multiply_high_64 | 0 |
| Foundation.UDB.Runtime:0x06000130 | UDB.Box.MemoryDump::DrawGUI | multiply_high_64 | 10 |
| Newtonsoft.Json:0x06000248 | Newtonsoft.Json.Utilities.DateTimeUtils::UniversalTicksToJavaScriptTicks | multiply_high_64 | 0 |
| Newtonsoft.Json:0x06000259 | Newtonsoft.Json.Utilities.DateTimeUtils::WriteDefaultIsoDate | multiply_high_64 | 0 |
| Newtonsoft.Json:0x0600025D | Newtonsoft.Json.Utilities.DateTimeUtils::GetDateValues | multiply_high_64 | 0 |
| SolitarySpark.Saver:0x06000142 | SolitarySpark.Saver.SaverTransactionStorage::ReadJournal | multiply_high_64 | 11 |

The JSON retains all B20 problems verbatim and separately lists the diagnostics addressed by each source family. An empty untouched-problem list means only that the baseline reports no second family; it does not mean the original method is fixed. Exact closed native getters and original-method HIR/IL emission still need centralized confirmation.

Other retained game gaps: exception reconstruction, WriteBarrier, frame values, multiply-indexed loads, unknown interface dispatch, class metadata used as data, unknown x1 call return lane, and the existing StateLoading receiver proof. These are not suppressed by the arithmetic fixes.
