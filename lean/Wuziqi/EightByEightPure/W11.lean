import Wuziqi.EightByEightPure.W11.S0
import Wuziqi.EightByEightPure.W11.S1
import Wuziqi.EightByEightPure.W11.S2
import Wuziqi.EightByEightPure.W11.S3
import Wuziqi.EightByEightPure.W11.S4
import Wuziqi.EightByEightPure.W11.S5
import Wuziqi.EightByEightPure.W11.S6
import Wuziqi.EightByEightPure.W11.S7
import Wuziqi.EightByEightPure.W11.S8
import Wuziqi.EightByEightPure.W11.S9
import Wuziqi.EightByEightPure.W11.S10
import Wuziqi.EightByEightPure.W11.S11
import Wuziqi.EightByEightPure.W11.S12
import Wuziqi.EightByEightPure.W11.S13
import Wuziqi.EightByEightPure.W11.S14
import Wuziqi.EightByEightPure.W11.S15

namespace Wuziqi.EightByEightPure.W11
open Wuziqi.BitCert8Nat
set_option maxHeartbeats 16000000

theorem not_blackWin : ¬ BlackWin 8 (1, 1) := by
  apply not_blackWin_of_bit (i := 9) (of_decide_eq_true rfl)
  apply step_sound lineMasks8Lit_eq (d := 27) rfl (of_decide_eq_true rfl) rfl rfl
  intro b1 hb1 hfree1
  match b1, hb1 with
  | 0, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) rfl (of_decide_eq_true rfl) rfl rfl
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => cases hfree2
    | 1, _ => exact S8.s_648
    | 2, _ => exact S2.s_649
    | 3, _ => exact S1.s_651
    | 4, _ => exact S7.s_654
    | 5, _ => exact S6.s_658
    | 6, _ => exact S1.s_663
    | 7, _ => exact S2.s_669
    | 8, _ => exact not_wins_transpose_iff (opp' := 515) (defn' := 68853694464) (by decide) (by decide) S8.s_648
    | 9, _ => cases hfree2
    | 10, _ => exact S10.s_682
    | 11, _ => exact S11.s_689
    | 12, _ => exact S4.s_696
    | 13, _ => exact S13.s_703
    | 14, _ => exact S10.s_710
    | 15, _ => exact S6.s_723
    | 16, _ => exact not_wins_transpose_iff (opp' := 517) (defn' := 68853694464) (by decide) (by decide) S2.s_649
    | 17, _ => exact not_wins_transpose_iff (opp' := 1537) (defn' := 68853694464) (by decide) (by decide) S10.s_682
    | 18, _ => exact S5.s_756
    | 19, _ => exact S10.s_770
    | 20, _ => exact S9.s_788
    | 21, _ => exact S4.s_807
    | 22, _ => exact S6.s_827
    | 23, _ => exact S9.s_848
    | 24, _ => exact not_wins_transpose_iff (opp' := 521) (defn' := 68853694464) (by decide) (by decide) S1.s_651
    | 25, _ => exact not_wins_transpose_iff (opp' := 2561) (defn' := 68853694464) (by decide) (by decide) S11.s_689
    | 26, _ => exact not_wins_transpose_iff (opp' := 524801) (defn' := 68853694464) (by decide) (by decide) S10.s_770
    | 27, _ => cases hfree2
    | 28, _ => exact S5.s_909
    | 29, _ => exact S0.s_935
    | 30, _ => exact S3.s_962
    | 31, _ => exact S1.s_990
    | 32, _ => exact not_wins_transpose_iff (opp' := 529) (defn' := 68853694464) (by decide) (by decide) S7.s_654
    | 33, _ => exact not_wins_transpose_iff (opp' := 4609) (defn' := 68853694464) (by decide) (by decide) S4.s_696
    | 34, _ => exact not_wins_transpose_iff (opp' := 1049089) (defn' := 68853694464) (by decide) (by decide) S9.s_788
    | 35, _ => exact not_wins_transpose_iff (opp' := 268435969) (defn' := 68853694464) (by decide) (by decide) S5.s_909
    | 36, _ => cases hfree2
    | 37, _ => exact S1.s_1075
    | 38, _ => exact S8.s_1109
    | 39, _ => exact S1.s_1144
    | 40, _ => exact not_wins_transpose_iff (opp' := 545) (defn' := 68853694464) (by decide) (by decide) S6.s_658
    | 41, _ => exact not_wins_transpose_iff (opp' := 8705) (defn' := 68853694464) (by decide) (by decide) S13.s_703
    | 42, _ => exact not_wins_transpose_iff (opp' := 2097665) (defn' := 68853694464) (by decide) (by decide) S4.s_807
    | 43, _ => exact not_wins_transpose_iff (opp' := 536871425) (defn' := 68853694464) (by decide) (by decide) S0.s_935
    | 44, _ => exact not_wins_transpose_iff (opp' := 137438953985) (defn' := 68853694464) (by decide) (by decide) S1.s_1075
    | 45, _ => exact S2.s_1244
    | 46, _ => exact S0.s_1271
    | 47, _ => exact S3.s_1314
    | 48, _ => exact not_wins_transpose_iff (opp' := 577) (defn' := 68853694464) (by decide) (by decide) S1.s_663
    | 49, _ => exact not_wins_transpose_iff (opp' := 16897) (defn' := 68853694464) (by decide) (by decide) S10.s_710
    | 50, _ => exact not_wins_transpose_iff (opp' := 4194817) (defn' := 68853694464) (by decide) (by decide) S6.s_827
    | 51, _ => exact not_wins_transpose_iff (opp' := 1073742337) (defn' := 68853694464) (by decide) (by decide) S3.s_962
    | 52, _ => exact not_wins_transpose_iff (opp' := 274877907457) (defn' := 68853694464) (by decide) (by decide) S8.s_1109
    | 53, _ => exact not_wins_transpose_iff (opp' := 70368744178177) (defn' := 68853694464) (by decide) (by decide) S0.s_1271
    | 54, _ => exact S13.s_1415
    | 55, _ => exact S4.s_1445
    | 56, _ => exact not_wins_transpose_iff (opp' := 641) (defn' := 68853694464) (by decide) (by decide) S2.s_669
    | 57, _ => exact not_wins_transpose_iff (opp' := 33281) (defn' := 68853694464) (by decide) (by decide) S6.s_723
    | 58, _ => exact not_wins_transpose_iff (opp' := 8389121) (defn' := 68853694464) (by decide) (by decide) S9.s_848
    | 59, _ => exact not_wins_transpose_iff (opp' := 2147484161) (defn' := 68853694464) (by decide) (by decide) S1.s_990
    | 60, _ => exact not_wins_transpose_iff (opp' := 549755814401) (defn' := 68853694464) (by decide) (by decide) S1.s_1144
    | 61, _ => exact not_wins_transpose_iff (opp' := 140737488355841) (defn' := 68853694464) (by decide) (by decide) S3.s_1314
    | 62, _ => exact not_wins_transpose_iff (opp' := 36028797018964481) (defn' := 68853694464) (by decide) (by decide) S4.s_1445
    | 63, _ => exact S3.s_1525
    | b2 + 64, hb2 => omega
  | 1, _ =>
    apply step_sound lineMasks8Lit_eq (d := 25) rfl (of_decide_eq_true rfl) rfl rfl
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => exact S15.s_294
    | 1, _ => cases hfree2
    | 2, _ => exact S2.s_295
    | 3, _ => exact S12.s_296
    | 4, _ => exact S13.s_297
    | 5, _ => exact S8.s_298
    | 6, _ => exact S6.s_299
    | 7, _ => exact S5.s_300
    | 8, _ => exact S3.s_301
    | 9, _ => cases hfree2
    | 10, _ => exact S2.s_302
    | 11, _ => exact S3.s_303
    | 12, _ => exact S4.s_304
    | 13, _ => exact S14.s_305
    | 14, _ => exact S4.s_306
    | 15, _ => exact S3.s_307
    | 16, _ => exact S6.s_308
    | 17, _ => exact S4.s_310
    | 18, _ => exact S2.s_325
    | 19, _ => exact S2.s_327
    | 20, _ => exact S10.s_329
    | 21, _ => exact S15.s_331
    | 22, _ => exact S12.s_333
    | 23, _ => exact S14.s_335
    | 24, _ => exact S9.s_337
    | 25, _ => cases hfree2
    | 26, _ => exact S6.s_339
    | 27, _ => cases hfree2
    | 28, _ => exact S11.s_341
    | 29, _ => exact S1.s_343
    | 30, _ => exact S2.s_345
    | 31, _ => exact S8.s_347
    | 32, _ => exact S12.s_349
    | 33, _ => exact S6.s_352
    | 34, _ => exact S4.s_381
    | 35, _ => exact S8.s_384
    | 36, _ => exact S8.s_387
    | 37, _ => exact S1.s_390
    | 38, _ => exact S12.s_393
    | 39, _ => exact S1.s_396
    | 40, _ => exact S11.s_399
    | 41, _ => exact S13.s_403
    | 42, _ => exact S13.s_440
    | 43, _ => exact S15.s_444
    | 44, _ => exact S5.s_448
    | 45, _ => exact S10.s_452
    | 46, _ => exact S3.s_456
    | 47, _ => exact S7.s_460
    | 48, _ => exact S9.s_464
    | 49, _ => exact S5.s_468
    | 50, _ => exact S0.s_472
    | 51, _ => exact S13.s_476
    | 52, _ => exact S4.s_480
    | 53, _ => exact S2.s_484
    | 54, _ => exact S2.s_488
    | 55, _ => exact S15.s_492
    | 56, _ => exact S11.s_496
    | 57, _ => exact S13.s_500
    | 58, _ => exact S4.s_504
    | 59, _ => exact S5.s_508
    | 60, _ => exact S3.s_512
    | 61, _ => exact S10.s_516
    | 62, _ => exact S13.s_520
    | 63, _ => exact S13.s_524
    | b2 + 64, hb2 => omega
  | 2, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) rfl (of_decide_eq_true rfl) rfl rfl
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => exact S2.s_649
    | 1, _ => exact S13.s_650
    | 2, _ => cases hfree2
    | 3, _ => exact S8.s_653
    | 4, _ => exact S10.s_656
    | 5, _ => exact S10.s_660
    | 6, _ => exact S4.s_665
    | 7, _ => exact S4.s_671
    | 8, _ => exact S15.s_676
    | 9, _ => cases hfree2
    | 10, _ => exact S1.s_683
    | 11, _ => exact S12.s_690
    | 12, _ => exact S7.s_697
    | 13, _ => exact S11.s_704
    | 14, _ => exact S12.s_712
    | 15, _ => exact S15.s_725
    | 16, _ => exact S7.s_737
    | 17, _ => exact not_wins_transpose_iff (opp' := 67072) (defn' := 68853694464) (by decide) (by decide) S10.s_743
    | 18, _ => exact S0.s_758
    | 19, _ => exact S15.s_772
    | 20, _ => exact S15.s_790
    | 21, _ => exact S0.s_809
    | 22, _ => exact S0.s_829
    | 23, _ => exact S6.s_850
    | 24, _ => exact not_wins_transpose_iff (opp' := 66056) (defn' := 68853694464) (by decide) (by decide) S12.s_738
    | 25, _ => exact not_wins_transpose_iff (opp' := 68096) (defn' := 68853694464) (by decide) (by decide) S0.s_744
    | 26, _ => exact not_wins_transpose_iff (opp' := 590336) (defn' := 68853694464) (by decide) (by decide) S9.s_785
    | 27, _ => cases hfree2
    | 28, _ => exact S4.s_911
    | 29, _ => exact S14.s_937
    | 30, _ => exact S6.s_964
    | 31, _ => exact S5.s_992
    | 32, _ => exact not_wins_transpose_iff (opp' := 66064) (defn' := 68853694464) (by decide) (by decide) S4.s_739
    | 33, _ => exact not_wins_transpose_iff (opp' := 70144) (defn' := 68853694464) (by decide) (by decide) S15.s_745
    | 34, _ => exact not_wins_transpose_iff (opp' := 1114624) (defn' := 68853694464) (by decide) (by decide) S11.s_803
    | 35, _ => exact not_wins_transpose_iff (opp' := 268501504) (defn' := 68853694464) (by decide) (by decide) S6.s_924
    | 36, _ => cases hfree2
    | 37, _ => exact S6.s_1077
    | 38, _ => exact S4.s_1111
    | 39, _ => exact S8.s_1146
    | 40, _ => exact not_wins_transpose_iff (opp' := 66080) (defn' := 68853694464) (by decide) (by decide) S9.s_740
    | 41, _ => exact not_wins_transpose_iff (opp' := 74240) (defn' := 68853694464) (by decide) (by decide) S12.s_746
    | 42, _ => exact not_wins_transpose_iff (opp' := 2163200) (defn' := 68853694464) (by decide) (by decide) S0.s_822
    | 43, _ => exact not_wins_transpose_iff (opp' := 536936960) (defn' := 68853694464) (by decide) (by decide) S5.s_950
    | 44, _ => exact not_wins_transpose_iff (opp' := 137439019520) (defn' := 68853694464) (by decide) (by decide) S9.s_1090
    | 45, _ => exact S0.s_1246
    | 46, _ => exact S9.s_1273
    | 47, _ => exact S5.s_1316
    | 48, _ => exact not_wins_transpose_iff (opp' := 66112) (defn' := 68853694464) (by decide) (by decide) S6.s_741
    | 49, _ => exact not_wins_transpose_iff (opp' := 82432) (defn' := 68853694464) (by decide) (by decide) S8.s_747
    | 50, _ => exact not_wins_transpose_iff (opp' := 4260352) (defn' := 68853694464) (by decide) (by decide) S7.s_842
    | 51, _ => exact not_wins_transpose_iff (opp' := 1073807872) (defn' := 68853694464) (by decide) (by decide) S2.s_977
    | 52, _ => exact not_wins_transpose_iff (opp' := 274877972992) (defn' := 68853694464) (by decide) (by decide) S0.s_1124
    | 53, _ => exact not_wins_transpose_iff (opp' := 70368744243712) (defn' := 68853694464) (by decide) (by decide) S3.s_1286
    | 54, _ => exact S12.s_1417
    | 55, _ => exact S14.s_1447
    | 56, _ => exact not_wins_transpose_iff (opp' := 66176) (defn' := 68853694464) (by decide) (by decide) S13.s_742
    | 57, _ => exact not_wins_transpose_iff (opp' := 98816) (defn' := 68853694464) (by decide) (by decide) S7.s_748
    | 58, _ => exact not_wins_transpose_iff (opp' := 8454656) (defn' := 68853694464) (by decide) (by decide) S13.s_863
    | 59, _ => exact not_wins_transpose_iff (opp' := 2147549696) (defn' := 68853694464) (by decide) (by decide) S2.s_1005
    | 60, _ => exact not_wins_transpose_iff (opp' := 549755879936) (defn' := 68853694464) (by decide) (by decide) S11.s_1159
    | 61, _ => exact not_wins_transpose_iff (opp' := 140737488421376) (defn' := 68853694464) (by decide) (by decide) S13.s_1329
    | 62, _ => exact not_wins_transpose_iff (opp' := 36028797019030016) (defn' := 68853694464) (by decide) (by decide) S4.s_1460
    | 63, _ => exact S0.s_1527
    | b2 + 64, hb2 => omega
  | 3, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) rfl (of_decide_eq_true rfl) rfl rfl
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => exact S1.s_651
    | 1, _ => exact S12.s_652
    | 2, _ => exact S8.s_653
    | 3, _ => cases hfree2
    | 4, _ => exact S4.s_657
    | 5, _ => exact S10.s_661
    | 6, _ => exact S5.s_666
    | 7, _ => exact S3.s_672
    | 8, _ => exact S1.s_677
    | 9, _ => cases hfree2
    | 10, _ => exact S7.s_684
    | 11, _ => exact S15.s_691
    | 12, _ => exact S15.s_698
    | 13, _ => exact S9.s_705
    | 14, _ => exact S0.s_713
    | 15, _ => exact S2.s_726
    | 16, _ => exact S12.s_738
    | 17, _ => exact S3.s_749
    | 18, _ => exact S15.s_759
    | 19, _ => exact S4.s_773
    | 20, _ => exact S11.s_791
    | 21, _ => exact S12.s_810
    | 22, _ => exact S15.s_830
    | 23, _ => exact S1.s_851
    | 24, _ => exact S10.s_870
    | 25, _ => exact not_wins_transpose_iff (opp' := 16779776) (defn' := 68853694464) (by decide) (by decide) S11.s_875
    | 26, _ => exact not_wins_transpose_iff (opp' := 17302016) (defn' := 68853694464) (by decide) (by decide) S9.s_880
    | 27, _ => cases hfree2
    | 28, _ => exact S3.s_912
    | 29, _ => exact S14.s_938
    | 30, _ => exact S9.s_965
    | 31, _ => exact S13.s_993
    | 32, _ => exact not_wins_transpose_iff (opp' := 16777744) (defn' := 68853694464) (by decide) (by decide) S8.s_871
    | 33, _ => exact not_wins_transpose_iff (opp' := 16781824) (defn' := 68853694464) (by decide) (by decide) S3.s_876
    | 34, _ => exact not_wins_transpose_iff (opp' := 17826304) (defn' := 68853694464) (by decide) (by decide) S7.s_881
    | 35, _ => exact not_wins_transpose_iff (opp' := 285213184) (defn' := 68853694464) (by decide) (by decide) S1.s_932
    | 36, _ => cases hfree2
    | 37, _ => exact S2.s_1078
    | 38, _ => exact S0.s_1112
    | 39, _ => exact S12.s_1147
    | 40, _ => exact not_wins_transpose_iff (opp' := 16777760) (defn' := 68853694464) (by decide) (by decide) S7.s_872
    | 41, _ => exact not_wins_transpose_iff (opp' := 16785920) (defn' := 68853694464) (by decide) (by decide) S1.s_877
    | 42, _ => exact not_wins_transpose_iff (opp' := 18874880) (defn' := 68853694464) (by decide) (by decide) S1.s_882
    | 43, _ => exact not_wins_transpose_iff (opp' := 553648640) (defn' := 68853694464) (by decide) (by decide) S12.s_958
    | 44, _ => exact not_wins_transpose_iff (opp' := 137455731200) (defn' := 68853694464) (by decide) (by decide) S5.s_1098
    | 45, _ => exact S15.s_1247
    | 46, _ => exact S11.s_1274
    | 47, _ => exact S8.s_1317
    | 48, _ => exact not_wins_transpose_iff (opp' := 16777792) (defn' := 68853694464) (by decide) (by decide) S6.s_873
    | 49, _ => exact not_wins_transpose_iff (opp' := 16794112) (defn' := 68853694464) (by decide) (by decide) S11.s_878
    | 50, _ => exact not_wins_transpose_iff (opp' := 20972032) (defn' := 68853694464) (by decide) (by decide) S5.s_883
    | 51, _ => exact not_wins_transpose_iff (opp' := 1090519552) (defn' := 68853694464) (by decide) (by decide) S4.s_985
    | 52, _ => exact not_wins_transpose_iff (opp' := 274894684672) (defn' := 68853694464) (by decide) (by decide) S5.s_1132
    | 53, _ => exact not_wins_transpose_iff (opp' := 70368760955392) (defn' := 68853694464) (by decide) (by decide) S6.s_1294
    | 54, _ => exact S0.s_1418
    | 55, _ => exact S14.s_1448
    | 56, _ => exact not_wins_transpose_iff (opp' := 16777856) (defn' := 68853694464) (by decide) (by decide) S5.s_874
    | 57, _ => exact not_wins_transpose_iff (opp' := 16810496) (defn' := 68853694464) (by decide) (by decide) S4.s_879
    | 58, _ => exact not_wins_transpose_iff (opp' := 25166336) (defn' := 68853694464) (by decide) (by decide) S10.s_884
    | 59, _ => exact not_wins_transpose_iff (opp' := 2164261376) (defn' := 68853694464) (by decide) (by decide) S12.s_1013
    | 60, _ => exact not_wins_transpose_iff (opp' := 549772591616) (defn' := 68853694464) (by decide) (by decide) S6.s_1167
    | 61, _ => exact not_wins_transpose_iff (opp' := 140737505133056) (defn' := 68853694464) (by decide) (by decide) S15.s_1337
    | 62, _ => exact not_wins_transpose_iff (opp' := 36028797035741696) (defn' := 68853694464) (by decide) (by decide) S5.s_1468
    | 63, _ => exact S10.s_1528
    | b2 + 64, hb2 => omega
  | 4, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) rfl (of_decide_eq_true rfl) rfl rfl
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => exact S7.s_654
    | 1, _ => exact S11.s_655
    | 2, _ => exact S10.s_656
    | 3, _ => exact S4.s_657
    | 4, _ => cases hfree2
    | 5, _ => exact S5.s_662
    | 6, _ => exact S13.s_667
    | 7, _ => exact S2.s_673
    | 8, _ => exact S13.s_678
    | 9, _ => cases hfree2
    | 10, _ => exact S6.s_685
    | 11, _ => exact S10.s_692
    | 12, _ => exact S8.s_699
    | 13, _ => exact S8.s_706
    | 14, _ => exact S5.s_714
    | 15, _ => exact S4.s_727
    | 16, _ => exact S4.s_739
    | 17, _ => exact S7.s_750
    | 18, _ => exact S1.s_760
    | 19, _ => exact S4.s_774
    | 20, _ => exact S7.s_792
    | 21, _ => exact S3.s_811
    | 22, _ => exact S2.s_831
    | 23, _ => exact S15.s_852
    | 24, _ => exact S8.s_871
    | 25, _ => exact S8.s_885
    | 26, _ => exact S1.s_896
    | 27, _ => cases hfree2
    | 28, _ => exact S6.s_913
    | 29, _ => exact S13.s_939
    | 30, _ => exact S8.s_966
    | 31, _ => exact S9.s_994
    | 32, _ => exact S10.s_1019
    | 33, _ => exact not_wins_transpose_iff (opp' := 4294971904) (defn' := 68853694464) (by decide) (by decide) S14.s_1023
    | 34, _ => exact not_wins_transpose_iff (opp' := 4296016384) (defn' := 68853694464) (by decide) (by decide) S5.s_1027
    | 35, _ => exact not_wins_transpose_iff (opp' := 4563403264) (defn' := 68853694464) (by decide) (by decide) S11.s_1031
    | 36, _ => cases hfree2
    | 37, _ => exact S1.s_1079
    | 38, _ => exact S7.s_1113
    | 39, _ => exact S15.s_1148
    | 40, _ => exact not_wins_transpose_iff (opp' := 4294967840) (defn' := 68853694464) (by decide) (by decide) S0.s_1020
    | 41, _ => exact not_wins_transpose_iff (opp' := 4294976000) (defn' := 68853694464) (by decide) (by decide) S12.s_1024
    | 42, _ => exact not_wins_transpose_iff (opp' := 4297064960) (defn' := 68853694464) (by decide) (by decide) S13.s_1028
    | 43, _ => exact not_wins_transpose_iff (opp' := 4831838720) (defn' := 68853694464) (by decide) (by decide) S9.s_1032
    | 44, _ => exact not_wins_transpose_iff (opp' := 141733921280) (defn' := 68853694464) (by decide) (by decide) S12.s_1105
    | 45, _ => exact S6.s_1248
    | 46, _ => exact S10.s_1275
    | 47, _ => exact S13.s_1318
    | 48, _ => exact not_wins_transpose_iff (opp' := 4294967872) (defn' := 68853694464) (by decide) (by decide) S3.s_1021
    | 49, _ => exact not_wins_transpose_iff (opp' := 4294984192) (defn' := 68853694464) (by decide) (by decide) S1.s_1025
    | 50, _ => exact not_wins_transpose_iff (opp' := 4299162112) (defn' := 68853694464) (by decide) (by decide) S15.s_1029
    | 51, _ => exact not_wins_transpose_iff (opp' := 5368709632) (defn' := 68853694464) (by decide) (by decide) S0.s_1033
    | 52, _ => exact not_wins_transpose_iff (opp' := 279172874752) (defn' := 68853694464) (by decide) (by decide) S6.s_1139
    | 53, _ => exact not_wins_transpose_iff (opp' := 70373039145472) (defn' := 68853694464) (by decide) (by decide) S7.s_1301
    | 54, _ => exact S12.s_1419
    | 55, _ => exact S13.s_1449
    | 56, _ => exact not_wins_transpose_iff (opp' := 4294967936) (defn' := 68853694464) (by decide) (by decide) S10.s_1022
    | 57, _ => exact not_wins_transpose_iff (opp' := 4295000576) (defn' := 68853694464) (by decide) (by decide) S14.s_1026
    | 58, _ => exact not_wins_transpose_iff (opp' := 4303356416) (defn' := 68853694464) (by decide) (by decide) S2.s_1030
    | 59, _ => exact not_wins_transpose_iff (opp' := 6442451456) (defn' := 68853694464) (by decide) (by decide) S12.s_1034
    | 60, _ => exact not_wins_transpose_iff (opp' := 554050781696) (defn' := 68853694464) (by decide) (by decide) S4.s_1174
    | 61, _ => exact not_wins_transpose_iff (opp' := 140741783323136) (defn' := 68853694464) (by decide) (by decide) S12.s_1344
    | 62, _ => exact not_wins_transpose_iff (opp' := 36028801313931776) (defn' := 68853694464) (by decide) (by decide) S8.s_1475
    | 63, _ => exact S11.s_1529
    | b2 + 64, hb2 => omega
  | 5, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) rfl (of_decide_eq_true rfl) rfl rfl
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => exact S6.s_658
    | 1, _ => exact S5.s_659
    | 2, _ => exact S10.s_660
    | 3, _ => exact S10.s_661
    | 4, _ => exact S5.s_662
    | 5, _ => cases hfree2
    | 6, _ => exact S0.s_668
    | 7, _ => exact S1.s_674
    | 8, _ => exact S14.s_679
    | 9, _ => cases hfree2
    | 10, _ => exact S11.s_686
    | 11, _ => exact S1.s_693
    | 12, _ => exact S14.s_700
    | 13, _ => exact S14.s_707
    | 14, _ => exact S11.s_715
    | 15, _ => exact S5.s_728
    | 16, _ => exact S9.s_740
    | 17, _ => exact S11.s_751
    | 18, _ => exact S0.s_761
    | 19, _ => exact S11.s_775
    | 20, _ => exact S14.s_793
    | 21, _ => exact S4.s_812
    | 22, _ => exact S1.s_832
    | 23, _ => exact S14.s_853
    | 24, _ => exact S7.s_872
    | 25, _ => exact S15.s_886
    | 26, _ => exact S10.s_897
    | 27, _ => cases hfree2
    | 28, _ => exact S6.s_914
    | 29, _ => exact S2.s_940
    | 30, _ => exact S5.s_967
    | 31, _ => exact S3.s_995
    | 32, _ => exact S0.s_1020
    | 33, _ => exact S4.s_1035
    | 34, _ => exact S10.s_1048
    | 35, _ => exact S8.s_1062
    | 36, _ => cases hfree2
    | 37, _ => exact S1.s_1080
    | 38, _ => exact S14.s_1114
    | 39, _ => exact S7.s_1149
    | 40, _ => exact S3.s_1180
    | 41, _ => exact not_wins_transpose_iff (opp' := 1099511636480) (defn' := 68853694464) (by decide) (by decide) S12.s_1183
    | 42, _ => exact not_wins_transpose_iff (opp' := 1099513725440) (defn' := 68853694464) (by decide) (by decide) S2.s_1186
    | 43, _ => exact not_wins_transpose_iff (opp' := 1100048499200) (defn' := 68853694464) (by decide) (by decide) S1.s_1189
    | 44, _ => exact not_wins_transpose_iff (opp' := 1236950581760) (defn' := 68853694464) (by decide) (by decide) S2.s_1192
    | 45, _ => exact S15.s_1249
    | 46, _ => exact S13.s_1276
    | 47, _ => exact S2.s_1319
    | 48, _ => exact not_wins_transpose_iff (opp' := 1099511628352) (defn' := 68853694464) (by decide) (by decide) S15.s_1181
    | 49, _ => exact not_wins_transpose_iff (opp' := 1099511644672) (defn' := 68853694464) (by decide) (by decide) S2.s_1184
    | 50, _ => exact not_wins_transpose_iff (opp' := 1099515822592) (defn' := 68853694464) (by decide) (by decide) S13.s_1187
    | 51, _ => exact not_wins_transpose_iff (opp' := 1100585370112) (defn' := 68853694464) (by decide) (by decide) S1.s_1190
    | 52, _ => exact not_wins_transpose_iff (opp' := 1374389535232) (defn' := 68853694464) (by decide) (by decide) S1.s_1193
    | 53, _ => exact not_wins_transpose_iff (opp' := 71468255805952) (defn' := 68853694464) (by decide) (by decide) S10.s_1308
    | 54, _ => exact S11.s_1420
    | 55, _ => exact S13.s_1450
    | 56, _ => exact not_wins_transpose_iff (opp' := 1099511628416) (defn' := 68853694464) (by decide) (by decide) S4.s_1182
    | 57, _ => exact not_wins_transpose_iff (opp' := 1099511661056) (defn' := 68853694464) (by decide) (by decide) S3.s_1185
    | 58, _ => exact not_wins_transpose_iff (opp' := 1099520016896) (defn' := 68853694464) (by decide) (by decide) S0.s_1188
    | 59, _ => exact not_wins_transpose_iff (opp' := 1101659111936) (defn' := 68853694464) (by decide) (by decide) S14.s_1191
    | 60, _ => exact not_wins_transpose_iff (opp' := 1649267442176) (defn' := 68853694464) (by decide) (by decide) S0.s_1194
    | 61, _ => exact not_wins_transpose_iff (opp' := 141836999983616) (defn' := 68853694464) (by decide) (by decide) S11.s_1351
    | 62, _ => exact not_wins_transpose_iff (opp' := 36029896530592256) (defn' := 68853694464) (by decide) (by decide) S6.s_1482
    | 63, _ => exact S10.s_1530
    | b2 + 64, hb2 => omega
  | 6, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) rfl (of_decide_eq_true rfl) rfl rfl
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => exact S1.s_663
    | 1, _ => exact S3.s_664
    | 2, _ => exact S4.s_665
    | 3, _ => exact S5.s_666
    | 4, _ => exact S13.s_667
    | 5, _ => exact S0.s_668
    | 6, _ => cases hfree2
    | 7, _ => exact S2.s_675
    | 8, _ => exact S14.s_680
    | 9, _ => cases hfree2
    | 10, _ => exact S12.s_687
    | 11, _ => exact S2.s_694
    | 12, _ => exact S8.s_701
    | 13, _ => exact S3.s_708
    | 14, _ => exact S9.s_716
    | 15, _ => exact S4.s_729
    | 16, _ => exact S6.s_741
    | 17, _ => exact S10.s_752
    | 18, _ => exact S6.s_762
    | 19, _ => exact S8.s_776
    | 20, _ => exact S6.s_794
    | 21, _ => exact S10.s_813
    | 22, _ => exact S2.s_833
    | 23, _ => exact S2.s_854
    | 24, _ => exact S6.s_873
    | 25, _ => exact S9.s_887
    | 26, _ => exact S8.s_898
    | 27, _ => cases hfree2
    | 28, _ => exact S9.s_915
    | 29, _ => exact S8.s_941
    | 30, _ => exact S4.s_968
    | 31, _ => exact S4.s_996
    | 32, _ => exact S3.s_1021
    | 33, _ => exact S0.s_1036
    | 34, _ => exact S11.s_1049
    | 35, _ => exact S10.s_1063
    | 36, _ => cases hfree2
    | 37, _ => exact S8.s_1081
    | 38, _ => exact S7.s_1115
    | 39, _ => exact S14.s_1150
    | 40, _ => exact S15.s_1181
    | 41, _ => exact S15.s_1195
    | 42, _ => exact S4.s_1208
    | 43, _ => exact S12.s_1221
    | 44, _ => exact S8.s_1233
    | 45, _ => exact S15.s_1250
    | 46, _ => exact S9.s_1277
    | 47, _ => exact S13.s_1320
    | 48, _ => exact S5.s_1358
    | 49, _ => exact not_wins_transpose_iff (opp' := 281474976727552) (defn' := 68853694464) (by decide) (by decide) S11.s_1360
    | 50, _ => exact not_wins_transpose_iff (opp' := 281474980905472) (defn' := 68853694464) (by decide) (by decide) S4.s_1362
    | 51, _ => exact not_wins_transpose_iff (opp' := 281476050452992) (defn' := 68853694464) (by decide) (by decide) S10.s_1364
    | 52, _ => exact not_wins_transpose_iff (opp' := 281749854618112) (defn' := 68853694464) (by decide) (by decide) S4.s_1366
    | 53, _ => exact not_wins_transpose_iff (opp' := 351843720888832) (defn' := 68853694464) (by decide) (by decide) S8.s_1368
    | 54, _ => exact S1.s_1421
    | 55, _ => exact S7.s_1451
    | 56, _ => exact not_wins_transpose_iff (opp' := 281474976711296) (defn' := 68853694464) (by decide) (by decide) S9.s_1359
    | 57, _ => exact not_wins_transpose_iff (opp' := 281474976743936) (defn' := 68853694464) (by decide) (by decide) S13.s_1361
    | 58, _ => exact not_wins_transpose_iff (opp' := 281474985099776) (defn' := 68853694464) (by decide) (by decide) S3.s_1363
    | 59, _ => exact not_wins_transpose_iff (opp' := 281477124194816) (defn' := 68853694464) (by decide) (by decide) S12.s_1365
    | 60, _ => exact not_wins_transpose_iff (opp' := 282024732525056) (defn' := 68853694464) (by decide) (by decide) S9.s_1367
    | 61, _ => exact not_wins_transpose_iff (opp' := 422212465066496) (defn' := 68853694464) (by decide) (by decide) S8.s_1369
    | 62, _ => exact not_wins_transpose_iff (opp' := 36310271995675136) (defn' := 68853694464) (by decide) (by decide) S2.s_1490
    | 63, _ => exact S2.s_1531
    | b2 + 64, hb2 => omega
  | 7, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) rfl (of_decide_eq_true rfl) rfl rfl
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => exact S2.s_669
    | 1, _ => exact S14.s_670
    | 2, _ => exact S4.s_671
    | 3, _ => exact S3.s_672
    | 4, _ => exact S2.s_673
    | 5, _ => exact S1.s_674
    | 6, _ => exact S2.s_675
    | 7, _ => cases hfree2
    | 8, _ => exact S12.s_681
    | 9, _ => cases hfree2
    | 10, _ => exact S2.s_688
    | 11, _ => exact S8.s_695
    | 12, _ => exact S7.s_702
    | 13, _ => exact S7.s_709
    | 14, _ => exact S0.s_717
    | 15, _ => exact S11.s_730
    | 16, _ => exact S13.s_742
    | 17, _ => exact S12.s_753
    | 18, _ => exact S9.s_763
    | 19, _ => exact S10.s_777
    | 20, _ => exact S5.s_795
    | 21, _ => exact S3.s_814
    | 22, _ => exact S0.s_834
    | 23, _ => exact S8.s_855
    | 24, _ => exact S5.s_874
    | 25, _ => exact S12.s_888
    | 26, _ => exact S3.s_899
    | 27, _ => cases hfree2
    | 28, _ => exact S2.s_916
    | 29, _ => exact S14.s_942
    | 30, _ => exact S14.s_969
    | 31, _ => exact S14.s_997
    | 32, _ => exact S10.s_1022
    | 33, _ => exact S7.s_1037
    | 34, _ => exact S13.s_1050
    | 35, _ => exact S9.s_1064
    | 36, _ => cases hfree2
    | 37, _ => exact S10.s_1082
    | 38, _ => exact S12.s_1116
    | 39, _ => exact S0.s_1151
    | 40, _ => exact S4.s_1182
    | 41, _ => exact S14.s_1196
    | 42, _ => exact S3.s_1209
    | 43, _ => exact S11.s_1222
    | 44, _ => exact S7.s_1234
    | 45, _ => exact S14.s_1251
    | 46, _ => exact S6.s_1278
    | 47, _ => exact S4.s_1321
    | 48, _ => exact S9.s_1359
    | 49, _ => exact S7.s_1370
    | 50, _ => exact S2.s_1381
    | 51, _ => exact S14.s_1391
    | 52, _ => exact S4.s_1400
    | 53, _ => exact S3.s_1408
    | 54, _ => exact S4.s_1422
    | 55, _ => exact S12.s_1452
    | 56, _ => exact S5.s_1497
    | 57, _ => exact not_wins_transpose_iff (opp' := 72057594037961216) (defn' := 68853694464) (by decide) (by decide) S13.s_1498
    | 58, _ => exact not_wins_transpose_iff (opp' := 72057594046317056) (defn' := 68853694464) (by decide) (by decide) S2.s_1499
    | 59, _ => exact not_wins_transpose_iff (opp' := 72057596185412096) (defn' := 68853694464) (by decide) (by decide) S13.s_1500
    | 60, _ => exact not_wins_transpose_iff (opp' := 72058143793742336) (defn' := 68853694464) (by decide) (by decide) S4.s_1501
    | 61, _ => exact not_wins_transpose_iff (opp' := 72198331526283776) (defn' := 68853694464) (by decide) (by decide) S15.s_1502
    | 62, _ => exact not_wins_transpose_iff (opp' := 108086391056892416) (defn' := 68853694464) (by decide) (by decide) S5.s_1503
    | 63, _ => exact S9.s_1532
    | b2 + 64, hb2 => omega
  | 8, _ =>
    apply step_sound lineMasks8Lit_eq (d := 11) rfl (of_decide_eq_true rfl) rfl rfl
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => exact S6.s_0
    | 1, _ => exact S0.s_1
    | 2, _ => exact S0.s_2
    | 3, _ => exact S12.s_3
    | 4, _ => exact S3.s_4
    | 5, _ => exact S12.s_5
    | 6, _ => exact S15.s_6
    | 7, _ => exact S5.s_7
    | 8, _ => cases hfree2
    | 9, _ => cases hfree2
    | 10, _ => exact S4.s_16
    | 11, _ => cases hfree2
    | 12, _ => exact S5.s_25
    | 13, _ => exact S11.s_35
    | 14, _ => exact S10.s_38
    | 15, _ => exact S9.s_42
    | 16, _ => exact S0.s_46
    | 17, _ => exact S6.s_50
    | 18, _ => exact S12.s_54
    | 19, _ => exact S4.s_58
    | 20, _ => exact S0.s_62
    | 21, _ => exact S7.s_66
    | 22, _ => exact S2.s_70
    | 23, _ => exact S2.s_74
    | 24, _ => exact S13.s_78
    | 25, _ => exact S14.s_82
    | 26, _ => exact S1.s_86
    | 27, _ => cases hfree2
    | 28, _ => exact S12.s_90
    | 29, _ => exact S11.s_94
    | 30, _ => exact S9.s_98
    | 31, _ => exact S4.s_102
    | 32, _ => exact S9.s_106
    | 33, _ => exact S5.s_110
    | 34, _ => exact S11.s_114
    | 35, _ => exact S3.s_118
    | 36, _ => exact S2.s_122
    | 37, _ => exact S4.s_126
    | 38, _ => exact S11.s_130
    | 39, _ => exact S0.s_134
    | 40, _ => exact S5.s_138
    | 41, _ => exact S9.s_142
    | 42, _ => exact S12.s_146
    | 43, _ => exact S11.s_150
    | 44, _ => exact S6.s_154
    | 45, _ => exact S14.s_158
    | 46, _ => exact S1.s_162
    | 47, _ => exact S1.s_166
    | 48, _ => exact S10.s_170
    | 49, _ => exact S8.s_174
    | 50, _ => exact S7.s_178
    | 51, _ => exact S15.s_182
    | 52, _ => exact S13.s_186
    | 53, _ => exact S14.s_190
    | 54, _ => exact S6.s_194
    | 55, _ => exact S8.s_198
    | 56, _ => exact S0.s_202
    | 57, _ => exact S8.s_206
    | 58, _ => exact S7.s_210
    | 59, _ => exact S0.s_214
    | 60, _ => exact S9.s_218
    | 61, _ => exact S13.s_222
    | 62, _ => exact S2.s_226
    | 63, _ => exact S4.s_230
    | b2 + 64, hb2 => omega
  | 9, _ => cases hfree1
  | 10, _ =>
    apply step_sound lineMasks8Lit_eq (d := 11) rfl (of_decide_eq_true rfl) rfl rfl
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => exact S6.s_8
    | 1, _ => exact S8.s_9
    | 2, _ => exact S15.s_10
    | 3, _ => exact S14.s_11
    | 4, _ => exact S1.s_12
    | 5, _ => exact S13.s_13
    | 6, _ => exact S8.s_14
    | 7, _ => exact S2.s_15
    | 8, _ => exact S4.s_16
    | 9, _ => cases hfree2
    | 10, _ => cases hfree2
    | 11, _ => cases hfree2
    | 12, _ => exact S0.s_26
    | 13, _ => exact S12.s_36
    | 14, _ => exact S1.s_39
    | 15, _ => exact S13.s_43
    | 16, _ => exact S13.s_47
    | 17, _ => exact S13.s_51
    | 18, _ => exact S1.s_55
    | 19, _ => exact S5.s_59
    | 20, _ => exact S6.s_63
    | 21, _ => exact S5.s_67
    | 22, _ => exact S14.s_71
    | 23, _ => exact S15.s_75
    | 24, _ => exact S13.s_79
    | 25, _ => exact S6.s_83
    | 26, _ => exact S4.s_87
    | 27, _ => cases hfree2
    | 28, _ => exact S5.s_91
    | 29, _ => exact S15.s_95
    | 30, _ => exact S11.s_99
    | 31, _ => exact S7.s_103
    | 32, _ => exact S14.s_107
    | 33, _ => exact S7.s_111
    | 34, _ => exact S3.s_115
    | 35, _ => exact S7.s_119
    | 36, _ => exact S14.s_123
    | 37, _ => exact S10.s_127
    | 38, _ => exact S6.s_131
    | 39, _ => exact S5.s_135
    | 40, _ => exact S2.s_139
    | 41, _ => exact S9.s_143
    | 42, _ => exact S15.s_147
    | 43, _ => exact S7.s_151
    | 44, _ => exact S13.s_155
    | 45, _ => exact S5.s_159
    | 46, _ => exact S6.s_163
    | 47, _ => exact S14.s_167
    | 48, _ => exact S12.s_171
    | 49, _ => exact S2.s_175
    | 50, _ => exact S15.s_179
    | 51, _ => exact S6.s_183
    | 52, _ => exact S7.s_187
    | 53, _ => exact S3.s_191
    | 54, _ => exact S1.s_195
    | 55, _ => exact S11.s_199
    | 56, _ => exact S6.s_203
    | 57, _ => exact S5.s_207
    | 58, _ => exact S5.s_211
    | 59, _ => exact S7.s_215
    | 60, _ => exact S9.s_219
    | 61, _ => exact S0.s_223
    | 62, _ => exact S12.s_227
    | 63, _ => exact S15.s_231
    | b2 + 64, hb2 => omega
  | 11, _ =>
    apply step_sound lineMasks8Lit_eq (d := 12) rfl (of_decide_eq_true rfl) rfl rfl
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => exact S13.s_234
    | 1, _ => exact S12.s_235
    | 2, _ => exact S0.s_236
    | 3, _ => exact S12.s_237
    | 4, _ => exact S9.s_238
    | 5, _ => exact S11.s_239
    | 6, _ => exact S15.s_240
    | 7, _ => exact S8.s_241
    | 8, _ => exact S0.s_242
    | 9, _ => cases hfree2
    | 10, _ => exact S7.s_243
    | 11, _ => cases hfree2
    | 12, _ => cases hfree2
    | 13, _ => exact S0.s_244
    | 14, _ => exact S3.s_245
    | 15, _ => exact S15.s_246
    | 16, _ => exact S9.s_247
    | 17, _ => exact S10.s_248
    | 18, _ => exact S0.s_249
    | 19, _ => exact S8.s_250
    | 20, _ => exact S14.s_251
    | 21, _ => exact S5.s_252
    | 22, _ => exact S5.s_253
    | 23, _ => exact S14.s_254
    | 24, _ => exact S12.s_255
    | 25, _ => exact S4.s_256
    | 26, _ => exact S1.s_257
    | 27, _ => cases hfree2
    | 28, _ => exact S9.s_258
    | 29, _ => exact S7.s_259
    | 30, _ => exact S2.s_260
    | 31, _ => exact S2.s_261
    | 32, _ => exact S6.s_262
    | 33, _ => exact S6.s_263
    | 34, _ => exact S15.s_264
    | 35, _ => exact S1.s_265
    | 36, _ => exact S11.s_266
    | 37, _ => exact S1.s_267
    | 38, _ => exact S5.s_268
    | 39, _ => exact S15.s_269
    | 40, _ => exact S5.s_270
    | 41, _ => exact S12.s_271
    | 42, _ => exact S5.s_272
    | 43, _ => exact S3.s_273
    | 44, _ => exact S10.s_274
    | 45, _ => exact S0.s_275
    | 46, _ => exact S13.s_276
    | 47, _ => exact S11.s_277
    | 48, _ => exact S6.s_278
    | 49, _ => exact S10.s_279
    | 50, _ => exact S10.s_280
    | 51, _ => exact S3.s_281
    | 52, _ => exact S12.s_282
    | 53, _ => exact S11.s_283
    | 54, _ => exact S0.s_284
    | 55, _ => exact S10.s_285
    | 56, _ => exact S9.s_286
    | 57, _ => exact S15.s_287
    | 58, _ => exact S10.s_288
    | 59, _ => exact S5.s_289
    | 60, _ => exact S3.s_290
    | 61, _ => exact S11.s_291
    | 62, _ => exact S15.s_292
    | 63, _ => exact S10.s_293
    | b2 + 64, hb2 => omega
  | 12, _ =>
    apply step_sound lineMasks8Lit_eq (d := 11) rfl (of_decide_eq_true rfl) rfl rfl
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => exact S4.s_17
    | 1, _ => exact S4.s_18
    | 2, _ => exact S11.s_19
    | 3, _ => exact S13.s_20
    | 4, _ => exact S8.s_21
    | 5, _ => exact S11.s_22
    | 6, _ => exact S13.s_23
    | 7, _ => exact S0.s_24
    | 8, _ => exact S5.s_25
    | 9, _ => cases hfree2
    | 10, _ => exact S0.s_26
    | 11, _ => cases hfree2
    | 12, _ => cases hfree2
    | 13, _ => exact S9.s_37
    | 14, _ => exact S15.s_40
    | 15, _ => exact S15.s_44
    | 16, _ => exact S9.s_48
    | 17, _ => exact S3.s_52
    | 18, _ => exact S9.s_56
    | 19, _ => exact S13.s_60
    | 20, _ => exact S15.s_64
    | 21, _ => exact S12.s_68
    | 22, _ => exact S3.s_72
    | 23, _ => exact S11.s_76
    | 24, _ => exact S1.s_80
    | 25, _ => exact S10.s_84
    | 26, _ => exact S11.s_88
    | 27, _ => cases hfree2
    | 28, _ => exact S10.s_92
    | 29, _ => exact S12.s_96
    | 30, _ => exact S14.s_100
    | 31, _ => exact S12.s_104
    | 32, _ => exact S0.s_108
    | 33, _ => exact S4.s_112
    | 34, _ => exact S13.s_116
    | 35, _ => exact S10.s_120
    | 36, _ => exact S6.s_124
    | 37, _ => exact S2.s_128
    | 38, _ => exact S12.s_132
    | 39, _ => exact S2.s_136
    | 40, _ => exact S13.s_140
    | 41, _ => exact S9.s_144
    | 42, _ => exact S0.s_148
    | 43, _ => exact S6.s_152
    | 44, _ => exact S14.s_156
    | 45, _ => exact S1.s_160
    | 46, _ => exact S14.s_164
    | 47, _ => exact S15.s_168
    | 48, _ => exact S2.s_172
    | 49, _ => exact S13.s_176
    | 50, _ => exact S3.s_180
    | 51, _ => exact S5.s_184
    | 52, _ => exact S5.s_188
    | 53, _ => exact S2.s_192
    | 54, _ => exact S5.s_196
    | 55, _ => exact S8.s_200
    | 56, _ => exact S15.s_204
    | 57, _ => exact S12.s_208
    | 58, _ => exact S15.s_212
    | 59, _ => exact S3.s_216
    | 60, _ => exact S11.s_220
    | 61, _ => exact S1.s_224
    | 62, _ => exact S5.s_228
    | 63, _ => exact S11.s_232
    | b2 + 64, hb2 => omega
  | 13, _ =>
    apply step_sound lineMasks8Lit_eq (d := 11) rfl (of_decide_eq_true rfl) rfl rfl
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => exact S2.s_27
    | 1, _ => exact S4.s_28
    | 2, _ => exact S7.s_29
    | 3, _ => exact S7.s_30
    | 4, _ => exact S15.s_31
    | 5, _ => exact S3.s_32
    | 6, _ => exact S10.s_33
    | 7, _ => exact S15.s_34
    | 8, _ => exact S11.s_35
    | 9, _ => cases hfree2
    | 10, _ => exact S12.s_36
    | 11, _ => cases hfree2
    | 12, _ => exact S9.s_37
    | 13, _ => cases hfree2
    | 14, _ => exact S11.s_41
    | 15, _ => exact S6.s_45
    | 16, _ => exact S7.s_49
    | 17, _ => exact S12.s_53
    | 18, _ => exact S7.s_57
    | 19, _ => exact S8.s_61
    | 20, _ => exact S0.s_65
    | 21, _ => exact S15.s_69
    | 22, _ => exact S3.s_73
    | 23, _ => exact S12.s_77
    | 24, _ => exact S6.s_81
    | 25, _ => exact S3.s_85
    | 26, _ => exact S10.s_89
    | 27, _ => cases hfree2
    | 28, _ => exact S2.s_93
    | 29, _ => exact S5.s_97
    | 30, _ => exact S13.s_101
    | 31, _ => exact S14.s_105
    | 32, _ => exact S10.s_109
    | 33, _ => exact S9.s_113
    | 34, _ => exact S4.s_117
    | 35, _ => exact S11.s_121
    | 36, _ => exact S6.s_125
    | 37, _ => exact S14.s_129
    | 38, _ => exact S3.s_133
    | 39, _ => exact S0.s_137
    | 40, _ => exact S4.s_141
    | 41, _ => exact S4.s_145
    | 42, _ => exact S6.s_149
    | 43, _ => exact S8.s_153
    | 44, _ => exact S0.s_157
    | 45, _ => exact S14.s_161
    | 46, _ => exact S10.s_165
    | 47, _ => exact S9.s_169
    | 48, _ => exact S10.s_173
    | 49, _ => exact S1.s_177
    | 50, _ => exact S14.s_181
    | 51, _ => exact S4.s_185
    | 52, _ => exact S8.s_189
    | 53, _ => exact S14.s_193
    | 54, _ => exact S5.s_197
    | 55, _ => exact S8.s_201
    | 56, _ => exact S13.s_205
    | 57, _ => exact S5.s_209
    | 58, _ => exact S0.s_213
    | 59, _ => exact S1.s_217
    | 60, _ => exact S11.s_221
    | 61, _ => exact S4.s_225
    | 62, _ => exact S9.s_229
    | 63, _ => exact S11.s_233
    | b2 + 64, hb2 => omega
  | 14, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) rfl (of_decide_eq_true rfl) rfl rfl
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => exact S10.s_710
    | 1, _ => exact S13.s_711
    | 2, _ => exact S12.s_712
    | 3, _ => exact S0.s_713
    | 4, _ => exact S5.s_714
    | 5, _ => exact S11.s_715
    | 6, _ => exact S9.s_716
    | 7, _ => exact S0.s_717
    | 8, _ => exact S8.s_718
    | 9, _ => cases hfree2
    | 10, _ => exact S11.s_719
    | 11, _ => exact S11.s_720
    | 12, _ => exact S5.s_721
    | 13, _ => exact S15.s_722
    | 14, _ => cases hfree2
    | 15, _ => exact S13.s_736
    | 16, _ => exact S8.s_747
    | 17, _ => exact S14.s_754
    | 18, _ => exact S2.s_768
    | 19, _ => exact S1.s_783
    | 20, _ => exact S7.s_801
    | 21, _ => exact S3.s_820
    | 22, _ => exact S10.s_840
    | 23, _ => exact S7.s_861
    | 24, _ => exact S11.s_878
    | 25, _ => exact S7.s_889
    | 26, _ => exact S4.s_902
    | 27, _ => cases hfree2
    | 28, _ => exact S15.s_922
    | 29, _ => exact S7.s_948
    | 30, _ => exact S10.s_975
    | 31, _ => exact S12.s_1003
    | 32, _ => exact S1.s_1025
    | 33, _ => exact S10.s_1038
    | 34, _ => exact S10.s_1052
    | 35, _ => exact S7.s_1066
    | 36, _ => cases hfree2
    | 37, _ => exact S2.s_1088
    | 38, _ => exact S7.s_1122
    | 39, _ => exact S12.s_1157
    | 40, _ => exact S2.s_1184
    | 41, _ => exact S13.s_1197
    | 42, _ => exact S9.s_1210
    | 43, _ => exact S10.s_1223
    | 44, _ => exact S7.s_1235
    | 45, _ => exact S5.s_1256
    | 46, _ => exact S4.s_1284
    | 47, _ => exact S3.s_1327
    | 48, _ => exact S11.s_1360
    | 49, _ => exact S10.s_1371
    | 50, _ => exact not_wins_transpose_iff (opp' := 562949957616128) (defn' := 68853694464) (by decide) (by decide) S15.s_1373
    | 51, _ => exact not_wins_transpose_iff (opp' := 562951027163648) (defn' := 68853694464) (by decide) (by decide) S9.s_1375
    | 52, _ => exact not_wins_transpose_iff (opp' := 563224831328768) (defn' := 68853694464) (by decide) (by decide) S7.s_1377
    | 53, _ => exact not_wins_transpose_iff (opp' := 633318697599488) (defn' := 68853694464) (by decide) (by decide) S8.s_1379
    | 54, _ => exact S10.s_1427
    | 55, _ => exact S15.s_1458
    | 56, _ => exact not_wins_transpose_iff (opp' := 562949953421952) (defn' := 68853694464) (by decide) (by decide) S7.s_1370
    | 57, _ => exact not_wins_transpose_iff (opp' := 562949953454592) (defn' := 68853694464) (by decide) (by decide) S0.s_1372
    | 58, _ => exact not_wins_transpose_iff (opp' := 562949961810432) (defn' := 68853694464) (by decide) (by decide) S15.s_1374
    | 59, _ => exact not_wins_transpose_iff (opp' := 562952100905472) (defn' := 68853694464) (by decide) (by decide) S3.s_1376
    | 60, _ => exact not_wins_transpose_iff (opp' := 563499709235712) (defn' := 68853694464) (by decide) (by decide) S10.s_1378
    | 61, _ => exact not_wins_transpose_iff (opp' := 703687441777152) (defn' := 68853694464) (by decide) (by decide) S11.s_1380
    | 62, _ => exact not_wins_transpose_iff (opp' := 36591746972385792) (defn' := 68853694464) (by decide) (by decide) S1.s_1491
    | 63, _ => exact S1.s_1537
    | b2 + 64, hb2 => omega
  | 15, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) rfl (of_decide_eq_true rfl) rfl rfl
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => exact S6.s_723
    | 1, _ => exact S12.s_724
    | 2, _ => exact S15.s_725
    | 3, _ => exact S2.s_726
    | 4, _ => exact S4.s_727
    | 5, _ => exact S5.s_728
    | 6, _ => exact S4.s_729
    | 7, _ => exact S11.s_730
    | 8, _ => exact S10.s_731
    | 9, _ => cases hfree2
    | 10, _ => exact S1.s_732
    | 11, _ => exact S9.s_733
    | 12, _ => exact S1.s_734
    | 13, _ => exact S14.s_735
    | 14, _ => exact S13.s_736
    | 15, _ => cases hfree2
    | 16, _ => exact S7.s_748
    | 17, _ => exact S13.s_755
    | 18, _ => exact S15.s_769
    | 19, _ => exact S14.s_784
    | 20, _ => exact S3.s_802
    | 21, _ => exact S3.s_821
    | 22, _ => exact S15.s_841
    | 23, _ => exact S5.s_862
    | 24, _ => exact S4.s_879
    | 25, _ => exact S10.s_890
    | 26, _ => exact S6.s_903
    | 27, _ => cases hfree2
    | 28, _ => exact S1.s_923
    | 29, _ => exact S14.s_949
    | 30, _ => exact S8.s_976
    | 31, _ => exact S10.s_1004
    | 32, _ => exact S14.s_1026
    | 33, _ => exact S5.s_1039
    | 34, _ => exact S12.s_1053
    | 35, _ => exact S9.s_1067
    | 36, _ => cases hfree2
    | 37, _ => exact S8.s_1089
    | 38, _ => exact S3.s_1123
    | 39, _ => exact S6.s_1158
    | 40, _ => exact S3.s_1185
    | 41, _ => exact S13.s_1198
    | 42, _ => exact S6.s_1211
    | 43, _ => exact S9.s_1224
    | 44, _ => exact S11.s_1236
    | 45, _ => exact S9.s_1257
    | 46, _ => exact S7.s_1285
    | 47, _ => exact S2.s_1328
    | 48, _ => exact S13.s_1361
    | 49, _ => exact S0.s_1372
    | 50, _ => exact S2.s_1382
    | 51, _ => exact S7.s_1392
    | 52, _ => exact S11.s_1401
    | 53, _ => exact S2.s_1409
    | 54, _ => exact S9.s_1428
    | 55, _ => exact S4.s_1459
    | 56, _ => exact S13.s_1498
    | 57, _ => exact S12.s_1504
    | 58, _ => exact not_wins_transpose_iff (opp' := 144115188084244992) (defn' := 68853694464) (by decide) (by decide) S0.s_1505
    | 59, _ => exact not_wins_transpose_iff (opp' := 144115190223340032) (defn' := 68853694464) (by decide) (by decide) S6.s_1506
    | 60, _ => exact not_wins_transpose_iff (opp' := 144115737831670272) (defn' := 68853694464) (by decide) (by decide) S3.s_1507
    | 61, _ => exact not_wins_transpose_iff (opp' := 144255925564211712) (defn' := 68853694464) (by decide) (by decide) S12.s_1508
    | 62, _ => exact not_wins_transpose_iff (opp' := 180143985094820352) (defn' := 68853694464) (by decide) (by decide) S5.s_1509
    | 63, _ => exact S12.s_1538
    | b2 + 64, hb2 => omega
  | 16, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) rfl (of_decide_eq_true rfl) rfl rfl
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => exact not_wins_transpose_iff (opp' := 517) (defn' := 68853694464) (by decide) (by decide) S2.s_649
    | 1, _ => exact not_wins_transpose_iff (opp' := 772) (defn' := 68853694464) (by decide) (by decide) S15.s_676
    | 2, _ => exact S7.s_737
    | 3, _ => exact S12.s_738
    | 4, _ => exact S4.s_739
    | 5, _ => exact S9.s_740
    | 6, _ => exact S6.s_741
    | 7, _ => exact S13.s_742
    | 8, _ => exact not_wins_transpose_iff (opp' := 518) (defn' := 68853694464) (by decide) (by decide) S13.s_650
    | 9, _ => cases hfree2
    | 10, _ => exact S10.s_743
    | 11, _ => exact S0.s_744
    | 12, _ => exact S15.s_745
    | 13, _ => exact S12.s_746
    | 14, _ => exact S8.s_747
    | 15, _ => exact S7.s_748
    | 16, _ => cases hfree2
    | 17, _ => exact not_wins_transpose_iff (opp' := 1540) (defn' := 68853694464) (by decide) (by decide) S1.s_683
    | 18, _ => exact not_wins_transpose_iff (opp' := 262660) (defn' := 68853694464) (by decide) (by decide) S0.s_758
    | 19, _ => exact S9.s_785
    | 20, _ => exact S11.s_803
    | 21, _ => exact S0.s_822
    | 22, _ => exact S7.s_842
    | 23, _ => exact S13.s_863
    | 24, _ => exact not_wins_transpose_iff (opp' := 524) (defn' := 68853694464) (by decide) (by decide) S8.s_653
    | 25, _ => exact not_wins_transpose_iff (opp' := 2564) (defn' := 68853694464) (by decide) (by decide) S12.s_690
    | 26, _ => exact not_wins_transpose_iff (opp' := 524804) (defn' := 68853694464) (by decide) (by decide) S15.s_772
    | 27, _ => cases hfree2
    | 28, _ => exact S6.s_924
    | 29, _ => exact S5.s_950
    | 30, _ => exact S2.s_977
    | 31, _ => exact S2.s_1005
    | 32, _ => exact not_wins_transpose_iff (opp' := 532) (defn' := 68853694464) (by decide) (by decide) S10.s_656
    | 33, _ => exact not_wins_transpose_iff (opp' := 4612) (defn' := 68853694464) (by decide) (by decide) S7.s_697
    | 34, _ => exact not_wins_transpose_iff (opp' := 1049092) (defn' := 68853694464) (by decide) (by decide) S15.s_790
    | 35, _ => exact not_wins_transpose_iff (opp' := 268435972) (defn' := 68853694464) (by decide) (by decide) S4.s_911
    | 36, _ => cases hfree2
    | 37, _ => exact S9.s_1090
    | 38, _ => exact S0.s_1124
    | 39, _ => exact S11.s_1159
    | 40, _ => exact not_wins_transpose_iff (opp' := 548) (defn' := 68853694464) (by decide) (by decide) S10.s_660
    | 41, _ => exact not_wins_transpose_iff (opp' := 8708) (defn' := 68853694464) (by decide) (by decide) S11.s_704
    | 42, _ => exact not_wins_transpose_iff (opp' := 2097668) (defn' := 68853694464) (by decide) (by decide) S0.s_809
    | 43, _ => exact not_wins_transpose_iff (opp' := 536871428) (defn' := 68853694464) (by decide) (by decide) S14.s_937
    | 44, _ => exact not_wins_transpose_iff (opp' := 137438953988) (defn' := 68853694464) (by decide) (by decide) S6.s_1077
    | 45, _ => exact not_wins_transpose_iff (opp' := 35184372089348) (defn' := 68853694464) (by decide) (by decide) S0.s_1246
    | 46, _ => exact S3.s_1286
    | 47, _ => exact S13.s_1329
    | 48, _ => exact not_wins_transpose_iff (opp' := 580) (defn' := 68853694464) (by decide) (by decide) S4.s_665
    | 49, _ => exact not_wins_transpose_iff (opp' := 16900) (defn' := 68853694464) (by decide) (by decide) S12.s_712
    | 50, _ => exact not_wins_transpose_iff (opp' := 4194820) (defn' := 68853694464) (by decide) (by decide) S0.s_829
    | 51, _ => exact not_wins_transpose_iff (opp' := 1073742340) (defn' := 68853694464) (by decide) (by decide) S6.s_964
    | 52, _ => exact not_wins_transpose_iff (opp' := 274877907460) (defn' := 68853694464) (by decide) (by decide) S4.s_1111
    | 53, _ => exact not_wins_transpose_iff (opp' := 70368744178180) (defn' := 68853694464) (by decide) (by decide) S9.s_1273
    | 54, _ => exact not_wins_transpose_iff (opp' := 18014398509482500) (defn' := 68853694464) (by decide) (by decide) S12.s_1417
    | 55, _ => exact S4.s_1460
    | 56, _ => exact not_wins_transpose_iff (opp' := 644) (defn' := 68853694464) (by decide) (by decide) S4.s_671
    | 57, _ => exact not_wins_transpose_iff (opp' := 33284) (defn' := 68853694464) (by decide) (by decide) S15.s_725
    | 58, _ => exact not_wins_transpose_iff (opp' := 8389124) (defn' := 68853694464) (by decide) (by decide) S6.s_850
    | 59, _ => exact not_wins_transpose_iff (opp' := 2147484164) (defn' := 68853694464) (by decide) (by decide) S5.s_992
    | 60, _ => exact not_wins_transpose_iff (opp' := 549755814404) (defn' := 68853694464) (by decide) (by decide) S8.s_1146
    | 61, _ => exact not_wins_transpose_iff (opp' := 140737488355844) (defn' := 68853694464) (by decide) (by decide) S5.s_1316
    | 62, _ => exact not_wins_transpose_iff (opp' := 36028797018964484) (defn' := 68853694464) (by decide) (by decide) S14.s_1447
    | 63, _ => exact not_wins_transpose_iff (opp' := 9223372036854776324) (defn' := 68853694464) (by decide) (by decide) S0.s_1527
    | b2 + 64, hb2 => omega
  | 17, _ =>
    apply step_sound lineMasks8Lit_eq (d := 25) rfl (of_decide_eq_true rfl) rfl rfl
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => exact S12.s_309
    | 1, _ => exact S4.s_310
    | 2, _ => exact S3.s_311
    | 3, _ => exact S3.s_312
    | 4, _ => exact S0.s_313
    | 5, _ => exact S4.s_314
    | 6, _ => exact S11.s_315
    | 7, _ => exact S15.s_316
    | 8, _ => exact S15.s_317
    | 9, _ => cases hfree2
    | 10, _ => exact S7.s_318
    | 11, _ => exact S13.s_319
    | 12, _ => exact S11.s_320
    | 13, _ => exact S4.s_321
    | 14, _ => exact S3.s_322
    | 15, _ => exact S11.s_323
    | 16, _ => exact S13.s_324
    | 17, _ => cases hfree2
    | 18, _ => exact S13.s_326
    | 19, _ => exact S4.s_328
    | 20, _ => exact S15.s_330
    | 21, _ => exact S2.s_332
    | 22, _ => exact S9.s_334
    | 23, _ => exact S2.s_336
    | 24, _ => exact S3.s_338
    | 25, _ => cases hfree2
    | 26, _ => exact S9.s_340
    | 27, _ => cases hfree2
    | 28, _ => exact S0.s_342
    | 29, _ => exact S12.s_344
    | 30, _ => exact S0.s_346
    | 31, _ => exact S5.s_348
    | 32, _ => exact S4.s_350
    | 33, _ => exact S14.s_367
    | 34, _ => exact S15.s_382
    | 35, _ => exact S11.s_385
    | 36, _ => exact S10.s_388
    | 37, _ => exact S9.s_391
    | 38, _ => exact S4.s_394
    | 39, _ => exact S2.s_397
    | 40, _ => exact S4.s_400
    | 41, _ => exact S2.s_418
    | 42, _ => exact S14.s_441
    | 43, _ => exact S13.s_445
    | 44, _ => exact S7.s_449
    | 45, _ => exact S4.s_453
    | 46, _ => exact S12.s_457
    | 47, _ => exact S13.s_461
    | 48, _ => exact S14.s_465
    | 49, _ => exact S7.s_469
    | 50, _ => exact S2.s_473
    | 51, _ => exact S1.s_477
    | 52, _ => exact S3.s_481
    | 53, _ => exact S12.s_485
    | 54, _ => exact S15.s_489
    | 55, _ => exact S9.s_493
    | 56, _ => exact S5.s_497
    | 57, _ => exact S9.s_501
    | 58, _ => exact S12.s_505
    | 59, _ => exact S14.s_509
    | 60, _ => exact S15.s_513
    | 61, _ => exact S14.s_517
    | 62, _ => exact S9.s_521
    | 63, _ => exact S2.s_525
    | b2 + 64, hb2 => omega
  | 18, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) rfl (of_decide_eq_true rfl) rfl rfl
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => exact S5.s_756
    | 1, _ => exact S11.s_757
    | 2, _ => exact S0.s_758
    | 3, _ => exact S15.s_759
    | 4, _ => exact S1.s_760
    | 5, _ => exact S0.s_761
    | 6, _ => exact S6.s_762
    | 7, _ => exact S9.s_763
    | 8, _ => exact not_wins_transpose_iff (opp' := 262658) (defn' := 68853694464) (by decide) (by decide) S11.s_757
    | 9, _ => cases hfree2
    | 10, _ => exact S15.s_764
    | 11, _ => exact S9.s_765
    | 12, _ => exact S0.s_766
    | 13, _ => exact S5.s_767
    | 14, _ => exact S2.s_768
    | 15, _ => exact S15.s_769
    | 16, _ => exact not_wins_transpose_iff (opp' := 262660) (defn' := 68853694464) (by decide) (by decide) S0.s_758
    | 17, _ => exact not_wins_transpose_iff (opp' := 263680) (defn' := 68853694464) (by decide) (by decide) S15.s_764
    | 18, _ => cases hfree2
    | 19, _ => exact S10.s_787
    | 20, _ => exact S3.s_805
    | 21, _ => exact S13.s_824
    | 22, _ => exact S10.s_844
    | 23, _ => exact S9.s_865
    | 24, _ => exact not_wins_transpose_iff (opp' := 262664) (defn' := 68853694464) (by decide) (by decide) S15.s_759
    | 25, _ => exact not_wins_transpose_iff (opp' := 264704) (defn' := 68853694464) (by decide) (by decide) S9.s_765
    | 26, _ => exact not_wins_transpose_iff (opp' := 786944) (defn' := 68853694464) (by decide) (by decide) S10.s_787
    | 27, _ => cases hfree2
    | 28, _ => exact S3.s_926
    | 29, _ => exact S13.s_952
    | 30, _ => exact S12.s_979
    | 31, _ => exact S13.s_1007
    | 32, _ => exact not_wins_transpose_iff (opp' := 262672) (defn' := 68853694464) (by decide) (by decide) S1.s_760
    | 33, _ => exact not_wins_transpose_iff (opp' := 266752) (defn' := 68853694464) (by decide) (by decide) S0.s_766
    | 34, _ => exact not_wins_transpose_iff (opp' := 1311232) (defn' := 68853694464) (by decide) (by decide) S3.s_805
    | 35, _ => exact not_wins_transpose_iff (opp' := 268698112) (defn' := 68853694464) (by decide) (by decide) S3.s_926
    | 36, _ => cases hfree2
    | 37, _ => exact S11.s_1092
    | 38, _ => exact S1.s_1126
    | 39, _ => exact S0.s_1161
    | 40, _ => exact not_wins_transpose_iff (opp' := 262688) (defn' := 68853694464) (by decide) (by decide) S0.s_761
    | 41, _ => exact not_wins_transpose_iff (opp' := 270848) (defn' := 68853694464) (by decide) (by decide) S5.s_767
    | 42, _ => exact not_wins_transpose_iff (opp' := 2359808) (defn' := 68853694464) (by decide) (by decide) S13.s_824
    | 43, _ => exact not_wins_transpose_iff (opp' := 537133568) (defn' := 68853694464) (by decide) (by decide) S13.s_952
    | 44, _ => exact not_wins_transpose_iff (opp' := 137439216128) (defn' := 68853694464) (by decide) (by decide) S11.s_1092
    | 45, _ => exact S15.s_1258
    | 46, _ => exact S2.s_1288
    | 47, _ => exact S0.s_1331
    | 48, _ => exact not_wins_transpose_iff (opp' := 262720) (defn' := 68853694464) (by decide) (by decide) S6.s_762
    | 49, _ => exact not_wins_transpose_iff (opp' := 279040) (defn' := 68853694464) (by decide) (by decide) S2.s_768
    | 50, _ => exact not_wins_transpose_iff (opp' := 4456960) (defn' := 68853694464) (by decide) (by decide) S10.s_844
    | 51, _ => exact not_wins_transpose_iff (opp' := 1074004480) (defn' := 68853694464) (by decide) (by decide) S12.s_979
    | 52, _ => exact not_wins_transpose_iff (opp' := 274878169600) (defn' := 68853694464) (by decide) (by decide) S1.s_1126
    | 53, _ => exact not_wins_transpose_iff (opp' := 70368744440320) (defn' := 68853694464) (by decide) (by decide) S2.s_1288
    | 54, _ => exact S8.s_1429
    | 55, _ => exact S2.s_1462
    | 56, _ => exact not_wins_transpose_iff (opp' := 262784) (defn' := 68853694464) (by decide) (by decide) S9.s_763
    | 57, _ => exact not_wins_transpose_iff (opp' := 295424) (defn' := 68853694464) (by decide) (by decide) S15.s_769
    | 58, _ => exact not_wins_transpose_iff (opp' := 8651264) (defn' := 68853694464) (by decide) (by decide) S9.s_865
    | 59, _ => exact not_wins_transpose_iff (opp' := 2147746304) (defn' := 68853694464) (by decide) (by decide) S13.s_1007
    | 60, _ => exact not_wins_transpose_iff (opp' := 549756076544) (defn' := 68853694464) (by decide) (by decide) S0.s_1161
    | 61, _ => exact not_wins_transpose_iff (opp' := 140737488617984) (defn' := 68853694464) (by decide) (by decide) S0.s_1331
    | 62, _ => exact not_wins_transpose_iff (opp' := 36028797019226624) (defn' := 68853694464) (by decide) (by decide) S2.s_1462
    | 63, _ => exact S14.s_1539
    | b2 + 64, hb2 => omega
  | 19, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) rfl (of_decide_eq_true rfl) rfl rfl
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => exact S10.s_770
    | 1, _ => exact S14.s_771
    | 2, _ => exact S15.s_772
    | 3, _ => exact S4.s_773
    | 4, _ => exact S4.s_774
    | 5, _ => exact S11.s_775
    | 6, _ => exact S8.s_776
    | 7, _ => exact S10.s_777
    | 8, _ => exact S7.s_778
    | 9, _ => cases hfree2
    | 10, _ => exact S12.s_779
    | 11, _ => exact S15.s_780
    | 12, _ => exact S14.s_781
    | 13, _ => exact S0.s_782
    | 14, _ => exact S1.s_783
    | 15, _ => exact S14.s_784
    | 16, _ => exact S9.s_785
    | 17, _ => exact S11.s_786
    | 18, _ => exact S10.s_787
    | 19, _ => cases hfree2
    | 20, _ => exact S13.s_806
    | 21, _ => exact S8.s_825
    | 22, _ => exact S6.s_845
    | 23, _ => exact S13.s_866
    | 24, _ => exact S9.s_880
    | 25, _ => exact S9.s_891
    | 26, _ => exact S15.s_904
    | 27, _ => cases hfree2
    | 28, _ => exact S15.s_927
    | 29, _ => exact S13.s_953
    | 30, _ => exact S8.s_980
    | 31, _ => exact S8.s_1008
    | 32, _ => exact not_wins_transpose_iff (opp' := 67109392) (defn' := 68853694464) (by decide) (by decide) S1.s_896
    | 33, _ => exact not_wins_transpose_iff (opp' := 67113472) (defn' := 68853694464) (by decide) (by decide) S15.s_900
    | 34, _ => exact not_wins_transpose_iff (opp' := 68157952) (defn' := 68853694464) (by decide) (by decide) S14.s_905
    | 35, _ => exact not_wins_transpose_iff (opp' := 335544832) (defn' := 68853694464) (by decide) (by decide) S7.s_934
    | 36, _ => cases hfree2
    | 37, _ => exact S5.s_1093
    | 38, _ => exact S13.s_1127
    | 39, _ => exact S14.s_1162
    | 40, _ => exact not_wins_transpose_iff (opp' := 67109408) (defn' := 68853694464) (by decide) (by decide) S10.s_897
    | 41, _ => exact not_wins_transpose_iff (opp' := 67117568) (defn' := 68853694464) (by decide) (by decide) S11.s_901
    | 42, _ => exact not_wins_transpose_iff (opp' := 69206528) (defn' := 68853694464) (by decide) (by decide) S5.s_906
    | 43, _ => exact not_wins_transpose_iff (opp' := 603980288) (defn' := 68853694464) (by decide) (by decide) S1.s_960
    | 44, _ => exact not_wins_transpose_iff (opp' := 137506062848) (defn' := 68853694464) (by decide) (by decide) S9.s_1100
    | 45, _ => exact S4.s_1259
    | 46, _ => exact S3.s_1289
    | 47, _ => exact S8.s_1332
    | 48, _ => exact not_wins_transpose_iff (opp' := 67109440) (defn' := 68853694464) (by decide) (by decide) S8.s_898
    | 49, _ => exact not_wins_transpose_iff (opp' := 67125760) (defn' := 68853694464) (by decide) (by decide) S4.s_902
    | 50, _ => exact not_wins_transpose_iff (opp' := 71303680) (defn' := 68853694464) (by decide) (by decide) S3.s_907
    | 51, _ => exact not_wins_transpose_iff (opp' := 1140851200) (defn' := 68853694464) (by decide) (by decide) S13.s_987
    | 52, _ => exact not_wins_transpose_iff (opp' := 274945016320) (defn' := 68853694464) (by decide) (by decide) S10.s_1134
    | 53, _ => exact not_wins_transpose_iff (opp' := 70368811287040) (defn' := 68853694464) (by decide) (by decide) S2.s_1296
    | 54, _ => exact S0.s_1430
    | 55, _ => exact S11.s_1463
    | 56, _ => exact not_wins_transpose_iff (opp' := 67109504) (defn' := 68853694464) (by decide) (by decide) S3.s_899
    | 57, _ => exact not_wins_transpose_iff (opp' := 67142144) (defn' := 68853694464) (by decide) (by decide) S6.s_903
    | 58, _ => exact not_wins_transpose_iff (opp' := 75497984) (defn' := 68853694464) (by decide) (by decide) S7.s_908
    | 59, _ => exact not_wins_transpose_iff (opp' := 2214593024) (defn' := 68853694464) (by decide) (by decide) S11.s_1015
    | 60, _ => exact not_wins_transpose_iff (opp' := 549822923264) (defn' := 68853694464) (by decide) (by decide) S11.s_1169
    | 61, _ => exact not_wins_transpose_iff (opp' := 140737555464704) (defn' := 68853694464) (by decide) (by decide) S8.s_1339
    | 62, _ => exact not_wins_transpose_iff (opp' := 36028797086073344) (defn' := 68853694464) (by decide) (by decide) S9.s_1470
    | 63, _ => exact S9.s_1540
    | b2 + 64, hb2 => omega
  | 20, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) rfl (of_decide_eq_true rfl) rfl rfl
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => exact S9.s_788
    | 1, _ => exact S8.s_789
    | 2, _ => exact S15.s_790
    | 3, _ => exact S11.s_791
    | 4, _ => exact S7.s_792
    | 5, _ => exact S14.s_793
    | 6, _ => exact S6.s_794
    | 7, _ => exact S5.s_795
    | 8, _ => exact S3.s_796
    | 9, _ => cases hfree2
    | 10, _ => exact S6.s_797
    | 11, _ => exact S14.s_798
    | 12, _ => exact S8.s_799
    | 13, _ => exact S4.s_800
    | 14, _ => exact S7.s_801
    | 15, _ => exact S3.s_802
    | 16, _ => exact S11.s_803
    | 17, _ => exact S12.s_804
    | 18, _ => exact S3.s_805
    | 19, _ => exact S13.s_806
    | 20, _ => cases hfree2
    | 21, _ => exact S6.s_826
    | 22, _ => exact S14.s_846
    | 23, _ => exact S12.s_867
    | 24, _ => exact S7.s_881
    | 25, _ => exact S4.s_892
    | 26, _ => exact S14.s_905
    | 27, _ => cases hfree2
    | 28, _ => exact S6.s_928
    | 29, _ => exact S7.s_954
    | 30, _ => exact S7.s_981
    | 31, _ => exact S9.s_1009
    | 32, _ => exact S5.s_1027
    | 33, _ => exact S1.s_1040
    | 34, _ => exact S7.s_1054
    | 35, _ => exact not_wins_transpose_iff (opp' := 17448305152) (defn' := 68853694464) (by decide) (by decide) S9.s_1058
    | 36, _ => cases hfree2
    | 37, _ => exact S4.s_1094
    | 38, _ => exact S8.s_1128
    | 39, _ => exact S13.s_1163
    | 40, _ => exact not_wins_transpose_iff (opp' := 17179869728) (defn' := 68853694464) (by decide) (by decide) S10.s_1048
    | 41, _ => exact not_wins_transpose_iff (opp' := 17179877888) (defn' := 68853694464) (by decide) (by decide) S8.s_1051
    | 42, _ => exact not_wins_transpose_iff (opp' := 17181966848) (defn' := 68853694464) (by decide) (by decide) S9.s_1055
    | 43, _ => exact not_wins_transpose_iff (opp' := 17716740608) (defn' := 68853694464) (by decide) (by decide) S8.s_1059
    | 44, _ => exact not_wins_transpose_iff (opp' := 154618823168) (defn' := 68853694464) (by decide) (by decide) S9.s_1107
    | 45, _ => exact S12.s_1260
    | 46, _ => exact S11.s_1290
    | 47, _ => exact S7.s_1333
    | 48, _ => exact not_wins_transpose_iff (opp' := 17179869760) (defn' := 68853694464) (by decide) (by decide) S11.s_1049
    | 49, _ => exact not_wins_transpose_iff (opp' := 17179886080) (defn' := 68853694464) (by decide) (by decide) S10.s_1052
    | 50, _ => exact not_wins_transpose_iff (opp' := 17184064000) (defn' := 68853694464) (by decide) (by decide) S11.s_1056
    | 51, _ => exact not_wins_transpose_iff (opp' := 18253611520) (defn' := 68853694464) (by decide) (by decide) S7.s_1060
    | 52, _ => exact not_wins_transpose_iff (opp' := 292057776640) (defn' := 68853694464) (by decide) (by decide) S0.s_1141
    | 53, _ => exact not_wins_transpose_iff (opp' := 70385924047360) (defn' := 68853694464) (by decide) (by decide) S6.s_1303
    | 54, _ => exact S15.s_1431
    | 55, _ => exact S1.s_1464
    | 56, _ => exact not_wins_transpose_iff (opp' := 17179869824) (defn' := 68853694464) (by decide) (by decide) S13.s_1050
    | 57, _ => exact not_wins_transpose_iff (opp' := 17179902464) (defn' := 68853694464) (by decide) (by decide) S12.s_1053
    | 58, _ => exact not_wins_transpose_iff (opp' := 17188258304) (defn' := 68853694464) (by decide) (by decide) S10.s_1057
    | 59, _ => exact not_wins_transpose_iff (opp' := 19327353344) (defn' := 68853694464) (by decide) (by decide) S7.s_1061
    | 60, _ => exact not_wins_transpose_iff (opp' := 566935683584) (defn' := 68853694464) (by decide) (by decide) S6.s_1176
    | 61, _ => exact not_wins_transpose_iff (opp' := 140754668225024) (defn' := 68853694464) (by decide) (by decide) S13.s_1346
    | 62, _ => exact not_wins_transpose_iff (opp' := 36028814198833664) (defn' := 68853694464) (by decide) (by decide) S7.s_1477
    | 63, _ => exact S7.s_1541
    | b2 + 64, hb2 => omega
  | 21, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) rfl (of_decide_eq_true rfl) rfl rfl
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => exact S4.s_807
    | 1, _ => exact S13.s_808
    | 2, _ => exact S0.s_809
    | 3, _ => exact S12.s_810
    | 4, _ => exact S3.s_811
    | 5, _ => exact S4.s_812
    | 6, _ => exact S10.s_813
    | 7, _ => exact S3.s_814
    | 8, _ => exact S2.s_815
    | 9, _ => cases hfree2
    | 10, _ => exact S12.s_816
    | 11, _ => exact S10.s_817
    | 12, _ => exact S12.s_818
    | 13, _ => exact S8.s_819
    | 14, _ => exact S3.s_820
    | 15, _ => exact S3.s_821
    | 16, _ => exact S0.s_822
    | 17, _ => exact S14.s_823
    | 18, _ => exact S13.s_824
    | 19, _ => exact S8.s_825
    | 20, _ => exact S6.s_826
    | 21, _ => cases hfree2
    | 22, _ => exact S10.s_847
    | 23, _ => exact S8.s_868
    | 24, _ => exact S1.s_882
    | 25, _ => exact S4.s_893
    | 26, _ => exact S5.s_906
    | 27, _ => cases hfree2
    | 28, _ => exact S7.s_929
    | 29, _ => exact S13.s_955
    | 30, _ => exact S4.s_982
    | 31, _ => exact S6.s_1010
    | 32, _ => exact S13.s_1028
    | 33, _ => exact S0.s_1041
    | 34, _ => exact S9.s_1055
    | 35, _ => exact S12.s_1068
    | 36, _ => cases hfree2
    | 37, _ => exact S1.s_1095
    | 38, _ => exact S6.s_1129
    | 39, _ => exact S15.s_1164
    | 40, _ => exact S2.s_1186
    | 41, _ => exact S14.s_1199
    | 42, _ => exact S15.s_1212
    | 43, _ => exact not_wins_transpose_iff (opp' := 4398583382528) (defn' := 68853694464) (by decide) (by decide) S3.s_1215
    | 44, _ => exact not_wins_transpose_iff (opp' := 4535485465088) (defn' := 68853694464) (by decide) (by decide) S14.s_1218
    | 45, _ => exact S3.s_1261
    | 46, _ => exact S14.s_1291
    | 47, _ => exact S1.s_1334
    | 48, _ => exact not_wins_transpose_iff (opp' := 4398046511680) (defn' := 68853694464) (by decide) (by decide) S4.s_1208
    | 49, _ => exact not_wins_transpose_iff (opp' := 4398046528000) (defn' := 68853694464) (by decide) (by decide) S9.s_1210
    | 50, _ => exact not_wins_transpose_iff (opp' := 4398050705920) (defn' := 68853694464) (by decide) (by decide) S13.s_1213
    | 51, _ => exact not_wins_transpose_iff (opp' := 4399120253440) (defn' := 68853694464) (by decide) (by decide) S2.s_1216
    | 52, _ => exact not_wins_transpose_iff (opp' := 4672924418560) (defn' := 68853694464) (by decide) (by decide) S9.s_1219
    | 53, _ => exact not_wins_transpose_iff (opp' := 74766790689280) (defn' := 68853694464) (by decide) (by decide) S5.s_1310
    | 54, _ => exact S2.s_1432
    | 55, _ => exact S10.s_1465
    | 56, _ => exact not_wins_transpose_iff (opp' := 4398046511744) (defn' := 68853694464) (by decide) (by decide) S3.s_1209
    | 57, _ => exact not_wins_transpose_iff (opp' := 4398046544384) (defn' := 68853694464) (by decide) (by decide) S6.s_1211
    | 58, _ => exact not_wins_transpose_iff (opp' := 4398054900224) (defn' := 68853694464) (by decide) (by decide) S14.s_1214
    | 59, _ => exact not_wins_transpose_iff (opp' := 4400193995264) (defn' := 68853694464) (by decide) (by decide) S10.s_1217
    | 60, _ => exact not_wins_transpose_iff (opp' := 4947802325504) (defn' := 68853694464) (by decide) (by decide) S10.s_1220
    | 61, _ => exact not_wins_transpose_iff (opp' := 145135534866944) (defn' := 68853694464) (by decide) (by decide) S12.s_1353
    | 62, _ => exact not_wins_transpose_iff (opp' := 36033195065475584) (defn' := 68853694464) (by decide) (by decide) S5.s_1484
    | 63, _ => exact S6.s_1542
    | b2 + 64, hb2 => omega
  | 22, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) rfl (of_decide_eq_true rfl) rfl rfl
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => exact S6.s_827
    | 1, _ => exact S11.s_828
    | 2, _ => exact S0.s_829
    | 3, _ => exact S15.s_830
    | 4, _ => exact S2.s_831
    | 5, _ => exact S1.s_832
    | 6, _ => exact S2.s_833
    | 7, _ => exact S0.s_834
    | 8, _ => exact S7.s_835
    | 9, _ => cases hfree2
    | 10, _ => exact S9.s_836
    | 11, _ => exact S8.s_837
    | 12, _ => exact S0.s_838
    | 13, _ => exact S15.s_839
    | 14, _ => exact S10.s_840
    | 15, _ => exact S15.s_841
    | 16, _ => exact S7.s_842
    | 17, _ => exact S11.s_843
    | 18, _ => exact S10.s_844
    | 19, _ => exact S6.s_845
    | 20, _ => exact S14.s_846
    | 21, _ => exact S10.s_847
    | 22, _ => cases hfree2
    | 23, _ => exact S12.s_869
    | 24, _ => exact S5.s_883
    | 25, _ => exact S0.s_894
    | 26, _ => exact S3.s_907
    | 27, _ => cases hfree2
    | 28, _ => exact S2.s_930
    | 29, _ => exact S4.s_956
    | 30, _ => exact S8.s_983
    | 31, _ => exact S11.s_1011
    | 32, _ => exact S15.s_1029
    | 33, _ => exact S1.s_1042
    | 34, _ => exact S11.s_1056
    | 35, _ => exact S6.s_1069
    | 36, _ => cases hfree2
    | 37, _ => exact S0.s_1096
    | 38, _ => exact S7.s_1130
    | 39, _ => exact S0.s_1165
    | 40, _ => exact S13.s_1187
    | 41, _ => exact S11.s_1200
    | 42, _ => exact S13.s_1213
    | 43, _ => exact S0.s_1225
    | 44, _ => exact S11.s_1237
    | 45, _ => exact S10.s_1262
    | 46, _ => exact S2.s_1292
    | 47, _ => exact S0.s_1335
    | 48, _ => exact S4.s_1362
    | 49, _ => exact S15.s_1373
    | 50, _ => exact S6.s_1383
    | 51, _ => exact not_wins_transpose_iff (opp' := 1125900980584960) (defn' := 68853694464) (by decide) (by decide) S9.s_1385
    | 52, _ => exact not_wins_transpose_iff (opp' := 1126174784750080) (defn' := 68853694464) (by decide) (by decide) S5.s_1387
    | 53, _ => exact not_wins_transpose_iff (opp' := 1196268651020800) (defn' := 68853694464) (by decide) (by decide) S6.s_1389
    | 54, _ => exact S9.s_1433
    | 55, _ => exact S11.s_1466
    | 56, _ => exact not_wins_transpose_iff (opp' := 1125899906843264) (defn' := 68853694464) (by decide) (by decide) S2.s_1381
    | 57, _ => exact not_wins_transpose_iff (opp' := 1125899906875904) (defn' := 68853694464) (by decide) (by decide) S2.s_1382
    | 58, _ => exact not_wins_transpose_iff (opp' := 1125899915231744) (defn' := 68853694464) (by decide) (by decide) S10.s_1384
    | 59, _ => exact not_wins_transpose_iff (opp' := 1125902054326784) (defn' := 68853694464) (by decide) (by decide) S5.s_1386
    | 60, _ => exact not_wins_transpose_iff (opp' := 1126449662657024) (defn' := 68853694464) (by decide) (by decide) S1.s_1388
    | 61, _ => exact not_wins_transpose_iff (opp' := 1266637395198464) (defn' := 68853694464) (by decide) (by decide) S4.s_1390
    | 62, _ => exact not_wins_transpose_iff (opp' := 37154696925807104) (defn' := 68853694464) (by decide) (by decide) S10.s_1492
    | 63, _ => exact S5.s_1543
    | b2 + 64, hb2 => omega
  | 23, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) rfl (of_decide_eq_true rfl) rfl rfl
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => exact S9.s_848
    | 1, _ => exact S13.s_849
    | 2, _ => exact S6.s_850
    | 3, _ => exact S1.s_851
    | 4, _ => exact S15.s_852
    | 5, _ => exact S14.s_853
    | 6, _ => exact S2.s_854
    | 7, _ => exact S8.s_855
    | 8, _ => exact S12.s_856
    | 9, _ => cases hfree2
    | 10, _ => exact S11.s_857
    | 11, _ => exact S11.s_858
    | 12, _ => exact S11.s_859
    | 13, _ => exact S10.s_860
    | 14, _ => exact S7.s_861
    | 15, _ => exact S5.s_862
    | 16, _ => exact S13.s_863
    | 17, _ => exact S9.s_864
    | 18, _ => exact S9.s_865
    | 19, _ => exact S13.s_866
    | 20, _ => exact S12.s_867
    | 21, _ => exact S8.s_868
    | 22, _ => exact S12.s_869
    | 23, _ => cases hfree2
    | 24, _ => exact S10.s_884
    | 25, _ => exact S14.s_895
    | 26, _ => exact S7.s_908
    | 27, _ => cases hfree2
    | 28, _ => exact S2.s_931
    | 29, _ => exact S6.s_957
    | 30, _ => exact S15.s_984
    | 31, _ => exact S3.s_1012
    | 32, _ => exact S2.s_1030
    | 33, _ => exact S9.s_1043
    | 34, _ => exact S10.s_1057
    | 35, _ => exact S15.s_1070
    | 36, _ => cases hfree2
    | 37, _ => exact S6.s_1097
    | 38, _ => exact S4.s_1131
    | 39, _ => exact S14.s_1166
    | 40, _ => exact S0.s_1188
    | 41, _ => exact S10.s_1201
    | 42, _ => exact S14.s_1214
    | 43, _ => exact S12.s_1226
    | 44, _ => exact S0.s_1238
    | 45, _ => exact S8.s_1263
    | 46, _ => exact S7.s_1293
    | 47, _ => exact S7.s_1336
    | 48, _ => exact S3.s_1363
    | 49, _ => exact S15.s_1374
    | 50, _ => exact S10.s_1384
    | 51, _ => exact S0.s_1393
    | 52, _ => exact S1.s_1402
    | 53, _ => exact S9.s_1410
    | 54, _ => exact S8.s_1434
    | 55, _ => exact S3.s_1467
    | 56, _ => exact S2.s_1499
    | 57, _ => exact S0.s_1505
    | 58, _ => exact S11.s_1510
    | 59, _ => exact not_wins_transpose_iff (opp' := 288230378299195904) (defn' := 68853694464) (by decide) (by decide) S1.s_1511
    | 60, _ => exact not_wins_transpose_iff (opp' := 288230925907526144) (defn' := 68853694464) (by decide) (by decide) S4.s_1512
    | 61, _ => exact not_wins_transpose_iff (opp' := 288371113640067584) (defn' := 68853694464) (by decide) (by decide) S4.s_1513
    | 62, _ => exact not_wins_transpose_iff (opp' := 324259173170676224) (defn' := 68853694464) (by decide) (by decide) S3.s_1514
    | 63, _ => exact S15.s_1544
    | b2 + 64, hb2 => omega
  | 24, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) rfl (of_decide_eq_true rfl) rfl rfl
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => exact not_wins_transpose_iff (opp' := 521) (defn' := 68853694464) (by decide) (by decide) S1.s_651
    | 1, _ => exact not_wins_transpose_iff (opp' := 776) (defn' := 68853694464) (by decide) (by decide) S1.s_677
    | 2, _ => exact not_wins_transpose_iff (opp' := 66056) (defn' := 68853694464) (by decide) (by decide) S12.s_738
    | 3, _ => exact S10.s_870
    | 4, _ => exact S8.s_871
    | 5, _ => exact S7.s_872
    | 6, _ => exact S6.s_873
    | 7, _ => exact S5.s_874
    | 8, _ => exact not_wins_transpose_iff (opp' := 522) (defn' := 68853694464) (by decide) (by decide) S12.s_652
    | 9, _ => cases hfree2
    | 10, _ => exact not_wins_transpose_iff (opp' := 131592) (defn' := 68853694464) (by decide) (by decide) S3.s_749
    | 11, _ => exact S11.s_875
    | 12, _ => exact S3.s_876
    | 13, _ => exact S1.s_877
    | 14, _ => exact S11.s_878
    | 15, _ => exact S4.s_879
    | 16, _ => exact not_wins_transpose_iff (opp' := 524) (defn' := 68853694464) (by decide) (by decide) S8.s_653
    | 17, _ => exact not_wins_transpose_iff (opp' := 1544) (defn' := 68853694464) (by decide) (by decide) S7.s_684
    | 18, _ => exact not_wins_transpose_iff (opp' := 262664) (defn' := 68853694464) (by decide) (by decide) S15.s_759
    | 19, _ => exact S9.s_880
    | 20, _ => exact S7.s_881
    | 21, _ => exact S1.s_882
    | 22, _ => exact S5.s_883
    | 23, _ => exact S10.s_884
    | 24, _ => cases hfree2
    | 25, _ => exact not_wins_transpose_iff (opp' := 2568) (defn' := 68853694464) (by decide) (by decide) S15.s_691
    | 26, _ => exact not_wins_transpose_iff (opp' := 524808) (defn' := 68853694464) (by decide) (by decide) S4.s_773
    | 27, _ => cases hfree2
    | 28, _ => exact S1.s_932
    | 29, _ => exact S12.s_958
    | 30, _ => exact S4.s_985
    | 31, _ => exact S12.s_1013
    | 32, _ => exact not_wins_transpose_iff (opp' := 536) (defn' := 68853694464) (by decide) (by decide) S4.s_657
    | 33, _ => exact not_wins_transpose_iff (opp' := 4616) (defn' := 68853694464) (by decide) (by decide) S15.s_698
    | 34, _ => exact not_wins_transpose_iff (opp' := 1049096) (defn' := 68853694464) (by decide) (by decide) S11.s_791
    | 35, _ => exact not_wins_transpose_iff (opp' := 268435976) (defn' := 68853694464) (by decide) (by decide) S3.s_912
    | 36, _ => cases hfree2
    | 37, _ => exact S5.s_1098
    | 38, _ => exact S5.s_1132
    | 39, _ => exact S6.s_1167
    | 40, _ => exact not_wins_transpose_iff (opp' := 552) (defn' := 68853694464) (by decide) (by decide) S10.s_661
    | 41, _ => exact not_wins_transpose_iff (opp' := 8712) (defn' := 68853694464) (by decide) (by decide) S9.s_705
    | 42, _ => exact not_wins_transpose_iff (opp' := 2097672) (defn' := 68853694464) (by decide) (by decide) S12.s_810
    | 43, _ => exact not_wins_transpose_iff (opp' := 536871432) (defn' := 68853694464) (by decide) (by decide) S14.s_938
    | 44, _ => exact not_wins_transpose_iff (opp' := 137438953992) (defn' := 68853694464) (by decide) (by decide) S2.s_1078
    | 45, _ => exact not_wins_transpose_iff (opp' := 35184372089352) (defn' := 68853694464) (by decide) (by decide) S15.s_1247
    | 46, _ => exact S6.s_1294
    | 47, _ => exact S15.s_1337
    | 48, _ => exact not_wins_transpose_iff (opp' := 584) (defn' := 68853694464) (by decide) (by decide) S5.s_666
    | 49, _ => exact not_wins_transpose_iff (opp' := 16904) (defn' := 68853694464) (by decide) (by decide) S0.s_713
    | 50, _ => exact not_wins_transpose_iff (opp' := 4194824) (defn' := 68853694464) (by decide) (by decide) S15.s_830
    | 51, _ => exact not_wins_transpose_iff (opp' := 1073742344) (defn' := 68853694464) (by decide) (by decide) S9.s_965
    | 52, _ => exact not_wins_transpose_iff (opp' := 274877907464) (defn' := 68853694464) (by decide) (by decide) S0.s_1112
    | 53, _ => exact not_wins_transpose_iff (opp' := 70368744178184) (defn' := 68853694464) (by decide) (by decide) S11.s_1274
    | 54, _ => exact not_wins_transpose_iff (opp' := 18014398509482504) (defn' := 68853694464) (by decide) (by decide) S0.s_1418
    | 55, _ => exact S5.s_1468
    | 56, _ => exact not_wins_transpose_iff (opp' := 648) (defn' := 68853694464) (by decide) (by decide) S3.s_672
    | 57, _ => exact not_wins_transpose_iff (opp' := 33288) (defn' := 68853694464) (by decide) (by decide) S2.s_726
    | 58, _ => exact not_wins_transpose_iff (opp' := 8389128) (defn' := 68853694464) (by decide) (by decide) S1.s_851
    | 59, _ => exact not_wins_transpose_iff (opp' := 2147484168) (defn' := 68853694464) (by decide) (by decide) S13.s_993
    | 60, _ => exact not_wins_transpose_iff (opp' := 549755814408) (defn' := 68853694464) (by decide) (by decide) S12.s_1147
    | 61, _ => exact not_wins_transpose_iff (opp' := 140737488355848) (defn' := 68853694464) (by decide) (by decide) S8.s_1317
    | 62, _ => exact not_wins_transpose_iff (opp' := 36028797018964488) (defn' := 68853694464) (by decide) (by decide) S14.s_1448
    | 63, _ => exact not_wins_transpose_iff (opp' := 9223372036854776328) (defn' := 68853694464) (by decide) (by decide) S10.s_1528
    | b2 + 64, hb2 => omega
  | 25, _ =>
    apply step_sound lineMasks8Lit_eq (d := 33) rfl (of_decide_eq_true rfl) rfl rfl
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => exact S15.s_588
    | 1, _ => exact S4.s_589
    | 2, _ => exact S6.s_590
    | 3, _ => exact S13.s_591
    | 4, _ => exact S5.s_592
    | 5, _ => exact S11.s_593
    | 6, _ => exact S3.s_594
    | 7, _ => exact S8.s_595
    | 8, _ => exact S14.s_596
    | 9, _ => cases hfree2
    | 10, _ => exact S0.s_597
    | 11, _ => exact S0.s_598
    | 12, _ => exact S1.s_599
    | 13, _ => exact S9.s_600
    | 14, _ => exact S3.s_601
    | 15, _ => exact S8.s_602
    | 16, _ => exact S5.s_603
    | 17, _ => exact S13.s_604
    | 18, _ => exact S12.s_605
    | 19, _ => exact S14.s_606
    | 20, _ => exact S13.s_607
    | 21, _ => exact S3.s_608
    | 22, _ => exact S2.s_609
    | 23, _ => exact S1.s_610
    | 24, _ => exact S12.s_611
    | 25, _ => cases hfree2
    | 26, _ => exact S1.s_612
    | 27, _ => cases hfree2
    | 28, _ => exact S3.s_613
    | 29, _ => exact S2.s_614
    | 30, _ => exact S9.s_615
    | 31, _ => exact S11.s_616
    | 32, _ => exact S0.s_617
    | 33, _ => cases hfree2
    | 34, _ => exact S14.s_618
    | 35, _ => exact S11.s_619
    | 36, _ => exact S12.s_620
    | 37, _ => exact S14.s_621
    | 38, _ => exact S9.s_622
    | 39, _ => exact S12.s_623
    | 40, _ => exact S8.s_624
    | 41, _ => exact S7.s_625
    | 42, _ => exact S1.s_626
    | 43, _ => exact S12.s_627
    | 44, _ => exact S8.s_628
    | 45, _ => exact S15.s_629
    | 46, _ => exact S4.s_630
    | 47, _ => exact S6.s_631
    | 48, _ => exact S7.s_632
    | 49, _ => exact S3.s_633
    | 50, _ => exact S2.s_634
    | 51, _ => exact S14.s_635
    | 52, _ => exact S5.s_636
    | 53, _ => exact S7.s_637
    | 54, _ => exact S8.s_638
    | 55, _ => exact S7.s_639
    | 56, _ => exact S6.s_640
    | 57, _ => exact S5.s_641
    | 58, _ => exact S5.s_642
    | 59, _ => exact S4.s_643
    | 60, _ => exact S6.s_644
    | 61, _ => exact S4.s_645
    | 62, _ => exact S5.s_646
    | 63, _ => exact S3.s_647
    | b2 + 64, hb2 => omega
  | 26, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) rfl (of_decide_eq_true rfl) rfl rfl
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => exact not_wins_transpose_iff (opp' := 524801) (defn' := 68853694464) (by decide) (by decide) S10.s_770
    | 1, _ => exact not_wins_transpose_iff (opp' := 525056) (defn' := 68853694464) (by decide) (by decide) S7.s_778
    | 2, _ => exact not_wins_transpose_iff (opp' := 590336) (defn' := 68853694464) (by decide) (by decide) S9.s_785
    | 3, _ => exact not_wins_transpose_iff (opp' := 17302016) (defn' := 68853694464) (by decide) (by decide) S9.s_880
    | 4, _ => exact S1.s_896
    | 5, _ => exact S10.s_897
    | 6, _ => exact S8.s_898
    | 7, _ => exact S3.s_899
    | 8, _ => exact not_wins_transpose_iff (opp' := 524802) (defn' := 68853694464) (by decide) (by decide) S14.s_771
    | 9, _ => cases hfree2
    | 10, _ => exact not_wins_transpose_iff (opp' := 655872) (defn' := 68853694464) (by decide) (by decide) S11.s_786
    | 11, _ => exact not_wins_transpose_iff (opp' := 34079232) (defn' := 68853694464) (by decide) (by decide) S9.s_891
    | 12, _ => exact S15.s_900
    | 13, _ => exact S11.s_901
    | 14, _ => exact S4.s_902
    | 15, _ => exact S6.s_903
    | 16, _ => exact not_wins_transpose_iff (opp' := 524804) (defn' := 68853694464) (by decide) (by decide) S15.s_772
    | 17, _ => exact not_wins_transpose_iff (opp' := 525824) (defn' := 68853694464) (by decide) (by decide) S12.s_779
    | 18, _ => exact not_wins_transpose_iff (opp' := 786944) (defn' := 68853694464) (by decide) (by decide) S10.s_787
    | 19, _ => exact S15.s_904
    | 20, _ => exact S14.s_905
    | 21, _ => exact S5.s_906
    | 22, _ => exact S3.s_907
    | 23, _ => exact S7.s_908
    | 24, _ => exact not_wins_transpose_iff (opp' := 524808) (defn' := 68853694464) (by decide) (by decide) S4.s_773
    | 25, _ => exact not_wins_transpose_iff (opp' := 526848) (defn' := 68853694464) (by decide) (by decide) S15.s_780
    | 26, _ => cases hfree2
    | 27, _ => cases hfree2
    | 28, _ => exact S7.s_934
    | 29, _ => exact S1.s_960
    | 30, _ => exact S13.s_987
    | 31, _ => exact S11.s_1015
    | 32, _ => exact not_wins_transpose_iff (opp' := 524816) (defn' := 68853694464) (by decide) (by decide) S4.s_774
    | 33, _ => exact not_wins_transpose_iff (opp' := 528896) (defn' := 68853694464) (by decide) (by decide) S14.s_781
    | 34, _ => exact not_wins_transpose_iff (opp' := 1573376) (defn' := 68853694464) (by decide) (by decide) S13.s_806
    | 35, _ => exact not_wins_transpose_iff (opp' := 268960256) (defn' := 68853694464) (by decide) (by decide) S15.s_927
    | 36, _ => cases hfree2
    | 37, _ => exact S9.s_1100
    | 38, _ => exact S10.s_1134
    | 39, _ => exact S11.s_1169
    | 40, _ => exact not_wins_transpose_iff (opp' := 524832) (defn' := 68853694464) (by decide) (by decide) S11.s_775
    | 41, _ => exact not_wins_transpose_iff (opp' := 532992) (defn' := 68853694464) (by decide) (by decide) S0.s_782
    | 42, _ => exact not_wins_transpose_iff (opp' := 2621952) (defn' := 68853694464) (by decide) (by decide) S8.s_825
    | 43, _ => exact not_wins_transpose_iff (opp' := 537395712) (defn' := 68853694464) (by decide) (by decide) S13.s_953
    | 44, _ => exact not_wins_transpose_iff (opp' := 137439478272) (defn' := 68853694464) (by decide) (by decide) S5.s_1093
    | 45, _ => exact not_wins_transpose_iff (opp' := 35184372613632) (defn' := 68853694464) (by decide) (by decide) S4.s_1259
    | 46, _ => exact S2.s_1296
    | 47, _ => exact S8.s_1339
    | 48, _ => exact not_wins_transpose_iff (opp' := 524864) (defn' := 68853694464) (by decide) (by decide) S8.s_776
    | 49, _ => exact not_wins_transpose_iff (opp' := 541184) (defn' := 68853694464) (by decide) (by decide) S1.s_783
    | 50, _ => exact not_wins_transpose_iff (opp' := 4719104) (defn' := 68853694464) (by decide) (by decide) S6.s_845
    | 51, _ => exact not_wins_transpose_iff (opp' := 1074266624) (defn' := 68853694464) (by decide) (by decide) S8.s_980
    | 52, _ => exact not_wins_transpose_iff (opp' := 274878431744) (defn' := 68853694464) (by decide) (by decide) S13.s_1127
    | 53, _ => exact not_wins_transpose_iff (opp' := 70368744702464) (defn' := 68853694464) (by decide) (by decide) S3.s_1289
    | 54, _ => exact not_wins_transpose_iff (opp' := 18014398510006784) (defn' := 68853694464) (by decide) (by decide) S0.s_1430
    | 55, _ => exact S9.s_1470
    | 56, _ => exact not_wins_transpose_iff (opp' := 524928) (defn' := 68853694464) (by decide) (by decide) S10.s_777
    | 57, _ => exact not_wins_transpose_iff (opp' := 557568) (defn' := 68853694464) (by decide) (by decide) S14.s_784
    | 58, _ => exact not_wins_transpose_iff (opp' := 8913408) (defn' := 68853694464) (by decide) (by decide) S13.s_866
    | 59, _ => exact not_wins_transpose_iff (opp' := 2148008448) (defn' := 68853694464) (by decide) (by decide) S8.s_1008
    | 60, _ => exact not_wins_transpose_iff (opp' := 549756338688) (defn' := 68853694464) (by decide) (by decide) S14.s_1162
    | 61, _ => exact not_wins_transpose_iff (opp' := 140737488880128) (defn' := 68853694464) (by decide) (by decide) S8.s_1332
    | 62, _ => exact not_wins_transpose_iff (opp' := 36028797019488768) (defn' := 68853694464) (by decide) (by decide) S11.s_1463
    | 63, _ => exact not_wins_transpose_iff (opp' := 9223372036855300608) (defn' := 68853694464) (by decide) (by decide) S9.s_1540
    | b2 + 64, hb2 => omega
  | 27, _ => cases hfree1
  | 28, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) rfl (of_decide_eq_true rfl) rfl rfl
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => exact S5.s_909
    | 1, _ => exact S2.s_910
    | 2, _ => exact S4.s_911
    | 3, _ => exact S3.s_912
    | 4, _ => exact S6.s_913
    | 5, _ => exact S6.s_914
    | 6, _ => exact S9.s_915
    | 7, _ => exact S2.s_916
    | 8, _ => exact S1.s_917
    | 9, _ => cases hfree2
    | 10, _ => exact S9.s_918
    | 11, _ => exact S0.s_919
    | 12, _ => exact S8.s_920
    | 13, _ => exact S5.s_921
    | 14, _ => exact S15.s_922
    | 15, _ => exact S1.s_923
    | 16, _ => exact S6.s_924
    | 17, _ => exact S11.s_925
    | 18, _ => exact S3.s_926
    | 19, _ => exact S15.s_927
    | 20, _ => exact S6.s_928
    | 21, _ => exact S7.s_929
    | 22, _ => exact S2.s_930
    | 23, _ => exact S2.s_931
    | 24, _ => exact S1.s_932
    | 25, _ => exact S1.s_933
    | 26, _ => exact S7.s_934
    | 27, _ => cases hfree2
    | 28, _ => cases hfree2
    | 29, _ => exact S11.s_961
    | 30, _ => exact S5.s_988
    | 31, _ => exact S8.s_1016
    | 32, _ => exact S11.s_1031
    | 33, _ => exact S10.s_1044
    | 34, _ => exact S9.s_1058
    | 35, _ => exact S4.s_1071
    | 36, _ => cases hfree2
    | 37, _ => exact S2.s_1101
    | 38, _ => exact S5.s_1135
    | 39, _ => exact S2.s_1170
    | 40, _ => exact not_wins_transpose_iff (opp' := 34359738912) (defn' := 68853694464) (by decide) (by decide) S8.s_1062
    | 41, _ => exact not_wins_transpose_iff (opp' := 34359747072) (defn' := 68853694464) (by decide) (by decide) S8.s_1065
    | 42, _ => exact not_wins_transpose_iff (opp' := 34361836032) (defn' := 68853694464) (by decide) (by decide) S12.s_1068
    | 43, _ => exact not_wins_transpose_iff (opp' := 34896609792) (defn' := 68853694464) (by decide) (by decide) S4.s_1072
    | 44, _ => exact not_wins_transpose_iff (opp' := 171798692352) (defn' := 68853694464) (by decide) (by decide) S8.s_1108
    | 45, _ => exact S3.s_1264
    | 46, _ => exact S11.s_1297
    | 47, _ => exact S4.s_1340
    | 48, _ => exact not_wins_transpose_iff (opp' := 34359738944) (defn' := 68853694464) (by decide) (by decide) S10.s_1063
    | 49, _ => exact not_wins_transpose_iff (opp' := 34359755264) (defn' := 68853694464) (by decide) (by decide) S7.s_1066
    | 50, _ => exact not_wins_transpose_iff (opp' := 34363933184) (defn' := 68853694464) (by decide) (by decide) S6.s_1069
    | 51, _ => exact not_wins_transpose_iff (opp' := 35433480704) (defn' := 68853694464) (by decide) (by decide) S7.s_1073
    | 52, _ => exact not_wins_transpose_iff (opp' := 309237645824) (defn' := 68853694464) (by decide) (by decide) S3.s_1142
    | 53, _ => exact not_wins_transpose_iff (opp' := 70403103916544) (defn' := 68853694464) (by decide) (by decide) S1.s_1304
    | 54, _ => exact S7.s_1435
    | 55, _ => exact S3.s_1471
    | 56, _ => exact not_wins_transpose_iff (opp' := 34359739008) (defn' := 68853694464) (by decide) (by decide) S9.s_1064
    | 57, _ => exact not_wins_transpose_iff (opp' := 34359771648) (defn' := 68853694464) (by decide) (by decide) S9.s_1067
    | 58, _ => exact not_wins_transpose_iff (opp' := 34368127488) (defn' := 68853694464) (by decide) (by decide) S15.s_1070
    | 59, _ => exact not_wins_transpose_iff (opp' := 36507222528) (defn' := 68853694464) (by decide) (by decide) S6.s_1074
    | 60, _ => exact not_wins_transpose_iff (opp' := 584115552768) (defn' := 68853694464) (by decide) (by decide) S1.s_1177
    | 61, _ => exact not_wins_transpose_iff (opp' := 140771848094208) (defn' := 68853694464) (by decide) (by decide) S3.s_1347
    | 62, _ => exact not_wins_transpose_iff (opp' := 36028831378702848) (defn' := 68853694464) (by decide) (by decide) S9.s_1478
    | 63, _ => exact S8.s_1545
    | b2 + 64, hb2 => omega
  | 29, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) rfl (of_decide_eq_true rfl) rfl rfl
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => exact S0.s_935
    | 1, _ => exact S15.s_936
    | 2, _ => exact S14.s_937
    | 3, _ => exact S14.s_938
    | 4, _ => exact S13.s_939
    | 5, _ => exact S2.s_940
    | 6, _ => exact S8.s_941
    | 7, _ => exact S14.s_942
    | 8, _ => exact S1.s_943
    | 9, _ => cases hfree2
    | 10, _ => exact S0.s_944
    | 11, _ => exact S7.s_945
    | 12, _ => exact S10.s_946
    | 13, _ => exact S10.s_947
    | 14, _ => exact S7.s_948
    | 15, _ => exact S14.s_949
    | 16, _ => exact S5.s_950
    | 17, _ => exact S6.s_951
    | 18, _ => exact S13.s_952
    | 19, _ => exact S13.s_953
    | 20, _ => exact S7.s_954
    | 21, _ => exact S13.s_955
    | 22, _ => exact S4.s_956
    | 23, _ => exact S6.s_957
    | 24, _ => exact S12.s_958
    | 25, _ => exact S7.s_959
    | 26, _ => exact S1.s_960
    | 27, _ => cases hfree2
    | 28, _ => exact S11.s_961
    | 29, _ => cases hfree2
    | 30, _ => exact S4.s_989
    | 31, _ => exact S0.s_1017
    | 32, _ => exact S9.s_1032
    | 33, _ => exact S10.s_1045
    | 34, _ => exact S8.s_1059
    | 35, _ => exact S4.s_1072
    | 36, _ => cases hfree2
    | 37, _ => exact S7.s_1102
    | 38, _ => exact S12.s_1136
    | 39, _ => exact S5.s_1171
    | 40, _ => exact S1.s_1189
    | 41, _ => exact S5.s_1202
    | 42, _ => exact S3.s_1215
    | 43, _ => exact S8.s_1227
    | 44, _ => exact not_wins_transpose_iff (opp' := 8933531976192) (defn' := 68853694464) (by decide) (by decide) S2.s_1230
    | 45, _ => exact S0.s_1265
    | 46, _ => exact S1.s_1298
    | 47, _ => exact S6.s_1341
    | 48, _ => exact not_wins_transpose_iff (opp' := 8796093022784) (defn' := 68853694464) (by decide) (by decide) S12.s_1221
    | 49, _ => exact not_wins_transpose_iff (opp' := 8796093039104) (defn' := 68853694464) (by decide) (by decide) S10.s_1223
    | 50, _ => exact not_wins_transpose_iff (opp' := 8796097217024) (defn' := 68853694464) (by decide) (by decide) S0.s_1225
    | 51, _ => exact not_wins_transpose_iff (opp' := 8797166764544) (defn' := 68853694464) (by decide) (by decide) S6.s_1228
    | 52, _ => exact not_wins_transpose_iff (opp' := 9070970929664) (defn' := 68853694464) (by decide) (by decide) S2.s_1231
    | 53, _ => exact not_wins_transpose_iff (opp' := 79164837200384) (defn' := 68853694464) (by decide) (by decide) S0.s_1311
    | 54, _ => exact S6.s_1436
    | 55, _ => exact S1.s_1472
    | 56, _ => exact not_wins_transpose_iff (opp' := 8796093022848) (defn' := 68853694464) (by decide) (by decide) S11.s_1222
    | 57, _ => exact not_wins_transpose_iff (opp' := 8796093055488) (defn' := 68853694464) (by decide) (by decide) S9.s_1224
    | 58, _ => exact not_wins_transpose_iff (opp' := 8796101411328) (defn' := 68853694464) (by decide) (by decide) S12.s_1226
    | 59, _ => exact not_wins_transpose_iff (opp' := 8798240506368) (defn' := 68853694464) (by decide) (by decide) S9.s_1229
    | 60, _ => exact not_wins_transpose_iff (opp' := 9345848836608) (defn' := 68853694464) (by decide) (by decide) S8.s_1232
    | 61, _ => exact not_wins_transpose_iff (opp' := 149533581378048) (defn' := 68853694464) (by decide) (by decide) S11.s_1354
    | 62, _ => exact not_wins_transpose_iff (opp' := 36037593111986688) (defn' := 68853694464) (by decide) (by decide) S7.s_1485
    | 63, _ => exact S13.s_1546
    | b2 + 64, hb2 => omega
  | 30, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) rfl (of_decide_eq_true rfl) rfl rfl
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => exact S3.s_962
    | 1, _ => exact S2.s_963
    | 2, _ => exact S6.s_964
    | 3, _ => exact S9.s_965
    | 4, _ => exact S8.s_966
    | 5, _ => exact S5.s_967
    | 6, _ => exact S4.s_968
    | 7, _ => exact S14.s_969
    | 8, _ => exact S0.s_970
    | 9, _ => cases hfree2
    | 10, _ => exact S10.s_971
    | 11, _ => exact S7.s_972
    | 12, _ => exact S1.s_973
    | 13, _ => exact S15.s_974
    | 14, _ => exact S10.s_975
    | 15, _ => exact S8.s_976
    | 16, _ => exact S2.s_977
    | 17, _ => exact S13.s_978
    | 18, _ => exact S12.s_979
    | 19, _ => exact S8.s_980
    | 20, _ => exact S7.s_981
    | 21, _ => exact S4.s_982
    | 22, _ => exact S8.s_983
    | 23, _ => exact S15.s_984
    | 24, _ => exact S4.s_985
    | 25, _ => exact S11.s_986
    | 26, _ => exact S13.s_987
    | 27, _ => cases hfree2
    | 28, _ => exact S5.s_988
    | 29, _ => exact S4.s_989
    | 30, _ => cases hfree2
    | 31, _ => exact S5.s_1018
    | 32, _ => exact S0.s_1033
    | 33, _ => exact S3.s_1046
    | 34, _ => exact S7.s_1060
    | 35, _ => exact S7.s_1073
    | 36, _ => cases hfree2
    | 37, _ => exact S0.s_1103
    | 38, _ => exact S5.s_1137
    | 39, _ => exact S3.s_1172
    | 40, _ => exact S1.s_1190
    | 41, _ => exact S10.s_1203
    | 42, _ => exact S2.s_1216
    | 43, _ => exact S6.s_1228
    | 44, _ => exact S6.s_1239
    | 45, _ => exact S1.s_1266
    | 46, _ => exact S7.s_1299
    | 47, _ => exact S14.s_1342
    | 48, _ => exact S10.s_1364
    | 49, _ => exact S9.s_1375
    | 50, _ => exact S9.s_1385
    | 51, _ => exact S1.s_1394
    | 52, _ => exact not_wins_transpose_iff (opp' := 2252074691592704) (defn' := 68853694464) (by decide) (by decide) S10.s_1396
    | 53, _ => exact not_wins_transpose_iff (opp' := 2322168557863424) (defn' := 68853694464) (by decide) (by decide) S0.s_1398
    | 54, _ => exact S14.s_1437
    | 55, _ => exact S14.s_1473
    | 56, _ => exact not_wins_transpose_iff (opp' := 2251799813685888) (defn' := 68853694464) (by decide) (by decide) S14.s_1391
    | 57, _ => exact not_wins_transpose_iff (opp' := 2251799813718528) (defn' := 68853694464) (by decide) (by decide) S7.s_1392
    | 58, _ => exact not_wins_transpose_iff (opp' := 2251799822074368) (defn' := 68853694464) (by decide) (by decide) S0.s_1393
    | 59, _ => exact not_wins_transpose_iff (opp' := 2251801961169408) (defn' := 68853694464) (by decide) (by decide) S7.s_1395
    | 60, _ => exact not_wins_transpose_iff (opp' := 2252349569499648) (defn' := 68853694464) (by decide) (by decide) S15.s_1397
    | 61, _ => exact not_wins_transpose_iff (opp' := 2392537302041088) (defn' := 68853694464) (by decide) (by decide) S13.s_1399
    | 62, _ => exact not_wins_transpose_iff (opp' := 38280596832649728) (defn' := 68853694464) (by decide) (by decide) S0.s_1493
    | 63, _ => exact S12.s_1547
    | b2 + 64, hb2 => omega
  | 31, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) rfl (of_decide_eq_true rfl) rfl rfl
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => exact S1.s_990
    | 1, _ => exact S14.s_991
    | 2, _ => exact S5.s_992
    | 3, _ => exact S13.s_993
    | 4, _ => exact S9.s_994
    | 5, _ => exact S3.s_995
    | 6, _ => exact S4.s_996
    | 7, _ => exact S14.s_997
    | 8, _ => exact S3.s_998
    | 9, _ => cases hfree2
    | 10, _ => exact S0.s_999
    | 11, _ => exact S5.s_1000
    | 12, _ => exact S7.s_1001
    | 13, _ => exact S13.s_1002
    | 14, _ => exact S12.s_1003
    | 15, _ => exact S10.s_1004
    | 16, _ => exact S2.s_1005
    | 17, _ => exact S11.s_1006
    | 18, _ => exact S13.s_1007
    | 19, _ => exact S8.s_1008
    | 20, _ => exact S9.s_1009
    | 21, _ => exact S6.s_1010
    | 22, _ => exact S11.s_1011
    | 23, _ => exact S3.s_1012
    | 24, _ => exact S12.s_1013
    | 25, _ => exact S1.s_1014
    | 26, _ => exact S11.s_1015
    | 27, _ => cases hfree2
    | 28, _ => exact S8.s_1016
    | 29, _ => exact S0.s_1017
    | 30, _ => exact S5.s_1018
    | 31, _ => cases hfree2
    | 32, _ => exact S12.s_1034
    | 33, _ => exact S10.s_1047
    | 34, _ => exact S7.s_1061
    | 35, _ => exact S6.s_1074
    | 36, _ => cases hfree2
    | 37, _ => exact S3.s_1104
    | 38, _ => exact S2.s_1138
    | 39, _ => exact S0.s_1173
    | 40, _ => exact S14.s_1191
    | 41, _ => exact S10.s_1204
    | 42, _ => exact S10.s_1217
    | 43, _ => exact S9.s_1229
    | 44, _ => exact S7.s_1240
    | 45, _ => exact S9.s_1267
    | 46, _ => exact S5.s_1300
    | 47, _ => exact S6.s_1343
    | 48, _ => exact S12.s_1365
    | 49, _ => exact S3.s_1376
    | 50, _ => exact S5.s_1386
    | 51, _ => exact S7.s_1395
    | 52, _ => exact S7.s_1403
    | 53, _ => exact S3.s_1411
    | 54, _ => exact S2.s_1438
    | 55, _ => exact S0.s_1474
    | 56, _ => exact S13.s_1500
    | 57, _ => exact S6.s_1506
    | 58, _ => exact S1.s_1511
    | 59, _ => exact S11.s_1515
    | 60, _ => exact not_wins_transpose_iff (opp' := 576461302059237888) (defn' := 68853694464) (by decide) (by decide) S6.s_1516
    | 61, _ => exact not_wins_transpose_iff (opp' := 576601489791779328) (defn' := 68853694464) (by decide) (by decide) S15.s_1517
    | 62, _ => exact not_wins_transpose_iff (opp' := 612489549322387968) (defn' := 68853694464) (by decide) (by decide) S1.s_1518
    | 63, _ => exact S11.s_1548
    | b2 + 64, hb2 => omega
  | 32, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) rfl (of_decide_eq_true rfl) rfl rfl
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => exact not_wins_transpose_iff (opp' := 529) (defn' := 68853694464) (by decide) (by decide) S7.s_654
    | 1, _ => exact not_wins_transpose_iff (opp' := 784) (defn' := 68853694464) (by decide) (by decide) S13.s_678
    | 2, _ => exact not_wins_transpose_iff (opp' := 66064) (defn' := 68853694464) (by decide) (by decide) S4.s_739
    | 3, _ => exact not_wins_transpose_iff (opp' := 16777744) (defn' := 68853694464) (by decide) (by decide) S8.s_871
    | 4, _ => exact S10.s_1019
    | 5, _ => exact S0.s_1020
    | 6, _ => exact S3.s_1021
    | 7, _ => exact S10.s_1022
    | 8, _ => exact not_wins_transpose_iff (opp' := 530) (defn' := 68853694464) (by decide) (by decide) S11.s_655
    | 9, _ => cases hfree2
    | 10, _ => exact not_wins_transpose_iff (opp' := 131600) (defn' := 68853694464) (by decide) (by decide) S7.s_750
    | 11, _ => exact not_wins_transpose_iff (opp' := 33554960) (defn' := 68853694464) (by decide) (by decide) S8.s_885
    | 12, _ => exact S14.s_1023
    | 13, _ => exact S12.s_1024
    | 14, _ => exact S1.s_1025
    | 15, _ => exact S14.s_1026
    | 16, _ => exact not_wins_transpose_iff (opp' := 532) (defn' := 68853694464) (by decide) (by decide) S10.s_656
    | 17, _ => exact not_wins_transpose_iff (opp' := 1552) (defn' := 68853694464) (by decide) (by decide) S6.s_685
    | 18, _ => exact not_wins_transpose_iff (opp' := 262672) (defn' := 68853694464) (by decide) (by decide) S1.s_760
    | 19, _ => exact not_wins_transpose_iff (opp' := 67109392) (defn' := 68853694464) (by decide) (by decide) S1.s_896
    | 20, _ => exact S5.s_1027
    | 21, _ => exact S13.s_1028
    | 22, _ => exact S15.s_1029
    | 23, _ => exact S2.s_1030
    | 24, _ => exact not_wins_transpose_iff (opp' := 536) (defn' := 68853694464) (by decide) (by decide) S4.s_657
    | 25, _ => exact not_wins_transpose_iff (opp' := 2576) (defn' := 68853694464) (by decide) (by decide) S10.s_692
    | 26, _ => exact not_wins_transpose_iff (opp' := 524816) (defn' := 68853694464) (by decide) (by decide) S4.s_774
    | 27, _ => cases hfree2
    | 28, _ => exact S11.s_1031
    | 29, _ => exact S9.s_1032
    | 30, _ => exact S0.s_1033
    | 31, _ => exact S12.s_1034
    | 32, _ => cases hfree2
    | 33, _ => exact not_wins_transpose_iff (opp' := 4624) (defn' := 68853694464) (by decide) (by decide) S8.s_699
    | 34, _ => exact not_wins_transpose_iff (opp' := 1049104) (defn' := 68853694464) (by decide) (by decide) S7.s_792
    | 35, _ => exact not_wins_transpose_iff (opp' := 268435984) (defn' := 68853694464) (by decide) (by decide) S6.s_913
    | 36, _ => cases hfree2
    | 37, _ => exact S12.s_1105
    | 38, _ => exact S6.s_1139
    | 39, _ => exact S4.s_1174
    | 40, _ => exact not_wins_transpose_iff (opp' := 560) (defn' := 68853694464) (by decide) (by decide) S5.s_662
    | 41, _ => exact not_wins_transpose_iff (opp' := 8720) (defn' := 68853694464) (by decide) (by decide) S8.s_706
    | 42, _ => exact not_wins_transpose_iff (opp' := 2097680) (defn' := 68853694464) (by decide) (by decide) S3.s_811
    | 43, _ => exact not_wins_transpose_iff (opp' := 536871440) (defn' := 68853694464) (by decide) (by decide) S13.s_939
    | 44, _ => exact not_wins_transpose_iff (opp' := 137438954000) (defn' := 68853694464) (by decide) (by decide) S1.s_1079
    | 45, _ => exact not_wins_transpose_iff (opp' := 35184372089360) (defn' := 68853694464) (by decide) (by decide) S6.s_1248
    | 46, _ => exact S7.s_1301
    | 47, _ => exact S12.s_1344
    | 48, _ => exact not_wins_transpose_iff (opp' := 592) (defn' := 68853694464) (by decide) (by decide) S13.s_667
    | 49, _ => exact not_wins_transpose_iff (opp' := 16912) (defn' := 68853694464) (by decide) (by decide) S5.s_714
    | 50, _ => exact not_wins_transpose_iff (opp' := 4194832) (defn' := 68853694464) (by decide) (by decide) S2.s_831
    | 51, _ => exact not_wins_transpose_iff (opp' := 1073742352) (defn' := 68853694464) (by decide) (by decide) S8.s_966
    | 52, _ => exact not_wins_transpose_iff (opp' := 274877907472) (defn' := 68853694464) (by decide) (by decide) S7.s_1113
    | 53, _ => exact not_wins_transpose_iff (opp' := 70368744178192) (defn' := 68853694464) (by decide) (by decide) S10.s_1275
    | 54, _ => exact not_wins_transpose_iff (opp' := 18014398509482512) (defn' := 68853694464) (by decide) (by decide) S12.s_1419
    | 55, _ => exact S8.s_1475
    | 56, _ => exact not_wins_transpose_iff (opp' := 656) (defn' := 68853694464) (by decide) (by decide) S2.s_673
    | 57, _ => exact not_wins_transpose_iff (opp' := 33296) (defn' := 68853694464) (by decide) (by decide) S4.s_727
    | 58, _ => exact not_wins_transpose_iff (opp' := 8389136) (defn' := 68853694464) (by decide) (by decide) S15.s_852
    | 59, _ => exact not_wins_transpose_iff (opp' := 2147484176) (defn' := 68853694464) (by decide) (by decide) S9.s_994
    | 60, _ => exact not_wins_transpose_iff (opp' := 549755814416) (defn' := 68853694464) (by decide) (by decide) S15.s_1148
    | 61, _ => exact not_wins_transpose_iff (opp' := 140737488355856) (defn' := 68853694464) (by decide) (by decide) S13.s_1318
    | 62, _ => exact not_wins_transpose_iff (opp' := 36028797018964496) (defn' := 68853694464) (by decide) (by decide) S13.s_1449
    | 63, _ => exact not_wins_transpose_iff (opp' := 9223372036854776336) (defn' := 68853694464) (by decide) (by decide) S11.s_1529
    | b2 + 64, hb2 => omega
  | 33, _ =>
    apply step_sound lineMasks8Lit_eq (d := 25) rfl (of_decide_eq_true rfl) rfl rfl
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => exact S1.s_351
    | 1, _ => exact S6.s_352
    | 2, _ => exact S10.s_353
    | 3, _ => exact S0.s_354
    | 4, _ => exact S2.s_355
    | 5, _ => exact S8.s_356
    | 6, _ => exact S12.s_357
    | 7, _ => exact S2.s_358
    | 8, _ => exact S10.s_359
    | 9, _ => cases hfree2
    | 10, _ => exact S15.s_360
    | 11, _ => exact S0.s_361
    | 12, _ => exact S3.s_362
    | 13, _ => exact S9.s_363
    | 14, _ => exact S15.s_364
    | 15, _ => exact S6.s_365
    | 16, _ => exact S3.s_366
    | 17, _ => exact S14.s_367
    | 18, _ => exact S12.s_368
    | 19, _ => exact S9.s_369
    | 20, _ => exact S13.s_370
    | 21, _ => exact S9.s_371
    | 22, _ => exact S7.s_372
    | 23, _ => exact S11.s_373
    | 24, _ => exact S14.s_374
    | 25, _ => cases hfree2
    | 26, _ => exact S12.s_375
    | 27, _ => cases hfree2
    | 28, _ => exact S9.s_376
    | 29, _ => exact S8.s_377
    | 30, _ => exact S13.s_378
    | 31, _ => exact S3.s_379
    | 32, _ => exact S8.s_380
    | 33, _ => cases hfree2
    | 34, _ => exact S4.s_383
    | 35, _ => exact S8.s_386
    | 36, _ => exact S8.s_389
    | 37, _ => exact S1.s_392
    | 38, _ => exact S11.s_395
    | 39, _ => exact S7.s_398
    | 40, _ => exact S1.s_401
    | 41, _ => exact S12.s_432
    | 42, _ => exact S14.s_442
    | 43, _ => exact S2.s_446
    | 44, _ => exact S5.s_450
    | 45, _ => exact S4.s_454
    | 46, _ => exact S9.s_458
    | 47, _ => exact S8.s_462
    | 48, _ => exact S13.s_466
    | 49, _ => exact S2.s_470
    | 50, _ => exact S15.s_474
    | 51, _ => exact S7.s_478
    | 52, _ => exact S3.s_482
    | 53, _ => exact S15.s_486
    | 54, _ => exact S2.s_490
    | 55, _ => exact S4.s_494
    | 56, _ => exact S10.s_498
    | 57, _ => exact S2.s_502
    | 58, _ => exact S8.s_506
    | 59, _ => exact S7.s_510
    | 60, _ => exact S10.s_514
    | 61, _ => exact S2.s_518
    | 62, _ => exact S1.s_522
    | 63, _ => exact S9.s_526
    | b2 + 64, hb2 => omega
  | 34, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) rfl (of_decide_eq_true rfl) rfl rfl
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => exact not_wins_transpose_iff (opp' := 1049089) (defn' := 68853694464) (by decide) (by decide) S9.s_788
    | 1, _ => exact not_wins_transpose_iff (opp' := 1049344) (defn' := 68853694464) (by decide) (by decide) S3.s_796
    | 2, _ => exact not_wins_transpose_iff (opp' := 1114624) (defn' := 68853694464) (by decide) (by decide) S11.s_803
    | 3, _ => exact not_wins_transpose_iff (opp' := 17826304) (defn' := 68853694464) (by decide) (by decide) S7.s_881
    | 4, _ => exact not_wins_transpose_iff (opp' := 4296016384) (defn' := 68853694464) (by decide) (by decide) S5.s_1027
    | 5, _ => exact S10.s_1048
    | 6, _ => exact S11.s_1049
    | 7, _ => exact S13.s_1050
    | 8, _ => exact not_wins_transpose_iff (opp' := 1049090) (defn' := 68853694464) (by decide) (by decide) S8.s_789
    | 9, _ => cases hfree2
    | 10, _ => exact not_wins_transpose_iff (opp' := 1180160) (defn' := 68853694464) (by decide) (by decide) S12.s_804
    | 11, _ => exact not_wins_transpose_iff (opp' := 34603520) (defn' := 68853694464) (by decide) (by decide) S4.s_892
    | 12, _ => exact not_wins_transpose_iff (opp' := 8590983680) (defn' := 68853694464) (by decide) (by decide) S1.s_1040
    | 13, _ => exact S8.s_1051
    | 14, _ => exact S10.s_1052
    | 15, _ => exact S12.s_1053
    | 16, _ => exact not_wins_transpose_iff (opp' := 1049092) (defn' := 68853694464) (by decide) (by decide) S15.s_790
    | 17, _ => exact not_wins_transpose_iff (opp' := 1050112) (defn' := 68853694464) (by decide) (by decide) S6.s_797
    | 18, _ => exact not_wins_transpose_iff (opp' := 1311232) (defn' := 68853694464) (by decide) (by decide) S3.s_805
    | 19, _ => exact not_wins_transpose_iff (opp' := 68157952) (defn' := 68853694464) (by decide) (by decide) S14.s_905
    | 20, _ => exact S7.s_1054
    | 21, _ => exact S9.s_1055
    | 22, _ => exact S11.s_1056
    | 23, _ => exact S10.s_1057
    | 24, _ => exact not_wins_transpose_iff (opp' := 1049096) (defn' := 68853694464) (by decide) (by decide) S11.s_791
    | 25, _ => exact not_wins_transpose_iff (opp' := 1051136) (defn' := 68853694464) (by decide) (by decide) S14.s_798
    | 26, _ => exact not_wins_transpose_iff (opp' := 1573376) (defn' := 68853694464) (by decide) (by decide) S13.s_806
    | 27, _ => cases hfree2
    | 28, _ => exact S9.s_1058
    | 29, _ => exact S8.s_1059
    | 30, _ => exact S7.s_1060
    | 31, _ => exact S7.s_1061
    | 32, _ => exact not_wins_transpose_iff (opp' := 1049104) (defn' := 68853694464) (by decide) (by decide) S7.s_792
    | 33, _ => exact not_wins_transpose_iff (opp' := 1053184) (defn' := 68853694464) (by decide) (by decide) S8.s_799
    | 34, _ => cases hfree2
    | 35, _ => exact not_wins_transpose_iff (opp' := 269484544) (defn' := 68853694464) (by decide) (by decide) S6.s_928
    | 36, _ => cases hfree2
    | 37, _ => exact S9.s_1107
    | 38, _ => exact S0.s_1141
    | 39, _ => exact S6.s_1176
    | 40, _ => exact not_wins_transpose_iff (opp' := 1049120) (defn' := 68853694464) (by decide) (by decide) S14.s_793
    | 41, _ => exact not_wins_transpose_iff (opp' := 1057280) (defn' := 68853694464) (by decide) (by decide) S4.s_800
    | 42, _ => exact not_wins_transpose_iff (opp' := 3146240) (defn' := 68853694464) (by decide) (by decide) S6.s_826
    | 43, _ => exact not_wins_transpose_iff (opp' := 537920000) (defn' := 68853694464) (by decide) (by decide) S7.s_954
    | 44, _ => exact not_wins_transpose_iff (opp' := 137440002560) (defn' := 68853694464) (by decide) (by decide) S4.s_1094
    | 45, _ => exact not_wins_transpose_iff (opp' := 35184373137920) (defn' := 68853694464) (by decide) (by decide) S12.s_1260
    | 46, _ => exact S6.s_1303
    | 47, _ => exact S13.s_1346
    | 48, _ => exact not_wins_transpose_iff (opp' := 1049152) (defn' := 68853694464) (by decide) (by decide) S6.s_794
    | 49, _ => exact not_wins_transpose_iff (opp' := 1065472) (defn' := 68853694464) (by decide) (by decide) S7.s_801
    | 50, _ => exact not_wins_transpose_iff (opp' := 5243392) (defn' := 68853694464) (by decide) (by decide) S14.s_846
    | 51, _ => exact not_wins_transpose_iff (opp' := 1074790912) (defn' := 68853694464) (by decide) (by decide) S7.s_981
    | 52, _ => exact not_wins_transpose_iff (opp' := 274878956032) (defn' := 68853694464) (by decide) (by decide) S8.s_1128
    | 53, _ => exact not_wins_transpose_iff (opp' := 70368745226752) (defn' := 68853694464) (by decide) (by decide) S11.s_1290
    | 54, _ => exact not_wins_transpose_iff (opp' := 18014398510531072) (defn' := 68853694464) (by decide) (by decide) S15.s_1431
    | 55, _ => exact S7.s_1477
    | 56, _ => exact not_wins_transpose_iff (opp' := 1049216) (defn' := 68853694464) (by decide) (by decide) S5.s_795
    | 57, _ => exact not_wins_transpose_iff (opp' := 1081856) (defn' := 68853694464) (by decide) (by decide) S3.s_802
    | 58, _ => exact not_wins_transpose_iff (opp' := 9437696) (defn' := 68853694464) (by decide) (by decide) S12.s_867
    | 59, _ => exact not_wins_transpose_iff (opp' := 2148532736) (defn' := 68853694464) (by decide) (by decide) S9.s_1009
    | 60, _ => exact not_wins_transpose_iff (opp' := 549756862976) (defn' := 68853694464) (by decide) (by decide) S13.s_1163
    | 61, _ => exact not_wins_transpose_iff (opp' := 140737489404416) (defn' := 68853694464) (by decide) (by decide) S7.s_1333
    | 62, _ => exact not_wins_transpose_iff (opp' := 36028797020013056) (defn' := 68853694464) (by decide) (by decide) S1.s_1464
    | 63, _ => exact not_wins_transpose_iff (opp' := 9223372036855824896) (defn' := 68853694464) (by decide) (by decide) S7.s_1541
    | b2 + 64, hb2 => omega
  | 35, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) rfl (of_decide_eq_true rfl) rfl rfl
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => exact not_wins_transpose_iff (opp' := 268435969) (defn' := 68853694464) (by decide) (by decide) S5.s_909
    | 1, _ => exact not_wins_transpose_iff (opp' := 268436224) (defn' := 68853694464) (by decide) (by decide) S1.s_917
    | 2, _ => exact not_wins_transpose_iff (opp' := 268501504) (defn' := 68853694464) (by decide) (by decide) S6.s_924
    | 3, _ => exact not_wins_transpose_iff (opp' := 285213184) (defn' := 68853694464) (by decide) (by decide) S1.s_932
    | 4, _ => exact not_wins_transpose_iff (opp' := 4563403264) (defn' := 68853694464) (by decide) (by decide) S11.s_1031
    | 5, _ => exact S8.s_1062
    | 6, _ => exact S10.s_1063
    | 7, _ => exact S9.s_1064
    | 8, _ => exact not_wins_transpose_iff (opp' := 268435970) (defn' := 68853694464) (by decide) (by decide) S2.s_910
    | 9, _ => cases hfree2
    | 10, _ => exact not_wins_transpose_iff (opp' := 268567040) (defn' := 68853694464) (by decide) (by decide) S11.s_925
    | 11, _ => exact not_wins_transpose_iff (opp' := 301990400) (defn' := 68853694464) (by decide) (by decide) S1.s_933
    | 12, _ => exact not_wins_transpose_iff (opp' := 8858370560) (defn' := 68853694464) (by decide) (by decide) S10.s_1044
    | 13, _ => exact S8.s_1065
    | 14, _ => exact S7.s_1066
    | 15, _ => exact S9.s_1067
    | 16, _ => exact not_wins_transpose_iff (opp' := 268435972) (defn' := 68853694464) (by decide) (by decide) S4.s_911
    | 17, _ => exact not_wins_transpose_iff (opp' := 268436992) (defn' := 68853694464) (by decide) (by decide) S9.s_918
    | 18, _ => exact not_wins_transpose_iff (opp' := 268698112) (defn' := 68853694464) (by decide) (by decide) S3.s_926
    | 19, _ => exact not_wins_transpose_iff (opp' := 335544832) (defn' := 68853694464) (by decide) (by decide) S7.s_934
    | 20, _ => exact not_wins_transpose_iff (opp' := 17448305152) (defn' := 68853694464) (by decide) (by decide) S9.s_1058
    | 21, _ => exact S12.s_1068
    | 22, _ => exact S6.s_1069
    | 23, _ => exact S15.s_1070
    | 24, _ => exact not_wins_transpose_iff (opp' := 268435976) (defn' := 68853694464) (by decide) (by decide) S3.s_912
    | 25, _ => exact not_wins_transpose_iff (opp' := 268438016) (defn' := 68853694464) (by decide) (by decide) S0.s_919
    | 26, _ => exact not_wins_transpose_iff (opp' := 268960256) (defn' := 68853694464) (by decide) (by decide) S15.s_927
    | 27, _ => cases hfree2
    | 28, _ => exact S4.s_1071
    | 29, _ => exact S4.s_1072
    | 30, _ => exact S7.s_1073
    | 31, _ => exact S6.s_1074
    | 32, _ => exact not_wins_transpose_iff (opp' := 268435984) (defn' := 68853694464) (by decide) (by decide) S6.s_913
    | 33, _ => exact not_wins_transpose_iff (opp' := 268440064) (defn' := 68853694464) (by decide) (by decide) S8.s_920
    | 34, _ => exact not_wins_transpose_iff (opp' := 269484544) (defn' := 68853694464) (by decide) (by decide) S6.s_928
    | 35, _ => cases hfree2
    | 36, _ => cases hfree2
    | 37, _ => exact S8.s_1108
    | 38, _ => exact S3.s_1142
    | 39, _ => exact S1.s_1177
    | 40, _ => exact not_wins_transpose_iff (opp' := 268436000) (defn' := 68853694464) (by decide) (by decide) S6.s_914
    | 41, _ => exact not_wins_transpose_iff (opp' := 268444160) (defn' := 68853694464) (by decide) (by decide) S5.s_921
    | 42, _ => exact not_wins_transpose_iff (opp' := 270533120) (defn' := 68853694464) (by decide) (by decide) S7.s_929
    | 43, _ => exact not_wins_transpose_iff (opp' := 805306880) (defn' := 68853694464) (by decide) (by decide) S11.s_961
    | 44, _ => exact not_wins_transpose_iff (opp' := 137707389440) (defn' := 68853694464) (by decide) (by decide) S2.s_1101
    | 45, _ => exact not_wins_transpose_iff (opp' := 35184640524800) (defn' := 68853694464) (by decide) (by decide) S3.s_1264
    | 46, _ => exact S1.s_1304
    | 47, _ => exact S3.s_1347
    | 48, _ => exact not_wins_transpose_iff (opp' := 268436032) (defn' := 68853694464) (by decide) (by decide) S9.s_915
    | 49, _ => exact not_wins_transpose_iff (opp' := 268452352) (defn' := 68853694464) (by decide) (by decide) S15.s_922
    | 50, _ => exact not_wins_transpose_iff (opp' := 272630272) (defn' := 68853694464) (by decide) (by decide) S2.s_930
    | 51, _ => exact not_wins_transpose_iff (opp' := 1342177792) (defn' := 68853694464) (by decide) (by decide) S5.s_988
    | 52, _ => exact not_wins_transpose_iff (opp' := 275146342912) (defn' := 68853694464) (by decide) (by decide) S5.s_1135
    | 53, _ => exact not_wins_transpose_iff (opp' := 70369012613632) (defn' := 68853694464) (by decide) (by decide) S11.s_1297
    | 54, _ => exact not_wins_transpose_iff (opp' := 18014398777917952) (defn' := 68853694464) (by decide) (by decide) S7.s_1435
    | 55, _ => exact S9.s_1478
    | 56, _ => exact not_wins_transpose_iff (opp' := 268436096) (defn' := 68853694464) (by decide) (by decide) S2.s_916
    | 57, _ => exact not_wins_transpose_iff (opp' := 268468736) (defn' := 68853694464) (by decide) (by decide) S1.s_923
    | 58, _ => exact not_wins_transpose_iff (opp' := 276824576) (defn' := 68853694464) (by decide) (by decide) S2.s_931
    | 59, _ => exact not_wins_transpose_iff (opp' := 2415919616) (defn' := 68853694464) (by decide) (by decide) S8.s_1016
    | 60, _ => exact not_wins_transpose_iff (opp' := 550024249856) (defn' := 68853694464) (by decide) (by decide) S2.s_1170
    | 61, _ => exact not_wins_transpose_iff (opp' := 140737756791296) (defn' := 68853694464) (by decide) (by decide) S4.s_1340
    | 62, _ => exact not_wins_transpose_iff (opp' := 36028797287399936) (defn' := 68853694464) (by decide) (by decide) S3.s_1471
    | 63, _ => exact not_wins_transpose_iff (opp' := 9223372037123211776) (defn' := 68853694464) (by decide) (by decide) S8.s_1545
    | b2 + 64, hb2 => omega
  | 36, _ =>
    apply step_sound lineMasks8Lit_eq (d := 28) rfl (of_decide_eq_true rfl) rfl rfl
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => exact S14.s_528
    | 1, _ => exact S13.s_529
    | 2, _ => exact S7.s_530
    | 3, _ => exact S10.s_531
    | 4, _ => exact S8.s_532
    | 5, _ => exact S12.s_533
    | 6, _ => exact S4.s_534
    | 7, _ => exact S13.s_535
    | 8, _ => exact S0.s_536
    | 9, _ => cases hfree2
    | 10, _ => exact S13.s_537
    | 11, _ => exact S5.s_538
    | 12, _ => exact S5.s_539
    | 13, _ => exact S4.s_540
    | 14, _ => exact S1.s_541
    | 15, _ => exact S8.s_542
    | 16, _ => exact S12.s_543
    | 17, _ => exact S4.s_544
    | 18, _ => exact S7.s_545
    | 19, _ => exact S9.s_546
    | 20, _ => exact S13.s_547
    | 21, _ => exact S4.s_548
    | 22, _ => exact S10.s_549
    | 23, _ => exact S5.s_550
    | 24, _ => exact S6.s_551
    | 25, _ => exact S3.s_552
    | 26, _ => exact S4.s_553
    | 27, _ => cases hfree2
    | 28, _ => cases hfree2
    | 29, _ => exact S2.s_554
    | 30, _ => exact S3.s_555
    | 31, _ => exact S2.s_556
    | 32, _ => exact S5.s_557
    | 33, _ => exact S0.s_558
    | 34, _ => exact S13.s_559
    | 35, _ => exact S8.s_560
    | 36, _ => cases hfree2
    | 37, _ => exact S2.s_561
    | 38, _ => exact S1.s_562
    | 39, _ => exact S11.s_563
    | 40, _ => exact S14.s_564
    | 41, _ => exact S12.s_565
    | 42, _ => exact S14.s_566
    | 43, _ => exact S11.s_567
    | 44, _ => exact S7.s_568
    | 45, _ => exact S9.s_569
    | 46, _ => exact S9.s_570
    | 47, _ => exact S10.s_571
    | 48, _ => exact S8.s_572
    | 49, _ => exact S8.s_573
    | 50, _ => exact S15.s_574
    | 51, _ => exact S10.s_575
    | 52, _ => exact S6.s_576
    | 53, _ => exact S3.s_577
    | 54, _ => exact S0.s_578
    | 55, _ => exact S11.s_579
    | 56, _ => exact S6.s_580
    | 57, _ => exact S5.s_581
    | 58, _ => exact S2.s_582
    | 59, _ => exact S9.s_583
    | 60, _ => exact S2.s_584
    | 61, _ => exact S1.s_585
    | 62, _ => exact S0.s_586
    | 63, _ => exact S9.s_587
    | b2 + 64, hb2 => omega
  | 37, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) rfl (of_decide_eq_true rfl) rfl rfl
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => exact S1.s_1075
    | 1, _ => exact S7.s_1076
    | 2, _ => exact S6.s_1077
    | 3, _ => exact S2.s_1078
    | 4, _ => exact S1.s_1079
    | 5, _ => exact S1.s_1080
    | 6, _ => exact S8.s_1081
    | 7, _ => exact S10.s_1082
    | 8, _ => exact S5.s_1083
    | 9, _ => cases hfree2
    | 10, _ => exact S12.s_1084
    | 11, _ => exact S9.s_1085
    | 12, _ => exact S3.s_1086
    | 13, _ => exact S11.s_1087
    | 14, _ => exact S2.s_1088
    | 15, _ => exact S8.s_1089
    | 16, _ => exact S9.s_1090
    | 17, _ => exact S6.s_1091
    | 18, _ => exact S11.s_1092
    | 19, _ => exact S5.s_1093
    | 20, _ => exact S4.s_1094
    | 21, _ => exact S1.s_1095
    | 22, _ => exact S0.s_1096
    | 23, _ => exact S6.s_1097
    | 24, _ => exact S5.s_1098
    | 25, _ => exact S2.s_1099
    | 26, _ => exact S9.s_1100
    | 27, _ => cases hfree2
    | 28, _ => exact S2.s_1101
    | 29, _ => exact S7.s_1102
    | 30, _ => exact S0.s_1103
    | 31, _ => exact S3.s_1104
    | 32, _ => exact S12.s_1105
    | 33, _ => exact S10.s_1106
    | 34, _ => exact S9.s_1107
    | 35, _ => exact S8.s_1108
    | 36, _ => cases hfree2
    | 37, _ => cases hfree2
    | 38, _ => exact S5.s_1143
    | 39, _ => exact S4.s_1178
    | 40, _ => exact S2.s_1192
    | 41, _ => exact S12.s_1205
    | 42, _ => exact S14.s_1218
    | 43, _ => exact S2.s_1230
    | 44, _ => exact S9.s_1241
    | 45, _ => exact S6.s_1268
    | 46, _ => exact S4.s_1305
    | 47, _ => exact S12.s_1348
    | 48, _ => exact not_wins_transpose_iff (opp' := 17592186044992) (defn' := 68853694464) (by decide) (by decide) S8.s_1233
    | 49, _ => exact not_wins_transpose_iff (opp' := 17592186061312) (defn' := 68853694464) (by decide) (by decide) S7.s_1235
    | 50, _ => exact not_wins_transpose_iff (opp' := 17592190239232) (defn' := 68853694464) (by decide) (by decide) S11.s_1237
    | 51, _ => exact not_wins_transpose_iff (opp' := 17593259786752) (defn' := 68853694464) (by decide) (by decide) S6.s_1239
    | 52, _ => exact not_wins_transpose_iff (opp' := 17867063951872) (defn' := 68853694464) (by decide) (by decide) S13.s_1242
    | 53, _ => exact not_wins_transpose_iff (opp' := 87960930222592) (defn' := 68853694464) (by decide) (by decide) S0.s_1312
    | 54, _ => exact S5.s_1439
    | 55, _ => exact S2.s_1479
    | 56, _ => exact not_wins_transpose_iff (opp' := 17592186045056) (defn' := 68853694464) (by decide) (by decide) S7.s_1234
    | 57, _ => exact not_wins_transpose_iff (opp' := 17592186077696) (defn' := 68853694464) (by decide) (by decide) S11.s_1236
    | 58, _ => exact not_wins_transpose_iff (opp' := 17592194433536) (defn' := 68853694464) (by decide) (by decide) S0.s_1238
    | 59, _ => exact not_wins_transpose_iff (opp' := 17594333528576) (defn' := 68853694464) (by decide) (by decide) S7.s_1240
    | 60, _ => exact not_wins_transpose_iff (opp' := 18141941858816) (defn' := 68853694464) (by decide) (by decide) S8.s_1243
    | 61, _ => exact not_wins_transpose_iff (opp' := 158329674400256) (defn' := 68853694464) (by decide) (by decide) S0.s_1355
    | 62, _ => exact not_wins_transpose_iff (opp' := 36046389205008896) (defn' := 68853694464) (by decide) (by decide) S6.s_1486
    | 63, _ => exact S11.s_1549
    | b2 + 64, hb2 => omega
  | 38, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) rfl (of_decide_eq_true rfl) rfl rfl
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => exact S8.s_1109
    | 1, _ => exact S5.s_1110
    | 2, _ => exact S4.s_1111
    | 3, _ => exact S0.s_1112
    | 4, _ => exact S7.s_1113
    | 5, _ => exact S14.s_1114
    | 6, _ => exact S7.s_1115
    | 7, _ => exact S12.s_1116
    | 8, _ => exact S6.s_1117
    | 9, _ => cases hfree2
    | 10, _ => exact S9.s_1118
    | 11, _ => exact S1.s_1119
    | 12, _ => exact S6.s_1120
    | 13, _ => exact S2.s_1121
    | 14, _ => exact S7.s_1122
    | 15, _ => exact S3.s_1123
    | 16, _ => exact S0.s_1124
    | 17, _ => exact S11.s_1125
    | 18, _ => exact S1.s_1126
    | 19, _ => exact S13.s_1127
    | 20, _ => exact S8.s_1128
    | 21, _ => exact S6.s_1129
    | 22, _ => exact S7.s_1130
    | 23, _ => exact S4.s_1131
    | 24, _ => exact S5.s_1132
    | 25, _ => exact S3.s_1133
    | 26, _ => exact S10.s_1134
    | 27, _ => cases hfree2
    | 28, _ => exact S5.s_1135
    | 29, _ => exact S12.s_1136
    | 30, _ => exact S5.s_1137
    | 31, _ => exact S2.s_1138
    | 32, _ => exact S6.s_1139
    | 33, _ => exact S6.s_1140
    | 34, _ => exact S0.s_1141
    | 35, _ => exact S3.s_1142
    | 36, _ => cases hfree2
    | 37, _ => exact S5.s_1143
    | 38, _ => cases hfree2
    | 39, _ => exact S15.s_1179
    | 40, _ => exact S1.s_1193
    | 41, _ => exact S12.s_1206
    | 42, _ => exact S9.s_1219
    | 43, _ => exact S2.s_1231
    | 44, _ => exact S13.s_1242
    | 45, _ => exact S10.s_1269
    | 46, _ => exact S13.s_1306
    | 47, _ => exact S14.s_1349
    | 48, _ => exact S4.s_1366
    | 49, _ => exact S7.s_1377
    | 50, _ => exact S5.s_1387
    | 51, _ => exact S10.s_1396
    | 52, _ => exact S9.s_1404
    | 53, _ => exact not_wins_transpose_iff (opp' := 4573968371548672) (defn' := 68853694464) (by decide) (by decide) S15.s_1406
    | 54, _ => exact S3.s_1440
    | 55, _ => exact S1.s_1480
    | 56, _ => exact not_wins_transpose_iff (opp' := 4503599627371136) (defn' := 68853694464) (by decide) (by decide) S4.s_1400
    | 57, _ => exact not_wins_transpose_iff (opp' := 4503599627403776) (defn' := 68853694464) (by decide) (by decide) S11.s_1401
    | 58, _ => exact not_wins_transpose_iff (opp' := 4503599635759616) (defn' := 68853694464) (by decide) (by decide) S1.s_1402
    | 59, _ => exact not_wins_transpose_iff (opp' := 4503601774854656) (defn' := 68853694464) (by decide) (by decide) S7.s_1403
    | 60, _ => exact not_wins_transpose_iff (opp' := 4504149383184896) (defn' := 68853694464) (by decide) (by decide) S7.s_1405
    | 61, _ => exact not_wins_transpose_iff (opp' := 4644337115726336) (defn' := 68853694464) (by decide) (by decide) S14.s_1407
    | 62, _ => exact not_wins_transpose_iff (opp' := 40532396646334976) (defn' := 68853694464) (by decide) (by decide) S14.s_1494
    | 63, _ => exact S10.s_1550
    | b2 + 64, hb2 => omega
  | 39, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) rfl (of_decide_eq_true rfl) rfl rfl
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => exact S1.s_1144
    | 1, _ => exact S7.s_1145
    | 2, _ => exact S8.s_1146
    | 3, _ => exact S12.s_1147
    | 4, _ => exact S15.s_1148
    | 5, _ => exact S7.s_1149
    | 6, _ => exact S14.s_1150
    | 7, _ => exact S0.s_1151
    | 8, _ => exact S13.s_1152
    | 9, _ => cases hfree2
    | 10, _ => exact S7.s_1153
    | 11, _ => exact S12.s_1154
    | 12, _ => exact S6.s_1155
    | 13, _ => exact S3.s_1156
    | 14, _ => exact S12.s_1157
    | 15, _ => exact S6.s_1158
    | 16, _ => exact S11.s_1159
    | 17, _ => exact S9.s_1160
    | 18, _ => exact S0.s_1161
    | 19, _ => exact S14.s_1162
    | 20, _ => exact S13.s_1163
    | 21, _ => exact S15.s_1164
    | 22, _ => exact S0.s_1165
    | 23, _ => exact S14.s_1166
    | 24, _ => exact S6.s_1167
    | 25, _ => exact S8.s_1168
    | 26, _ => exact S11.s_1169
    | 27, _ => cases hfree2
    | 28, _ => exact S2.s_1170
    | 29, _ => exact S5.s_1171
    | 30, _ => exact S3.s_1172
    | 31, _ => exact S0.s_1173
    | 32, _ => exact S4.s_1174
    | 33, _ => exact S6.s_1175
    | 34, _ => exact S6.s_1176
    | 35, _ => exact S1.s_1177
    | 36, _ => cases hfree2
    | 37, _ => exact S4.s_1178
    | 38, _ => exact S15.s_1179
    | 39, _ => cases hfree2
    | 40, _ => exact S0.s_1194
    | 41, _ => exact S11.s_1207
    | 42, _ => exact S10.s_1220
    | 43, _ => exact S8.s_1232
    | 44, _ => exact S8.s_1243
    | 45, _ => exact S5.s_1270
    | 46, _ => exact S14.s_1307
    | 47, _ => exact S13.s_1350
    | 48, _ => exact S9.s_1367
    | 49, _ => exact S10.s_1378
    | 50, _ => exact S1.s_1388
    | 51, _ => exact S15.s_1397
    | 52, _ => exact S7.s_1405
    | 53, _ => exact S6.s_1412
    | 54, _ => exact S1.s_1441
    | 55, _ => exact S13.s_1481
    | 56, _ => exact S4.s_1501
    | 57, _ => exact S3.s_1507
    | 58, _ => exact S4.s_1512
    | 59, _ => exact S6.s_1516
    | 60, _ => exact S6.s_1519
    | 61, _ => exact not_wins_transpose_iff (opp' := 1153062242095202816) (defn' := 68853694464) (by decide) (by decide) S13.s_1520
    | 62, _ => exact not_wins_transpose_iff (opp' := 1188950301625811456) (defn' := 68853694464) (by decide) (by decide) S14.s_1521
    | 63, _ => exact S0.s_1551
    | b2 + 64, hb2 => omega
  | 40, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) rfl (of_decide_eq_true rfl) rfl rfl
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => exact not_wins_transpose_iff (opp' := 545) (defn' := 68853694464) (by decide) (by decide) S6.s_658
    | 1, _ => exact not_wins_transpose_iff (opp' := 800) (defn' := 68853694464) (by decide) (by decide) S14.s_679
    | 2, _ => exact not_wins_transpose_iff (opp' := 66080) (defn' := 68853694464) (by decide) (by decide) S9.s_740
    | 3, _ => exact not_wins_transpose_iff (opp' := 16777760) (defn' := 68853694464) (by decide) (by decide) S7.s_872
    | 4, _ => exact not_wins_transpose_iff (opp' := 4294967840) (defn' := 68853694464) (by decide) (by decide) S0.s_1020
    | 5, _ => exact S3.s_1180
    | 6, _ => exact S15.s_1181
    | 7, _ => exact S4.s_1182
    | 8, _ => exact not_wins_transpose_iff (opp' := 546) (defn' := 68853694464) (by decide) (by decide) S5.s_659
    | 9, _ => cases hfree2
    | 10, _ => exact not_wins_transpose_iff (opp' := 131616) (defn' := 68853694464) (by decide) (by decide) S11.s_751
    | 11, _ => exact not_wins_transpose_iff (opp' := 33554976) (defn' := 68853694464) (by decide) (by decide) S15.s_886
    | 12, _ => exact not_wins_transpose_iff (opp' := 8589935136) (defn' := 68853694464) (by decide) (by decide) S4.s_1035
    | 13, _ => exact S12.s_1183
    | 14, _ => exact S2.s_1184
    | 15, _ => exact S3.s_1185
    | 16, _ => exact not_wins_transpose_iff (opp' := 548) (defn' := 68853694464) (by decide) (by decide) S10.s_660
    | 17, _ => exact not_wins_transpose_iff (opp' := 1568) (defn' := 68853694464) (by decide) (by decide) S11.s_686
    | 18, _ => exact not_wins_transpose_iff (opp' := 262688) (defn' := 68853694464) (by decide) (by decide) S0.s_761
    | 19, _ => exact not_wins_transpose_iff (opp' := 67109408) (defn' := 68853694464) (by decide) (by decide) S10.s_897
    | 20, _ => exact not_wins_transpose_iff (opp' := 17179869728) (defn' := 68853694464) (by decide) (by decide) S10.s_1048
    | 21, _ => exact S2.s_1186
    | 22, _ => exact S13.s_1187
    | 23, _ => exact S0.s_1188
    | 24, _ => exact not_wins_transpose_iff (opp' := 552) (defn' := 68853694464) (by decide) (by decide) S10.s_661
    | 25, _ => exact not_wins_transpose_iff (opp' := 2592) (defn' := 68853694464) (by decide) (by decide) S1.s_693
    | 26, _ => exact not_wins_transpose_iff (opp' := 524832) (defn' := 68853694464) (by decide) (by decide) S11.s_775
    | 27, _ => cases hfree2
    | 28, _ => exact not_wins_transpose_iff (opp' := 34359738912) (defn' := 68853694464) (by decide) (by decide) S8.s_1062
    | 29, _ => exact S1.s_1189
    | 30, _ => exact S1.s_1190
    | 31, _ => exact S14.s_1191
    | 32, _ => exact not_wins_transpose_iff (opp' := 560) (defn' := 68853694464) (by decide) (by decide) S5.s_662
    | 33, _ => exact not_wins_transpose_iff (opp' := 4640) (defn' := 68853694464) (by decide) (by decide) S14.s_700
    | 34, _ => exact not_wins_transpose_iff (opp' := 1049120) (defn' := 68853694464) (by decide) (by decide) S14.s_793
    | 35, _ => exact not_wins_transpose_iff (opp' := 268436000) (defn' := 68853694464) (by decide) (by decide) S6.s_914
    | 36, _ => cases hfree2
    | 37, _ => exact S2.s_1192
    | 38, _ => exact S1.s_1193
    | 39, _ => exact S0.s_1194
    | 40, _ => cases hfree2
    | 41, _ => exact not_wins_transpose_iff (opp' := 8736) (defn' := 68853694464) (by decide) (by decide) S14.s_707
    | 42, _ => exact not_wins_transpose_iff (opp' := 2097696) (defn' := 68853694464) (by decide) (by decide) S4.s_812
    | 43, _ => exact not_wins_transpose_iff (opp' := 536871456) (defn' := 68853694464) (by decide) (by decide) S2.s_940
    | 44, _ => exact not_wins_transpose_iff (opp' := 137438954016) (defn' := 68853694464) (by decide) (by decide) S1.s_1080
    | 45, _ => exact not_wins_transpose_iff (opp' := 35184372089376) (defn' := 68853694464) (by decide) (by decide) S15.s_1249
    | 46, _ => exact S10.s_1308
    | 47, _ => exact S11.s_1351
    | 48, _ => exact not_wins_transpose_iff (opp' := 608) (defn' := 68853694464) (by decide) (by decide) S0.s_668
    | 49, _ => exact not_wins_transpose_iff (opp' := 16928) (defn' := 68853694464) (by decide) (by decide) S11.s_715
    | 50, _ => exact not_wins_transpose_iff (opp' := 4194848) (defn' := 68853694464) (by decide) (by decide) S1.s_832
    | 51, _ => exact not_wins_transpose_iff (opp' := 1073742368) (defn' := 68853694464) (by decide) (by decide) S5.s_967
    | 52, _ => exact not_wins_transpose_iff (opp' := 274877907488) (defn' := 68853694464) (by decide) (by decide) S14.s_1114
    | 53, _ => exact not_wins_transpose_iff (opp' := 70368744178208) (defn' := 68853694464) (by decide) (by decide) S13.s_1276
    | 54, _ => exact not_wins_transpose_iff (opp' := 18014398509482528) (defn' := 68853694464) (by decide) (by decide) S11.s_1420
    | 55, _ => exact S6.s_1482
    | 56, _ => exact not_wins_transpose_iff (opp' := 672) (defn' := 68853694464) (by decide) (by decide) S1.s_674
    | 57, _ => exact not_wins_transpose_iff (opp' := 33312) (defn' := 68853694464) (by decide) (by decide) S5.s_728
    | 58, _ => exact not_wins_transpose_iff (opp' := 8389152) (defn' := 68853694464) (by decide) (by decide) S14.s_853
    | 59, _ => exact not_wins_transpose_iff (opp' := 2147484192) (defn' := 68853694464) (by decide) (by decide) S3.s_995
    | 60, _ => exact not_wins_transpose_iff (opp' := 549755814432) (defn' := 68853694464) (by decide) (by decide) S7.s_1149
    | 61, _ => exact not_wins_transpose_iff (opp' := 140737488355872) (defn' := 68853694464) (by decide) (by decide) S2.s_1319
    | 62, _ => exact not_wins_transpose_iff (opp' := 36028797018964512) (defn' := 68853694464) (by decide) (by decide) S13.s_1450
    | 63, _ => exact not_wins_transpose_iff (opp' := 9223372036854776352) (defn' := 68853694464) (by decide) (by decide) S10.s_1530
    | b2 + 64, hb2 => omega
  | 41, _ =>
    apply step_sound lineMasks8Lit_eq (d := 25) rfl (of_decide_eq_true rfl) rfl rfl
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => exact S4.s_402
    | 1, _ => exact S13.s_403
    | 2, _ => exact S3.s_404
    | 3, _ => exact S5.s_405
    | 4, _ => exact S10.s_406
    | 5, _ => exact S9.s_407
    | 6, _ => exact S3.s_408
    | 7, _ => exact S3.s_409
    | 8, _ => exact S1.s_410
    | 9, _ => cases hfree2
    | 10, _ => exact S15.s_411
    | 11, _ => exact S1.s_412
    | 12, _ => exact S2.s_413
    | 13, _ => exact S14.s_414
    | 14, _ => exact S3.s_415
    | 15, _ => exact S14.s_416
    | 16, _ => exact S1.s_417
    | 17, _ => exact S2.s_418
    | 18, _ => exact S14.s_419
    | 19, _ => exact S3.s_420
    | 20, _ => exact S0.s_421
    | 21, _ => exact S1.s_422
    | 22, _ => exact S15.s_423
    | 23, _ => exact S15.s_424
    | 24, _ => exact S14.s_425
    | 25, _ => cases hfree2
    | 26, _ => exact S8.s_426
    | 27, _ => cases hfree2
    | 28, _ => exact S15.s_427
    | 29, _ => exact S15.s_428
    | 30, _ => exact S10.s_429
    | 31, _ => exact S10.s_430
    | 32, _ => exact S14.s_431
    | 33, _ => exact S12.s_432
    | 34, _ => exact S6.s_433
    | 35, _ => exact S12.s_434
    | 36, _ => exact S14.s_435
    | 37, _ => exact S4.s_436
    | 38, _ => exact S5.s_437
    | 39, _ => exact S7.s_438
    | 40, _ => exact S1.s_439
    | 41, _ => cases hfree2
    | 42, _ => exact S6.s_443
    | 43, _ => exact S12.s_447
    | 44, _ => exact S10.s_451
    | 45, _ => exact S7.s_455
    | 46, _ => exact S8.s_459
    | 47, _ => exact S14.s_463
    | 48, _ => exact S15.s_467
    | 49, _ => exact S12.s_471
    | 50, _ => exact S11.s_475
    | 51, _ => exact S14.s_479
    | 52, _ => exact S13.s_483
    | 53, _ => exact S6.s_487
    | 54, _ => exact S4.s_491
    | 55, _ => exact S11.s_495
    | 56, _ => exact S10.s_499
    | 57, _ => exact S1.s_503
    | 58, _ => exact S9.s_507
    | 59, _ => exact S1.s_511
    | 60, _ => exact S14.s_515
    | 61, _ => exact S4.s_519
    | 62, _ => exact S13.s_523
    | 63, _ => exact S3.s_527
    | b2 + 64, hb2 => omega
  | 42, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) rfl (of_decide_eq_true rfl) rfl rfl
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => exact not_wins_transpose_iff (opp' := 2097665) (defn' := 68853694464) (by decide) (by decide) S4.s_807
    | 1, _ => exact not_wins_transpose_iff (opp' := 2097920) (defn' := 68853694464) (by decide) (by decide) S2.s_815
    | 2, _ => exact not_wins_transpose_iff (opp' := 2163200) (defn' := 68853694464) (by decide) (by decide) S0.s_822
    | 3, _ => exact not_wins_transpose_iff (opp' := 18874880) (defn' := 68853694464) (by decide) (by decide) S1.s_882
    | 4, _ => exact not_wins_transpose_iff (opp' := 4297064960) (defn' := 68853694464) (by decide) (by decide) S13.s_1028
    | 5, _ => exact not_wins_transpose_iff (opp' := 1099513725440) (defn' := 68853694464) (by decide) (by decide) S2.s_1186
    | 6, _ => exact S4.s_1208
    | 7, _ => exact S3.s_1209
    | 8, _ => exact not_wins_transpose_iff (opp' := 2097666) (defn' := 68853694464) (by decide) (by decide) S13.s_808
    | 9, _ => cases hfree2
    | 10, _ => exact not_wins_transpose_iff (opp' := 2228736) (defn' := 68853694464) (by decide) (by decide) S14.s_823
    | 11, _ => exact not_wins_transpose_iff (opp' := 35652096) (defn' := 68853694464) (by decide) (by decide) S4.s_893
    | 12, _ => exact not_wins_transpose_iff (opp' := 8592032256) (defn' := 68853694464) (by decide) (by decide) S0.s_1041
    | 13, _ => exact not_wins_transpose_iff (opp' := 2199025353216) (defn' := 68853694464) (by decide) (by decide) S14.s_1199
    | 14, _ => exact S9.s_1210
    | 15, _ => exact S6.s_1211
    | 16, _ => exact not_wins_transpose_iff (opp' := 2097668) (defn' := 68853694464) (by decide) (by decide) S0.s_809
    | 17, _ => exact not_wins_transpose_iff (opp' := 2098688) (defn' := 68853694464) (by decide) (by decide) S12.s_816
    | 18, _ => exact not_wins_transpose_iff (opp' := 2359808) (defn' := 68853694464) (by decide) (by decide) S13.s_824
    | 19, _ => exact not_wins_transpose_iff (opp' := 69206528) (defn' := 68853694464) (by decide) (by decide) S5.s_906
    | 20, _ => exact not_wins_transpose_iff (opp' := 17181966848) (defn' := 68853694464) (by decide) (by decide) S9.s_1055
    | 21, _ => exact S15.s_1212
    | 22, _ => exact S13.s_1213
    | 23, _ => exact S14.s_1214
    | 24, _ => exact not_wins_transpose_iff (opp' := 2097672) (defn' := 68853694464) (by decide) (by decide) S12.s_810
    | 25, _ => exact not_wins_transpose_iff (opp' := 2099712) (defn' := 68853694464) (by decide) (by decide) S10.s_817
    | 26, _ => exact not_wins_transpose_iff (opp' := 2621952) (defn' := 68853694464) (by decide) (by decide) S8.s_825
    | 27, _ => cases hfree2
    | 28, _ => exact not_wins_transpose_iff (opp' := 34361836032) (defn' := 68853694464) (by decide) (by decide) S12.s_1068
    | 29, _ => exact S3.s_1215
    | 30, _ => exact S2.s_1216
    | 31, _ => exact S10.s_1217
    | 32, _ => exact not_wins_transpose_iff (opp' := 2097680) (defn' := 68853694464) (by decide) (by decide) S3.s_811
    | 33, _ => exact not_wins_transpose_iff (opp' := 2101760) (defn' := 68853694464) (by decide) (by decide) S12.s_818
    | 34, _ => exact not_wins_transpose_iff (opp' := 3146240) (defn' := 68853694464) (by decide) (by decide) S6.s_826
    | 35, _ => exact not_wins_transpose_iff (opp' := 270533120) (defn' := 68853694464) (by decide) (by decide) S7.s_929
    | 36, _ => cases hfree2
    | 37, _ => exact S14.s_1218
    | 38, _ => exact S9.s_1219
    | 39, _ => exact S10.s_1220
    | 40, _ => exact not_wins_transpose_iff (opp' := 2097696) (defn' := 68853694464) (by decide) (by decide) S4.s_812
    | 41, _ => exact not_wins_transpose_iff (opp' := 2105856) (defn' := 68853694464) (by decide) (by decide) S8.s_819
    | 42, _ => cases hfree2
    | 43, _ => exact not_wins_transpose_iff (opp' := 538968576) (defn' := 68853694464) (by decide) (by decide) S13.s_955
    | 44, _ => exact not_wins_transpose_iff (opp' := 137441051136) (defn' := 68853694464) (by decide) (by decide) S1.s_1095
    | 45, _ => exact not_wins_transpose_iff (opp' := 35184374186496) (defn' := 68853694464) (by decide) (by decide) S3.s_1261
    | 46, _ => exact S5.s_1310
    | 47, _ => exact S12.s_1353
    | 48, _ => exact not_wins_transpose_iff (opp' := 2097728) (defn' := 68853694464) (by decide) (by decide) S10.s_813
    | 49, _ => exact not_wins_transpose_iff (opp' := 2114048) (defn' := 68853694464) (by decide) (by decide) S3.s_820
    | 50, _ => exact not_wins_transpose_iff (opp' := 6291968) (defn' := 68853694464) (by decide) (by decide) S10.s_847
    | 51, _ => exact not_wins_transpose_iff (opp' := 1075839488) (defn' := 68853694464) (by decide) (by decide) S4.s_982
    | 52, _ => exact not_wins_transpose_iff (opp' := 274880004608) (defn' := 68853694464) (by decide) (by decide) S6.s_1129
    | 53, _ => exact not_wins_transpose_iff (opp' := 70368746275328) (defn' := 68853694464) (by decide) (by decide) S14.s_1291
    | 54, _ => exact not_wins_transpose_iff (opp' := 18014398511579648) (defn' := 68853694464) (by decide) (by decide) S2.s_1432
    | 55, _ => exact S5.s_1484
    | 56, _ => exact not_wins_transpose_iff (opp' := 2097792) (defn' := 68853694464) (by decide) (by decide) S3.s_814
    | 57, _ => exact not_wins_transpose_iff (opp' := 2130432) (defn' := 68853694464) (by decide) (by decide) S3.s_821
    | 58, _ => exact not_wins_transpose_iff (opp' := 10486272) (defn' := 68853694464) (by decide) (by decide) S8.s_868
    | 59, _ => exact not_wins_transpose_iff (opp' := 2149581312) (defn' := 68853694464) (by decide) (by decide) S6.s_1010
    | 60, _ => exact not_wins_transpose_iff (opp' := 549757911552) (defn' := 68853694464) (by decide) (by decide) S15.s_1164
    | 61, _ => exact not_wins_transpose_iff (opp' := 140737490452992) (defn' := 68853694464) (by decide) (by decide) S1.s_1334
    | 62, _ => exact not_wins_transpose_iff (opp' := 36028797021061632) (defn' := 68853694464) (by decide) (by decide) S10.s_1465
    | 63, _ => exact not_wins_transpose_iff (opp' := 9223372036856873472) (defn' := 68853694464) (by decide) (by decide) S6.s_1542
    | b2 + 64, hb2 => omega
  | 43, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) rfl (of_decide_eq_true rfl) rfl rfl
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => exact not_wins_transpose_iff (opp' := 536871425) (defn' := 68853694464) (by decide) (by decide) S0.s_935
    | 1, _ => exact not_wins_transpose_iff (opp' := 536871680) (defn' := 68853694464) (by decide) (by decide) S1.s_943
    | 2, _ => exact not_wins_transpose_iff (opp' := 536936960) (defn' := 68853694464) (by decide) (by decide) S5.s_950
    | 3, _ => exact not_wins_transpose_iff (opp' := 553648640) (defn' := 68853694464) (by decide) (by decide) S12.s_958
    | 4, _ => exact not_wins_transpose_iff (opp' := 4831838720) (defn' := 68853694464) (by decide) (by decide) S9.s_1032
    | 5, _ => exact not_wins_transpose_iff (opp' := 1100048499200) (defn' := 68853694464) (by decide) (by decide) S1.s_1189
    | 6, _ => exact S12.s_1221
    | 7, _ => exact S11.s_1222
    | 8, _ => exact not_wins_transpose_iff (opp' := 536871426) (defn' := 68853694464) (by decide) (by decide) S15.s_936
    | 9, _ => cases hfree2
    | 10, _ => exact not_wins_transpose_iff (opp' := 537002496) (defn' := 68853694464) (by decide) (by decide) S6.s_951
    | 11, _ => exact not_wins_transpose_iff (opp' := 570425856) (defn' := 68853694464) (by decide) (by decide) S7.s_959
    | 12, _ => exact not_wins_transpose_iff (opp' := 9126806016) (defn' := 68853694464) (by decide) (by decide) S10.s_1045
    | 13, _ => exact not_wins_transpose_iff (opp' := 2199560126976) (defn' := 68853694464) (by decide) (by decide) S5.s_1202
    | 14, _ => exact S10.s_1223
    | 15, _ => exact S9.s_1224
    | 16, _ => exact not_wins_transpose_iff (opp' := 536871428) (defn' := 68853694464) (by decide) (by decide) S14.s_937
    | 17, _ => exact not_wins_transpose_iff (opp' := 536872448) (defn' := 68853694464) (by decide) (by decide) S0.s_944
    | 18, _ => exact not_wins_transpose_iff (opp' := 537133568) (defn' := 68853694464) (by decide) (by decide) S13.s_952
    | 19, _ => exact not_wins_transpose_iff (opp' := 603980288) (defn' := 68853694464) (by decide) (by decide) S1.s_960
    | 20, _ => exact not_wins_transpose_iff (opp' := 17716740608) (defn' := 68853694464) (by decide) (by decide) S8.s_1059
    | 21, _ => exact not_wins_transpose_iff (opp' := 4398583382528) (defn' := 68853694464) (by decide) (by decide) S3.s_1215
    | 22, _ => exact S0.s_1225
    | 23, _ => exact S12.s_1226
    | 24, _ => exact not_wins_transpose_iff (opp' := 536871432) (defn' := 68853694464) (by decide) (by decide) S14.s_938
    | 25, _ => exact not_wins_transpose_iff (opp' := 536873472) (defn' := 68853694464) (by decide) (by decide) S7.s_945
    | 26, _ => exact not_wins_transpose_iff (opp' := 537395712) (defn' := 68853694464) (by decide) (by decide) S13.s_953
    | 27, _ => cases hfree2
    | 28, _ => exact not_wins_transpose_iff (opp' := 34896609792) (defn' := 68853694464) (by decide) (by decide) S4.s_1072
    | 29, _ => exact S8.s_1227
    | 30, _ => exact S6.s_1228
    | 31, _ => exact S9.s_1229
    | 32, _ => exact not_wins_transpose_iff (opp' := 536871440) (defn' := 68853694464) (by decide) (by decide) S13.s_939
    | 33, _ => exact not_wins_transpose_iff (opp' := 536875520) (defn' := 68853694464) (by decide) (by decide) S10.s_946
    | 34, _ => exact not_wins_transpose_iff (opp' := 537920000) (defn' := 68853694464) (by decide) (by decide) S7.s_954
    | 35, _ => exact not_wins_transpose_iff (opp' := 805306880) (defn' := 68853694464) (by decide) (by decide) S11.s_961
    | 36, _ => cases hfree2
    | 37, _ => exact S2.s_1230
    | 38, _ => exact S2.s_1231
    | 39, _ => exact S8.s_1232
    | 40, _ => exact not_wins_transpose_iff (opp' := 536871456) (defn' := 68853694464) (by decide) (by decide) S2.s_940
    | 41, _ => exact not_wins_transpose_iff (opp' := 536879616) (defn' := 68853694464) (by decide) (by decide) S10.s_947
    | 42, _ => exact not_wins_transpose_iff (opp' := 538968576) (defn' := 68853694464) (by decide) (by decide) S13.s_955
    | 43, _ => cases hfree2
    | 44, _ => exact not_wins_transpose_iff (opp' := 137975824896) (defn' := 68853694464) (by decide) (by decide) S7.s_1102
    | 45, _ => exact not_wins_transpose_iff (opp' := 35184908960256) (defn' := 68853694464) (by decide) (by decide) S0.s_1265
    | 46, _ => exact S0.s_1311
    | 47, _ => exact S11.s_1354
    | 48, _ => exact not_wins_transpose_iff (opp' := 536871488) (defn' := 68853694464) (by decide) (by decide) S8.s_941
    | 49, _ => exact not_wins_transpose_iff (opp' := 536887808) (defn' := 68853694464) (by decide) (by decide) S7.s_948
    | 50, _ => exact not_wins_transpose_iff (opp' := 541065728) (defn' := 68853694464) (by decide) (by decide) S4.s_956
    | 51, _ => exact not_wins_transpose_iff (opp' := 1610613248) (defn' := 68853694464) (by decide) (by decide) S4.s_989
    | 52, _ => exact not_wins_transpose_iff (opp' := 275414778368) (defn' := 68853694464) (by decide) (by decide) S12.s_1136
    | 53, _ => exact not_wins_transpose_iff (opp' := 70369281049088) (defn' := 68853694464) (by decide) (by decide) S1.s_1298
    | 54, _ => exact not_wins_transpose_iff (opp' := 18014399046353408) (defn' := 68853694464) (by decide) (by decide) S6.s_1436
    | 55, _ => exact S7.s_1485
    | 56, _ => exact not_wins_transpose_iff (opp' := 536871552) (defn' := 68853694464) (by decide) (by decide) S14.s_942
    | 57, _ => exact not_wins_transpose_iff (opp' := 536904192) (defn' := 68853694464) (by decide) (by decide) S14.s_949
    | 58, _ => exact not_wins_transpose_iff (opp' := 545260032) (defn' := 68853694464) (by decide) (by decide) S6.s_957
    | 59, _ => exact not_wins_transpose_iff (opp' := 2684355072) (defn' := 68853694464) (by decide) (by decide) S0.s_1017
    | 60, _ => exact not_wins_transpose_iff (opp' := 550292685312) (defn' := 68853694464) (by decide) (by decide) S5.s_1171
    | 61, _ => exact not_wins_transpose_iff (opp' := 140738025226752) (defn' := 68853694464) (by decide) (by decide) S6.s_1341
    | 62, _ => exact not_wins_transpose_iff (opp' := 36028797555835392) (defn' := 68853694464) (by decide) (by decide) S1.s_1472
    | 63, _ => exact not_wins_transpose_iff (opp' := 9223372037391647232) (defn' := 68853694464) (by decide) (by decide) S13.s_1546
    | b2 + 64, hb2 => omega
  | 44, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) rfl (of_decide_eq_true rfl) rfl rfl
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => exact not_wins_transpose_iff (opp' := 137438953985) (defn' := 68853694464) (by decide) (by decide) S1.s_1075
    | 1, _ => exact not_wins_transpose_iff (opp' := 137438954240) (defn' := 68853694464) (by decide) (by decide) S5.s_1083
    | 2, _ => exact not_wins_transpose_iff (opp' := 137439019520) (defn' := 68853694464) (by decide) (by decide) S9.s_1090
    | 3, _ => exact not_wins_transpose_iff (opp' := 137455731200) (defn' := 68853694464) (by decide) (by decide) S5.s_1098
    | 4, _ => exact not_wins_transpose_iff (opp' := 141733921280) (defn' := 68853694464) (by decide) (by decide) S12.s_1105
    | 5, _ => exact not_wins_transpose_iff (opp' := 1236950581760) (defn' := 68853694464) (by decide) (by decide) S2.s_1192
    | 6, _ => exact S8.s_1233
    | 7, _ => exact S7.s_1234
    | 8, _ => exact not_wins_transpose_iff (opp' := 137438953986) (defn' := 68853694464) (by decide) (by decide) S7.s_1076
    | 9, _ => cases hfree2
    | 10, _ => exact not_wins_transpose_iff (opp' := 137439085056) (defn' := 68853694464) (by decide) (by decide) S6.s_1091
    | 11, _ => exact not_wins_transpose_iff (opp' := 137472508416) (defn' := 68853694464) (by decide) (by decide) S2.s_1099
    | 12, _ => exact not_wins_transpose_iff (opp' := 146028888576) (defn' := 68853694464) (by decide) (by decide) S10.s_1106
    | 13, _ => exact not_wins_transpose_iff (opp' := 2336462209536) (defn' := 68853694464) (by decide) (by decide) S12.s_1205
    | 14, _ => exact S7.s_1235
    | 15, _ => exact S11.s_1236
    | 16, _ => exact not_wins_transpose_iff (opp' := 137438953988) (defn' := 68853694464) (by decide) (by decide) S6.s_1077
    | 17, _ => exact not_wins_transpose_iff (opp' := 137438955008) (defn' := 68853694464) (by decide) (by decide) S12.s_1084
    | 18, _ => exact not_wins_transpose_iff (opp' := 137439216128) (defn' := 68853694464) (by decide) (by decide) S11.s_1092
    | 19, _ => exact not_wins_transpose_iff (opp' := 137506062848) (defn' := 68853694464) (by decide) (by decide) S9.s_1100
    | 20, _ => exact not_wins_transpose_iff (opp' := 154618823168) (defn' := 68853694464) (by decide) (by decide) S9.s_1107
    | 21, _ => exact not_wins_transpose_iff (opp' := 4535485465088) (defn' := 68853694464) (by decide) (by decide) S14.s_1218
    | 22, _ => exact S11.s_1237
    | 23, _ => exact S0.s_1238
    | 24, _ => exact not_wins_transpose_iff (opp' := 137438953992) (defn' := 68853694464) (by decide) (by decide) S2.s_1078
    | 25, _ => exact not_wins_transpose_iff (opp' := 137438956032) (defn' := 68853694464) (by decide) (by decide) S9.s_1085
    | 26, _ => exact not_wins_transpose_iff (opp' := 137439478272) (defn' := 68853694464) (by decide) (by decide) S5.s_1093
    | 27, _ => cases hfree2
    | 28, _ => exact not_wins_transpose_iff (opp' := 171798692352) (defn' := 68853694464) (by decide) (by decide) S8.s_1108
    | 29, _ => exact not_wins_transpose_iff (opp' := 8933531976192) (defn' := 68853694464) (by decide) (by decide) S2.s_1230
    | 30, _ => exact S6.s_1239
    | 31, _ => exact S7.s_1240
    | 32, _ => exact not_wins_transpose_iff (opp' := 137438954000) (defn' := 68853694464) (by decide) (by decide) S1.s_1079
    | 33, _ => exact not_wins_transpose_iff (opp' := 137438958080) (defn' := 68853694464) (by decide) (by decide) S3.s_1086
    | 34, _ => exact not_wins_transpose_iff (opp' := 137440002560) (defn' := 68853694464) (by decide) (by decide) S4.s_1094
    | 35, _ => exact not_wins_transpose_iff (opp' := 137707389440) (defn' := 68853694464) (by decide) (by decide) S2.s_1101
    | 36, _ => cases hfree2
    | 37, _ => exact S9.s_1241
    | 38, _ => exact S13.s_1242
    | 39, _ => exact S8.s_1243
    | 40, _ => exact not_wins_transpose_iff (opp' := 137438954016) (defn' := 68853694464) (by decide) (by decide) S1.s_1080
    | 41, _ => exact not_wins_transpose_iff (opp' := 137438962176) (defn' := 68853694464) (by decide) (by decide) S11.s_1087
    | 42, _ => exact not_wins_transpose_iff (opp' := 137441051136) (defn' := 68853694464) (by decide) (by decide) S1.s_1095
    | 43, _ => exact not_wins_transpose_iff (opp' := 137975824896) (defn' := 68853694464) (by decide) (by decide) S7.s_1102
    | 44, _ => cases hfree2
    | 45, _ => exact not_wins_transpose_iff (opp' := 35321811042816) (defn' := 68853694464) (by decide) (by decide) S6.s_1268
    | 46, _ => exact S0.s_1312
    | 47, _ => exact S0.s_1355
    | 48, _ => exact not_wins_transpose_iff (opp' := 137438954048) (defn' := 68853694464) (by decide) (by decide) S8.s_1081
    | 49, _ => exact not_wins_transpose_iff (opp' := 137438970368) (defn' := 68853694464) (by decide) (by decide) S2.s_1088
    | 50, _ => exact not_wins_transpose_iff (opp' := 137443148288) (defn' := 68853694464) (by decide) (by decide) S0.s_1096
    | 51, _ => exact not_wins_transpose_iff (opp' := 138512695808) (defn' := 68853694464) (by decide) (by decide) S0.s_1103
    | 52, _ => exact not_wins_transpose_iff (opp' := 412316860928) (defn' := 68853694464) (by decide) (by decide) S5.s_1143
    | 53, _ => exact not_wins_transpose_iff (opp' := 70506183131648) (defn' := 68853694464) (by decide) (by decide) S4.s_1305
    | 54, _ => exact not_wins_transpose_iff (opp' := 18014535948435968) (defn' := 68853694464) (by decide) (by decide) S5.s_1439
    | 55, _ => exact S6.s_1486
    | 56, _ => exact not_wins_transpose_iff (opp' := 137438954112) (defn' := 68853694464) (by decide) (by decide) S10.s_1082
    | 57, _ => exact not_wins_transpose_iff (opp' := 137438986752) (defn' := 68853694464) (by decide) (by decide) S8.s_1089
    | 58, _ => exact not_wins_transpose_iff (opp' := 137447342592) (defn' := 68853694464) (by decide) (by decide) S6.s_1097
    | 59, _ => exact not_wins_transpose_iff (opp' := 139586437632) (defn' := 68853694464) (by decide) (by decide) S3.s_1104
    | 60, _ => exact not_wins_transpose_iff (opp' := 687194767872) (defn' := 68853694464) (by decide) (by decide) S4.s_1178
    | 61, _ => exact not_wins_transpose_iff (opp' := 140874927309312) (defn' := 68853694464) (by decide) (by decide) S12.s_1348
    | 62, _ => exact not_wins_transpose_iff (opp' := 36028934457917952) (defn' := 68853694464) (by decide) (by decide) S2.s_1479
    | 63, _ => exact not_wins_transpose_iff (opp' := 9223372174293729792) (defn' := 68853694464) (by decide) (by decide) S11.s_1549
    | b2 + 64, hb2 => omega
  | 45, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) rfl (of_decide_eq_true rfl) rfl rfl
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => exact S2.s_1244
    | 1, _ => exact S1.s_1245
    | 2, _ => exact S0.s_1246
    | 3, _ => exact S15.s_1247
    | 4, _ => exact S6.s_1248
    | 5, _ => exact S15.s_1249
    | 6, _ => exact S15.s_1250
    | 7, _ => exact S14.s_1251
    | 8, _ => exact not_wins_transpose_iff (opp' := 35184372089346) (defn' := 68853694464) (by decide) (by decide) S1.s_1245
    | 9, _ => cases hfree2
    | 10, _ => exact S6.s_1252
    | 11, _ => exact S2.s_1253
    | 12, _ => exact S6.s_1254
    | 13, _ => exact S1.s_1255
    | 14, _ => exact S5.s_1256
    | 15, _ => exact S9.s_1257
    | 16, _ => exact not_wins_transpose_iff (opp' := 35184372089348) (defn' := 68853694464) (by decide) (by decide) S0.s_1246
    | 17, _ => exact not_wins_transpose_iff (opp' := 35184372090368) (defn' := 68853694464) (by decide) (by decide) S6.s_1252
    | 18, _ => exact S15.s_1258
    | 19, _ => exact S4.s_1259
    | 20, _ => exact S12.s_1260
    | 21, _ => exact S3.s_1261
    | 22, _ => exact S10.s_1262
    | 23, _ => exact S8.s_1263
    | 24, _ => exact not_wins_transpose_iff (opp' := 35184372089352) (defn' := 68853694464) (by decide) (by decide) S15.s_1247
    | 25, _ => exact not_wins_transpose_iff (opp' := 35184372091392) (defn' := 68853694464) (by decide) (by decide) S2.s_1253
    | 26, _ => exact not_wins_transpose_iff (opp' := 35184372613632) (defn' := 68853694464) (by decide) (by decide) S4.s_1259
    | 27, _ => cases hfree2
    | 28, _ => exact S3.s_1264
    | 29, _ => exact S0.s_1265
    | 30, _ => exact S1.s_1266
    | 31, _ => exact S9.s_1267
    | 32, _ => exact not_wins_transpose_iff (opp' := 35184372089360) (defn' := 68853694464) (by decide) (by decide) S6.s_1248
    | 33, _ => exact not_wins_transpose_iff (opp' := 35184372093440) (defn' := 68853694464) (by decide) (by decide) S6.s_1254
    | 34, _ => exact not_wins_transpose_iff (opp' := 35184373137920) (defn' := 68853694464) (by decide) (by decide) S12.s_1260
    | 35, _ => exact not_wins_transpose_iff (opp' := 35184640524800) (defn' := 68853694464) (by decide) (by decide) S3.s_1264
    | 36, _ => cases hfree2
    | 37, _ => exact S6.s_1268
    | 38, _ => exact S10.s_1269
    | 39, _ => exact S5.s_1270
    | 40, _ => exact not_wins_transpose_iff (opp' := 35184372089376) (defn' := 68853694464) (by decide) (by decide) S15.s_1249
    | 41, _ => exact not_wins_transpose_iff (opp' := 35184372097536) (defn' := 68853694464) (by decide) (by decide) S1.s_1255
    | 42, _ => exact not_wins_transpose_iff (opp' := 35184374186496) (defn' := 68853694464) (by decide) (by decide) S3.s_1261
    | 43, _ => exact not_wins_transpose_iff (opp' := 35184908960256) (defn' := 68853694464) (by decide) (by decide) S0.s_1265
    | 44, _ => exact not_wins_transpose_iff (opp' := 35321811042816) (defn' := 68853694464) (by decide) (by decide) S6.s_1268
    | 45, _ => cases hfree2
    | 46, _ => exact S4.s_1313
    | 47, _ => exact S5.s_1356
    | 48, _ => exact not_wins_transpose_iff (opp' := 35184372089408) (defn' := 68853694464) (by decide) (by decide) S15.s_1250
    | 49, _ => exact not_wins_transpose_iff (opp' := 35184372105728) (defn' := 68853694464) (by decide) (by decide) S5.s_1256
    | 50, _ => exact not_wins_transpose_iff (opp' := 35184376283648) (defn' := 68853694464) (by decide) (by decide) S10.s_1262
    | 51, _ => exact not_wins_transpose_iff (opp' := 35185445831168) (defn' := 68853694464) (by decide) (by decide) S1.s_1266
    | 52, _ => exact not_wins_transpose_iff (opp' := 35459249996288) (defn' := 68853694464) (by decide) (by decide) S10.s_1269
    | 53, _ => exact not_wins_transpose_iff (opp' := 105553116267008) (defn' := 68853694464) (by decide) (by decide) S4.s_1313
    | 54, _ => exact S7.s_1442
    | 55, _ => exact S4.s_1487
    | 56, _ => exact not_wins_transpose_iff (opp' := 35184372089472) (defn' := 68853694464) (by decide) (by decide) S14.s_1251
    | 57, _ => exact not_wins_transpose_iff (opp' := 35184372122112) (defn' := 68853694464) (by decide) (by decide) S9.s_1257
    | 58, _ => exact not_wins_transpose_iff (opp' := 35184380477952) (defn' := 68853694464) (by decide) (by decide) S8.s_1263
    | 59, _ => exact not_wins_transpose_iff (opp' := 35186519572992) (defn' := 68853694464) (by decide) (by decide) S9.s_1267
    | 60, _ => exact not_wins_transpose_iff (opp' := 35734127903232) (defn' := 68853694464) (by decide) (by decide) S5.s_1270
    | 61, _ => exact not_wins_transpose_iff (opp' := 175921860444672) (defn' := 68853694464) (by decide) (by decide) S5.s_1356
    | 62, _ => exact not_wins_transpose_iff (opp' := 36063981391053312) (defn' := 68853694464) (by decide) (by decide) S4.s_1487
    | 63, _ => exact S13.s_1552
    | b2 + 64, hb2 => omega
  | 46, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) rfl (of_decide_eq_true rfl) rfl rfl
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => exact S0.s_1271
    | 1, _ => exact S8.s_1272
    | 2, _ => exact S9.s_1273
    | 3, _ => exact S11.s_1274
    | 4, _ => exact S10.s_1275
    | 5, _ => exact S13.s_1276
    | 6, _ => exact S9.s_1277
    | 7, _ => exact S6.s_1278
    | 8, _ => exact S4.s_1279
    | 9, _ => cases hfree2
    | 10, _ => exact S8.s_1280
    | 11, _ => exact S5.s_1281
    | 12, _ => exact S6.s_1282
    | 13, _ => exact S15.s_1283
    | 14, _ => exact S4.s_1284
    | 15, _ => exact S7.s_1285
    | 16, _ => exact S3.s_1286
    | 17, _ => exact S12.s_1287
    | 18, _ => exact S2.s_1288
    | 19, _ => exact S3.s_1289
    | 20, _ => exact S11.s_1290
    | 21, _ => exact S14.s_1291
    | 22, _ => exact S2.s_1292
    | 23, _ => exact S7.s_1293
    | 24, _ => exact S6.s_1294
    | 25, _ => exact S10.s_1295
    | 26, _ => exact S2.s_1296
    | 27, _ => cases hfree2
    | 28, _ => exact S11.s_1297
    | 29, _ => exact S1.s_1298
    | 30, _ => exact S7.s_1299
    | 31, _ => exact S5.s_1300
    | 32, _ => exact S7.s_1301
    | 33, _ => exact S8.s_1302
    | 34, _ => exact S6.s_1303
    | 35, _ => exact S1.s_1304
    | 36, _ => cases hfree2
    | 37, _ => exact S4.s_1305
    | 38, _ => exact S13.s_1306
    | 39, _ => exact S14.s_1307
    | 40, _ => exact S10.s_1308
    | 41, _ => exact S14.s_1309
    | 42, _ => exact S5.s_1310
    | 43, _ => exact S0.s_1311
    | 44, _ => exact S0.s_1312
    | 45, _ => exact S4.s_1313
    | 46, _ => cases hfree2
    | 47, _ => exact S15.s_1357
    | 48, _ => exact S8.s_1368
    | 49, _ => exact S8.s_1379
    | 50, _ => exact S6.s_1389
    | 51, _ => exact S0.s_1398
    | 52, _ => exact S15.s_1406
    | 53, _ => exact S2.s_1413
    | 54, _ => exact S6.s_1443
    | 55, _ => exact S3.s_1488
    | 56, _ => exact not_wins_transpose_iff (opp' := 9007199254741632) (defn' := 68853694464) (by decide) (by decide) S3.s_1408
    | 57, _ => exact not_wins_transpose_iff (opp' := 9007199254774272) (defn' := 68853694464) (by decide) (by decide) S2.s_1409
    | 58, _ => exact not_wins_transpose_iff (opp' := 9007199263130112) (defn' := 68853694464) (by decide) (by decide) S9.s_1410
    | 59, _ => exact not_wins_transpose_iff (opp' := 9007201402225152) (defn' := 68853694464) (by decide) (by decide) S3.s_1411
    | 60, _ => exact not_wins_transpose_iff (opp' := 9007749010555392) (defn' := 68853694464) (by decide) (by decide) S6.s_1412
    | 61, _ => exact not_wins_transpose_iff (opp' := 9147936743096832) (defn' := 68853694464) (by decide) (by decide) S5.s_1414
    | 62, _ => exact not_wins_transpose_iff (opp' := 45035996273705472) (defn' := 68853694464) (by decide) (by decide) S13.s_1495
    | 63, _ => exact S1.s_1553
    | b2 + 64, hb2 => omega
  | 47, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) rfl (of_decide_eq_true rfl) rfl rfl
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => exact S3.s_1314
    | 1, _ => exact S9.s_1315
    | 2, _ => exact S5.s_1316
    | 3, _ => exact S8.s_1317
    | 4, _ => exact S13.s_1318
    | 5, _ => exact S2.s_1319
    | 6, _ => exact S13.s_1320
    | 7, _ => exact S4.s_1321
    | 8, _ => exact S7.s_1322
    | 9, _ => cases hfree2
    | 10, _ => exact S6.s_1323
    | 11, _ => exact S15.s_1324
    | 12, _ => exact S8.s_1325
    | 13, _ => exact S5.s_1326
    | 14, _ => exact S3.s_1327
    | 15, _ => exact S2.s_1328
    | 16, _ => exact S13.s_1329
    | 17, _ => exact S1.s_1330
    | 18, _ => exact S0.s_1331
    | 19, _ => exact S8.s_1332
    | 20, _ => exact S7.s_1333
    | 21, _ => exact S1.s_1334
    | 22, _ => exact S0.s_1335
    | 23, _ => exact S7.s_1336
    | 24, _ => exact S15.s_1337
    | 25, _ => exact S6.s_1338
    | 26, _ => exact S8.s_1339
    | 27, _ => cases hfree2
    | 28, _ => exact S4.s_1340
    | 29, _ => exact S6.s_1341
    | 30, _ => exact S14.s_1342
    | 31, _ => exact S6.s_1343
    | 32, _ => exact S12.s_1344
    | 33, _ => exact S15.s_1345
    | 34, _ => exact S13.s_1346
    | 35, _ => exact S3.s_1347
    | 36, _ => cases hfree2
    | 37, _ => exact S12.s_1348
    | 38, _ => exact S14.s_1349
    | 39, _ => exact S13.s_1350
    | 40, _ => exact S11.s_1351
    | 41, _ => exact S6.s_1352
    | 42, _ => exact S12.s_1353
    | 43, _ => exact S11.s_1354
    | 44, _ => exact S0.s_1355
    | 45, _ => exact S5.s_1356
    | 46, _ => exact S15.s_1357
    | 47, _ => cases hfree2
    | 48, _ => exact S8.s_1369
    | 49, _ => exact S11.s_1380
    | 50, _ => exact S4.s_1390
    | 51, _ => exact S13.s_1399
    | 52, _ => exact S14.s_1407
    | 53, _ => exact S5.s_1414
    | 54, _ => exact S5.s_1444
    | 55, _ => exact S5.s_1489
    | 56, _ => exact S15.s_1502
    | 57, _ => exact S12.s_1508
    | 58, _ => exact S4.s_1513
    | 59, _ => exact S15.s_1517
    | 60, _ => exact S13.s_1520
    | 61, _ => exact S10.s_1522
    | 62, _ => exact not_wins_transpose_iff (opp' := 2341871806232658432) (defn' := 68853694464) (by decide) (by decide) S14.s_1523
    | 63, _ => exact S7.s_1554
    | b2 + 64, hb2 => omega
  | 48, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) rfl (of_decide_eq_true rfl) rfl rfl
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => exact not_wins_transpose_iff (opp' := 577) (defn' := 68853694464) (by decide) (by decide) S1.s_663
    | 1, _ => exact not_wins_transpose_iff (opp' := 832) (defn' := 68853694464) (by decide) (by decide) S14.s_680
    | 2, _ => exact not_wins_transpose_iff (opp' := 66112) (defn' := 68853694464) (by decide) (by decide) S6.s_741
    | 3, _ => exact not_wins_transpose_iff (opp' := 16777792) (defn' := 68853694464) (by decide) (by decide) S6.s_873
    | 4, _ => exact not_wins_transpose_iff (opp' := 4294967872) (defn' := 68853694464) (by decide) (by decide) S3.s_1021
    | 5, _ => exact not_wins_transpose_iff (opp' := 1099511628352) (defn' := 68853694464) (by decide) (by decide) S15.s_1181
    | 6, _ => exact S5.s_1358
    | 7, _ => exact S9.s_1359
    | 8, _ => exact not_wins_transpose_iff (opp' := 578) (defn' := 68853694464) (by decide) (by decide) S3.s_664
    | 9, _ => cases hfree2
    | 10, _ => exact not_wins_transpose_iff (opp' := 131648) (defn' := 68853694464) (by decide) (by decide) S10.s_752
    | 11, _ => exact not_wins_transpose_iff (opp' := 33555008) (defn' := 68853694464) (by decide) (by decide) S9.s_887
    | 12, _ => exact not_wins_transpose_iff (opp' := 8589935168) (defn' := 68853694464) (by decide) (by decide) S0.s_1036
    | 13, _ => exact not_wins_transpose_iff (opp' := 2199023256128) (defn' := 68853694464) (by decide) (by decide) S15.s_1195
    | 14, _ => exact S11.s_1360
    | 15, _ => exact S13.s_1361
    | 16, _ => exact not_wins_transpose_iff (opp' := 580) (defn' := 68853694464) (by decide) (by decide) S4.s_665
    | 17, _ => exact not_wins_transpose_iff (opp' := 1600) (defn' := 68853694464) (by decide) (by decide) S12.s_687
    | 18, _ => exact not_wins_transpose_iff (opp' := 262720) (defn' := 68853694464) (by decide) (by decide) S6.s_762
    | 19, _ => exact not_wins_transpose_iff (opp' := 67109440) (defn' := 68853694464) (by decide) (by decide) S8.s_898
    | 20, _ => exact not_wins_transpose_iff (opp' := 17179869760) (defn' := 68853694464) (by decide) (by decide) S11.s_1049
    | 21, _ => exact not_wins_transpose_iff (opp' := 4398046511680) (defn' := 68853694464) (by decide) (by decide) S4.s_1208
    | 22, _ => exact S4.s_1362
    | 23, _ => exact S3.s_1363
    | 24, _ => exact not_wins_transpose_iff (opp' := 584) (defn' := 68853694464) (by decide) (by decide) S5.s_666
    | 25, _ => exact not_wins_transpose_iff (opp' := 2624) (defn' := 68853694464) (by decide) (by decide) S2.s_694
    | 26, _ => exact not_wins_transpose_iff (opp' := 524864) (defn' := 68853694464) (by decide) (by decide) S8.s_776
    | 27, _ => cases hfree2
    | 28, _ => exact not_wins_transpose_iff (opp' := 34359738944) (defn' := 68853694464) (by decide) (by decide) S10.s_1063
    | 29, _ => exact not_wins_transpose_iff (opp' := 8796093022784) (defn' := 68853694464) (by decide) (by decide) S12.s_1221
    | 30, _ => exact S10.s_1364
    | 31, _ => exact S12.s_1365
    | 32, _ => exact not_wins_transpose_iff (opp' := 592) (defn' := 68853694464) (by decide) (by decide) S13.s_667
    | 33, _ => exact not_wins_transpose_iff (opp' := 4672) (defn' := 68853694464) (by decide) (by decide) S8.s_701
    | 34, _ => exact not_wins_transpose_iff (opp' := 1049152) (defn' := 68853694464) (by decide) (by decide) S6.s_794
    | 35, _ => exact not_wins_transpose_iff (opp' := 268436032) (defn' := 68853694464) (by decide) (by decide) S9.s_915
    | 36, _ => cases hfree2
    | 37, _ => exact not_wins_transpose_iff (opp' := 17592186044992) (defn' := 68853694464) (by decide) (by decide) S8.s_1233
    | 38, _ => exact S4.s_1366
    | 39, _ => exact S9.s_1367
    | 40, _ => exact not_wins_transpose_iff (opp' := 608) (defn' := 68853694464) (by decide) (by decide) S0.s_668
    | 41, _ => exact not_wins_transpose_iff (opp' := 8768) (defn' := 68853694464) (by decide) (by decide) S3.s_708
    | 42, _ => exact not_wins_transpose_iff (opp' := 2097728) (defn' := 68853694464) (by decide) (by decide) S10.s_813
    | 43, _ => exact not_wins_transpose_iff (opp' := 536871488) (defn' := 68853694464) (by decide) (by decide) S8.s_941
    | 44, _ => exact not_wins_transpose_iff (opp' := 137438954048) (defn' := 68853694464) (by decide) (by decide) S8.s_1081
    | 45, _ => exact not_wins_transpose_iff (opp' := 35184372089408) (defn' := 68853694464) (by decide) (by decide) S15.s_1250
    | 46, _ => exact S8.s_1368
    | 47, _ => exact S8.s_1369
    | 48, _ => cases hfree2
    | 49, _ => exact not_wins_transpose_iff (opp' := 16960) (defn' := 68853694464) (by decide) (by decide) S9.s_716
    | 50, _ => exact not_wins_transpose_iff (opp' := 4194880) (defn' := 68853694464) (by decide) (by decide) S2.s_833
    | 51, _ => exact not_wins_transpose_iff (opp' := 1073742400) (defn' := 68853694464) (by decide) (by decide) S4.s_968
    | 52, _ => exact not_wins_transpose_iff (opp' := 274877907520) (defn' := 68853694464) (by decide) (by decide) S7.s_1115
    | 53, _ => exact not_wins_transpose_iff (opp' := 70368744178240) (defn' := 68853694464) (by decide) (by decide) S9.s_1277
    | 54, _ => exact not_wins_transpose_iff (opp' := 18014398509482560) (defn' := 68853694464) (by decide) (by decide) S1.s_1421
    | 55, _ => exact S2.s_1490
    | 56, _ => exact not_wins_transpose_iff (opp' := 704) (defn' := 68853694464) (by decide) (by decide) S2.s_675
    | 57, _ => exact not_wins_transpose_iff (opp' := 33344) (defn' := 68853694464) (by decide) (by decide) S4.s_729
    | 58, _ => exact not_wins_transpose_iff (opp' := 8389184) (defn' := 68853694464) (by decide) (by decide) S2.s_854
    | 59, _ => exact not_wins_transpose_iff (opp' := 2147484224) (defn' := 68853694464) (by decide) (by decide) S4.s_996
    | 60, _ => exact not_wins_transpose_iff (opp' := 549755814464) (defn' := 68853694464) (by decide) (by decide) S14.s_1150
    | 61, _ => exact not_wins_transpose_iff (opp' := 140737488355904) (defn' := 68853694464) (by decide) (by decide) S13.s_1320
    | 62, _ => exact not_wins_transpose_iff (opp' := 36028797018964544) (defn' := 68853694464) (by decide) (by decide) S7.s_1451
    | 63, _ => exact not_wins_transpose_iff (opp' := 9223372036854776384) (defn' := 68853694464) (by decide) (by decide) S2.s_1531
    | b2 + 64, hb2 => omega
  | 49, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) rfl (of_decide_eq_true rfl) rfl rfl
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => exact not_wins_transpose_iff (opp' := 16897) (defn' := 68853694464) (by decide) (by decide) S10.s_710
    | 1, _ => exact not_wins_transpose_iff (opp' := 17152) (defn' := 68853694464) (by decide) (by decide) S8.s_718
    | 2, _ => exact not_wins_transpose_iff (opp' := 82432) (defn' := 68853694464) (by decide) (by decide) S8.s_747
    | 3, _ => exact not_wins_transpose_iff (opp' := 16794112) (defn' := 68853694464) (by decide) (by decide) S11.s_878
    | 4, _ => exact not_wins_transpose_iff (opp' := 4294984192) (defn' := 68853694464) (by decide) (by decide) S1.s_1025
    | 5, _ => exact not_wins_transpose_iff (opp' := 1099511644672) (defn' := 68853694464) (by decide) (by decide) S2.s_1184
    | 6, _ => exact not_wins_transpose_iff (opp' := 281474976727552) (defn' := 68853694464) (by decide) (by decide) S11.s_1360
    | 7, _ => exact S7.s_1370
    | 8, _ => exact not_wins_transpose_iff (opp' := 16898) (defn' := 68853694464) (by decide) (by decide) S13.s_711
    | 9, _ => cases hfree2
    | 10, _ => exact not_wins_transpose_iff (opp' := 147968) (defn' := 68853694464) (by decide) (by decide) S14.s_754
    | 11, _ => exact not_wins_transpose_iff (opp' := 33571328) (defn' := 68853694464) (by decide) (by decide) S7.s_889
    | 12, _ => exact not_wins_transpose_iff (opp' := 8589951488) (defn' := 68853694464) (by decide) (by decide) S10.s_1038
    | 13, _ => exact not_wins_transpose_iff (opp' := 2199023272448) (defn' := 68853694464) (by decide) (by decide) S13.s_1197
    | 14, _ => exact S10.s_1371
    | 15, _ => exact S0.s_1372
    | 16, _ => exact not_wins_transpose_iff (opp' := 16900) (defn' := 68853694464) (by decide) (by decide) S12.s_712
    | 17, _ => exact not_wins_transpose_iff (opp' := 17920) (defn' := 68853694464) (by decide) (by decide) S11.s_719
    | 18, _ => exact not_wins_transpose_iff (opp' := 279040) (defn' := 68853694464) (by decide) (by decide) S2.s_768
    | 19, _ => exact not_wins_transpose_iff (opp' := 67125760) (defn' := 68853694464) (by decide) (by decide) S4.s_902
    | 20, _ => exact not_wins_transpose_iff (opp' := 17179886080) (defn' := 68853694464) (by decide) (by decide) S10.s_1052
    | 21, _ => exact not_wins_transpose_iff (opp' := 4398046528000) (defn' := 68853694464) (by decide) (by decide) S9.s_1210
    | 22, _ => exact S15.s_1373
    | 23, _ => exact S15.s_1374
    | 24, _ => exact not_wins_transpose_iff (opp' := 16904) (defn' := 68853694464) (by decide) (by decide) S0.s_713
    | 25, _ => exact not_wins_transpose_iff (opp' := 18944) (defn' := 68853694464) (by decide) (by decide) S11.s_720
    | 26, _ => exact not_wins_transpose_iff (opp' := 541184) (defn' := 68853694464) (by decide) (by decide) S1.s_783
    | 27, _ => cases hfree2
    | 28, _ => exact not_wins_transpose_iff (opp' := 34359755264) (defn' := 68853694464) (by decide) (by decide) S7.s_1066
    | 29, _ => exact not_wins_transpose_iff (opp' := 8796093039104) (defn' := 68853694464) (by decide) (by decide) S10.s_1223
    | 30, _ => exact S9.s_1375
    | 31, _ => exact S3.s_1376
    | 32, _ => exact not_wins_transpose_iff (opp' := 16912) (defn' := 68853694464) (by decide) (by decide) S5.s_714
    | 33, _ => exact not_wins_transpose_iff (opp' := 20992) (defn' := 68853694464) (by decide) (by decide) S5.s_721
    | 34, _ => exact not_wins_transpose_iff (opp' := 1065472) (defn' := 68853694464) (by decide) (by decide) S7.s_801
    | 35, _ => exact not_wins_transpose_iff (opp' := 268452352) (defn' := 68853694464) (by decide) (by decide) S15.s_922
    | 36, _ => cases hfree2
    | 37, _ => exact not_wins_transpose_iff (opp' := 17592186061312) (defn' := 68853694464) (by decide) (by decide) S7.s_1235
    | 38, _ => exact S7.s_1377
    | 39, _ => exact S10.s_1378
    | 40, _ => exact not_wins_transpose_iff (opp' := 16928) (defn' := 68853694464) (by decide) (by decide) S11.s_715
    | 41, _ => exact not_wins_transpose_iff (opp' := 25088) (defn' := 68853694464) (by decide) (by decide) S15.s_722
    | 42, _ => exact not_wins_transpose_iff (opp' := 2114048) (defn' := 68853694464) (by decide) (by decide) S3.s_820
    | 43, _ => exact not_wins_transpose_iff (opp' := 536887808) (defn' := 68853694464) (by decide) (by decide) S7.s_948
    | 44, _ => exact not_wins_transpose_iff (opp' := 137438970368) (defn' := 68853694464) (by decide) (by decide) S2.s_1088
    | 45, _ => exact not_wins_transpose_iff (opp' := 35184372105728) (defn' := 68853694464) (by decide) (by decide) S5.s_1256
    | 46, _ => exact S8.s_1379
    | 47, _ => exact S11.s_1380
    | 48, _ => exact not_wins_transpose_iff (opp' := 16960) (defn' := 68853694464) (by decide) (by decide) S9.s_716
    | 49, _ => cases hfree2
    | 50, _ => exact not_wins_transpose_iff (opp' := 4211200) (defn' := 68853694464) (by decide) (by decide) S10.s_840
    | 51, _ => exact not_wins_transpose_iff (opp' := 1073758720) (defn' := 68853694464) (by decide) (by decide) S10.s_975
    | 52, _ => exact not_wins_transpose_iff (opp' := 274877923840) (defn' := 68853694464) (by decide) (by decide) S7.s_1122
    | 53, _ => exact not_wins_transpose_iff (opp' := 70368744194560) (defn' := 68853694464) (by decide) (by decide) S4.s_1284
    | 54, _ => exact not_wins_transpose_iff (opp' := 18014398509498880) (defn' := 68853694464) (by decide) (by decide) S10.s_1427
    | 55, _ => exact S1.s_1491
    | 56, _ => exact not_wins_transpose_iff (opp' := 17024) (defn' := 68853694464) (by decide) (by decide) S0.s_717
    | 57, _ => exact not_wins_transpose_iff (opp' := 49664) (defn' := 68853694464) (by decide) (by decide) S13.s_736
    | 58, _ => exact not_wins_transpose_iff (opp' := 8405504) (defn' := 68853694464) (by decide) (by decide) S7.s_861
    | 59, _ => exact not_wins_transpose_iff (opp' := 2147500544) (defn' := 68853694464) (by decide) (by decide) S12.s_1003
    | 60, _ => exact not_wins_transpose_iff (opp' := 549755830784) (defn' := 68853694464) (by decide) (by decide) S12.s_1157
    | 61, _ => exact not_wins_transpose_iff (opp' := 140737488372224) (defn' := 68853694464) (by decide) (by decide) S3.s_1327
    | 62, _ => exact not_wins_transpose_iff (opp' := 36028797018980864) (defn' := 68853694464) (by decide) (by decide) S15.s_1458
    | 63, _ => exact not_wins_transpose_iff (opp' := 9223372036854792704) (defn' := 68853694464) (by decide) (by decide) S1.s_1537
    | b2 + 64, hb2 => omega
  | 50, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) rfl (of_decide_eq_true rfl) rfl rfl
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => exact not_wins_transpose_iff (opp' := 4194817) (defn' := 68853694464) (by decide) (by decide) S6.s_827
    | 1, _ => exact not_wins_transpose_iff (opp' := 4195072) (defn' := 68853694464) (by decide) (by decide) S7.s_835
    | 2, _ => exact not_wins_transpose_iff (opp' := 4260352) (defn' := 68853694464) (by decide) (by decide) S7.s_842
    | 3, _ => exact not_wins_transpose_iff (opp' := 20972032) (defn' := 68853694464) (by decide) (by decide) S5.s_883
    | 4, _ => exact not_wins_transpose_iff (opp' := 4299162112) (defn' := 68853694464) (by decide) (by decide) S15.s_1029
    | 5, _ => exact not_wins_transpose_iff (opp' := 1099515822592) (defn' := 68853694464) (by decide) (by decide) S13.s_1187
    | 6, _ => exact not_wins_transpose_iff (opp' := 281474980905472) (defn' := 68853694464) (by decide) (by decide) S4.s_1362
    | 7, _ => exact S2.s_1381
    | 8, _ => exact not_wins_transpose_iff (opp' := 4194818) (defn' := 68853694464) (by decide) (by decide) S11.s_828
    | 9, _ => cases hfree2
    | 10, _ => exact not_wins_transpose_iff (opp' := 4325888) (defn' := 68853694464) (by decide) (by decide) S11.s_843
    | 11, _ => exact not_wins_transpose_iff (opp' := 37749248) (defn' := 68853694464) (by decide) (by decide) S0.s_894
    | 12, _ => exact not_wins_transpose_iff (opp' := 8594129408) (defn' := 68853694464) (by decide) (by decide) S1.s_1042
    | 13, _ => exact not_wins_transpose_iff (opp' := 2199027450368) (defn' := 68853694464) (by decide) (by decide) S11.s_1200
    | 14, _ => exact not_wins_transpose_iff (opp' := 562949957616128) (defn' := 68853694464) (by decide) (by decide) S15.s_1373
    | 15, _ => exact S2.s_1382
    | 16, _ => exact not_wins_transpose_iff (opp' := 4194820) (defn' := 68853694464) (by decide) (by decide) S0.s_829
    | 17, _ => exact not_wins_transpose_iff (opp' := 4195840) (defn' := 68853694464) (by decide) (by decide) S9.s_836
    | 18, _ => exact not_wins_transpose_iff (opp' := 4456960) (defn' := 68853694464) (by decide) (by decide) S10.s_844
    | 19, _ => exact not_wins_transpose_iff (opp' := 71303680) (defn' := 68853694464) (by decide) (by decide) S3.s_907
    | 20, _ => exact not_wins_transpose_iff (opp' := 17184064000) (defn' := 68853694464) (by decide) (by decide) S11.s_1056
    | 21, _ => exact not_wins_transpose_iff (opp' := 4398050705920) (defn' := 68853694464) (by decide) (by decide) S13.s_1213
    | 22, _ => exact S6.s_1383
    | 23, _ => exact S10.s_1384
    | 24, _ => exact not_wins_transpose_iff (opp' := 4194824) (defn' := 68853694464) (by decide) (by decide) S15.s_830
    | 25, _ => exact not_wins_transpose_iff (opp' := 4196864) (defn' := 68853694464) (by decide) (by decide) S8.s_837
    | 26, _ => exact not_wins_transpose_iff (opp' := 4719104) (defn' := 68853694464) (by decide) (by decide) S6.s_845
    | 27, _ => cases hfree2
    | 28, _ => exact not_wins_transpose_iff (opp' := 34363933184) (defn' := 68853694464) (by decide) (by decide) S6.s_1069
    | 29, _ => exact not_wins_transpose_iff (opp' := 8796097217024) (defn' := 68853694464) (by decide) (by decide) S0.s_1225
    | 30, _ => exact S9.s_1385
    | 31, _ => exact S5.s_1386
    | 32, _ => exact not_wins_transpose_iff (opp' := 4194832) (defn' := 68853694464) (by decide) (by decide) S2.s_831
    | 33, _ => exact not_wins_transpose_iff (opp' := 4198912) (defn' := 68853694464) (by decide) (by decide) S0.s_838
    | 34, _ => exact not_wins_transpose_iff (opp' := 5243392) (defn' := 68853694464) (by decide) (by decide) S14.s_846
    | 35, _ => exact not_wins_transpose_iff (opp' := 272630272) (defn' := 68853694464) (by decide) (by decide) S2.s_930
    | 36, _ => cases hfree2
    | 37, _ => exact not_wins_transpose_iff (opp' := 17592190239232) (defn' := 68853694464) (by decide) (by decide) S11.s_1237
    | 38, _ => exact S5.s_1387
    | 39, _ => exact S1.s_1388
    | 40, _ => exact not_wins_transpose_iff (opp' := 4194848) (defn' := 68853694464) (by decide) (by decide) S1.s_832
    | 41, _ => exact not_wins_transpose_iff (opp' := 4203008) (defn' := 68853694464) (by decide) (by decide) S15.s_839
    | 42, _ => exact not_wins_transpose_iff (opp' := 6291968) (defn' := 68853694464) (by decide) (by decide) S10.s_847
    | 43, _ => exact not_wins_transpose_iff (opp' := 541065728) (defn' := 68853694464) (by decide) (by decide) S4.s_956
    | 44, _ => exact not_wins_transpose_iff (opp' := 137443148288) (defn' := 68853694464) (by decide) (by decide) S0.s_1096
    | 45, _ => exact not_wins_transpose_iff (opp' := 35184376283648) (defn' := 68853694464) (by decide) (by decide) S10.s_1262
    | 46, _ => exact S6.s_1389
    | 47, _ => exact S4.s_1390
    | 48, _ => exact not_wins_transpose_iff (opp' := 4194880) (defn' := 68853694464) (by decide) (by decide) S2.s_833
    | 49, _ => exact not_wins_transpose_iff (opp' := 4211200) (defn' := 68853694464) (by decide) (by decide) S10.s_840
    | 50, _ => cases hfree2
    | 51, _ => exact not_wins_transpose_iff (opp' := 1077936640) (defn' := 68853694464) (by decide) (by decide) S8.s_983
    | 52, _ => exact not_wins_transpose_iff (opp' := 274882101760) (defn' := 68853694464) (by decide) (by decide) S7.s_1130
    | 53, _ => exact not_wins_transpose_iff (opp' := 70368748372480) (defn' := 68853694464) (by decide) (by decide) S2.s_1292
    | 54, _ => exact not_wins_transpose_iff (opp' := 18014398513676800) (defn' := 68853694464) (by decide) (by decide) S9.s_1433
    | 55, _ => exact S10.s_1492
    | 56, _ => exact not_wins_transpose_iff (opp' := 4194944) (defn' := 68853694464) (by decide) (by decide) S0.s_834
    | 57, _ => exact not_wins_transpose_iff (opp' := 4227584) (defn' := 68853694464) (by decide) (by decide) S15.s_841
    | 58, _ => exact not_wins_transpose_iff (opp' := 12583424) (defn' := 68853694464) (by decide) (by decide) S12.s_869
    | 59, _ => exact not_wins_transpose_iff (opp' := 2151678464) (defn' := 68853694464) (by decide) (by decide) S11.s_1011
    | 60, _ => exact not_wins_transpose_iff (opp' := 549760008704) (defn' := 68853694464) (by decide) (by decide) S0.s_1165
    | 61, _ => exact not_wins_transpose_iff (opp' := 140737492550144) (defn' := 68853694464) (by decide) (by decide) S0.s_1335
    | 62, _ => exact not_wins_transpose_iff (opp' := 36028797023158784) (defn' := 68853694464) (by decide) (by decide) S11.s_1466
    | 63, _ => exact not_wins_transpose_iff (opp' := 9223372036858970624) (defn' := 68853694464) (by decide) (by decide) S5.s_1543
    | b2 + 64, hb2 => omega
  | 51, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) rfl (of_decide_eq_true rfl) rfl rfl
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => exact not_wins_transpose_iff (opp' := 1073742337) (defn' := 68853694464) (by decide) (by decide) S3.s_962
    | 1, _ => exact not_wins_transpose_iff (opp' := 1073742592) (defn' := 68853694464) (by decide) (by decide) S0.s_970
    | 2, _ => exact not_wins_transpose_iff (opp' := 1073807872) (defn' := 68853694464) (by decide) (by decide) S2.s_977
    | 3, _ => exact not_wins_transpose_iff (opp' := 1090519552) (defn' := 68853694464) (by decide) (by decide) S4.s_985
    | 4, _ => exact not_wins_transpose_iff (opp' := 5368709632) (defn' := 68853694464) (by decide) (by decide) S0.s_1033
    | 5, _ => exact not_wins_transpose_iff (opp' := 1100585370112) (defn' := 68853694464) (by decide) (by decide) S1.s_1190
    | 6, _ => exact not_wins_transpose_iff (opp' := 281476050452992) (defn' := 68853694464) (by decide) (by decide) S10.s_1364
    | 7, _ => exact S14.s_1391
    | 8, _ => exact not_wins_transpose_iff (opp' := 1073742338) (defn' := 68853694464) (by decide) (by decide) S2.s_963
    | 9, _ => cases hfree2
    | 10, _ => exact not_wins_transpose_iff (opp' := 1073873408) (defn' := 68853694464) (by decide) (by decide) S13.s_978
    | 11, _ => exact not_wins_transpose_iff (opp' := 1107296768) (defn' := 68853694464) (by decide) (by decide) S11.s_986
    | 12, _ => exact not_wins_transpose_iff (opp' := 9663676928) (defn' := 68853694464) (by decide) (by decide) S3.s_1046
    | 13, _ => exact not_wins_transpose_iff (opp' := 2200096997888) (defn' := 68853694464) (by decide) (by decide) S10.s_1203
    | 14, _ => exact not_wins_transpose_iff (opp' := 562951027163648) (defn' := 68853694464) (by decide) (by decide) S9.s_1375
    | 15, _ => exact S7.s_1392
    | 16, _ => exact not_wins_transpose_iff (opp' := 1073742340) (defn' := 68853694464) (by decide) (by decide) S6.s_964
    | 17, _ => exact not_wins_transpose_iff (opp' := 1073743360) (defn' := 68853694464) (by decide) (by decide) S10.s_971
    | 18, _ => exact not_wins_transpose_iff (opp' := 1074004480) (defn' := 68853694464) (by decide) (by decide) S12.s_979
    | 19, _ => exact not_wins_transpose_iff (opp' := 1140851200) (defn' := 68853694464) (by decide) (by decide) S13.s_987
    | 20, _ => exact not_wins_transpose_iff (opp' := 18253611520) (defn' := 68853694464) (by decide) (by decide) S7.s_1060
    | 21, _ => exact not_wins_transpose_iff (opp' := 4399120253440) (defn' := 68853694464) (by decide) (by decide) S2.s_1216
    | 22, _ => exact not_wins_transpose_iff (opp' := 1125900980584960) (defn' := 68853694464) (by decide) (by decide) S9.s_1385
    | 23, _ => exact S0.s_1393
    | 24, _ => exact not_wins_transpose_iff (opp' := 1073742344) (defn' := 68853694464) (by decide) (by decide) S9.s_965
    | 25, _ => exact not_wins_transpose_iff (opp' := 1073744384) (defn' := 68853694464) (by decide) (by decide) S7.s_972
    | 26, _ => exact not_wins_transpose_iff (opp' := 1074266624) (defn' := 68853694464) (by decide) (by decide) S8.s_980
    | 27, _ => cases hfree2
    | 28, _ => exact not_wins_transpose_iff (opp' := 35433480704) (defn' := 68853694464) (by decide) (by decide) S7.s_1073
    | 29, _ => exact not_wins_transpose_iff (opp' := 8797166764544) (defn' := 68853694464) (by decide) (by decide) S6.s_1228
    | 30, _ => exact S1.s_1394
    | 31, _ => exact S7.s_1395
    | 32, _ => exact not_wins_transpose_iff (opp' := 1073742352) (defn' := 68853694464) (by decide) (by decide) S8.s_966
    | 33, _ => exact not_wins_transpose_iff (opp' := 1073746432) (defn' := 68853694464) (by decide) (by decide) S1.s_973
    | 34, _ => exact not_wins_transpose_iff (opp' := 1074790912) (defn' := 68853694464) (by decide) (by decide) S7.s_981
    | 35, _ => exact not_wins_transpose_iff (opp' := 1342177792) (defn' := 68853694464) (by decide) (by decide) S5.s_988
    | 36, _ => cases hfree2
    | 37, _ => exact not_wins_transpose_iff (opp' := 17593259786752) (defn' := 68853694464) (by decide) (by decide) S6.s_1239
    | 38, _ => exact S10.s_1396
    | 39, _ => exact S15.s_1397
    | 40, _ => exact not_wins_transpose_iff (opp' := 1073742368) (defn' := 68853694464) (by decide) (by decide) S5.s_967
    | 41, _ => exact not_wins_transpose_iff (opp' := 1073750528) (defn' := 68853694464) (by decide) (by decide) S15.s_974
    | 42, _ => exact not_wins_transpose_iff (opp' := 1075839488) (defn' := 68853694464) (by decide) (by decide) S4.s_982
    | 43, _ => exact not_wins_transpose_iff (opp' := 1610613248) (defn' := 68853694464) (by decide) (by decide) S4.s_989
    | 44, _ => exact not_wins_transpose_iff (opp' := 138512695808) (defn' := 68853694464) (by decide) (by decide) S0.s_1103
    | 45, _ => exact not_wins_transpose_iff (opp' := 35185445831168) (defn' := 68853694464) (by decide) (by decide) S1.s_1266
    | 46, _ => exact S0.s_1398
    | 47, _ => exact S13.s_1399
    | 48, _ => exact not_wins_transpose_iff (opp' := 1073742400) (defn' := 68853694464) (by decide) (by decide) S4.s_968
    | 49, _ => exact not_wins_transpose_iff (opp' := 1073758720) (defn' := 68853694464) (by decide) (by decide) S10.s_975
    | 50, _ => exact not_wins_transpose_iff (opp' := 1077936640) (defn' := 68853694464) (by decide) (by decide) S8.s_983
    | 51, _ => cases hfree2
    | 52, _ => exact not_wins_transpose_iff (opp' := 275951649280) (defn' := 68853694464) (by decide) (by decide) S5.s_1137
    | 53, _ => exact not_wins_transpose_iff (opp' := 70369817920000) (defn' := 68853694464) (by decide) (by decide) S7.s_1299
    | 54, _ => exact not_wins_transpose_iff (opp' := 18014399583224320) (defn' := 68853694464) (by decide) (by decide) S14.s_1437
    | 55, _ => exact S0.s_1493
    | 56, _ => exact not_wins_transpose_iff (opp' := 1073742464) (defn' := 68853694464) (by decide) (by decide) S14.s_969
    | 57, _ => exact not_wins_transpose_iff (opp' := 1073775104) (defn' := 68853694464) (by decide) (by decide) S8.s_976
    | 58, _ => exact not_wins_transpose_iff (opp' := 1082130944) (defn' := 68853694464) (by decide) (by decide) S15.s_984
    | 59, _ => exact not_wins_transpose_iff (opp' := 3221225984) (defn' := 68853694464) (by decide) (by decide) S5.s_1018
    | 60, _ => exact not_wins_transpose_iff (opp' := 550829556224) (defn' := 68853694464) (by decide) (by decide) S3.s_1172
    | 61, _ => exact not_wins_transpose_iff (opp' := 140738562097664) (defn' := 68853694464) (by decide) (by decide) S14.s_1342
    | 62, _ => exact not_wins_transpose_iff (opp' := 36028798092706304) (defn' := 68853694464) (by decide) (by decide) S14.s_1473
    | 63, _ => exact not_wins_transpose_iff (opp' := 9223372037928518144) (defn' := 68853694464) (by decide) (by decide) S12.s_1547
    | b2 + 64, hb2 => omega
  | 52, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) rfl (of_decide_eq_true rfl) rfl rfl
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => exact not_wins_transpose_iff (opp' := 274877907457) (defn' := 68853694464) (by decide) (by decide) S8.s_1109
    | 1, _ => exact not_wins_transpose_iff (opp' := 274877907712) (defn' := 68853694464) (by decide) (by decide) S6.s_1117
    | 2, _ => exact not_wins_transpose_iff (opp' := 274877972992) (defn' := 68853694464) (by decide) (by decide) S0.s_1124
    | 3, _ => exact not_wins_transpose_iff (opp' := 274894684672) (defn' := 68853694464) (by decide) (by decide) S5.s_1132
    | 4, _ => exact not_wins_transpose_iff (opp' := 279172874752) (defn' := 68853694464) (by decide) (by decide) S6.s_1139
    | 5, _ => exact not_wins_transpose_iff (opp' := 1374389535232) (defn' := 68853694464) (by decide) (by decide) S1.s_1193
    | 6, _ => exact not_wins_transpose_iff (opp' := 281749854618112) (defn' := 68853694464) (by decide) (by decide) S4.s_1366
    | 7, _ => exact S4.s_1400
    | 8, _ => exact not_wins_transpose_iff (opp' := 274877907458) (defn' := 68853694464) (by decide) (by decide) S5.s_1110
    | 9, _ => cases hfree2
    | 10, _ => exact not_wins_transpose_iff (opp' := 274878038528) (defn' := 68853694464) (by decide) (by decide) S11.s_1125
    | 11, _ => exact not_wins_transpose_iff (opp' := 274911461888) (defn' := 68853694464) (by decide) (by decide) S3.s_1133
    | 12, _ => exact not_wins_transpose_iff (opp' := 283467842048) (defn' := 68853694464) (by decide) (by decide) S6.s_1140
    | 13, _ => exact not_wins_transpose_iff (opp' := 2473901163008) (defn' := 68853694464) (by decide) (by decide) S12.s_1206
    | 14, _ => exact not_wins_transpose_iff (opp' := 563224831328768) (defn' := 68853694464) (by decide) (by decide) S7.s_1377
    | 15, _ => exact S11.s_1401
    | 16, _ => exact not_wins_transpose_iff (opp' := 274877907460) (defn' := 68853694464) (by decide) (by decide) S4.s_1111
    | 17, _ => exact not_wins_transpose_iff (opp' := 274877908480) (defn' := 68853694464) (by decide) (by decide) S9.s_1118
    | 18, _ => exact not_wins_transpose_iff (opp' := 274878169600) (defn' := 68853694464) (by decide) (by decide) S1.s_1126
    | 19, _ => exact not_wins_transpose_iff (opp' := 274945016320) (defn' := 68853694464) (by decide) (by decide) S10.s_1134
    | 20, _ => exact not_wins_transpose_iff (opp' := 292057776640) (defn' := 68853694464) (by decide) (by decide) S0.s_1141
    | 21, _ => exact not_wins_transpose_iff (opp' := 4672924418560) (defn' := 68853694464) (by decide) (by decide) S9.s_1219
    | 22, _ => exact not_wins_transpose_iff (opp' := 1126174784750080) (defn' := 68853694464) (by decide) (by decide) S5.s_1387
    | 23, _ => exact S1.s_1402
    | 24, _ => exact not_wins_transpose_iff (opp' := 274877907464) (defn' := 68853694464) (by decide) (by decide) S0.s_1112
    | 25, _ => exact not_wins_transpose_iff (opp' := 274877909504) (defn' := 68853694464) (by decide) (by decide) S1.s_1119
    | 26, _ => exact not_wins_transpose_iff (opp' := 274878431744) (defn' := 68853694464) (by decide) (by decide) S13.s_1127
    | 27, _ => cases hfree2
    | 28, _ => exact not_wins_transpose_iff (opp' := 309237645824) (defn' := 68853694464) (by decide) (by decide) S3.s_1142
    | 29, _ => exact not_wins_transpose_iff (opp' := 9070970929664) (defn' := 68853694464) (by decide) (by decide) S2.s_1231
    | 30, _ => exact not_wins_transpose_iff (opp' := 2252074691592704) (defn' := 68853694464) (by decide) (by decide) S10.s_1396
    | 31, _ => exact S7.s_1403
    | 32, _ => exact not_wins_transpose_iff (opp' := 274877907472) (defn' := 68853694464) (by decide) (by decide) S7.s_1113
    | 33, _ => exact not_wins_transpose_iff (opp' := 274877911552) (defn' := 68853694464) (by decide) (by decide) S6.s_1120
    | 34, _ => exact not_wins_transpose_iff (opp' := 274878956032) (defn' := 68853694464) (by decide) (by decide) S8.s_1128
    | 35, _ => exact not_wins_transpose_iff (opp' := 275146342912) (defn' := 68853694464) (by decide) (by decide) S5.s_1135
    | 36, _ => cases hfree2
    | 37, _ => exact not_wins_transpose_iff (opp' := 17867063951872) (defn' := 68853694464) (by decide) (by decide) S13.s_1242
    | 38, _ => exact S9.s_1404
    | 39, _ => exact S7.s_1405
    | 40, _ => exact not_wins_transpose_iff (opp' := 274877907488) (defn' := 68853694464) (by decide) (by decide) S14.s_1114
    | 41, _ => exact not_wins_transpose_iff (opp' := 274877915648) (defn' := 68853694464) (by decide) (by decide) S2.s_1121
    | 42, _ => exact not_wins_transpose_iff (opp' := 274880004608) (defn' := 68853694464) (by decide) (by decide) S6.s_1129
    | 43, _ => exact not_wins_transpose_iff (opp' := 275414778368) (defn' := 68853694464) (by decide) (by decide) S12.s_1136
    | 44, _ => exact not_wins_transpose_iff (opp' := 412316860928) (defn' := 68853694464) (by decide) (by decide) S5.s_1143
    | 45, _ => exact not_wins_transpose_iff (opp' := 35459249996288) (defn' := 68853694464) (by decide) (by decide) S10.s_1269
    | 46, _ => exact S15.s_1406
    | 47, _ => exact S14.s_1407
    | 48, _ => exact not_wins_transpose_iff (opp' := 274877907520) (defn' := 68853694464) (by decide) (by decide) S7.s_1115
    | 49, _ => exact not_wins_transpose_iff (opp' := 274877923840) (defn' := 68853694464) (by decide) (by decide) S7.s_1122
    | 50, _ => exact not_wins_transpose_iff (opp' := 274882101760) (defn' := 68853694464) (by decide) (by decide) S7.s_1130
    | 51, _ => exact not_wins_transpose_iff (opp' := 275951649280) (defn' := 68853694464) (by decide) (by decide) S5.s_1137
    | 52, _ => cases hfree2
    | 53, _ => exact not_wins_transpose_iff (opp' := 70643622085120) (defn' := 68853694464) (by decide) (by decide) S13.s_1306
    | 54, _ => exact not_wins_transpose_iff (opp' := 18014673387389440) (defn' := 68853694464) (by decide) (by decide) S3.s_1440
    | 55, _ => exact S14.s_1494
    | 56, _ => exact not_wins_transpose_iff (opp' := 274877907584) (defn' := 68853694464) (by decide) (by decide) S12.s_1116
    | 57, _ => exact not_wins_transpose_iff (opp' := 274877940224) (defn' := 68853694464) (by decide) (by decide) S3.s_1123
    | 58, _ => exact not_wins_transpose_iff (opp' := 274886296064) (defn' := 68853694464) (by decide) (by decide) S4.s_1131
    | 59, _ => exact not_wins_transpose_iff (opp' := 277025391104) (defn' := 68853694464) (by decide) (by decide) S2.s_1138
    | 60, _ => exact not_wins_transpose_iff (opp' := 824633721344) (defn' := 68853694464) (by decide) (by decide) S15.s_1179
    | 61, _ => exact not_wins_transpose_iff (opp' := 141012366262784) (defn' := 68853694464) (by decide) (by decide) S14.s_1349
    | 62, _ => exact not_wins_transpose_iff (opp' := 36029071896871424) (defn' := 68853694464) (by decide) (by decide) S1.s_1480
    | 63, _ => exact not_wins_transpose_iff (opp' := 9223372311732683264) (defn' := 68853694464) (by decide) (by decide) S10.s_1550
    | b2 + 64, hb2 => omega
  | 53, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) rfl (of_decide_eq_true rfl) rfl rfl
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => exact not_wins_transpose_iff (opp' := 70368744178177) (defn' := 68853694464) (by decide) (by decide) S0.s_1271
    | 1, _ => exact not_wins_transpose_iff (opp' := 70368744178432) (defn' := 68853694464) (by decide) (by decide) S4.s_1279
    | 2, _ => exact not_wins_transpose_iff (opp' := 70368744243712) (defn' := 68853694464) (by decide) (by decide) S3.s_1286
    | 3, _ => exact not_wins_transpose_iff (opp' := 70368760955392) (defn' := 68853694464) (by decide) (by decide) S6.s_1294
    | 4, _ => exact not_wins_transpose_iff (opp' := 70373039145472) (defn' := 68853694464) (by decide) (by decide) S7.s_1301
    | 5, _ => exact not_wins_transpose_iff (opp' := 71468255805952) (defn' := 68853694464) (by decide) (by decide) S10.s_1308
    | 6, _ => exact not_wins_transpose_iff (opp' := 351843720888832) (defn' := 68853694464) (by decide) (by decide) S8.s_1368
    | 7, _ => exact S3.s_1408
    | 8, _ => exact not_wins_transpose_iff (opp' := 70368744178178) (defn' := 68853694464) (by decide) (by decide) S8.s_1272
    | 9, _ => cases hfree2
    | 10, _ => exact not_wins_transpose_iff (opp' := 70368744309248) (defn' := 68853694464) (by decide) (by decide) S12.s_1287
    | 11, _ => exact not_wins_transpose_iff (opp' := 70368777732608) (defn' := 68853694464) (by decide) (by decide) S10.s_1295
    | 12, _ => exact not_wins_transpose_iff (opp' := 70377334112768) (defn' := 68853694464) (by decide) (by decide) S8.s_1302
    | 13, _ => exact not_wins_transpose_iff (opp' := 72567767433728) (defn' := 68853694464) (by decide) (by decide) S14.s_1309
    | 14, _ => exact not_wins_transpose_iff (opp' := 633318697599488) (defn' := 68853694464) (by decide) (by decide) S8.s_1379
    | 15, _ => exact S2.s_1409
    | 16, _ => exact not_wins_transpose_iff (opp' := 70368744178180) (defn' := 68853694464) (by decide) (by decide) S9.s_1273
    | 17, _ => exact not_wins_transpose_iff (opp' := 70368744179200) (defn' := 68853694464) (by decide) (by decide) S8.s_1280
    | 18, _ => exact not_wins_transpose_iff (opp' := 70368744440320) (defn' := 68853694464) (by decide) (by decide) S2.s_1288
    | 19, _ => exact not_wins_transpose_iff (opp' := 70368811287040) (defn' := 68853694464) (by decide) (by decide) S2.s_1296
    | 20, _ => exact not_wins_transpose_iff (opp' := 70385924047360) (defn' := 68853694464) (by decide) (by decide) S6.s_1303
    | 21, _ => exact not_wins_transpose_iff (opp' := 74766790689280) (defn' := 68853694464) (by decide) (by decide) S5.s_1310
    | 22, _ => exact not_wins_transpose_iff (opp' := 1196268651020800) (defn' := 68853694464) (by decide) (by decide) S6.s_1389
    | 23, _ => exact S9.s_1410
    | 24, _ => exact not_wins_transpose_iff (opp' := 70368744178184) (defn' := 68853694464) (by decide) (by decide) S11.s_1274
    | 25, _ => exact not_wins_transpose_iff (opp' := 70368744180224) (defn' := 68853694464) (by decide) (by decide) S5.s_1281
    | 26, _ => exact not_wins_transpose_iff (opp' := 70368744702464) (defn' := 68853694464) (by decide) (by decide) S3.s_1289
    | 27, _ => cases hfree2
    | 28, _ => exact not_wins_transpose_iff (opp' := 70403103916544) (defn' := 68853694464) (by decide) (by decide) S1.s_1304
    | 29, _ => exact not_wins_transpose_iff (opp' := 79164837200384) (defn' := 68853694464) (by decide) (by decide) S0.s_1311
    | 30, _ => exact not_wins_transpose_iff (opp' := 2322168557863424) (defn' := 68853694464) (by decide) (by decide) S0.s_1398
    | 31, _ => exact S3.s_1411
    | 32, _ => exact not_wins_transpose_iff (opp' := 70368744178192) (defn' := 68853694464) (by decide) (by decide) S10.s_1275
    | 33, _ => exact not_wins_transpose_iff (opp' := 70368744182272) (defn' := 68853694464) (by decide) (by decide) S6.s_1282
    | 34, _ => exact not_wins_transpose_iff (opp' := 70368745226752) (defn' := 68853694464) (by decide) (by decide) S11.s_1290
    | 35, _ => exact not_wins_transpose_iff (opp' := 70369012613632) (defn' := 68853694464) (by decide) (by decide) S11.s_1297
    | 36, _ => cases hfree2
    | 37, _ => exact not_wins_transpose_iff (opp' := 87960930222592) (defn' := 68853694464) (by decide) (by decide) S0.s_1312
    | 38, _ => exact not_wins_transpose_iff (opp' := 4573968371548672) (defn' := 68853694464) (by decide) (by decide) S15.s_1406
    | 39, _ => exact S6.s_1412
    | 40, _ => exact not_wins_transpose_iff (opp' := 70368744178208) (defn' := 68853694464) (by decide) (by decide) S13.s_1276
    | 41, _ => exact not_wins_transpose_iff (opp' := 70368744186368) (defn' := 68853694464) (by decide) (by decide) S15.s_1283
    | 42, _ => exact not_wins_transpose_iff (opp' := 70368746275328) (defn' := 68853694464) (by decide) (by decide) S14.s_1291
    | 43, _ => exact not_wins_transpose_iff (opp' := 70369281049088) (defn' := 68853694464) (by decide) (by decide) S1.s_1298
    | 44, _ => exact not_wins_transpose_iff (opp' := 70506183131648) (defn' := 68853694464) (by decide) (by decide) S4.s_1305
    | 45, _ => exact not_wins_transpose_iff (opp' := 105553116267008) (defn' := 68853694464) (by decide) (by decide) S4.s_1313
    | 46, _ => exact S2.s_1413
    | 47, _ => exact S5.s_1414
    | 48, _ => exact not_wins_transpose_iff (opp' := 70368744178240) (defn' := 68853694464) (by decide) (by decide) S9.s_1277
    | 49, _ => exact not_wins_transpose_iff (opp' := 70368744194560) (defn' := 68853694464) (by decide) (by decide) S4.s_1284
    | 50, _ => exact not_wins_transpose_iff (opp' := 70368748372480) (defn' := 68853694464) (by decide) (by decide) S2.s_1292
    | 51, _ => exact not_wins_transpose_iff (opp' := 70369817920000) (defn' := 68853694464) (by decide) (by decide) S7.s_1299
    | 52, _ => exact not_wins_transpose_iff (opp' := 70643622085120) (defn' := 68853694464) (by decide) (by decide) S13.s_1306
    | 53, _ => cases hfree2
    | 54, _ => exact not_wins_transpose_iff (opp' := 18084767253660160) (defn' := 68853694464) (by decide) (by decide) S6.s_1443
    | 55, _ => exact S13.s_1495
    | 56, _ => exact not_wins_transpose_iff (opp' := 70368744178304) (defn' := 68853694464) (by decide) (by decide) S6.s_1278
    | 57, _ => exact not_wins_transpose_iff (opp' := 70368744210944) (defn' := 68853694464) (by decide) (by decide) S7.s_1285
    | 58, _ => exact not_wins_transpose_iff (opp' := 70368752566784) (defn' := 68853694464) (by decide) (by decide) S7.s_1293
    | 59, _ => exact not_wins_transpose_iff (opp' := 70370891661824) (defn' := 68853694464) (by decide) (by decide) S5.s_1300
    | 60, _ => exact not_wins_transpose_iff (opp' := 70918499992064) (defn' := 68853694464) (by decide) (by decide) S14.s_1307
    | 61, _ => exact not_wins_transpose_iff (opp' := 211106232533504) (defn' := 68853694464) (by decide) (by decide) S15.s_1357
    | 62, _ => exact not_wins_transpose_iff (opp' := 36099165763142144) (defn' := 68853694464) (by decide) (by decide) S3.s_1488
    | 63, _ => exact not_wins_transpose_iff (opp' := 9223442405598953984) (defn' := 68853694464) (by decide) (by decide) S1.s_1553
    | b2 + 64, hb2 => omega
  | 54, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) rfl (of_decide_eq_true rfl) rfl rfl
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => exact S13.s_1415
    | 1, _ => exact S8.s_1416
    | 2, _ => exact S12.s_1417
    | 3, _ => exact S0.s_1418
    | 4, _ => exact S12.s_1419
    | 5, _ => exact S11.s_1420
    | 6, _ => exact S1.s_1421
    | 7, _ => exact S4.s_1422
    | 8, _ => exact not_wins_transpose_iff (opp' := 18014398509482498) (defn' := 68853694464) (by decide) (by decide) S8.s_1416
    | 9, _ => cases hfree2
    | 10, _ => exact S11.s_1423
    | 11, _ => exact S8.s_1424
    | 12, _ => exact S2.s_1425
    | 13, _ => exact S3.s_1426
    | 14, _ => exact S10.s_1427
    | 15, _ => exact S9.s_1428
    | 16, _ => exact not_wins_transpose_iff (opp' := 18014398509482500) (defn' := 68853694464) (by decide) (by decide) S12.s_1417
    | 17, _ => exact not_wins_transpose_iff (opp' := 18014398509483520) (defn' := 68853694464) (by decide) (by decide) S11.s_1423
    | 18, _ => exact S8.s_1429
    | 19, _ => exact S0.s_1430
    | 20, _ => exact S15.s_1431
    | 21, _ => exact S2.s_1432
    | 22, _ => exact S9.s_1433
    | 23, _ => exact S8.s_1434
    | 24, _ => exact not_wins_transpose_iff (opp' := 18014398509482504) (defn' := 68853694464) (by decide) (by decide) S0.s_1418
    | 25, _ => exact not_wins_transpose_iff (opp' := 18014398509484544) (defn' := 68853694464) (by decide) (by decide) S8.s_1424
    | 26, _ => exact not_wins_transpose_iff (opp' := 18014398510006784) (defn' := 68853694464) (by decide) (by decide) S0.s_1430
    | 27, _ => cases hfree2
    | 28, _ => exact S7.s_1435
    | 29, _ => exact S6.s_1436
    | 30, _ => exact S14.s_1437
    | 31, _ => exact S2.s_1438
    | 32, _ => exact not_wins_transpose_iff (opp' := 18014398509482512) (defn' := 68853694464) (by decide) (by decide) S12.s_1419
    | 33, _ => exact not_wins_transpose_iff (opp' := 18014398509486592) (defn' := 68853694464) (by decide) (by decide) S2.s_1425
    | 34, _ => exact not_wins_transpose_iff (opp' := 18014398510531072) (defn' := 68853694464) (by decide) (by decide) S15.s_1431
    | 35, _ => exact not_wins_transpose_iff (opp' := 18014398777917952) (defn' := 68853694464) (by decide) (by decide) S7.s_1435
    | 36, _ => cases hfree2
    | 37, _ => exact S5.s_1439
    | 38, _ => exact S3.s_1440
    | 39, _ => exact S1.s_1441
    | 40, _ => exact not_wins_transpose_iff (opp' := 18014398509482528) (defn' := 68853694464) (by decide) (by decide) S11.s_1420
    | 41, _ => exact not_wins_transpose_iff (opp' := 18014398509490688) (defn' := 68853694464) (by decide) (by decide) S3.s_1426
    | 42, _ => exact not_wins_transpose_iff (opp' := 18014398511579648) (defn' := 68853694464) (by decide) (by decide) S2.s_1432
    | 43, _ => exact not_wins_transpose_iff (opp' := 18014399046353408) (defn' := 68853694464) (by decide) (by decide) S6.s_1436
    | 44, _ => exact not_wins_transpose_iff (opp' := 18014535948435968) (defn' := 68853694464) (by decide) (by decide) S5.s_1439
    | 45, _ => exact S7.s_1442
    | 46, _ => exact S6.s_1443
    | 47, _ => exact S5.s_1444
    | 48, _ => exact not_wins_transpose_iff (opp' := 18014398509482560) (defn' := 68853694464) (by decide) (by decide) S1.s_1421
    | 49, _ => exact not_wins_transpose_iff (opp' := 18014398509498880) (defn' := 68853694464) (by decide) (by decide) S10.s_1427
    | 50, _ => exact not_wins_transpose_iff (opp' := 18014398513676800) (defn' := 68853694464) (by decide) (by decide) S9.s_1433
    | 51, _ => exact not_wins_transpose_iff (opp' := 18014399583224320) (defn' := 68853694464) (by decide) (by decide) S14.s_1437
    | 52, _ => exact not_wins_transpose_iff (opp' := 18014673387389440) (defn' := 68853694464) (by decide) (by decide) S3.s_1440
    | 53, _ => exact not_wins_transpose_iff (opp' := 18084767253660160) (defn' := 68853694464) (by decide) (by decide) S6.s_1443
    | 54, _ => cases hfree2
    | 55, _ => exact S14.s_1496
    | 56, _ => exact not_wins_transpose_iff (opp' := 18014398509482624) (defn' := 68853694464) (by decide) (by decide) S4.s_1422
    | 57, _ => exact not_wins_transpose_iff (opp' := 18014398509515264) (defn' := 68853694464) (by decide) (by decide) S9.s_1428
    | 58, _ => exact not_wins_transpose_iff (opp' := 18014398517871104) (defn' := 68853694464) (by decide) (by decide) S8.s_1434
    | 59, _ => exact not_wins_transpose_iff (opp' := 18014400656966144) (defn' := 68853694464) (by decide) (by decide) S2.s_1438
    | 60, _ => exact not_wins_transpose_iff (opp' := 18014948265296384) (defn' := 68853694464) (by decide) (by decide) S1.s_1441
    | 61, _ => exact not_wins_transpose_iff (opp' := 18155135997837824) (defn' := 68853694464) (by decide) (by decide) S5.s_1444
    | 62, _ => exact not_wins_transpose_iff (opp' := 54043195528446464) (defn' := 68853694464) (by decide) (by decide) S14.s_1496
    | 63, _ => exact S7.s_1555
    | b2 + 64, hb2 => omega
  | 55, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) rfl (of_decide_eq_true rfl) rfl rfl
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => exact S4.s_1445
    | 1, _ => exact S0.s_1446
    | 2, _ => exact S14.s_1447
    | 3, _ => exact S14.s_1448
    | 4, _ => exact S13.s_1449
    | 5, _ => exact S13.s_1450
    | 6, _ => exact S7.s_1451
    | 7, _ => exact S12.s_1452
    | 8, _ => exact S15.s_1453
    | 9, _ => cases hfree2
    | 10, _ => exact S1.s_1454
    | 11, _ => exact S9.s_1455
    | 12, _ => exact S1.s_1456
    | 13, _ => exact S12.s_1457
    | 14, _ => exact S15.s_1458
    | 15, _ => exact S4.s_1459
    | 16, _ => exact S4.s_1460
    | 17, _ => exact S3.s_1461
    | 18, _ => exact S2.s_1462
    | 19, _ => exact S11.s_1463
    | 20, _ => exact S1.s_1464
    | 21, _ => exact S10.s_1465
    | 22, _ => exact S11.s_1466
    | 23, _ => exact S3.s_1467
    | 24, _ => exact S5.s_1468
    | 25, _ => exact S9.s_1469
    | 26, _ => exact S9.s_1470
    | 27, _ => cases hfree2
    | 28, _ => exact S3.s_1471
    | 29, _ => exact S1.s_1472
    | 30, _ => exact S14.s_1473
    | 31, _ => exact S0.s_1474
    | 32, _ => exact S8.s_1475
    | 33, _ => exact S13.s_1476
    | 34, _ => exact S7.s_1477
    | 35, _ => exact S9.s_1478
    | 36, _ => cases hfree2
    | 37, _ => exact S2.s_1479
    | 38, _ => exact S1.s_1480
    | 39, _ => exact S13.s_1481
    | 40, _ => exact S6.s_1482
    | 41, _ => exact S14.s_1483
    | 42, _ => exact S5.s_1484
    | 43, _ => exact S7.s_1485
    | 44, _ => exact S6.s_1486
    | 45, _ => exact S4.s_1487
    | 46, _ => exact S3.s_1488
    | 47, _ => exact S5.s_1489
    | 48, _ => exact S2.s_1490
    | 49, _ => exact S1.s_1491
    | 50, _ => exact S10.s_1492
    | 51, _ => exact S0.s_1493
    | 52, _ => exact S14.s_1494
    | 53, _ => exact S13.s_1495
    | 54, _ => exact S14.s_1496
    | 55, _ => cases hfree2
    | 56, _ => exact S5.s_1503
    | 57, _ => exact S5.s_1509
    | 58, _ => exact S3.s_1514
    | 59, _ => exact S1.s_1518
    | 60, _ => exact S14.s_1521
    | 61, _ => exact S14.s_1523
    | 62, _ => exact S8.s_1524
    | 63, _ => exact S14.s_1556
    | b2 + 64, hb2 => omega
  | 56, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) rfl (of_decide_eq_true rfl) rfl rfl
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => exact not_wins_transpose_iff (opp' := 641) (defn' := 68853694464) (by decide) (by decide) S2.s_669
    | 1, _ => exact not_wins_transpose_iff (opp' := 896) (defn' := 68853694464) (by decide) (by decide) S12.s_681
    | 2, _ => exact not_wins_transpose_iff (opp' := 66176) (defn' := 68853694464) (by decide) (by decide) S13.s_742
    | 3, _ => exact not_wins_transpose_iff (opp' := 16777856) (defn' := 68853694464) (by decide) (by decide) S5.s_874
    | 4, _ => exact not_wins_transpose_iff (opp' := 4294967936) (defn' := 68853694464) (by decide) (by decide) S10.s_1022
    | 5, _ => exact not_wins_transpose_iff (opp' := 1099511628416) (defn' := 68853694464) (by decide) (by decide) S4.s_1182
    | 6, _ => exact not_wins_transpose_iff (opp' := 281474976711296) (defn' := 68853694464) (by decide) (by decide) S9.s_1359
    | 7, _ => exact S5.s_1497
    | 8, _ => exact not_wins_transpose_iff (opp' := 642) (defn' := 68853694464) (by decide) (by decide) S14.s_670
    | 9, _ => cases hfree2
    | 10, _ => exact not_wins_transpose_iff (opp' := 131712) (defn' := 68853694464) (by decide) (by decide) S12.s_753
    | 11, _ => exact not_wins_transpose_iff (opp' := 33555072) (defn' := 68853694464) (by decide) (by decide) S12.s_888
    | 12, _ => exact not_wins_transpose_iff (opp' := 8589935232) (defn' := 68853694464) (by decide) (by decide) S7.s_1037
    | 13, _ => exact not_wins_transpose_iff (opp' := 2199023256192) (defn' := 68853694464) (by decide) (by decide) S14.s_1196
    | 14, _ => exact not_wins_transpose_iff (opp' := 562949953421952) (defn' := 68853694464) (by decide) (by decide) S7.s_1370
    | 15, _ => exact S13.s_1498
    | 16, _ => exact not_wins_transpose_iff (opp' := 644) (defn' := 68853694464) (by decide) (by decide) S4.s_671
    | 17, _ => exact not_wins_transpose_iff (opp' := 1664) (defn' := 68853694464) (by decide) (by decide) S2.s_688
    | 18, _ => exact not_wins_transpose_iff (opp' := 262784) (defn' := 68853694464) (by decide) (by decide) S9.s_763
    | 19, _ => exact not_wins_transpose_iff (opp' := 67109504) (defn' := 68853694464) (by decide) (by decide) S3.s_899
    | 20, _ => exact not_wins_transpose_iff (opp' := 17179869824) (defn' := 68853694464) (by decide) (by decide) S13.s_1050
    | 21, _ => exact not_wins_transpose_iff (opp' := 4398046511744) (defn' := 68853694464) (by decide) (by decide) S3.s_1209
    | 22, _ => exact not_wins_transpose_iff (opp' := 1125899906843264) (defn' := 68853694464) (by decide) (by decide) S2.s_1381
    | 23, _ => exact S2.s_1499
    | 24, _ => exact not_wins_transpose_iff (opp' := 648) (defn' := 68853694464) (by decide) (by decide) S3.s_672
    | 25, _ => exact not_wins_transpose_iff (opp' := 2688) (defn' := 68853694464) (by decide) (by decide) S8.s_695
    | 26, _ => exact not_wins_transpose_iff (opp' := 524928) (defn' := 68853694464) (by decide) (by decide) S10.s_777
    | 27, _ => cases hfree2
    | 28, _ => exact not_wins_transpose_iff (opp' := 34359739008) (defn' := 68853694464) (by decide) (by decide) S9.s_1064
    | 29, _ => exact not_wins_transpose_iff (opp' := 8796093022848) (defn' := 68853694464) (by decide) (by decide) S11.s_1222
    | 30, _ => exact not_wins_transpose_iff (opp' := 2251799813685888) (defn' := 68853694464) (by decide) (by decide) S14.s_1391
    | 31, _ => exact S13.s_1500
    | 32, _ => exact not_wins_transpose_iff (opp' := 656) (defn' := 68853694464) (by decide) (by decide) S2.s_673
    | 33, _ => exact not_wins_transpose_iff (opp' := 4736) (defn' := 68853694464) (by decide) (by decide) S7.s_702
    | 34, _ => exact not_wins_transpose_iff (opp' := 1049216) (defn' := 68853694464) (by decide) (by decide) S5.s_795
    | 35, _ => exact not_wins_transpose_iff (opp' := 268436096) (defn' := 68853694464) (by decide) (by decide) S2.s_916
    | 36, _ => cases hfree2
    | 37, _ => exact not_wins_transpose_iff (opp' := 17592186045056) (defn' := 68853694464) (by decide) (by decide) S7.s_1234
    | 38, _ => exact not_wins_transpose_iff (opp' := 4503599627371136) (defn' := 68853694464) (by decide) (by decide) S4.s_1400
    | 39, _ => exact S4.s_1501
    | 40, _ => exact not_wins_transpose_iff (opp' := 672) (defn' := 68853694464) (by decide) (by decide) S1.s_674
    | 41, _ => exact not_wins_transpose_iff (opp' := 8832) (defn' := 68853694464) (by decide) (by decide) S7.s_709
    | 42, _ => exact not_wins_transpose_iff (opp' := 2097792) (defn' := 68853694464) (by decide) (by decide) S3.s_814
    | 43, _ => exact not_wins_transpose_iff (opp' := 536871552) (defn' := 68853694464) (by decide) (by decide) S14.s_942
    | 44, _ => exact not_wins_transpose_iff (opp' := 137438954112) (defn' := 68853694464) (by decide) (by decide) S10.s_1082
    | 45, _ => exact not_wins_transpose_iff (opp' := 35184372089472) (defn' := 68853694464) (by decide) (by decide) S14.s_1251
    | 46, _ => exact not_wins_transpose_iff (opp' := 9007199254741632) (defn' := 68853694464) (by decide) (by decide) S3.s_1408
    | 47, _ => exact S15.s_1502
    | 48, _ => exact not_wins_transpose_iff (opp' := 704) (defn' := 68853694464) (by decide) (by decide) S2.s_675
    | 49, _ => exact not_wins_transpose_iff (opp' := 17024) (defn' := 68853694464) (by decide) (by decide) S0.s_717
    | 50, _ => exact not_wins_transpose_iff (opp' := 4194944) (defn' := 68853694464) (by decide) (by decide) S0.s_834
    | 51, _ => exact not_wins_transpose_iff (opp' := 1073742464) (defn' := 68853694464) (by decide) (by decide) S14.s_969
    | 52, _ => exact not_wins_transpose_iff (opp' := 274877907584) (defn' := 68853694464) (by decide) (by decide) S12.s_1116
    | 53, _ => exact not_wins_transpose_iff (opp' := 70368744178304) (defn' := 68853694464) (by decide) (by decide) S6.s_1278
    | 54, _ => exact not_wins_transpose_iff (opp' := 18014398509482624) (defn' := 68853694464) (by decide) (by decide) S4.s_1422
    | 55, _ => exact S5.s_1503
    | 56, _ => cases hfree2
    | 57, _ => exact not_wins_transpose_iff (opp' := 33408) (defn' := 68853694464) (by decide) (by decide) S11.s_730
    | 58, _ => exact not_wins_transpose_iff (opp' := 8389248) (defn' := 68853694464) (by decide) (by decide) S8.s_855
    | 59, _ => exact not_wins_transpose_iff (opp' := 2147484288) (defn' := 68853694464) (by decide) (by decide) S14.s_997
    | 60, _ => exact not_wins_transpose_iff (opp' := 549755814528) (defn' := 68853694464) (by decide) (by decide) S0.s_1151
    | 61, _ => exact not_wins_transpose_iff (opp' := 140737488355968) (defn' := 68853694464) (by decide) (by decide) S4.s_1321
    | 62, _ => exact not_wins_transpose_iff (opp' := 36028797018964608) (defn' := 68853694464) (by decide) (by decide) S12.s_1452
    | 63, _ => exact not_wins_transpose_iff (opp' := 9223372036854776448) (defn' := 68853694464) (by decide) (by decide) S9.s_1532
    | b2 + 64, hb2 => omega
  | 57, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) rfl (of_decide_eq_true rfl) rfl rfl
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => exact not_wins_transpose_iff (opp' := 33281) (defn' := 68853694464) (by decide) (by decide) S6.s_723
    | 1, _ => exact not_wins_transpose_iff (opp' := 33536) (defn' := 68853694464) (by decide) (by decide) S10.s_731
    | 2, _ => exact not_wins_transpose_iff (opp' := 98816) (defn' := 68853694464) (by decide) (by decide) S7.s_748
    | 3, _ => exact not_wins_transpose_iff (opp' := 16810496) (defn' := 68853694464) (by decide) (by decide) S4.s_879
    | 4, _ => exact not_wins_transpose_iff (opp' := 4295000576) (defn' := 68853694464) (by decide) (by decide) S14.s_1026
    | 5, _ => exact not_wins_transpose_iff (opp' := 1099511661056) (defn' := 68853694464) (by decide) (by decide) S3.s_1185
    | 6, _ => exact not_wins_transpose_iff (opp' := 281474976743936) (defn' := 68853694464) (by decide) (by decide) S13.s_1361
    | 7, _ => exact not_wins_transpose_iff (opp' := 72057594037961216) (defn' := 68853694464) (by decide) (by decide) S13.s_1498
    | 8, _ => exact not_wins_transpose_iff (opp' := 33282) (defn' := 68853694464) (by decide) (by decide) S12.s_724
    | 9, _ => cases hfree2
    | 10, _ => exact not_wins_transpose_iff (opp' := 164352) (defn' := 68853694464) (by decide) (by decide) S13.s_755
    | 11, _ => exact not_wins_transpose_iff (opp' := 33587712) (defn' := 68853694464) (by decide) (by decide) S10.s_890
    | 12, _ => exact not_wins_transpose_iff (opp' := 8589967872) (defn' := 68853694464) (by decide) (by decide) S5.s_1039
    | 13, _ => exact not_wins_transpose_iff (opp' := 2199023288832) (defn' := 68853694464) (by decide) (by decide) S13.s_1198
    | 14, _ => exact not_wins_transpose_iff (opp' := 562949953454592) (defn' := 68853694464) (by decide) (by decide) S0.s_1372
    | 15, _ => exact S12.s_1504
    | 16, _ => exact not_wins_transpose_iff (opp' := 33284) (defn' := 68853694464) (by decide) (by decide) S15.s_725
    | 17, _ => exact not_wins_transpose_iff (opp' := 34304) (defn' := 68853694464) (by decide) (by decide) S1.s_732
    | 18, _ => exact not_wins_transpose_iff (opp' := 295424) (defn' := 68853694464) (by decide) (by decide) S15.s_769
    | 19, _ => exact not_wins_transpose_iff (opp' := 67142144) (defn' := 68853694464) (by decide) (by decide) S6.s_903
    | 20, _ => exact not_wins_transpose_iff (opp' := 17179902464) (defn' := 68853694464) (by decide) (by decide) S12.s_1053
    | 21, _ => exact not_wins_transpose_iff (opp' := 4398046544384) (defn' := 68853694464) (by decide) (by decide) S6.s_1211
    | 22, _ => exact not_wins_transpose_iff (opp' := 1125899906875904) (defn' := 68853694464) (by decide) (by decide) S2.s_1382
    | 23, _ => exact S0.s_1505
    | 24, _ => exact not_wins_transpose_iff (opp' := 33288) (defn' := 68853694464) (by decide) (by decide) S2.s_726
    | 25, _ => exact not_wins_transpose_iff (opp' := 35328) (defn' := 68853694464) (by decide) (by decide) S9.s_733
    | 26, _ => exact not_wins_transpose_iff (opp' := 557568) (defn' := 68853694464) (by decide) (by decide) S14.s_784
    | 27, _ => cases hfree2
    | 28, _ => exact not_wins_transpose_iff (opp' := 34359771648) (defn' := 68853694464) (by decide) (by decide) S9.s_1067
    | 29, _ => exact not_wins_transpose_iff (opp' := 8796093055488) (defn' := 68853694464) (by decide) (by decide) S9.s_1224
    | 30, _ => exact not_wins_transpose_iff (opp' := 2251799813718528) (defn' := 68853694464) (by decide) (by decide) S7.s_1392
    | 31, _ => exact S6.s_1506
    | 32, _ => exact not_wins_transpose_iff (opp' := 33296) (defn' := 68853694464) (by decide) (by decide) S4.s_727
    | 33, _ => exact not_wins_transpose_iff (opp' := 37376) (defn' := 68853694464) (by decide) (by decide) S1.s_734
    | 34, _ => exact not_wins_transpose_iff (opp' := 1081856) (defn' := 68853694464) (by decide) (by decide) S3.s_802
    | 35, _ => exact not_wins_transpose_iff (opp' := 268468736) (defn' := 68853694464) (by decide) (by decide) S1.s_923
    | 36, _ => cases hfree2
    | 37, _ => exact not_wins_transpose_iff (opp' := 17592186077696) (defn' := 68853694464) (by decide) (by decide) S11.s_1236
    | 38, _ => exact not_wins_transpose_iff (opp' := 4503599627403776) (defn' := 68853694464) (by decide) (by decide) S11.s_1401
    | 39, _ => exact S3.s_1507
    | 40, _ => exact not_wins_transpose_iff (opp' := 33312) (defn' := 68853694464) (by decide) (by decide) S5.s_728
    | 41, _ => exact not_wins_transpose_iff (opp' := 41472) (defn' := 68853694464) (by decide) (by decide) S14.s_735
    | 42, _ => exact not_wins_transpose_iff (opp' := 2130432) (defn' := 68853694464) (by decide) (by decide) S3.s_821
    | 43, _ => exact not_wins_transpose_iff (opp' := 536904192) (defn' := 68853694464) (by decide) (by decide) S14.s_949
    | 44, _ => exact not_wins_transpose_iff (opp' := 137438986752) (defn' := 68853694464) (by decide) (by decide) S8.s_1089
    | 45, _ => exact not_wins_transpose_iff (opp' := 35184372122112) (defn' := 68853694464) (by decide) (by decide) S9.s_1257
    | 46, _ => exact not_wins_transpose_iff (opp' := 9007199254774272) (defn' := 68853694464) (by decide) (by decide) S2.s_1409
    | 47, _ => exact S12.s_1508
    | 48, _ => exact not_wins_transpose_iff (opp' := 33344) (defn' := 68853694464) (by decide) (by decide) S4.s_729
    | 49, _ => exact not_wins_transpose_iff (opp' := 49664) (defn' := 68853694464) (by decide) (by decide) S13.s_736
    | 50, _ => exact not_wins_transpose_iff (opp' := 4227584) (defn' := 68853694464) (by decide) (by decide) S15.s_841
    | 51, _ => exact not_wins_transpose_iff (opp' := 1073775104) (defn' := 68853694464) (by decide) (by decide) S8.s_976
    | 52, _ => exact not_wins_transpose_iff (opp' := 274877940224) (defn' := 68853694464) (by decide) (by decide) S3.s_1123
    | 53, _ => exact not_wins_transpose_iff (opp' := 70368744210944) (defn' := 68853694464) (by decide) (by decide) S7.s_1285
    | 54, _ => exact not_wins_transpose_iff (opp' := 18014398509515264) (defn' := 68853694464) (by decide) (by decide) S9.s_1428
    | 55, _ => exact S5.s_1509
    | 56, _ => exact not_wins_transpose_iff (opp' := 33408) (defn' := 68853694464) (by decide) (by decide) S11.s_730
    | 57, _ => cases hfree2
    | 58, _ => exact not_wins_transpose_iff (opp' := 8421888) (defn' := 68853694464) (by decide) (by decide) S5.s_862
    | 59, _ => exact not_wins_transpose_iff (opp' := 2147516928) (defn' := 68853694464) (by decide) (by decide) S10.s_1004
    | 60, _ => exact not_wins_transpose_iff (opp' := 549755847168) (defn' := 68853694464) (by decide) (by decide) S6.s_1158
    | 61, _ => exact not_wins_transpose_iff (opp' := 140737488388608) (defn' := 68853694464) (by decide) (by decide) S2.s_1328
    | 62, _ => exact not_wins_transpose_iff (opp' := 36028797018997248) (defn' := 68853694464) (by decide) (by decide) S4.s_1459
    | 63, _ => exact not_wins_transpose_iff (opp' := 9223372036854809088) (defn' := 68853694464) (by decide) (by decide) S12.s_1538
    | b2 + 64, hb2 => omega
  | 58, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) rfl (of_decide_eq_true rfl) rfl rfl
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => exact not_wins_transpose_iff (opp' := 8389121) (defn' := 68853694464) (by decide) (by decide) S9.s_848
    | 1, _ => exact not_wins_transpose_iff (opp' := 8389376) (defn' := 68853694464) (by decide) (by decide) S12.s_856
    | 2, _ => exact not_wins_transpose_iff (opp' := 8454656) (defn' := 68853694464) (by decide) (by decide) S13.s_863
    | 3, _ => exact not_wins_transpose_iff (opp' := 25166336) (defn' := 68853694464) (by decide) (by decide) S10.s_884
    | 4, _ => exact not_wins_transpose_iff (opp' := 4303356416) (defn' := 68853694464) (by decide) (by decide) S2.s_1030
    | 5, _ => exact not_wins_transpose_iff (opp' := 1099520016896) (defn' := 68853694464) (by decide) (by decide) S0.s_1188
    | 6, _ => exact not_wins_transpose_iff (opp' := 281474985099776) (defn' := 68853694464) (by decide) (by decide) S3.s_1363
    | 7, _ => exact not_wins_transpose_iff (opp' := 72057594046317056) (defn' := 68853694464) (by decide) (by decide) S2.s_1499
    | 8, _ => exact not_wins_transpose_iff (opp' := 8389122) (defn' := 68853694464) (by decide) (by decide) S13.s_849
    | 9, _ => cases hfree2
    | 10, _ => exact not_wins_transpose_iff (opp' := 8520192) (defn' := 68853694464) (by decide) (by decide) S9.s_864
    | 11, _ => exact not_wins_transpose_iff (opp' := 41943552) (defn' := 68853694464) (by decide) (by decide) S14.s_895
    | 12, _ => exact not_wins_transpose_iff (opp' := 8598323712) (defn' := 68853694464) (by decide) (by decide) S9.s_1043
    | 13, _ => exact not_wins_transpose_iff (opp' := 2199031644672) (defn' := 68853694464) (by decide) (by decide) S10.s_1201
    | 14, _ => exact not_wins_transpose_iff (opp' := 562949961810432) (defn' := 68853694464) (by decide) (by decide) S15.s_1374
    | 15, _ => exact not_wins_transpose_iff (opp' := 144115188084244992) (defn' := 68853694464) (by decide) (by decide) S0.s_1505
    | 16, _ => exact not_wins_transpose_iff (opp' := 8389124) (defn' := 68853694464) (by decide) (by decide) S6.s_850
    | 17, _ => exact not_wins_transpose_iff (opp' := 8390144) (defn' := 68853694464) (by decide) (by decide) S11.s_857
    | 18, _ => exact not_wins_transpose_iff (opp' := 8651264) (defn' := 68853694464) (by decide) (by decide) S9.s_865
    | 19, _ => exact not_wins_transpose_iff (opp' := 75497984) (defn' := 68853694464) (by decide) (by decide) S7.s_908
    | 20, _ => exact not_wins_transpose_iff (opp' := 17188258304) (defn' := 68853694464) (by decide) (by decide) S10.s_1057
    | 21, _ => exact not_wins_transpose_iff (opp' := 4398054900224) (defn' := 68853694464) (by decide) (by decide) S14.s_1214
    | 22, _ => exact not_wins_transpose_iff (opp' := 1125899915231744) (defn' := 68853694464) (by decide) (by decide) S10.s_1384
    | 23, _ => exact S11.s_1510
    | 24, _ => exact not_wins_transpose_iff (opp' := 8389128) (defn' := 68853694464) (by decide) (by decide) S1.s_851
    | 25, _ => exact not_wins_transpose_iff (opp' := 8391168) (defn' := 68853694464) (by decide) (by decide) S11.s_858
    | 26, _ => exact not_wins_transpose_iff (opp' := 8913408) (defn' := 68853694464) (by decide) (by decide) S13.s_866
    | 27, _ => cases hfree2
    | 28, _ => exact not_wins_transpose_iff (opp' := 34368127488) (defn' := 68853694464) (by decide) (by decide) S15.s_1070
    | 29, _ => exact not_wins_transpose_iff (opp' := 8796101411328) (defn' := 68853694464) (by decide) (by decide) S12.s_1226
    | 30, _ => exact not_wins_transpose_iff (opp' := 2251799822074368) (defn' := 68853694464) (by decide) (by decide) S0.s_1393
    | 31, _ => exact S1.s_1511
    | 32, _ => exact not_wins_transpose_iff (opp' := 8389136) (defn' := 68853694464) (by decide) (by decide) S15.s_852
    | 33, _ => exact not_wins_transpose_iff (opp' := 8393216) (defn' := 68853694464) (by decide) (by decide) S11.s_859
    | 34, _ => exact not_wins_transpose_iff (opp' := 9437696) (defn' := 68853694464) (by decide) (by decide) S12.s_867
    | 35, _ => exact not_wins_transpose_iff (opp' := 276824576) (defn' := 68853694464) (by decide) (by decide) S2.s_931
    | 36, _ => cases hfree2
    | 37, _ => exact not_wins_transpose_iff (opp' := 17592194433536) (defn' := 68853694464) (by decide) (by decide) S0.s_1238
    | 38, _ => exact not_wins_transpose_iff (opp' := 4503599635759616) (defn' := 68853694464) (by decide) (by decide) S1.s_1402
    | 39, _ => exact S4.s_1512
    | 40, _ => exact not_wins_transpose_iff (opp' := 8389152) (defn' := 68853694464) (by decide) (by decide) S14.s_853
    | 41, _ => exact not_wins_transpose_iff (opp' := 8397312) (defn' := 68853694464) (by decide) (by decide) S10.s_860
    | 42, _ => exact not_wins_transpose_iff (opp' := 10486272) (defn' := 68853694464) (by decide) (by decide) S8.s_868
    | 43, _ => exact not_wins_transpose_iff (opp' := 545260032) (defn' := 68853694464) (by decide) (by decide) S6.s_957
    | 44, _ => exact not_wins_transpose_iff (opp' := 137447342592) (defn' := 68853694464) (by decide) (by decide) S6.s_1097
    | 45, _ => exact not_wins_transpose_iff (opp' := 35184380477952) (defn' := 68853694464) (by decide) (by decide) S8.s_1263
    | 46, _ => exact not_wins_transpose_iff (opp' := 9007199263130112) (defn' := 68853694464) (by decide) (by decide) S9.s_1410
    | 47, _ => exact S4.s_1513
    | 48, _ => exact not_wins_transpose_iff (opp' := 8389184) (defn' := 68853694464) (by decide) (by decide) S2.s_854
    | 49, _ => exact not_wins_transpose_iff (opp' := 8405504) (defn' := 68853694464) (by decide) (by decide) S7.s_861
    | 50, _ => exact not_wins_transpose_iff (opp' := 12583424) (defn' := 68853694464) (by decide) (by decide) S12.s_869
    | 51, _ => exact not_wins_transpose_iff (opp' := 1082130944) (defn' := 68853694464) (by decide) (by decide) S15.s_984
    | 52, _ => exact not_wins_transpose_iff (opp' := 274886296064) (defn' := 68853694464) (by decide) (by decide) S4.s_1131
    | 53, _ => exact not_wins_transpose_iff (opp' := 70368752566784) (defn' := 68853694464) (by decide) (by decide) S7.s_1293
    | 54, _ => exact not_wins_transpose_iff (opp' := 18014398517871104) (defn' := 68853694464) (by decide) (by decide) S8.s_1434
    | 55, _ => exact S3.s_1514
    | 56, _ => exact not_wins_transpose_iff (opp' := 8389248) (defn' := 68853694464) (by decide) (by decide) S8.s_855
    | 57, _ => exact not_wins_transpose_iff (opp' := 8421888) (defn' := 68853694464) (by decide) (by decide) S5.s_862
    | 58, _ => cases hfree2
    | 59, _ => exact not_wins_transpose_iff (opp' := 2155872768) (defn' := 68853694464) (by decide) (by decide) S3.s_1012
    | 60, _ => exact not_wins_transpose_iff (opp' := 549764203008) (defn' := 68853694464) (by decide) (by decide) S14.s_1166
    | 61, _ => exact not_wins_transpose_iff (opp' := 140737496744448) (defn' := 68853694464) (by decide) (by decide) S7.s_1336
    | 62, _ => exact not_wins_transpose_iff (opp' := 36028797027353088) (defn' := 68853694464) (by decide) (by decide) S3.s_1467
    | 63, _ => exact not_wins_transpose_iff (opp' := 9223372036863164928) (defn' := 68853694464) (by decide) (by decide) S15.s_1544
    | b2 + 64, hb2 => omega
  | 59, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) rfl (of_decide_eq_true rfl) rfl rfl
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => exact not_wins_transpose_iff (opp' := 2147484161) (defn' := 68853694464) (by decide) (by decide) S1.s_990
    | 1, _ => exact not_wins_transpose_iff (opp' := 2147484416) (defn' := 68853694464) (by decide) (by decide) S3.s_998
    | 2, _ => exact not_wins_transpose_iff (opp' := 2147549696) (defn' := 68853694464) (by decide) (by decide) S2.s_1005
    | 3, _ => exact not_wins_transpose_iff (opp' := 2164261376) (defn' := 68853694464) (by decide) (by decide) S12.s_1013
    | 4, _ => exact not_wins_transpose_iff (opp' := 6442451456) (defn' := 68853694464) (by decide) (by decide) S12.s_1034
    | 5, _ => exact not_wins_transpose_iff (opp' := 1101659111936) (defn' := 68853694464) (by decide) (by decide) S14.s_1191
    | 6, _ => exact not_wins_transpose_iff (opp' := 281477124194816) (defn' := 68853694464) (by decide) (by decide) S12.s_1365
    | 7, _ => exact not_wins_transpose_iff (opp' := 72057596185412096) (defn' := 68853694464) (by decide) (by decide) S13.s_1500
    | 8, _ => exact not_wins_transpose_iff (opp' := 2147484162) (defn' := 68853694464) (by decide) (by decide) S14.s_991
    | 9, _ => cases hfree2
    | 10, _ => exact not_wins_transpose_iff (opp' := 2147615232) (defn' := 68853694464) (by decide) (by decide) S11.s_1006
    | 11, _ => exact not_wins_transpose_iff (opp' := 2181038592) (defn' := 68853694464) (by decide) (by decide) S1.s_1014
    | 12, _ => exact not_wins_transpose_iff (opp' := 10737418752) (defn' := 68853694464) (by decide) (by decide) S10.s_1047
    | 13, _ => exact not_wins_transpose_iff (opp' := 2201170739712) (defn' := 68853694464) (by decide) (by decide) S10.s_1204
    | 14, _ => exact not_wins_transpose_iff (opp' := 562952100905472) (defn' := 68853694464) (by decide) (by decide) S3.s_1376
    | 15, _ => exact not_wins_transpose_iff (opp' := 144115190223340032) (defn' := 68853694464) (by decide) (by decide) S6.s_1506
    | 16, _ => exact not_wins_transpose_iff (opp' := 2147484164) (defn' := 68853694464) (by decide) (by decide) S5.s_992
    | 17, _ => exact not_wins_transpose_iff (opp' := 2147485184) (defn' := 68853694464) (by decide) (by decide) S0.s_999
    | 18, _ => exact not_wins_transpose_iff (opp' := 2147746304) (defn' := 68853694464) (by decide) (by decide) S13.s_1007
    | 19, _ => exact not_wins_transpose_iff (opp' := 2214593024) (defn' := 68853694464) (by decide) (by decide) S11.s_1015
    | 20, _ => exact not_wins_transpose_iff (opp' := 19327353344) (defn' := 68853694464) (by decide) (by decide) S7.s_1061
    | 21, _ => exact not_wins_transpose_iff (opp' := 4400193995264) (defn' := 68853694464) (by decide) (by decide) S10.s_1217
    | 22, _ => exact not_wins_transpose_iff (opp' := 1125902054326784) (defn' := 68853694464) (by decide) (by decide) S5.s_1386
    | 23, _ => exact not_wins_transpose_iff (opp' := 288230378299195904) (defn' := 68853694464) (by decide) (by decide) S1.s_1511
    | 24, _ => exact not_wins_transpose_iff (opp' := 2147484168) (defn' := 68853694464) (by decide) (by decide) S13.s_993
    | 25, _ => exact not_wins_transpose_iff (opp' := 2147486208) (defn' := 68853694464) (by decide) (by decide) S5.s_1000
    | 26, _ => exact not_wins_transpose_iff (opp' := 2148008448) (defn' := 68853694464) (by decide) (by decide) S8.s_1008
    | 27, _ => cases hfree2
    | 28, _ => exact not_wins_transpose_iff (opp' := 36507222528) (defn' := 68853694464) (by decide) (by decide) S6.s_1074
    | 29, _ => exact not_wins_transpose_iff (opp' := 8798240506368) (defn' := 68853694464) (by decide) (by decide) S9.s_1229
    | 30, _ => exact not_wins_transpose_iff (opp' := 2251801961169408) (defn' := 68853694464) (by decide) (by decide) S7.s_1395
    | 31, _ => exact S11.s_1515
    | 32, _ => exact not_wins_transpose_iff (opp' := 2147484176) (defn' := 68853694464) (by decide) (by decide) S9.s_994
    | 33, _ => exact not_wins_transpose_iff (opp' := 2147488256) (defn' := 68853694464) (by decide) (by decide) S7.s_1001
    | 34, _ => exact not_wins_transpose_iff (opp' := 2148532736) (defn' := 68853694464) (by decide) (by decide) S9.s_1009
    | 35, _ => exact not_wins_transpose_iff (opp' := 2415919616) (defn' := 68853694464) (by decide) (by decide) S8.s_1016
    | 36, _ => cases hfree2
    | 37, _ => exact not_wins_transpose_iff (opp' := 17594333528576) (defn' := 68853694464) (by decide) (by decide) S7.s_1240
    | 38, _ => exact not_wins_transpose_iff (opp' := 4503601774854656) (defn' := 68853694464) (by decide) (by decide) S7.s_1403
    | 39, _ => exact S6.s_1516
    | 40, _ => exact not_wins_transpose_iff (opp' := 2147484192) (defn' := 68853694464) (by decide) (by decide) S3.s_995
    | 41, _ => exact not_wins_transpose_iff (opp' := 2147492352) (defn' := 68853694464) (by decide) (by decide) S13.s_1002
    | 42, _ => exact not_wins_transpose_iff (opp' := 2149581312) (defn' := 68853694464) (by decide) (by decide) S6.s_1010
    | 43, _ => exact not_wins_transpose_iff (opp' := 2684355072) (defn' := 68853694464) (by decide) (by decide) S0.s_1017
    | 44, _ => exact not_wins_transpose_iff (opp' := 139586437632) (defn' := 68853694464) (by decide) (by decide) S3.s_1104
    | 45, _ => exact not_wins_transpose_iff (opp' := 35186519572992) (defn' := 68853694464) (by decide) (by decide) S9.s_1267
    | 46, _ => exact not_wins_transpose_iff (opp' := 9007201402225152) (defn' := 68853694464) (by decide) (by decide) S3.s_1411
    | 47, _ => exact S15.s_1517
    | 48, _ => exact not_wins_transpose_iff (opp' := 2147484224) (defn' := 68853694464) (by decide) (by decide) S4.s_996
    | 49, _ => exact not_wins_transpose_iff (opp' := 2147500544) (defn' := 68853694464) (by decide) (by decide) S12.s_1003
    | 50, _ => exact not_wins_transpose_iff (opp' := 2151678464) (defn' := 68853694464) (by decide) (by decide) S11.s_1011
    | 51, _ => exact not_wins_transpose_iff (opp' := 3221225984) (defn' := 68853694464) (by decide) (by decide) S5.s_1018
    | 52, _ => exact not_wins_transpose_iff (opp' := 277025391104) (defn' := 68853694464) (by decide) (by decide) S2.s_1138
    | 53, _ => exact not_wins_transpose_iff (opp' := 70370891661824) (defn' := 68853694464) (by decide) (by decide) S5.s_1300
    | 54, _ => exact not_wins_transpose_iff (opp' := 18014400656966144) (defn' := 68853694464) (by decide) (by decide) S2.s_1438
    | 55, _ => exact S1.s_1518
    | 56, _ => exact not_wins_transpose_iff (opp' := 2147484288) (defn' := 68853694464) (by decide) (by decide) S14.s_997
    | 57, _ => exact not_wins_transpose_iff (opp' := 2147516928) (defn' := 68853694464) (by decide) (by decide) S10.s_1004
    | 58, _ => exact not_wins_transpose_iff (opp' := 2155872768) (defn' := 68853694464) (by decide) (by decide) S3.s_1012
    | 59, _ => cases hfree2
    | 60, _ => exact not_wins_transpose_iff (opp' := 551903298048) (defn' := 68853694464) (by decide) (by decide) S0.s_1173
    | 61, _ => exact not_wins_transpose_iff (opp' := 140739635839488) (defn' := 68853694464) (by decide) (by decide) S6.s_1343
    | 62, _ => exact not_wins_transpose_iff (opp' := 36028799166448128) (defn' := 68853694464) (by decide) (by decide) S0.s_1474
    | 63, _ => exact not_wins_transpose_iff (opp' := 9223372039002259968) (defn' := 68853694464) (by decide) (by decide) S11.s_1548
    | b2 + 64, hb2 => omega
  | 60, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) rfl (of_decide_eq_true rfl) rfl rfl
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => exact not_wins_transpose_iff (opp' := 549755814401) (defn' := 68853694464) (by decide) (by decide) S1.s_1144
    | 1, _ => exact not_wins_transpose_iff (opp' := 549755814656) (defn' := 68853694464) (by decide) (by decide) S13.s_1152
    | 2, _ => exact not_wins_transpose_iff (opp' := 549755879936) (defn' := 68853694464) (by decide) (by decide) S11.s_1159
    | 3, _ => exact not_wins_transpose_iff (opp' := 549772591616) (defn' := 68853694464) (by decide) (by decide) S6.s_1167
    | 4, _ => exact not_wins_transpose_iff (opp' := 554050781696) (defn' := 68853694464) (by decide) (by decide) S4.s_1174
    | 5, _ => exact not_wins_transpose_iff (opp' := 1649267442176) (defn' := 68853694464) (by decide) (by decide) S0.s_1194
    | 6, _ => exact not_wins_transpose_iff (opp' := 282024732525056) (defn' := 68853694464) (by decide) (by decide) S9.s_1367
    | 7, _ => exact not_wins_transpose_iff (opp' := 72058143793742336) (defn' := 68853694464) (by decide) (by decide) S4.s_1501
    | 8, _ => exact not_wins_transpose_iff (opp' := 549755814402) (defn' := 68853694464) (by decide) (by decide) S7.s_1145
    | 9, _ => cases hfree2
    | 10, _ => exact not_wins_transpose_iff (opp' := 549755945472) (defn' := 68853694464) (by decide) (by decide) S9.s_1160
    | 11, _ => exact not_wins_transpose_iff (opp' := 549789368832) (defn' := 68853694464) (by decide) (by decide) S8.s_1168
    | 12, _ => exact not_wins_transpose_iff (opp' := 558345748992) (defn' := 68853694464) (by decide) (by decide) S6.s_1175
    | 13, _ => exact not_wins_transpose_iff (opp' := 2748779069952) (defn' := 68853694464) (by decide) (by decide) S11.s_1207
    | 14, _ => exact not_wins_transpose_iff (opp' := 563499709235712) (defn' := 68853694464) (by decide) (by decide) S10.s_1378
    | 15, _ => exact not_wins_transpose_iff (opp' := 144115737831670272) (defn' := 68853694464) (by decide) (by decide) S3.s_1507
    | 16, _ => exact not_wins_transpose_iff (opp' := 549755814404) (defn' := 68853694464) (by decide) (by decide) S8.s_1146
    | 17, _ => exact not_wins_transpose_iff (opp' := 549755815424) (defn' := 68853694464) (by decide) (by decide) S7.s_1153
    | 18, _ => exact not_wins_transpose_iff (opp' := 549756076544) (defn' := 68853694464) (by decide) (by decide) S0.s_1161
    | 19, _ => exact not_wins_transpose_iff (opp' := 549822923264) (defn' := 68853694464) (by decide) (by decide) S11.s_1169
    | 20, _ => exact not_wins_transpose_iff (opp' := 566935683584) (defn' := 68853694464) (by decide) (by decide) S6.s_1176
    | 21, _ => exact not_wins_transpose_iff (opp' := 4947802325504) (defn' := 68853694464) (by decide) (by decide) S10.s_1220
    | 22, _ => exact not_wins_transpose_iff (opp' := 1126449662657024) (defn' := 68853694464) (by decide) (by decide) S1.s_1388
    | 23, _ => exact not_wins_transpose_iff (opp' := 288230925907526144) (defn' := 68853694464) (by decide) (by decide) S4.s_1512
    | 24, _ => exact not_wins_transpose_iff (opp' := 549755814408) (defn' := 68853694464) (by decide) (by decide) S12.s_1147
    | 25, _ => exact not_wins_transpose_iff (opp' := 549755816448) (defn' := 68853694464) (by decide) (by decide) S12.s_1154
    | 26, _ => exact not_wins_transpose_iff (opp' := 549756338688) (defn' := 68853694464) (by decide) (by decide) S14.s_1162
    | 27, _ => cases hfree2
    | 28, _ => exact not_wins_transpose_iff (opp' := 584115552768) (defn' := 68853694464) (by decide) (by decide) S1.s_1177
    | 29, _ => exact not_wins_transpose_iff (opp' := 9345848836608) (defn' := 68853694464) (by decide) (by decide) S8.s_1232
    | 30, _ => exact not_wins_transpose_iff (opp' := 2252349569499648) (defn' := 68853694464) (by decide) (by decide) S15.s_1397
    | 31, _ => exact not_wins_transpose_iff (opp' := 576461302059237888) (defn' := 68853694464) (by decide) (by decide) S6.s_1516
    | 32, _ => exact not_wins_transpose_iff (opp' := 549755814416) (defn' := 68853694464) (by decide) (by decide) S15.s_1148
    | 33, _ => exact not_wins_transpose_iff (opp' := 549755818496) (defn' := 68853694464) (by decide) (by decide) S6.s_1155
    | 34, _ => exact not_wins_transpose_iff (opp' := 549756862976) (defn' := 68853694464) (by decide) (by decide) S13.s_1163
    | 35, _ => exact not_wins_transpose_iff (opp' := 550024249856) (defn' := 68853694464) (by decide) (by decide) S2.s_1170
    | 36, _ => cases hfree2
    | 37, _ => exact not_wins_transpose_iff (opp' := 18141941858816) (defn' := 68853694464) (by decide) (by decide) S8.s_1243
    | 38, _ => exact not_wins_transpose_iff (opp' := 4504149383184896) (defn' := 68853694464) (by decide) (by decide) S7.s_1405
    | 39, _ => exact S6.s_1519
    | 40, _ => exact not_wins_transpose_iff (opp' := 549755814432) (defn' := 68853694464) (by decide) (by decide) S7.s_1149
    | 41, _ => exact not_wins_transpose_iff (opp' := 549755822592) (defn' := 68853694464) (by decide) (by decide) S3.s_1156
    | 42, _ => exact not_wins_transpose_iff (opp' := 549757911552) (defn' := 68853694464) (by decide) (by decide) S15.s_1164
    | 43, _ => exact not_wins_transpose_iff (opp' := 550292685312) (defn' := 68853694464) (by decide) (by decide) S5.s_1171
    | 44, _ => exact not_wins_transpose_iff (opp' := 687194767872) (defn' := 68853694464) (by decide) (by decide) S4.s_1178
    | 45, _ => exact not_wins_transpose_iff (opp' := 35734127903232) (defn' := 68853694464) (by decide) (by decide) S5.s_1270
    | 46, _ => exact not_wins_transpose_iff (opp' := 9007749010555392) (defn' := 68853694464) (by decide) (by decide) S6.s_1412
    | 47, _ => exact S13.s_1520
    | 48, _ => exact not_wins_transpose_iff (opp' := 549755814464) (defn' := 68853694464) (by decide) (by decide) S14.s_1150
    | 49, _ => exact not_wins_transpose_iff (opp' := 549755830784) (defn' := 68853694464) (by decide) (by decide) S12.s_1157
    | 50, _ => exact not_wins_transpose_iff (opp' := 549760008704) (defn' := 68853694464) (by decide) (by decide) S0.s_1165
    | 51, _ => exact not_wins_transpose_iff (opp' := 550829556224) (defn' := 68853694464) (by decide) (by decide) S3.s_1172
    | 52, _ => exact not_wins_transpose_iff (opp' := 824633721344) (defn' := 68853694464) (by decide) (by decide) S15.s_1179
    | 53, _ => exact not_wins_transpose_iff (opp' := 70918499992064) (defn' := 68853694464) (by decide) (by decide) S14.s_1307
    | 54, _ => exact not_wins_transpose_iff (opp' := 18014948265296384) (defn' := 68853694464) (by decide) (by decide) S1.s_1441
    | 55, _ => exact S14.s_1521
    | 56, _ => exact not_wins_transpose_iff (opp' := 549755814528) (defn' := 68853694464) (by decide) (by decide) S0.s_1151
    | 57, _ => exact not_wins_transpose_iff (opp' := 549755847168) (defn' := 68853694464) (by decide) (by decide) S6.s_1158
    | 58, _ => exact not_wins_transpose_iff (opp' := 549764203008) (defn' := 68853694464) (by decide) (by decide) S14.s_1166
    | 59, _ => exact not_wins_transpose_iff (opp' := 551903298048) (defn' := 68853694464) (by decide) (by decide) S0.s_1173
    | 60, _ => cases hfree2
    | 61, _ => exact not_wins_transpose_iff (opp' := 141287244169728) (defn' := 68853694464) (by decide) (by decide) S13.s_1350
    | 62, _ => exact not_wins_transpose_iff (opp' := 36029346774778368) (defn' := 68853694464) (by decide) (by decide) S13.s_1481
    | 63, _ => exact not_wins_transpose_iff (opp' := 9223372586610590208) (defn' := 68853694464) (by decide) (by decide) S0.s_1551
    | b2 + 64, hb2 => omega
  | 61, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) rfl (of_decide_eq_true rfl) rfl rfl
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => exact not_wins_transpose_iff (opp' := 140737488355841) (defn' := 68853694464) (by decide) (by decide) S3.s_1314
    | 1, _ => exact not_wins_transpose_iff (opp' := 140737488356096) (defn' := 68853694464) (by decide) (by decide) S7.s_1322
    | 2, _ => exact not_wins_transpose_iff (opp' := 140737488421376) (defn' := 68853694464) (by decide) (by decide) S13.s_1329
    | 3, _ => exact not_wins_transpose_iff (opp' := 140737505133056) (defn' := 68853694464) (by decide) (by decide) S15.s_1337
    | 4, _ => exact not_wins_transpose_iff (opp' := 140741783323136) (defn' := 68853694464) (by decide) (by decide) S12.s_1344
    | 5, _ => exact not_wins_transpose_iff (opp' := 141836999983616) (defn' := 68853694464) (by decide) (by decide) S11.s_1351
    | 6, _ => exact not_wins_transpose_iff (opp' := 422212465066496) (defn' := 68853694464) (by decide) (by decide) S8.s_1369
    | 7, _ => exact not_wins_transpose_iff (opp' := 72198331526283776) (defn' := 68853694464) (by decide) (by decide) S15.s_1502
    | 8, _ => exact not_wins_transpose_iff (opp' := 140737488355842) (defn' := 68853694464) (by decide) (by decide) S9.s_1315
    | 9, _ => cases hfree2
    | 10, _ => exact not_wins_transpose_iff (opp' := 140737488486912) (defn' := 68853694464) (by decide) (by decide) S1.s_1330
    | 11, _ => exact not_wins_transpose_iff (opp' := 140737521910272) (defn' := 68853694464) (by decide) (by decide) S6.s_1338
    | 12, _ => exact not_wins_transpose_iff (opp' := 140746078290432) (defn' := 68853694464) (by decide) (by decide) S15.s_1345
    | 13, _ => exact not_wins_transpose_iff (opp' := 142936511611392) (defn' := 68853694464) (by decide) (by decide) S6.s_1352
    | 14, _ => exact not_wins_transpose_iff (opp' := 703687441777152) (defn' := 68853694464) (by decide) (by decide) S11.s_1380
    | 15, _ => exact not_wins_transpose_iff (opp' := 144255925564211712) (defn' := 68853694464) (by decide) (by decide) S12.s_1508
    | 16, _ => exact not_wins_transpose_iff (opp' := 140737488355844) (defn' := 68853694464) (by decide) (by decide) S5.s_1316
    | 17, _ => exact not_wins_transpose_iff (opp' := 140737488356864) (defn' := 68853694464) (by decide) (by decide) S6.s_1323
    | 18, _ => exact not_wins_transpose_iff (opp' := 140737488617984) (defn' := 68853694464) (by decide) (by decide) S0.s_1331
    | 19, _ => exact not_wins_transpose_iff (opp' := 140737555464704) (defn' := 68853694464) (by decide) (by decide) S8.s_1339
    | 20, _ => exact not_wins_transpose_iff (opp' := 140754668225024) (defn' := 68853694464) (by decide) (by decide) S13.s_1346
    | 21, _ => exact not_wins_transpose_iff (opp' := 145135534866944) (defn' := 68853694464) (by decide) (by decide) S12.s_1353
    | 22, _ => exact not_wins_transpose_iff (opp' := 1266637395198464) (defn' := 68853694464) (by decide) (by decide) S4.s_1390
    | 23, _ => exact not_wins_transpose_iff (opp' := 288371113640067584) (defn' := 68853694464) (by decide) (by decide) S4.s_1513
    | 24, _ => exact not_wins_transpose_iff (opp' := 140737488355848) (defn' := 68853694464) (by decide) (by decide) S8.s_1317
    | 25, _ => exact not_wins_transpose_iff (opp' := 140737488357888) (defn' := 68853694464) (by decide) (by decide) S15.s_1324
    | 26, _ => exact not_wins_transpose_iff (opp' := 140737488880128) (defn' := 68853694464) (by decide) (by decide) S8.s_1332
    | 27, _ => cases hfree2
    | 28, _ => exact not_wins_transpose_iff (opp' := 140771848094208) (defn' := 68853694464) (by decide) (by decide) S3.s_1347
    | 29, _ => exact not_wins_transpose_iff (opp' := 149533581378048) (defn' := 68853694464) (by decide) (by decide) S11.s_1354
    | 30, _ => exact not_wins_transpose_iff (opp' := 2392537302041088) (defn' := 68853694464) (by decide) (by decide) S13.s_1399
    | 31, _ => exact not_wins_transpose_iff (opp' := 576601489791779328) (defn' := 68853694464) (by decide) (by decide) S15.s_1517
    | 32, _ => exact not_wins_transpose_iff (opp' := 140737488355856) (defn' := 68853694464) (by decide) (by decide) S13.s_1318
    | 33, _ => exact not_wins_transpose_iff (opp' := 140737488359936) (defn' := 68853694464) (by decide) (by decide) S8.s_1325
    | 34, _ => exact not_wins_transpose_iff (opp' := 140737489404416) (defn' := 68853694464) (by decide) (by decide) S7.s_1333
    | 35, _ => exact not_wins_transpose_iff (opp' := 140737756791296) (defn' := 68853694464) (by decide) (by decide) S4.s_1340
    | 36, _ => cases hfree2
    | 37, _ => exact not_wins_transpose_iff (opp' := 158329674400256) (defn' := 68853694464) (by decide) (by decide) S0.s_1355
    | 38, _ => exact not_wins_transpose_iff (opp' := 4644337115726336) (defn' := 68853694464) (by decide) (by decide) S14.s_1407
    | 39, _ => exact not_wins_transpose_iff (opp' := 1153062242095202816) (defn' := 68853694464) (by decide) (by decide) S13.s_1520
    | 40, _ => exact not_wins_transpose_iff (opp' := 140737488355872) (defn' := 68853694464) (by decide) (by decide) S2.s_1319
    | 41, _ => exact not_wins_transpose_iff (opp' := 140737488364032) (defn' := 68853694464) (by decide) (by decide) S5.s_1326
    | 42, _ => exact not_wins_transpose_iff (opp' := 140737490452992) (defn' := 68853694464) (by decide) (by decide) S1.s_1334
    | 43, _ => exact not_wins_transpose_iff (opp' := 140738025226752) (defn' := 68853694464) (by decide) (by decide) S6.s_1341
    | 44, _ => exact not_wins_transpose_iff (opp' := 140874927309312) (defn' := 68853694464) (by decide) (by decide) S12.s_1348
    | 45, _ => exact not_wins_transpose_iff (opp' := 175921860444672) (defn' := 68853694464) (by decide) (by decide) S5.s_1356
    | 46, _ => exact not_wins_transpose_iff (opp' := 9147936743096832) (defn' := 68853694464) (by decide) (by decide) S5.s_1414
    | 47, _ => exact S10.s_1522
    | 48, _ => exact not_wins_transpose_iff (opp' := 140737488355904) (defn' := 68853694464) (by decide) (by decide) S13.s_1320
    | 49, _ => exact not_wins_transpose_iff (opp' := 140737488372224) (defn' := 68853694464) (by decide) (by decide) S3.s_1327
    | 50, _ => exact not_wins_transpose_iff (opp' := 140737492550144) (defn' := 68853694464) (by decide) (by decide) S0.s_1335
    | 51, _ => exact not_wins_transpose_iff (opp' := 140738562097664) (defn' := 68853694464) (by decide) (by decide) S14.s_1342
    | 52, _ => exact not_wins_transpose_iff (opp' := 141012366262784) (defn' := 68853694464) (by decide) (by decide) S14.s_1349
    | 53, _ => exact not_wins_transpose_iff (opp' := 211106232533504) (defn' := 68853694464) (by decide) (by decide) S15.s_1357
    | 54, _ => exact not_wins_transpose_iff (opp' := 18155135997837824) (defn' := 68853694464) (by decide) (by decide) S5.s_1444
    | 55, _ => exact S14.s_1523
    | 56, _ => exact not_wins_transpose_iff (opp' := 140737488355968) (defn' := 68853694464) (by decide) (by decide) S4.s_1321
    | 57, _ => exact not_wins_transpose_iff (opp' := 140737488388608) (defn' := 68853694464) (by decide) (by decide) S2.s_1328
    | 58, _ => exact not_wins_transpose_iff (opp' := 140737496744448) (defn' := 68853694464) (by decide) (by decide) S7.s_1336
    | 59, _ => exact not_wins_transpose_iff (opp' := 140739635839488) (defn' := 68853694464) (by decide) (by decide) S6.s_1343
    | 60, _ => exact not_wins_transpose_iff (opp' := 141287244169728) (defn' := 68853694464) (by decide) (by decide) S13.s_1350
    | 61, _ => cases hfree2
    | 62, _ => exact not_wins_transpose_iff (opp' := 36169534507319808) (defn' := 68853694464) (by decide) (by decide) S5.s_1489
    | 63, _ => exact not_wins_transpose_iff (opp' := 9223512774343131648) (defn' := 68853694464) (by decide) (by decide) S7.s_1554
    | b2 + 64, hb2 => omega
  | 62, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) rfl (of_decide_eq_true rfl) rfl rfl
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => exact not_wins_transpose_iff (opp' := 36028797018964481) (defn' := 68853694464) (by decide) (by decide) S4.s_1445
    | 1, _ => exact not_wins_transpose_iff (opp' := 36028797018964736) (defn' := 68853694464) (by decide) (by decide) S15.s_1453
    | 2, _ => exact not_wins_transpose_iff (opp' := 36028797019030016) (defn' := 68853694464) (by decide) (by decide) S4.s_1460
    | 3, _ => exact not_wins_transpose_iff (opp' := 36028797035741696) (defn' := 68853694464) (by decide) (by decide) S5.s_1468
    | 4, _ => exact not_wins_transpose_iff (opp' := 36028801313931776) (defn' := 68853694464) (by decide) (by decide) S8.s_1475
    | 5, _ => exact not_wins_transpose_iff (opp' := 36029896530592256) (defn' := 68853694464) (by decide) (by decide) S6.s_1482
    | 6, _ => exact not_wins_transpose_iff (opp' := 36310271995675136) (defn' := 68853694464) (by decide) (by decide) S2.s_1490
    | 7, _ => exact not_wins_transpose_iff (opp' := 108086391056892416) (defn' := 68853694464) (by decide) (by decide) S5.s_1503
    | 8, _ => exact not_wins_transpose_iff (opp' := 36028797018964482) (defn' := 68853694464) (by decide) (by decide) S0.s_1446
    | 9, _ => cases hfree2
    | 10, _ => exact not_wins_transpose_iff (opp' := 36028797019095552) (defn' := 68853694464) (by decide) (by decide) S3.s_1461
    | 11, _ => exact not_wins_transpose_iff (opp' := 36028797052518912) (defn' := 68853694464) (by decide) (by decide) S9.s_1469
    | 12, _ => exact not_wins_transpose_iff (opp' := 36028805608899072) (defn' := 68853694464) (by decide) (by decide) S13.s_1476
    | 13, _ => exact not_wins_transpose_iff (opp' := 36030996042220032) (defn' := 68853694464) (by decide) (by decide) S14.s_1483
    | 14, _ => exact not_wins_transpose_iff (opp' := 36591746972385792) (defn' := 68853694464) (by decide) (by decide) S1.s_1491
    | 15, _ => exact not_wins_transpose_iff (opp' := 180143985094820352) (defn' := 68853694464) (by decide) (by decide) S5.s_1509
    | 16, _ => exact not_wins_transpose_iff (opp' := 36028797018964484) (defn' := 68853694464) (by decide) (by decide) S14.s_1447
    | 17, _ => exact not_wins_transpose_iff (opp' := 36028797018965504) (defn' := 68853694464) (by decide) (by decide) S1.s_1454
    | 18, _ => exact not_wins_transpose_iff (opp' := 36028797019226624) (defn' := 68853694464) (by decide) (by decide) S2.s_1462
    | 19, _ => exact not_wins_transpose_iff (opp' := 36028797086073344) (defn' := 68853694464) (by decide) (by decide) S9.s_1470
    | 20, _ => exact not_wins_transpose_iff (opp' := 36028814198833664) (defn' := 68853694464) (by decide) (by decide) S7.s_1477
    | 21, _ => exact not_wins_transpose_iff (opp' := 36033195065475584) (defn' := 68853694464) (by decide) (by decide) S5.s_1484
    | 22, _ => exact not_wins_transpose_iff (opp' := 37154696925807104) (defn' := 68853694464) (by decide) (by decide) S10.s_1492
    | 23, _ => exact not_wins_transpose_iff (opp' := 324259173170676224) (defn' := 68853694464) (by decide) (by decide) S3.s_1514
    | 24, _ => exact not_wins_transpose_iff (opp' := 36028797018964488) (defn' := 68853694464) (by decide) (by decide) S14.s_1448
    | 25, _ => exact not_wins_transpose_iff (opp' := 36028797018966528) (defn' := 68853694464) (by decide) (by decide) S9.s_1455
    | 26, _ => exact not_wins_transpose_iff (opp' := 36028797019488768) (defn' := 68853694464) (by decide) (by decide) S11.s_1463
    | 27, _ => cases hfree2
    | 28, _ => exact not_wins_transpose_iff (opp' := 36028831378702848) (defn' := 68853694464) (by decide) (by decide) S9.s_1478
    | 29, _ => exact not_wins_transpose_iff (opp' := 36037593111986688) (defn' := 68853694464) (by decide) (by decide) S7.s_1485
    | 30, _ => exact not_wins_transpose_iff (opp' := 38280596832649728) (defn' := 68853694464) (by decide) (by decide) S0.s_1493
    | 31, _ => exact not_wins_transpose_iff (opp' := 612489549322387968) (defn' := 68853694464) (by decide) (by decide) S1.s_1518
    | 32, _ => exact not_wins_transpose_iff (opp' := 36028797018964496) (defn' := 68853694464) (by decide) (by decide) S13.s_1449
    | 33, _ => exact not_wins_transpose_iff (opp' := 36028797018968576) (defn' := 68853694464) (by decide) (by decide) S1.s_1456
    | 34, _ => exact not_wins_transpose_iff (opp' := 36028797020013056) (defn' := 68853694464) (by decide) (by decide) S1.s_1464
    | 35, _ => exact not_wins_transpose_iff (opp' := 36028797287399936) (defn' := 68853694464) (by decide) (by decide) S3.s_1471
    | 36, _ => cases hfree2
    | 37, _ => exact not_wins_transpose_iff (opp' := 36046389205008896) (defn' := 68853694464) (by decide) (by decide) S6.s_1486
    | 38, _ => exact not_wins_transpose_iff (opp' := 40532396646334976) (defn' := 68853694464) (by decide) (by decide) S14.s_1494
    | 39, _ => exact not_wins_transpose_iff (opp' := 1188950301625811456) (defn' := 68853694464) (by decide) (by decide) S14.s_1521
    | 40, _ => exact not_wins_transpose_iff (opp' := 36028797018964512) (defn' := 68853694464) (by decide) (by decide) S13.s_1450
    | 41, _ => exact not_wins_transpose_iff (opp' := 36028797018972672) (defn' := 68853694464) (by decide) (by decide) S12.s_1457
    | 42, _ => exact not_wins_transpose_iff (opp' := 36028797021061632) (defn' := 68853694464) (by decide) (by decide) S10.s_1465
    | 43, _ => exact not_wins_transpose_iff (opp' := 36028797555835392) (defn' := 68853694464) (by decide) (by decide) S1.s_1472
    | 44, _ => exact not_wins_transpose_iff (opp' := 36028934457917952) (defn' := 68853694464) (by decide) (by decide) S2.s_1479
    | 45, _ => exact not_wins_transpose_iff (opp' := 36063981391053312) (defn' := 68853694464) (by decide) (by decide) S4.s_1487
    | 46, _ => exact not_wins_transpose_iff (opp' := 45035996273705472) (defn' := 68853694464) (by decide) (by decide) S13.s_1495
    | 47, _ => exact not_wins_transpose_iff (opp' := 2341871806232658432) (defn' := 68853694464) (by decide) (by decide) S14.s_1523
    | 48, _ => exact not_wins_transpose_iff (opp' := 36028797018964544) (defn' := 68853694464) (by decide) (by decide) S7.s_1451
    | 49, _ => exact not_wins_transpose_iff (opp' := 36028797018980864) (defn' := 68853694464) (by decide) (by decide) S15.s_1458
    | 50, _ => exact not_wins_transpose_iff (opp' := 36028797023158784) (defn' := 68853694464) (by decide) (by decide) S11.s_1466
    | 51, _ => exact not_wins_transpose_iff (opp' := 36028798092706304) (defn' := 68853694464) (by decide) (by decide) S14.s_1473
    | 52, _ => exact not_wins_transpose_iff (opp' := 36029071896871424) (defn' := 68853694464) (by decide) (by decide) S1.s_1480
    | 53, _ => exact not_wins_transpose_iff (opp' := 36099165763142144) (defn' := 68853694464) (by decide) (by decide) S3.s_1488
    | 54, _ => exact not_wins_transpose_iff (opp' := 54043195528446464) (defn' := 68853694464) (by decide) (by decide) S14.s_1496
    | 55, _ => exact S8.s_1524
    | 56, _ => exact not_wins_transpose_iff (opp' := 36028797018964608) (defn' := 68853694464) (by decide) (by decide) S12.s_1452
    | 57, _ => exact not_wins_transpose_iff (opp' := 36028797018997248) (defn' := 68853694464) (by decide) (by decide) S4.s_1459
    | 58, _ => exact not_wins_transpose_iff (opp' := 36028797027353088) (defn' := 68853694464) (by decide) (by decide) S3.s_1467
    | 59, _ => exact not_wins_transpose_iff (opp' := 36028799166448128) (defn' := 68853694464) (by decide) (by decide) S0.s_1474
    | 60, _ => exact not_wins_transpose_iff (opp' := 36029346774778368) (defn' := 68853694464) (by decide) (by decide) S13.s_1481
    | 61, _ => exact not_wins_transpose_iff (opp' := 36169534507319808) (defn' := 68853694464) (by decide) (by decide) S5.s_1489
    | 62, _ => cases hfree2
    | 63, _ => exact not_wins_transpose_iff (opp' := 9259400833873740288) (defn' := 68853694464) (by decide) (by decide) S14.s_1556
    | b2 + 64, hb2 => omega
  | 63, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) rfl (of_decide_eq_true rfl) rfl rfl
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => exact S3.s_1525
    | 1, _ => exact S12.s_1526
    | 2, _ => exact S0.s_1527
    | 3, _ => exact S10.s_1528
    | 4, _ => exact S11.s_1529
    | 5, _ => exact S10.s_1530
    | 6, _ => exact S2.s_1531
    | 7, _ => exact S9.s_1532
    | 8, _ => exact not_wins_transpose_iff (opp' := 9223372036854776322) (defn' := 68853694464) (by decide) (by decide) S12.s_1526
    | 9, _ => cases hfree2
    | 10, _ => exact S8.s_1533
    | 11, _ => exact S8.s_1534
    | 12, _ => exact S4.s_1535
    | 13, _ => exact S2.s_1536
    | 14, _ => exact S1.s_1537
    | 15, _ => exact S12.s_1538
    | 16, _ => exact not_wins_transpose_iff (opp' := 9223372036854776324) (defn' := 68853694464) (by decide) (by decide) S0.s_1527
    | 17, _ => exact not_wins_transpose_iff (opp' := 9223372036854777344) (defn' := 68853694464) (by decide) (by decide) S8.s_1533
    | 18, _ => exact S14.s_1539
    | 19, _ => exact S9.s_1540
    | 20, _ => exact S7.s_1541
    | 21, _ => exact S6.s_1542
    | 22, _ => exact S5.s_1543
    | 23, _ => exact S15.s_1544
    | 24, _ => exact not_wins_transpose_iff (opp' := 9223372036854776328) (defn' := 68853694464) (by decide) (by decide) S10.s_1528
    | 25, _ => exact not_wins_transpose_iff (opp' := 9223372036854778368) (defn' := 68853694464) (by decide) (by decide) S8.s_1534
    | 26, _ => exact not_wins_transpose_iff (opp' := 9223372036855300608) (defn' := 68853694464) (by decide) (by decide) S9.s_1540
    | 27, _ => cases hfree2
    | 28, _ => exact S8.s_1545
    | 29, _ => exact S13.s_1546
    | 30, _ => exact S12.s_1547
    | 31, _ => exact S11.s_1548
    | 32, _ => exact not_wins_transpose_iff (opp' := 9223372036854776336) (defn' := 68853694464) (by decide) (by decide) S11.s_1529
    | 33, _ => exact not_wins_transpose_iff (opp' := 9223372036854780416) (defn' := 68853694464) (by decide) (by decide) S4.s_1535
    | 34, _ => exact not_wins_transpose_iff (opp' := 9223372036855824896) (defn' := 68853694464) (by decide) (by decide) S7.s_1541
    | 35, _ => exact not_wins_transpose_iff (opp' := 9223372037123211776) (defn' := 68853694464) (by decide) (by decide) S8.s_1545
    | 36, _ => cases hfree2
    | 37, _ => exact S11.s_1549
    | 38, _ => exact S10.s_1550
    | 39, _ => exact S0.s_1551
    | 40, _ => exact not_wins_transpose_iff (opp' := 9223372036854776352) (defn' := 68853694464) (by decide) (by decide) S10.s_1530
    | 41, _ => exact not_wins_transpose_iff (opp' := 9223372036854784512) (defn' := 68853694464) (by decide) (by decide) S2.s_1536
    | 42, _ => exact not_wins_transpose_iff (opp' := 9223372036856873472) (defn' := 68853694464) (by decide) (by decide) S6.s_1542
    | 43, _ => exact not_wins_transpose_iff (opp' := 9223372037391647232) (defn' := 68853694464) (by decide) (by decide) S13.s_1546
    | 44, _ => exact not_wins_transpose_iff (opp' := 9223372174293729792) (defn' := 68853694464) (by decide) (by decide) S11.s_1549
    | 45, _ => exact S13.s_1552
    | 46, _ => exact S1.s_1553
    | 47, _ => exact S7.s_1554
    | 48, _ => exact not_wins_transpose_iff (opp' := 9223372036854776384) (defn' := 68853694464) (by decide) (by decide) S2.s_1531
    | 49, _ => exact not_wins_transpose_iff (opp' := 9223372036854792704) (defn' := 68853694464) (by decide) (by decide) S1.s_1537
    | 50, _ => exact not_wins_transpose_iff (opp' := 9223372036858970624) (defn' := 68853694464) (by decide) (by decide) S5.s_1543
    | 51, _ => exact not_wins_transpose_iff (opp' := 9223372037928518144) (defn' := 68853694464) (by decide) (by decide) S12.s_1547
    | 52, _ => exact not_wins_transpose_iff (opp' := 9223372311732683264) (defn' := 68853694464) (by decide) (by decide) S10.s_1550
    | 53, _ => exact not_wins_transpose_iff (opp' := 9223442405598953984) (defn' := 68853694464) (by decide) (by decide) S1.s_1553
    | 54, _ => exact S7.s_1555
    | 55, _ => exact S14.s_1556
    | 56, _ => exact not_wins_transpose_iff (opp' := 9223372036854776448) (defn' := 68853694464) (by decide) (by decide) S9.s_1532
    | 57, _ => exact not_wins_transpose_iff (opp' := 9223372036854809088) (defn' := 68853694464) (by decide) (by decide) S12.s_1538
    | 58, _ => exact not_wins_transpose_iff (opp' := 9223372036863164928) (defn' := 68853694464) (by decide) (by decide) S15.s_1544
    | 59, _ => exact not_wins_transpose_iff (opp' := 9223372039002259968) (defn' := 68853694464) (by decide) (by decide) S11.s_1548
    | 60, _ => exact not_wins_transpose_iff (opp' := 9223372586610590208) (defn' := 68853694464) (by decide) (by decide) S0.s_1551
    | 61, _ => exact not_wins_transpose_iff (opp' := 9223512774343131648) (defn' := 68853694464) (by decide) (by decide) S7.s_1554
    | 62, _ => exact not_wins_transpose_iff (opp' := 9259400833873740288) (defn' := 68853694464) (by decide) (by decide) S14.s_1556
    | 63, _ => cases hfree2
    | b2 + 64, hb2 => omega
  | b1 + 64, hb1 => omega

end Wuziqi.EightByEightPure.W11
