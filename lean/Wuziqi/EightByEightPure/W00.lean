import Wuziqi.EightByEightPure.W00.S0
import Wuziqi.EightByEightPure.W00.S1
import Wuziqi.EightByEightPure.W00.S2
import Wuziqi.EightByEightPure.W00.S3
import Wuziqi.EightByEightPure.W00.S4
import Wuziqi.EightByEightPure.W00.S5
import Wuziqi.EightByEightPure.W00.S6
import Wuziqi.EightByEightPure.W00.S7
import Wuziqi.EightByEightPure.W00.S8
import Wuziqi.EightByEightPure.W00.S9
import Wuziqi.EightByEightPure.W00.S10
import Wuziqi.EightByEightPure.W00.S11
import Wuziqi.EightByEightPure.W00.S12
import Wuziqi.EightByEightPure.W00.S13
import Wuziqi.EightByEightPure.W00.S14
import Wuziqi.EightByEightPure.W00.S15

namespace Wuziqi.EightByEightPure.W00
open Wuziqi.BitCert8Nat
set_option maxHeartbeats 16000000

theorem not_blackWin : ¬ BlackWin 8 (0, 0) := by
  apply not_blackWin_of_bit (i := 0) (by decide)
  apply step_sound lineMasks8Lit_eq (d := 27) (by rfl) (by decide) (by rfl) (by rfl)
  intro b1 hb1 hfree1
  match b1, hb1 with
  | 0, _ => cases hfree1
  | 1, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) (by rfl) (by decide) (by rfl) (by rfl)
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => cases hfree2
    | 1, _ => cases hfree2
    | 2, _ => exact S12.s_60
    | 3, _ => exact S13.s_61
    | 4, _ => exact S15.s_63
    | 5, _ => exact S2.s_66
    | 6, _ => exact S6.s_70
    | 7, _ => exact S11.s_75
    | 8, _ => exact S1.s_81
    | 9, _ => exact S8.s_88
    | 10, _ => exact S15.s_95
    | 11, _ => exact S8.s_104
    | 12, _ => exact S2.s_114
    | 13, _ => exact S13.s_125
    | 14, _ => exact S9.s_137
    | 15, _ => exact S6.s_150
    | 16, _ => exact not_wins_transpose_iff (opp' := 261) (defn' := 68853694464) (by decide) (by decide) S2.s_82
    | 17, _ => exact not_wins_transpose_iff (opp' := 1281) (defn' := 68853694464) (by decide) (by decide) S6.s_102
    | 18, _ => exact S11.s_187
    | 19, _ => exact S9.s_201
    | 20, _ => exact S11.s_219
    | 21, _ => exact S14.s_238
    | 22, _ => exact S2.s_258
    | 23, _ => exact S7.s_279
    | 24, _ => exact not_wins_transpose_iff (opp' := 265) (defn' := 68853694464) (by decide) (by decide) S3.s_83
    | 25, _ => exact not_wins_transpose_iff (opp' := 2305) (defn' := 68853694464) (by decide) (by decide) S15.s_111
    | 26, _ => exact not_wins_transpose_iff (opp' := 524545) (defn' := 68853694464) (by decide) (by decide) S0.s_208
    | 27, _ => cases hfree2
    | 28, _ => exact S7.s_343
    | 29, _ => exact S1.s_369
    | 30, _ => exact S12.s_396
    | 31, _ => exact S8.s_424
    | 32, _ => exact not_wins_transpose_iff (opp' := 273) (defn' := 68853694464) (by decide) (by decide) S4.s_84
    | 33, _ => exact not_wins_transpose_iff (opp' := 4353) (defn' := 68853694464) (by decide) (by decide) S9.s_121
    | 34, _ => exact not_wins_transpose_iff (opp' := 1048833) (defn' := 68853694464) (by decide) (by decide) S2.s_226
    | 35, _ => exact not_wins_transpose_iff (opp' := 268435713) (defn' := 68853694464) (by decide) (by decide) S14.s_350
    | 36, _ => cases hfree2
    | 37, _ => exact S15.s_511
    | 38, _ => exact S1.s_545
    | 39, _ => exact S4.s_580
    | 40, _ => exact not_wins_transpose_iff (opp' := 289) (defn' := 68853694464) (by decide) (by decide) S5.s_85
    | 41, _ => exact not_wins_transpose_iff (opp' := 8449) (defn' := 68853694464) (by decide) (by decide) S4.s_132
    | 42, _ => exact not_wins_transpose_iff (opp' := 2097409) (defn' := 68853694464) (by decide) (by decide) S5.s_245
    | 43, _ => exact not_wins_transpose_iff (opp' := 536871169) (defn' := 68853694464) (by decide) (by decide) S8.s_376
    | 44, _ => exact not_wins_transpose_iff (opp' := 137438953729) (defn' := 68853694464) (by decide) (by decide) S6.s_518
    | 45, _ => exact S9.s_681
    | 46, _ => exact S4.s_708
    | 47, _ => exact S15.s_751
    | 48, _ => exact not_wins_transpose_iff (opp' := 321) (defn' := 68853694464) (by decide) (by decide) S6.s_86
    | 49, _ => exact not_wins_transpose_iff (opp' := 16641) (defn' := 68853694464) (by decide) (by decide) S0.s_144
    | 50, _ => exact not_wins_transpose_iff (opp' := 4194561) (defn' := 68853694464) (by decide) (by decide) S9.s_265
    | 51, _ => exact not_wins_transpose_iff (opp' := 1073742081) (defn' := 68853694464) (by decide) (by decide) S3.s_403
    | 52, _ => exact not_wins_transpose_iff (opp' := 274877907201) (defn' := 68853694464) (by decide) (by decide) S8.s_552
    | 53, _ => exact not_wins_transpose_iff (opp' := 70368744177921) (defn' := 68853694464) (by decide) (by decide) S11.s_715
    | 54, _ => exact S4.s_852
    | 55, _ => exact S2.s_882
    | 56, _ => exact not_wins_transpose_iff (opp' := 385) (defn' := 68853694464) (by decide) (by decide) S7.s_87
    | 57, _ => exact not_wins_transpose_iff (opp' := 33025) (defn' := 68853694464) (by decide) (by decide) S13.s_157
    | 58, _ => exact not_wins_transpose_iff (opp' := 8388865) (defn' := 68853694464) (by decide) (by decide) S14.s_286
    | 59, _ => exact not_wins_transpose_iff (opp' := 2147483905) (defn' := 68853694464) (by decide) (by decide) S15.s_431
    | 60, _ => exact not_wins_transpose_iff (opp' := 549755814145) (defn' := 68853694464) (by decide) (by decide) S11.s_587
    | 61, _ => exact not_wins_transpose_iff (opp' := 140737488355585) (defn' := 68853694464) (by decide) (by decide) S6.s_758
    | 62, _ => exact not_wins_transpose_iff (opp' := 36028797018964225) (defn' := 68853694464) (by decide) (by decide) S9.s_889
    | 63, _ => exact S2.s_962
    | b2 + 64, hb2 => omega
  | 2, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) (by rfl) (by decide) (by rfl) (by rfl)
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => cases hfree2
    | 1, _ => exact S12.s_60
    | 2, _ => cases hfree2
    | 3, _ => exact S14.s_62
    | 4, _ => exact S0.s_64
    | 5, _ => exact S3.s_67
    | 6, _ => exact S7.s_71
    | 7, _ => exact S12.s_76
    | 8, _ => exact S2.s_82
    | 9, _ => exact S9.s_89
    | 10, _ => exact S0.s_96
    | 11, _ => exact S9.s_105
    | 12, _ => exact S3.s_115
    | 13, _ => exact S14.s_126
    | 14, _ => exact S10.s_138
    | 15, _ => exact S7.s_151
    | 16, _ => exact S4.s_164
    | 17, _ => exact not_wins_transpose_iff (opp' := 66561) (defn' := 68853694464) (by decide) (by decide) S10.s_170
    | 18, _ => exact S12.s_188
    | 19, _ => exact S10.s_202
    | 20, _ => exact S12.s_220
    | 21, _ => exact S15.s_239
    | 22, _ => exact S3.s_259
    | 23, _ => exact S8.s_280
    | 24, _ => exact not_wins_transpose_iff (opp' := 65545) (defn' := 68853694464) (by decide) (by decide) S5.s_165
    | 25, _ => exact not_wins_transpose_iff (opp' := 67585) (defn' := 68853694464) (by decide) (by decide) S11.s_171
    | 26, _ => exact not_wins_transpose_iff (opp' := 589825) (defn' := 68853694464) (by decide) (by decide) S8.s_216
    | 27, _ => cases hfree2
    | 28, _ => exact S8.s_344
    | 29, _ => exact S2.s_370
    | 30, _ => exact S13.s_397
    | 31, _ => exact S9.s_425
    | 32, _ => exact not_wins_transpose_iff (opp' := 65553) (defn' := 68853694464) (by decide) (by decide) S6.s_166
    | 33, _ => exact not_wins_transpose_iff (opp' := 69633) (defn' := 68853694464) (by decide) (by decide) S12.s_172
    | 34, _ => exact not_wins_transpose_iff (opp' := 1114113) (defn' := 68853694464) (by decide) (by decide) S10.s_234
    | 35, _ => exact not_wins_transpose_iff (opp' := 268500993) (defn' := 68853694464) (by decide) (by decide) S6.s_358
    | 36, _ => cases hfree2
    | 37, _ => exact S0.s_512
    | 38, _ => exact S2.s_546
    | 39, _ => exact S5.s_581
    | 40, _ => exact not_wins_transpose_iff (opp' := 65569) (defn' := 68853694464) (by decide) (by decide) S7.s_167
    | 41, _ => exact not_wins_transpose_iff (opp' := 73729) (defn' := 68853694464) (by decide) (by decide) S13.s_173
    | 42, _ => exact not_wins_transpose_iff (opp' := 2162689) (defn' := 68853694464) (by decide) (by decide) S13.s_253
    | 43, _ => exact not_wins_transpose_iff (opp' := 536936449) (defn' := 68853694464) (by decide) (by decide) S0.s_384
    | 44, _ => exact not_wins_transpose_iff (opp' := 137439019009) (defn' := 68853694464) (by decide) (by decide) S14.s_526
    | 45, _ => exact S10.s_682
    | 46, _ => exact S5.s_709
    | 47, _ => exact S0.s_752
    | 48, _ => exact not_wins_transpose_iff (opp' := 65601) (defn' := 68853694464) (by decide) (by decide) S8.s_168
    | 49, _ => exact not_wins_transpose_iff (opp' := 81921) (defn' := 68853694464) (by decide) (by decide) S14.s_174
    | 50, _ => exact not_wins_transpose_iff (opp' := 4259841) (defn' := 68853694464) (by decide) (by decide) S1.s_273
    | 51, _ => exact not_wins_transpose_iff (opp' := 1073807361) (defn' := 68853694464) (by decide) (by decide) S11.s_411
    | 52, _ => exact not_wins_transpose_iff (opp' := 274877972481) (defn' := 68853694464) (by decide) (by decide) S0.s_560
    | 53, _ => exact not_wins_transpose_iff (opp' := 70368744243201) (defn' := 68853694464) (by decide) (by decide) S3.s_723
    | 54, _ => exact S5.s_853
    | 55, _ => exact S3.s_883
    | 56, _ => exact not_wins_transpose_iff (opp' := 65665) (defn' := 68853694464) (by decide) (by decide) S9.s_169
    | 57, _ => exact not_wins_transpose_iff (opp' := 98305) (defn' := 68853694464) (by decide) (by decide) S15.s_175
    | 58, _ => exact not_wins_transpose_iff (opp' := 8454145) (defn' := 68853694464) (by decide) (by decide) S6.s_294
    | 59, _ => exact not_wins_transpose_iff (opp' := 2147549185) (defn' := 68853694464) (by decide) (by decide) S7.s_439
    | 60, _ => exact not_wins_transpose_iff (opp' := 549755879425) (defn' := 68853694464) (by decide) (by decide) S3.s_595
    | 61, _ => exact not_wins_transpose_iff (opp' := 140737488420865) (defn' := 68853694464) (by decide) (by decide) S14.s_766
    | 62, _ => exact not_wins_transpose_iff (opp' := 36028797019029505) (defn' := 68853694464) (by decide) (by decide) S1.s_897
    | 63, _ => exact S3.s_963
    | b2 + 64, hb2 => omega
  | 3, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) (by rfl) (by decide) (by rfl) (by rfl)
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => cases hfree2
    | 1, _ => exact S13.s_61
    | 2, _ => exact S14.s_62
    | 3, _ => cases hfree2
    | 4, _ => exact S1.s_65
    | 5, _ => exact S4.s_68
    | 6, _ => exact S8.s_72
    | 7, _ => exact S13.s_77
    | 8, _ => exact S3.s_83
    | 9, _ => exact S10.s_90
    | 10, _ => exact S1.s_97
    | 11, _ => exact S10.s_106
    | 12, _ => exact S4.s_116
    | 13, _ => exact S15.s_127
    | 14, _ => exact S11.s_139
    | 15, _ => exact S8.s_152
    | 16, _ => exact S5.s_165
    | 17, _ => exact S0.s_176
    | 18, _ => exact S13.s_189
    | 19, _ => exact S11.s_203
    | 20, _ => exact S13.s_221
    | 21, _ => exact S0.s_240
    | 22, _ => exact S4.s_260
    | 23, _ => exact S9.s_281
    | 24, _ => exact S13.s_301
    | 25, _ => exact not_wins_transpose_iff (opp' := 16779265) (defn' := 68853694464) (by decide) (by decide) S2.s_306
    | 26, _ => exact not_wins_transpose_iff (opp' := 17301505) (defn' := 68853694464) (by decide) (by decide) S7.s_311
    | 27, _ => cases hfree2
    | 28, _ => exact S9.s_345
    | 29, _ => exact S3.s_371
    | 30, _ => exact S14.s_398
    | 31, _ => exact S10.s_426
    | 32, _ => exact not_wins_transpose_iff (opp' := 16777233) (defn' := 68853694464) (by decide) (by decide) S14.s_302
    | 33, _ => exact not_wins_transpose_iff (opp' := 16781313) (defn' := 68853694464) (by decide) (by decide) S3.s_307
    | 34, _ => exact not_wins_transpose_iff (opp' := 17825793) (defn' := 68853694464) (by decide) (by decide) S8.s_312
    | 35, _ => exact not_wins_transpose_iff (opp' := 285212673) (defn' := 68853694464) (by decide) (by decide) S14.s_366
    | 36, _ => cases hfree2
    | 37, _ => exact S1.s_513
    | 38, _ => exact S3.s_547
    | 39, _ => exact S6.s_582
    | 40, _ => exact not_wins_transpose_iff (opp' := 16777249) (defn' := 68853694464) (by decide) (by decide) S15.s_303
    | 41, _ => exact not_wins_transpose_iff (opp' := 16785409) (defn' := 68853694464) (by decide) (by decide) S4.s_308
    | 42, _ => exact not_wins_transpose_iff (opp' := 18874369) (defn' := 68853694464) (by decide) (by decide) S9.s_313
    | 43, _ => exact not_wins_transpose_iff (opp' := 553648129) (defn' := 68853694464) (by decide) (by decide) S8.s_392
    | 44, _ => exact not_wins_transpose_iff (opp' := 137455730689) (defn' := 68853694464) (by decide) (by decide) S6.s_534
    | 45, _ => exact S11.s_683
    | 46, _ => exact S6.s_710
    | 47, _ => exact S1.s_753
    | 48, _ => exact not_wins_transpose_iff (opp' := 16777281) (defn' := 68853694464) (by decide) (by decide) S0.s_304
    | 49, _ => exact not_wins_transpose_iff (opp' := 16793601) (defn' := 68853694464) (by decide) (by decide) S5.s_309
    | 50, _ => exact not_wins_transpose_iff (opp' := 20971521) (defn' := 68853694464) (by decide) (by decide) S10.s_314
    | 51, _ => exact not_wins_transpose_iff (opp' := 1090519041) (defn' := 68853694464) (by decide) (by decide) S3.s_419
    | 52, _ => exact not_wins_transpose_iff (opp' := 274894684161) (defn' := 68853694464) (by decide) (by decide) S8.s_568
    | 53, _ => exact not_wins_transpose_iff (opp' := 70368760954881) (defn' := 68853694464) (by decide) (by decide) S11.s_731
    | 54, _ => exact S6.s_854
    | 55, _ => exact S4.s_884
    | 56, _ => exact not_wins_transpose_iff (opp' := 16777345) (defn' := 68853694464) (by decide) (by decide) S1.s_305
    | 57, _ => exact not_wins_transpose_iff (opp' := 16809985) (defn' := 68853694464) (by decide) (by decide) S6.s_310
    | 58, _ => exact not_wins_transpose_iff (opp' := 25165825) (defn' := 68853694464) (by decide) (by decide) S11.s_315
    | 59, _ => exact not_wins_transpose_iff (opp' := 2164260865) (defn' := 68853694464) (by decide) (by decide) S15.s_447
    | 60, _ => exact not_wins_transpose_iff (opp' := 549772591105) (defn' := 68853694464) (by decide) (by decide) S11.s_603
    | 61, _ => exact not_wins_transpose_iff (opp' := 140737505132545) (defn' := 68853694464) (by decide) (by decide) S6.s_774
    | 62, _ => exact not_wins_transpose_iff (opp' := 36028797035741185) (defn' := 68853694464) (by decide) (by decide) S9.s_905
    | 63, _ => exact S4.s_964
    | b2 + 64, hb2 => omega
  | 4, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) (by rfl) (by decide) (by rfl) (by rfl)
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => cases hfree2
    | 1, _ => exact S15.s_63
    | 2, _ => exact S0.s_64
    | 3, _ => exact S1.s_65
    | 4, _ => cases hfree2
    | 5, _ => exact S5.s_69
    | 6, _ => exact S9.s_73
    | 7, _ => exact S14.s_78
    | 8, _ => exact S4.s_84
    | 9, _ => exact S11.s_91
    | 10, _ => exact S2.s_98
    | 11, _ => exact S11.s_107
    | 12, _ => exact S5.s_117
    | 13, _ => exact S0.s_128
    | 14, _ => exact S12.s_140
    | 15, _ => exact S9.s_153
    | 16, _ => exact S6.s_166
    | 17, _ => exact S1.s_177
    | 18, _ => exact S14.s_190
    | 19, _ => exact S12.s_204
    | 20, _ => exact S14.s_222
    | 21, _ => exact S1.s_241
    | 22, _ => exact S5.s_261
    | 23, _ => exact S10.s_282
    | 24, _ => exact S14.s_302
    | 25, _ => exact S12.s_316
    | 26, _ => exact S10.s_330
    | 27, _ => cases hfree2
    | 28, _ => exact S10.s_346
    | 29, _ => exact S4.s_372
    | 30, _ => exact S15.s_399
    | 31, _ => exact S11.s_427
    | 32, _ => exact S5.s_453
    | 33, _ => exact not_wins_transpose_iff (opp' := 4294971393) (defn' := 68853694464) (by decide) (by decide) S9.s_457
    | 34, _ => exact not_wins_transpose_iff (opp' := 4296015873) (defn' := 68853694464) (by decide) (by decide) S13.s_461
    | 35, _ => exact not_wins_transpose_iff (opp' := 4563402753) (defn' := 68853694464) (by decide) (by decide) S1.s_465
    | 36, _ => cases hfree2
    | 37, _ => exact S2.s_514
    | 38, _ => exact S4.s_548
    | 39, _ => exact S7.s_583
    | 40, _ => exact not_wins_transpose_iff (opp' := 4294967329) (defn' := 68853694464) (by decide) (by decide) S6.s_454
    | 41, _ => exact not_wins_transpose_iff (opp' := 4294975489) (defn' := 68853694464) (by decide) (by decide) S10.s_458
    | 42, _ => exact not_wins_transpose_iff (opp' := 4297064449) (defn' := 68853694464) (by decide) (by decide) S14.s_462
    | 43, _ => exact not_wins_transpose_iff (opp' := 4831838209) (defn' := 68853694464) (by decide) (by decide) S2.s_466
    | 44, _ => exact not_wins_transpose_iff (opp' := 141733920769) (defn' := 68853694464) (by decide) (by decide) S13.s_541
    | 45, _ => exact S12.s_684
    | 46, _ => exact S7.s_711
    | 47, _ => exact S2.s_754
    | 48, _ => exact not_wins_transpose_iff (opp' := 4294967361) (defn' := 68853694464) (by decide) (by decide) S7.s_455
    | 49, _ => exact not_wins_transpose_iff (opp' := 4294983681) (defn' := 68853694464) (by decide) (by decide) S11.s_459
    | 50, _ => exact not_wins_transpose_iff (opp' := 4299161601) (defn' := 68853694464) (by decide) (by decide) S15.s_463
    | 51, _ => exact not_wins_transpose_iff (opp' := 5368709121) (defn' := 68853694464) (by decide) (by decide) S3.s_467
    | 52, _ => exact not_wins_transpose_iff (opp' := 279172874241) (defn' := 68853694464) (by decide) (by decide) S15.s_575
    | 53, _ => exact not_wins_transpose_iff (opp' := 70373039144961) (defn' := 68853694464) (by decide) (by decide) S2.s_738
    | 54, _ => exact S7.s_855
    | 55, _ => exact S5.s_885
    | 56, _ => exact not_wins_transpose_iff (opp' := 4294967425) (defn' := 68853694464) (by decide) (by decide) S8.s_456
    | 57, _ => exact not_wins_transpose_iff (opp' := 4295000065) (defn' := 68853694464) (by decide) (by decide) S12.s_460
    | 58, _ => exact not_wins_transpose_iff (opp' := 4303355905) (defn' := 68853694464) (by decide) (by decide) S0.s_464
    | 59, _ => exact not_wins_transpose_iff (opp' := 6442450945) (defn' := 68853694464) (by decide) (by decide) S4.s_468
    | 60, _ => exact not_wins_transpose_iff (opp' := 554050781185) (defn' := 68853694464) (by decide) (by decide) S2.s_610
    | 61, _ => exact not_wins_transpose_iff (opp' := 140741783322625) (defn' := 68853694464) (by decide) (by decide) S13.s_781
    | 62, _ => exact not_wins_transpose_iff (opp' := 36028801313931265) (defn' := 68853694464) (by decide) (by decide) S0.s_912
    | 63, _ => exact S5.s_965
    | b2 + 64, hb2 => omega
  | 5, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) (by rfl) (by decide) (by rfl) (by rfl)
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => cases hfree2
    | 1, _ => exact S2.s_66
    | 2, _ => exact S3.s_67
    | 3, _ => exact S4.s_68
    | 4, _ => exact S5.s_69
    | 5, _ => cases hfree2
    | 6, _ => exact S10.s_74
    | 7, _ => exact S15.s_79
    | 8, _ => exact S5.s_85
    | 9, _ => exact S12.s_92
    | 10, _ => exact S3.s_99
    | 11, _ => exact S12.s_108
    | 12, _ => exact S6.s_118
    | 13, _ => exact S1.s_129
    | 14, _ => exact S13.s_141
    | 15, _ => exact S10.s_154
    | 16, _ => exact S7.s_167
    | 17, _ => exact S2.s_178
    | 18, _ => exact S15.s_191
    | 19, _ => exact S13.s_205
    | 20, _ => exact S15.s_223
    | 21, _ => exact S2.s_242
    | 22, _ => exact S6.s_262
    | 23, _ => exact S11.s_283
    | 24, _ => exact S15.s_303
    | 25, _ => exact S13.s_317
    | 26, _ => exact S11.s_331
    | 27, _ => cases hfree2
    | 28, _ => exact S11.s_347
    | 29, _ => exact S5.s_373
    | 30, _ => exact S0.s_400
    | 31, _ => exact S12.s_428
    | 32, _ => exact S6.s_454
    | 33, _ => exact S5.s_469
    | 34, _ => exact S4.s_484
    | 35, _ => exact S2.s_498
    | 36, _ => cases hfree2
    | 37, _ => exact S3.s_515
    | 38, _ => exact S5.s_549
    | 39, _ => exact S8.s_584
    | 40, _ => exact S8.s_616
    | 41, _ => exact not_wins_transpose_iff (opp' := 1099511635969) (defn' := 68853694464) (by decide) (by decide) S11.s_619
    | 42, _ => exact not_wins_transpose_iff (opp' := 1099513724929) (defn' := 68853694464) (by decide) (by decide) S14.s_622
    | 43, _ => exact not_wins_transpose_iff (opp' := 1100048498689) (defn' := 68853694464) (by decide) (by decide) S1.s_625
    | 44, _ => exact not_wins_transpose_iff (opp' := 1236950581249) (defn' := 68853694464) (by decide) (by decide) S4.s_628
    | 45, _ => exact S13.s_685
    | 46, _ => exact S8.s_712
    | 47, _ => exact S3.s_755
    | 48, _ => exact not_wins_transpose_iff (opp' := 1099511627841) (defn' := 68853694464) (by decide) (by decide) S9.s_617
    | 49, _ => exact not_wins_transpose_iff (opp' := 1099511644161) (defn' := 68853694464) (by decide) (by decide) S12.s_620
    | 50, _ => exact not_wins_transpose_iff (opp' := 1099515822081) (defn' := 68853694464) (by decide) (by decide) S15.s_623
    | 51, _ => exact not_wins_transpose_iff (opp' := 1100585369601) (defn' := 68853694464) (by decide) (by decide) S2.s_626
    | 52, _ => exact not_wins_transpose_iff (opp' := 1374389534721) (defn' := 68853694464) (by decide) (by decide) S5.s_629
    | 53, _ => exact not_wins_transpose_iff (opp' := 71468255805441) (defn' := 68853694464) (by decide) (by decide) S9.s_745
    | 54, _ => exact S8.s_856
    | 55, _ => exact S6.s_886
    | 56, _ => exact not_wins_transpose_iff (opp' := 1099511627905) (defn' := 68853694464) (by decide) (by decide) S10.s_618
    | 57, _ => exact not_wins_transpose_iff (opp' := 1099511660545) (defn' := 68853694464) (by decide) (by decide) S13.s_621
    | 58, _ => exact not_wins_transpose_iff (opp' := 1099520016385) (defn' := 68853694464) (by decide) (by decide) S0.s_624
    | 59, _ => exact not_wins_transpose_iff (opp' := 1101659111425) (defn' := 68853694464) (by decide) (by decide) S3.s_627
    | 60, _ => exact not_wins_transpose_iff (opp' := 1649267441665) (defn' := 68853694464) (by decide) (by decide) S6.s_630
    | 61, _ => exact not_wins_transpose_iff (opp' := 141836999983105) (defn' := 68853694464) (by decide) (by decide) S4.s_788
    | 62, _ => exact not_wins_transpose_iff (opp' := 36029896530591745) (defn' := 68853694464) (by decide) (by decide) S7.s_919
    | 63, _ => exact S6.s_966
    | b2 + 64, hb2 => omega
  | 6, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) (by rfl) (by decide) (by rfl) (by rfl)
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => cases hfree2
    | 1, _ => exact S6.s_70
    | 2, _ => exact S7.s_71
    | 3, _ => exact S8.s_72
    | 4, _ => exact S9.s_73
    | 5, _ => exact S10.s_74
    | 6, _ => cases hfree2
    | 7, _ => exact S0.s_80
    | 8, _ => exact S6.s_86
    | 9, _ => exact S13.s_93
    | 10, _ => exact S4.s_100
    | 11, _ => exact S13.s_109
    | 12, _ => exact S7.s_119
    | 13, _ => exact S2.s_130
    | 14, _ => exact S14.s_142
    | 15, _ => exact S11.s_155
    | 16, _ => exact S8.s_168
    | 17, _ => exact S3.s_179
    | 18, _ => exact S0.s_192
    | 19, _ => exact S14.s_206
    | 20, _ => exact S0.s_224
    | 21, _ => exact S3.s_243
    | 22, _ => exact S7.s_263
    | 23, _ => exact S12.s_284
    | 24, _ => exact S0.s_304
    | 25, _ => exact S14.s_318
    | 26, _ => exact S12.s_332
    | 27, _ => cases hfree2
    | 28, _ => exact S12.s_348
    | 29, _ => exact S6.s_374
    | 30, _ => exact S1.s_401
    | 31, _ => exact S13.s_429
    | 32, _ => exact S7.s_455
    | 33, _ => exact S6.s_470
    | 34, _ => exact S5.s_485
    | 35, _ => exact S3.s_499
    | 36, _ => cases hfree2
    | 37, _ => exact S4.s_516
    | 38, _ => exact S6.s_550
    | 39, _ => exact S9.s_585
    | 40, _ => exact S9.s_617
    | 41, _ => exact S7.s_631
    | 42, _ => exact S5.s_645
    | 43, _ => exact S2.s_658
    | 44, _ => exact S14.s_670
    | 45, _ => exact S14.s_686
    | 46, _ => exact S9.s_713
    | 47, _ => exact S4.s_756
    | 48, _ => exact S11.s_795
    | 49, _ => exact not_wins_transpose_iff (opp' := 281474976727041) (defn' := 68853694464) (by decide) (by decide) S13.s_797
    | 50, _ => exact not_wins_transpose_iff (opp' := 281474980904961) (defn' := 68853694464) (by decide) (by decide) S15.s_799
    | 51, _ => exact not_wins_transpose_iff (opp' := 281476050452481) (defn' := 68853694464) (by decide) (by decide) S1.s_801
    | 52, _ => exact not_wins_transpose_iff (opp' := 281749854617601) (defn' := 68853694464) (by decide) (by decide) S3.s_803
    | 53, _ => exact not_wins_transpose_iff (opp' := 351843720888321) (defn' := 68853694464) (by decide) (by decide) S5.s_805
    | 54, _ => exact S9.s_857
    | 55, _ => exact S7.s_887
    | 56, _ => exact not_wins_transpose_iff (opp' := 281474976710785) (defn' := 68853694464) (by decide) (by decide) S12.s_796
    | 57, _ => exact not_wins_transpose_iff (opp' := 281474976743425) (defn' := 68853694464) (by decide) (by decide) S14.s_798
    | 58, _ => exact not_wins_transpose_iff (opp' := 281474985099265) (defn' := 68853694464) (by decide) (by decide) S0.s_800
    | 59, _ => exact not_wins_transpose_iff (opp' := 281477124194305) (defn' := 68853694464) (by decide) (by decide) S2.s_802
    | 60, _ => exact not_wins_transpose_iff (opp' := 282024732524545) (defn' := 68853694464) (by decide) (by decide) S4.s_804
    | 61, _ => exact not_wins_transpose_iff (opp' := 422212465065985) (defn' := 68853694464) (by decide) (by decide) S6.s_806
    | 62, _ => exact not_wins_transpose_iff (opp' := 36310271995674625) (defn' := 68853694464) (by decide) (by decide) S15.s_927
    | 63, _ => exact S7.s_967
    | b2 + 64, hb2 => omega
  | 7, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) (by rfl) (by decide) (by rfl) (by rfl)
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => cases hfree2
    | 1, _ => exact S11.s_75
    | 2, _ => exact S12.s_76
    | 3, _ => exact S13.s_77
    | 4, _ => exact S14.s_78
    | 5, _ => exact S15.s_79
    | 6, _ => exact S0.s_80
    | 7, _ => cases hfree2
    | 8, _ => exact S7.s_87
    | 9, _ => exact S14.s_94
    | 10, _ => exact S5.s_101
    | 11, _ => exact S14.s_110
    | 12, _ => exact S8.s_120
    | 13, _ => exact S3.s_131
    | 14, _ => exact S15.s_143
    | 15, _ => exact S12.s_156
    | 16, _ => exact S9.s_169
    | 17, _ => exact S4.s_180
    | 18, _ => exact S1.s_193
    | 19, _ => exact S15.s_207
    | 20, _ => exact S1.s_225
    | 21, _ => exact S4.s_244
    | 22, _ => exact S8.s_264
    | 23, _ => exact S13.s_285
    | 24, _ => exact S1.s_305
    | 25, _ => exact S15.s_319
    | 26, _ => exact S13.s_333
    | 27, _ => cases hfree2
    | 28, _ => exact S13.s_349
    | 29, _ => exact S7.s_375
    | 30, _ => exact S2.s_402
    | 31, _ => exact S14.s_430
    | 32, _ => exact S8.s_456
    | 33, _ => exact S7.s_471
    | 34, _ => exact S6.s_486
    | 35, _ => exact S4.s_500
    | 36, _ => cases hfree2
    | 37, _ => exact S5.s_517
    | 38, _ => exact S7.s_551
    | 39, _ => exact S10.s_586
    | 40, _ => exact S10.s_618
    | 41, _ => exact S8.s_632
    | 42, _ => exact S6.s_646
    | 43, _ => exact S3.s_659
    | 44, _ => exact S15.s_671
    | 45, _ => exact S15.s_687
    | 46, _ => exact S10.s_714
    | 47, _ => exact S5.s_757
    | 48, _ => exact S12.s_796
    | 49, _ => exact S7.s_807
    | 50, _ => exact S2.s_818
    | 51, _ => exact S12.s_828
    | 52, _ => exact S5.s_837
    | 53, _ => exact S13.s_845
    | 54, _ => exact S10.s_858
    | 55, _ => exact S8.s_888
    | 56, _ => exact S6.s_934
    | 57, _ => exact not_wins_transpose_iff (opp' := 72057594037960705) (defn' := 68853694464) (by decide) (by decide) S7.s_935
    | 58, _ => exact not_wins_transpose_iff (opp' := 72057594046316545) (defn' := 68853694464) (by decide) (by decide) S8.s_936
    | 59, _ => exact not_wins_transpose_iff (opp' := 72057596185411585) (defn' := 68853694464) (by decide) (by decide) S9.s_937
    | 60, _ => exact not_wins_transpose_iff (opp' := 72058143793741825) (defn' := 68853694464) (by decide) (by decide) S10.s_938
    | 61, _ => exact not_wins_transpose_iff (opp' := 72198331526283265) (defn' := 68853694464) (by decide) (by decide) S11.s_939
    | 62, _ => exact not_wins_transpose_iff (opp' := 108086391056891905) (defn' := 68853694464) (by decide) (by decide) S12.s_940
    | 63, _ => exact S8.s_968
    | b2 + 64, hb2 => omega
  | 8, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) (by rfl) (by decide) (by rfl) (by rfl)
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => cases hfree2
    | 1, _ => exact S1.s_81
    | 2, _ => exact S2.s_82
    | 3, _ => exact S3.s_83
    | 4, _ => exact S4.s_84
    | 5, _ => exact S5.s_85
    | 6, _ => exact S6.s_86
    | 7, _ => exact S7.s_87
    | 8, _ => cases hfree2
    | 9, _ => exact not_wins_transpose_iff (opp' := 515) (defn' := 68853694464) (by decide) (by decide) S8.s_88
    | 10, _ => exact S6.s_102
    | 11, _ => exact S15.s_111
    | 12, _ => exact S9.s_121
    | 13, _ => exact S4.s_132
    | 14, _ => exact S0.s_144
    | 15, _ => exact S13.s_157
    | 16, _ => exact not_wins_transpose_iff (opp' := 7) (defn' := 68853694464) (by decide) (by decide) S12.s_60
    | 17, _ => exact not_wins_transpose_iff (opp' := 1027) (defn' := 68853694464) (by decide) (by decide) S15.s_95
    | 18, _ => exact not_wins_transpose_iff (opp' := 262147) (defn' := 68853694464) (by decide) (by decide) S11.s_187
    | 19, _ => exact S0.s_208
    | 20, _ => exact S2.s_226
    | 21, _ => exact S5.s_245
    | 22, _ => exact S9.s_265
    | 23, _ => exact S14.s_286
    | 24, _ => exact not_wins_transpose_iff (opp' := 11) (defn' := 68853694464) (by decide) (by decide) S13.s_61
    | 25, _ => exact not_wins_transpose_iff (opp' := 2051) (defn' := 68853694464) (by decide) (by decide) S8.s_104
    | 26, _ => exact not_wins_transpose_iff (opp' := 524291) (defn' := 68853694464) (by decide) (by decide) S9.s_201
    | 27, _ => cases hfree2
    | 28, _ => exact S14.s_350
    | 29, _ => exact S8.s_376
    | 30, _ => exact S3.s_403
    | 31, _ => exact S15.s_431
    | 32, _ => exact not_wins_transpose_iff (opp' := 19) (defn' := 68853694464) (by decide) (by decide) S15.s_63
    | 33, _ => exact not_wins_transpose_iff (opp' := 4099) (defn' := 68853694464) (by decide) (by decide) S2.s_114
    | 34, _ => exact not_wins_transpose_iff (opp' := 1048579) (defn' := 68853694464) (by decide) (by decide) S11.s_219
    | 35, _ => exact not_wins_transpose_iff (opp' := 268435459) (defn' := 68853694464) (by decide) (by decide) S7.s_343
    | 36, _ => cases hfree2
    | 37, _ => exact S6.s_518
    | 38, _ => exact S8.s_552
    | 39, _ => exact S11.s_587
    | 40, _ => exact not_wins_transpose_iff (opp' := 35) (defn' := 68853694464) (by decide) (by decide) S2.s_66
    | 41, _ => exact not_wins_transpose_iff (opp' := 8195) (defn' := 68853694464) (by decide) (by decide) S13.s_125
    | 42, _ => exact not_wins_transpose_iff (opp' := 2097155) (defn' := 68853694464) (by decide) (by decide) S14.s_238
    | 43, _ => exact not_wins_transpose_iff (opp' := 536870915) (defn' := 68853694464) (by decide) (by decide) S1.s_369
    | 44, _ => exact not_wins_transpose_iff (opp' := 137438953475) (defn' := 68853694464) (by decide) (by decide) S15.s_511
    | 45, _ => exact not_wins_transpose_iff (opp' := 35184372088835) (defn' := 68853694464) (by decide) (by decide) S9.s_681
    | 46, _ => exact S11.s_715
    | 47, _ => exact S6.s_758
    | 48, _ => exact not_wins_transpose_iff (opp' := 67) (defn' := 68853694464) (by decide) (by decide) S6.s_70
    | 49, _ => exact not_wins_transpose_iff (opp' := 16387) (defn' := 68853694464) (by decide) (by decide) S9.s_137
    | 50, _ => exact not_wins_transpose_iff (opp' := 4194307) (defn' := 68853694464) (by decide) (by decide) S2.s_258
    | 51, _ => exact not_wins_transpose_iff (opp' := 1073741827) (defn' := 68853694464) (by decide) (by decide) S12.s_396
    | 52, _ => exact not_wins_transpose_iff (opp' := 274877906947) (defn' := 68853694464) (by decide) (by decide) S1.s_545
    | 53, _ => exact not_wins_transpose_iff (opp' := 70368744177667) (defn' := 68853694464) (by decide) (by decide) S4.s_708
    | 54, _ => exact not_wins_transpose_iff (opp' := 18014398509481987) (defn' := 68853694464) (by decide) (by decide) S4.s_852
    | 55, _ => exact S9.s_889
    | 56, _ => exact not_wins_transpose_iff (opp' := 131) (defn' := 68853694464) (by decide) (by decide) S11.s_75
    | 57, _ => exact not_wins_transpose_iff (opp' := 32771) (defn' := 68853694464) (by decide) (by decide) S6.s_150
    | 58, _ => exact not_wins_transpose_iff (opp' := 8388611) (defn' := 68853694464) (by decide) (by decide) S7.s_279
    | 59, _ => exact not_wins_transpose_iff (opp' := 2147483651) (defn' := 68853694464) (by decide) (by decide) S8.s_424
    | 60, _ => exact not_wins_transpose_iff (opp' := 549755813891) (defn' := 68853694464) (by decide) (by decide) S4.s_580
    | 61, _ => exact not_wins_transpose_iff (opp' := 140737488355331) (defn' := 68853694464) (by decide) (by decide) S15.s_751
    | 62, _ => exact not_wins_transpose_iff (opp' := 36028797018963971) (defn' := 68853694464) (by decide) (by decide) S2.s_882
    | 63, _ => exact not_wins_transpose_iff (opp' := 9223372036854775811) (defn' := 68853694464) (by decide) (by decide) S2.s_962
    | b2 + 64, hb2 => omega
  | 9, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) (by rfl) (by decide) (by rfl) (by rfl)
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => cases hfree2
    | 1, _ => exact S8.s_88
    | 2, _ => exact S9.s_89
    | 3, _ => exact S10.s_90
    | 4, _ => exact S11.s_91
    | 5, _ => exact S12.s_92
    | 6, _ => exact S13.s_93
    | 7, _ => exact S14.s_94
    | 8, _ => exact not_wins_transpose_iff (opp' := 515) (defn' := 68853694464) (by decide) (by decide) S8.s_88
    | 9, _ => cases hfree2
    | 10, _ => exact S7.s_103
    | 11, _ => exact S0.s_112
    | 12, _ => exact S10.s_122
    | 13, _ => exact S5.s_133
    | 14, _ => exact S1.s_145
    | 15, _ => exact S14.s_158
    | 16, _ => exact not_wins_transpose_iff (opp' := 517) (defn' := 68853694464) (by decide) (by decide) S9.s_89
    | 17, _ => exact not_wins_transpose_iff (opp' := 1537) (defn' := 68853694464) (by decide) (by decide) S7.s_103
    | 18, _ => exact S2.s_194
    | 19, _ => exact S1.s_209
    | 20, _ => exact S3.s_227
    | 21, _ => exact S6.s_246
    | 22, _ => exact S10.s_266
    | 23, _ => exact S15.s_287
    | 24, _ => exact not_wins_transpose_iff (opp' := 521) (defn' := 68853694464) (by decide) (by decide) S10.s_90
    | 25, _ => exact not_wins_transpose_iff (opp' := 2561) (defn' := 68853694464) (by decide) (by decide) S0.s_112
    | 26, _ => exact not_wins_transpose_iff (opp' := 524801) (defn' := 68853694464) (by decide) (by decide) S1.s_209
    | 27, _ => cases hfree2
    | 28, _ => exact S15.s_351
    | 29, _ => exact S9.s_377
    | 30, _ => exact S4.s_404
    | 31, _ => exact S0.s_432
    | 32, _ => exact not_wins_transpose_iff (opp' := 529) (defn' := 68853694464) (by decide) (by decide) S11.s_91
    | 33, _ => exact not_wins_transpose_iff (opp' := 4609) (defn' := 68853694464) (by decide) (by decide) S10.s_122
    | 34, _ => exact not_wins_transpose_iff (opp' := 1049089) (defn' := 68853694464) (by decide) (by decide) S3.s_227
    | 35, _ => exact not_wins_transpose_iff (opp' := 268435969) (defn' := 68853694464) (by decide) (by decide) S15.s_351
    | 36, _ => cases hfree2
    | 37, _ => exact S7.s_519
    | 38, _ => exact S9.s_553
    | 39, _ => exact S12.s_588
    | 40, _ => exact not_wins_transpose_iff (opp' := 545) (defn' := 68853694464) (by decide) (by decide) S12.s_92
    | 41, _ => exact not_wins_transpose_iff (opp' := 8705) (defn' := 68853694464) (by decide) (by decide) S5.s_133
    | 42, _ => exact not_wins_transpose_iff (opp' := 2097665) (defn' := 68853694464) (by decide) (by decide) S6.s_246
    | 43, _ => exact not_wins_transpose_iff (opp' := 536871425) (defn' := 68853694464) (by decide) (by decide) S9.s_377
    | 44, _ => exact not_wins_transpose_iff (opp' := 137438953985) (defn' := 68853694464) (by decide) (by decide) S7.s_519
    | 45, _ => exact S0.s_688
    | 46, _ => exact S12.s_716
    | 47, _ => exact S7.s_759
    | 48, _ => exact not_wins_transpose_iff (opp' := 577) (defn' := 68853694464) (by decide) (by decide) S13.s_93
    | 49, _ => exact not_wins_transpose_iff (opp' := 16897) (defn' := 68853694464) (by decide) (by decide) S1.s_145
    | 50, _ => exact not_wins_transpose_iff (opp' := 4194817) (defn' := 68853694464) (by decide) (by decide) S10.s_266
    | 51, _ => exact not_wins_transpose_iff (opp' := 1073742337) (defn' := 68853694464) (by decide) (by decide) S4.s_404
    | 52, _ => exact not_wins_transpose_iff (opp' := 274877907457) (defn' := 68853694464) (by decide) (by decide) S9.s_553
    | 53, _ => exact not_wins_transpose_iff (opp' := 70368744178177) (defn' := 68853694464) (by decide) (by decide) S12.s_716
    | 54, _ => exact S11.s_859
    | 55, _ => exact S10.s_890
    | 56, _ => exact not_wins_transpose_iff (opp' := 641) (defn' := 68853694464) (by decide) (by decide) S14.s_94
    | 57, _ => exact not_wins_transpose_iff (opp' := 33281) (defn' := 68853694464) (by decide) (by decide) S14.s_158
    | 58, _ => exact not_wins_transpose_iff (opp' := 8389121) (defn' := 68853694464) (by decide) (by decide) S15.s_287
    | 59, _ => exact not_wins_transpose_iff (opp' := 2147484161) (defn' := 68853694464) (by decide) (by decide) S0.s_432
    | 60, _ => exact not_wins_transpose_iff (opp' := 549755814401) (defn' := 68853694464) (by decide) (by decide) S12.s_588
    | 61, _ => exact not_wins_transpose_iff (opp' := 140737488355841) (defn' := 68853694464) (by decide) (by decide) S7.s_759
    | 62, _ => exact not_wins_transpose_iff (opp' := 36028797018964481) (defn' := 68853694464) (by decide) (by decide) S10.s_890
    | 63, _ => exact S9.s_969
    | b2 + 64, hb2 => omega
  | 10, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) (by rfl) (by decide) (by rfl) (by rfl)
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => cases hfree2
    | 1, _ => exact S15.s_95
    | 2, _ => exact S0.s_96
    | 3, _ => exact S1.s_97
    | 4, _ => exact S2.s_98
    | 5, _ => exact S3.s_99
    | 6, _ => exact S4.s_100
    | 7, _ => exact S5.s_101
    | 8, _ => exact S6.s_102
    | 9, _ => exact S7.s_103
    | 10, _ => cases hfree2
    | 11, _ => exact S1.s_113
    | 12, _ => exact S11.s_123
    | 13, _ => exact S6.s_134
    | 14, _ => exact S2.s_146
    | 15, _ => exact S15.s_159
    | 16, _ => exact S10.s_170
    | 17, _ => exact S5.s_181
    | 18, _ => exact S3.s_195
    | 19, _ => exact S2.s_210
    | 20, _ => exact S4.s_228
    | 21, _ => exact S7.s_247
    | 22, _ => exact S11.s_267
    | 23, _ => exact S0.s_288
    | 24, _ => exact not_wins_transpose_iff (opp' := 131081) (defn' := 68853694464) (by decide) (by decide) S0.s_176
    | 25, _ => exact not_wins_transpose_iff (opp' := 133121) (defn' := 68853694464) (by decide) (by decide) S6.s_182
    | 26, _ => exact not_wins_transpose_iff (opp' := 655361) (defn' := 68853694464) (by decide) (by decide) S9.s_217
    | 27, _ => cases hfree2
    | 28, _ => exact S0.s_352
    | 29, _ => exact S10.s_378
    | 30, _ => exact S5.s_405
    | 31, _ => exact S1.s_433
    | 32, _ => exact not_wins_transpose_iff (opp' := 131089) (defn' := 68853694464) (by decide) (by decide) S1.s_177
    | 33, _ => exact not_wins_transpose_iff (opp' := 135169) (defn' := 68853694464) (by decide) (by decide) S7.s_183
    | 34, _ => exact not_wins_transpose_iff (opp' := 1179649) (defn' := 68853694464) (by decide) (by decide) S11.s_235
    | 35, _ => exact not_wins_transpose_iff (opp' := 268566529) (defn' := 68853694464) (by decide) (by decide) S7.s_359
    | 36, _ => cases hfree2
    | 37, _ => exact S8.s_520
    | 38, _ => exact S10.s_554
    | 39, _ => exact S13.s_589
    | 40, _ => exact not_wins_transpose_iff (opp' := 131105) (defn' := 68853694464) (by decide) (by decide) S2.s_178
    | 41, _ => exact not_wins_transpose_iff (opp' := 139265) (defn' := 68853694464) (by decide) (by decide) S8.s_184
    | 42, _ => exact not_wins_transpose_iff (opp' := 2228225) (defn' := 68853694464) (by decide) (by decide) S14.s_254
    | 43, _ => exact not_wins_transpose_iff (opp' := 537001985) (defn' := 68853694464) (by decide) (by decide) S1.s_385
    | 44, _ => exact not_wins_transpose_iff (opp' := 137439084545) (defn' := 68853694464) (by decide) (by decide) S15.s_527
    | 45, _ => exact S1.s_689
    | 46, _ => exact S13.s_717
    | 47, _ => exact S8.s_760
    | 48, _ => exact not_wins_transpose_iff (opp' := 131137) (defn' := 68853694464) (by decide) (by decide) S3.s_179
    | 49, _ => exact not_wins_transpose_iff (opp' := 147457) (defn' := 68853694464) (by decide) (by decide) S9.s_185
    | 50, _ => exact not_wins_transpose_iff (opp' := 4325377) (defn' := 68853694464) (by decide) (by decide) S2.s_274
    | 51, _ => exact not_wins_transpose_iff (opp' := 1073872897) (defn' := 68853694464) (by decide) (by decide) S12.s_412
    | 52, _ => exact not_wins_transpose_iff (opp' := 274878038017) (defn' := 68853694464) (by decide) (by decide) S1.s_561
    | 53, _ => exact not_wins_transpose_iff (opp' := 70368744308737) (defn' := 68853694464) (by decide) (by decide) S4.s_724
    | 54, _ => exact S12.s_860
    | 55, _ => exact S11.s_891
    | 56, _ => exact not_wins_transpose_iff (opp' := 131201) (defn' := 68853694464) (by decide) (by decide) S4.s_180
    | 57, _ => exact not_wins_transpose_iff (opp' := 163841) (defn' := 68853694464) (by decide) (by decide) S10.s_186
    | 58, _ => exact not_wins_transpose_iff (opp' := 8519681) (defn' := 68853694464) (by decide) (by decide) S7.s_295
    | 59, _ => exact not_wins_transpose_iff (opp' := 2147614721) (defn' := 68853694464) (by decide) (by decide) S8.s_440
    | 60, _ => exact not_wins_transpose_iff (opp' := 549755944961) (defn' := 68853694464) (by decide) (by decide) S4.s_596
    | 61, _ => exact not_wins_transpose_iff (opp' := 140737488486401) (defn' := 68853694464) (by decide) (by decide) S15.s_767
    | 62, _ => exact not_wins_transpose_iff (opp' := 36028797019095041) (defn' := 68853694464) (by decide) (by decide) S2.s_898
    | 63, _ => exact S10.s_970
    | b2 + 64, hb2 => omega
  | 11, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) (by rfl) (by decide) (by rfl) (by rfl)
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => cases hfree2
    | 1, _ => exact S8.s_104
    | 2, _ => exact S9.s_105
    | 3, _ => exact S10.s_106
    | 4, _ => exact S11.s_107
    | 5, _ => exact S12.s_108
    | 6, _ => exact S13.s_109
    | 7, _ => exact S14.s_110
    | 8, _ => exact S15.s_111
    | 9, _ => exact S0.s_112
    | 10, _ => exact S1.s_113
    | 11, _ => cases hfree2
    | 12, _ => exact S12.s_124
    | 13, _ => exact S7.s_135
    | 14, _ => exact S3.s_147
    | 15, _ => exact S0.s_160
    | 16, _ => exact S11.s_171
    | 17, _ => exact S6.s_182
    | 18, _ => exact S4.s_196
    | 19, _ => exact S3.s_211
    | 20, _ => exact S5.s_229
    | 21, _ => exact S8.s_248
    | 22, _ => exact S12.s_268
    | 23, _ => exact S1.s_289
    | 24, _ => exact S2.s_306
    | 25, _ => exact S0.s_320
    | 26, _ => exact not_wins_transpose_iff (opp' := 34078721) (defn' := 68853694464) (by decide) (by decide) S5.s_325
    | 27, _ => cases hfree2
    | 28, _ => exact S1.s_353
    | 29, _ => exact S11.s_379
    | 30, _ => exact S6.s_406
    | 31, _ => exact S2.s_434
    | 32, _ => exact not_wins_transpose_iff (opp' := 33554449) (defn' := 68853694464) (by decide) (by decide) S12.s_316
    | 33, _ => exact not_wins_transpose_iff (opp' := 33558529) (defn' := 68853694464) (by decide) (by decide) S1.s_321
    | 34, _ => exact not_wins_transpose_iff (opp' := 34603009) (defn' := 68853694464) (by decide) (by decide) S6.s_326
    | 35, _ => exact not_wins_transpose_iff (opp' := 301989889) (defn' := 68853694464) (by decide) (by decide) S15.s_367
    | 36, _ => cases hfree2
    | 37, _ => exact S9.s_521
    | 38, _ => exact S11.s_555
    | 39, _ => exact S14.s_590
    | 40, _ => exact not_wins_transpose_iff (opp' := 33554465) (defn' := 68853694464) (by decide) (by decide) S13.s_317
    | 41, _ => exact not_wins_transpose_iff (opp' := 33562625) (defn' := 68853694464) (by decide) (by decide) S2.s_322
    | 42, _ => exact not_wins_transpose_iff (opp' := 35651585) (defn' := 68853694464) (by decide) (by decide) S7.s_327
    | 43, _ => exact not_wins_transpose_iff (opp' := 570425345) (defn' := 68853694464) (by decide) (by decide) S9.s_393
    | 44, _ => exact not_wins_transpose_iff (opp' := 137472507905) (defn' := 68853694464) (by decide) (by decide) S7.s_535
    | 45, _ => exact S2.s_690
    | 46, _ => exact S14.s_718
    | 47, _ => exact S9.s_761
    | 48, _ => exact not_wins_transpose_iff (opp' := 33554497) (defn' := 68853694464) (by decide) (by decide) S14.s_318
    | 49, _ => exact not_wins_transpose_iff (opp' := 33570817) (defn' := 68853694464) (by decide) (by decide) S3.s_323
    | 50, _ => exact not_wins_transpose_iff (opp' := 37748737) (defn' := 68853694464) (by decide) (by decide) S8.s_328
    | 51, _ => exact not_wins_transpose_iff (opp' := 1107296257) (defn' := 68853694464) (by decide) (by decide) S4.s_420
    | 52, _ => exact not_wins_transpose_iff (opp' := 274911461377) (defn' := 68853694464) (by decide) (by decide) S9.s_569
    | 53, _ => exact not_wins_transpose_iff (opp' := 70368777732097) (defn' := 68853694464) (by decide) (by decide) S12.s_732
    | 54, _ => exact S13.s_861
    | 55, _ => exact S12.s_892
    | 56, _ => exact not_wins_transpose_iff (opp' := 33554561) (defn' := 68853694464) (by decide) (by decide) S15.s_319
    | 57, _ => exact not_wins_transpose_iff (opp' := 33587201) (defn' := 68853694464) (by decide) (by decide) S4.s_324
    | 58, _ => exact not_wins_transpose_iff (opp' := 41943041) (defn' := 68853694464) (by decide) (by decide) S9.s_329
    | 59, _ => exact not_wins_transpose_iff (opp' := 2181038081) (defn' := 68853694464) (by decide) (by decide) S0.s_448
    | 60, _ => exact not_wins_transpose_iff (opp' := 549789368321) (defn' := 68853694464) (by decide) (by decide) S12.s_604
    | 61, _ => exact not_wins_transpose_iff (opp' := 140737521909761) (defn' := 68853694464) (by decide) (by decide) S7.s_775
    | 62, _ => exact not_wins_transpose_iff (opp' := 36028797052518401) (defn' := 68853694464) (by decide) (by decide) S10.s_906
    | 63, _ => exact S11.s_971
    | b2 + 64, hb2 => omega
  | 12, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) (by rfl) (by decide) (by rfl) (by rfl)
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => cases hfree2
    | 1, _ => exact S2.s_114
    | 2, _ => exact S3.s_115
    | 3, _ => exact S4.s_116
    | 4, _ => exact S5.s_117
    | 5, _ => exact S6.s_118
    | 6, _ => exact S7.s_119
    | 7, _ => exact S8.s_120
    | 8, _ => exact S9.s_121
    | 9, _ => exact S10.s_122
    | 10, _ => exact S11.s_123
    | 11, _ => exact S12.s_124
    | 12, _ => cases hfree2
    | 13, _ => exact S8.s_136
    | 14, _ => exact S4.s_148
    | 15, _ => exact S1.s_161
    | 16, _ => exact S12.s_172
    | 17, _ => exact S7.s_183
    | 18, _ => exact S5.s_197
    | 19, _ => exact S4.s_212
    | 20, _ => exact S6.s_230
    | 21, _ => exact S9.s_249
    | 22, _ => exact S13.s_269
    | 23, _ => exact S2.s_290
    | 24, _ => exact S3.s_307
    | 25, _ => exact S1.s_321
    | 26, _ => exact S14.s_334
    | 27, _ => cases hfree2
    | 28, _ => exact S2.s_354
    | 29, _ => exact S12.s_380
    | 30, _ => exact S7.s_407
    | 31, _ => exact S3.s_435
    | 32, _ => exact S9.s_457
    | 33, _ => exact S8.s_472
    | 34, _ => exact not_wins_transpose_iff (opp' := 8590983169) (defn' := 68853694464) (by decide) (by decide) S12.s_476
    | 35, _ => exact not_wins_transpose_iff (opp' := 8858370049) (defn' := 68853694464) (by decide) (by decide) S0.s_480
    | 36, _ => cases hfree2
    | 37, _ => exact S10.s_522
    | 38, _ => exact S12.s_556
    | 39, _ => exact S15.s_591
    | 40, _ => exact not_wins_transpose_iff (opp' := 8589934625) (defn' := 68853694464) (by decide) (by decide) S5.s_469
    | 41, _ => exact not_wins_transpose_iff (opp' := 8589942785) (defn' := 68853694464) (by decide) (by decide) S9.s_473
    | 42, _ => exact not_wins_transpose_iff (opp' := 8592031745) (defn' := 68853694464) (by decide) (by decide) S13.s_477
    | 43, _ => exact not_wins_transpose_iff (opp' := 9126805505) (defn' := 68853694464) (by decide) (by decide) S1.s_481
    | 44, _ => exact not_wins_transpose_iff (opp' := 146028888065) (defn' := 68853694464) (by decide) (by decide) S14.s_542
    | 45, _ => exact S3.s_691
    | 46, _ => exact S15.s_719
    | 47, _ => exact S10.s_762
    | 48, _ => exact not_wins_transpose_iff (opp' := 8589934657) (defn' := 68853694464) (by decide) (by decide) S6.s_470
    | 49, _ => exact not_wins_transpose_iff (opp' := 8589950977) (defn' := 68853694464) (by decide) (by decide) S10.s_474
    | 50, _ => exact not_wins_transpose_iff (opp' := 8594128897) (defn' := 68853694464) (by decide) (by decide) S14.s_478
    | 51, _ => exact not_wins_transpose_iff (opp' := 9663676417) (defn' := 68853694464) (by decide) (by decide) S2.s_482
    | 52, _ => exact not_wins_transpose_iff (opp' := 283467841537) (defn' := 68853694464) (by decide) (by decide) S0.s_576
    | 53, _ => exact not_wins_transpose_iff (opp' := 70377334112257) (defn' := 68853694464) (by decide) (by decide) S3.s_739
    | 54, _ => exact S14.s_862
    | 55, _ => exact S13.s_893
    | 56, _ => exact not_wins_transpose_iff (opp' := 8589934721) (defn' := 68853694464) (by decide) (by decide) S7.s_471
    | 57, _ => exact not_wins_transpose_iff (opp' := 8589967361) (defn' := 68853694464) (by decide) (by decide) S11.s_475
    | 58, _ => exact not_wins_transpose_iff (opp' := 8598323201) (defn' := 68853694464) (by decide) (by decide) S15.s_479
    | 59, _ => exact not_wins_transpose_iff (opp' := 10737418241) (defn' := 68853694464) (by decide) (by decide) S3.s_483
    | 60, _ => exact not_wins_transpose_iff (opp' := 558345748481) (defn' := 68853694464) (by decide) (by decide) S3.s_611
    | 61, _ => exact not_wins_transpose_iff (opp' := 140746078289921) (defn' := 68853694464) (by decide) (by decide) S14.s_782
    | 62, _ => exact not_wins_transpose_iff (opp' := 36028805608898561) (defn' := 68853694464) (by decide) (by decide) S1.s_913
    | 63, _ => exact S12.s_972
    | b2 + 64, hb2 => omega
  | 13, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) (by rfl) (by decide) (by rfl) (by rfl)
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => cases hfree2
    | 1, _ => exact S13.s_125
    | 2, _ => exact S14.s_126
    | 3, _ => exact S15.s_127
    | 4, _ => exact S0.s_128
    | 5, _ => exact S1.s_129
    | 6, _ => exact S2.s_130
    | 7, _ => exact S3.s_131
    | 8, _ => exact S4.s_132
    | 9, _ => exact S5.s_133
    | 10, _ => exact S6.s_134
    | 11, _ => exact S7.s_135
    | 12, _ => exact S8.s_136
    | 13, _ => cases hfree2
    | 14, _ => exact S5.s_149
    | 15, _ => exact S2.s_162
    | 16, _ => exact S13.s_173
    | 17, _ => exact S8.s_184
    | 18, _ => exact S6.s_198
    | 19, _ => exact S5.s_213
    | 20, _ => exact S7.s_231
    | 21, _ => exact S10.s_250
    | 22, _ => exact S14.s_270
    | 23, _ => exact S3.s_291
    | 24, _ => exact S4.s_308
    | 25, _ => exact S2.s_322
    | 26, _ => exact S15.s_335
    | 27, _ => cases hfree2
    | 28, _ => exact S3.s_355
    | 29, _ => exact S13.s_381
    | 30, _ => exact S8.s_408
    | 31, _ => exact S4.s_436
    | 32, _ => exact S10.s_458
    | 33, _ => exact S9.s_473
    | 34, _ => exact S7.s_487
    | 35, _ => exact S5.s_501
    | 36, _ => cases hfree2
    | 37, _ => exact S11.s_523
    | 38, _ => exact S13.s_557
    | 39, _ => exact S0.s_592
    | 40, _ => exact S11.s_619
    | 41, _ => exact S9.s_633
    | 42, _ => exact not_wins_transpose_iff (opp' := 2199025352705) (defn' := 68853694464) (by decide) (by decide) S12.s_636
    | 43, _ => exact not_wins_transpose_iff (opp' := 2199560126465) (defn' := 68853694464) (by decide) (by decide) S15.s_639
    | 44, _ => exact not_wins_transpose_iff (opp' := 2336462209025) (defn' := 68853694464) (by decide) (by decide) S2.s_642
    | 45, _ => exact S4.s_692
    | 46, _ => exact S0.s_720
    | 47, _ => exact S11.s_763
    | 48, _ => exact not_wins_transpose_iff (opp' := 2199023255617) (defn' := 68853694464) (by decide) (by decide) S7.s_631
    | 49, _ => exact not_wins_transpose_iff (opp' := 2199023271937) (defn' := 68853694464) (by decide) (by decide) S10.s_634
    | 50, _ => exact not_wins_transpose_iff (opp' := 2199027449857) (defn' := 68853694464) (by decide) (by decide) S13.s_637
    | 51, _ => exact not_wins_transpose_iff (opp' := 2200096997377) (defn' := 68853694464) (by decide) (by decide) S0.s_640
    | 52, _ => exact not_wins_transpose_iff (opp' := 2473901162497) (defn' := 68853694464) (by decide) (by decide) S3.s_643
    | 53, _ => exact not_wins_transpose_iff (opp' := 72567767433217) (defn' := 68853694464) (by decide) (by decide) S10.s_746
    | 54, _ => exact S15.s_863
    | 55, _ => exact S14.s_894
    | 56, _ => exact not_wins_transpose_iff (opp' := 2199023255681) (defn' := 68853694464) (by decide) (by decide) S8.s_632
    | 57, _ => exact not_wins_transpose_iff (opp' := 2199023288321) (defn' := 68853694464) (by decide) (by decide) S11.s_635
    | 58, _ => exact not_wins_transpose_iff (opp' := 2199031644161) (defn' := 68853694464) (by decide) (by decide) S14.s_638
    | 59, _ => exact not_wins_transpose_iff (opp' := 2201170739201) (defn' := 68853694464) (by decide) (by decide) S1.s_641
    | 60, _ => exact not_wins_transpose_iff (opp' := 2748779069441) (defn' := 68853694464) (by decide) (by decide) S4.s_644
    | 61, _ => exact not_wins_transpose_iff (opp' := 142936511610881) (defn' := 68853694464) (by decide) (by decide) S5.s_789
    | 62, _ => exact not_wins_transpose_iff (opp' := 36030996042219521) (defn' := 68853694464) (by decide) (by decide) S8.s_920
    | 63, _ => exact S13.s_973
    | b2 + 64, hb2 => omega
  | 14, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) (by rfl) (by decide) (by rfl) (by rfl)
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => cases hfree2
    | 1, _ => exact S9.s_137
    | 2, _ => exact S10.s_138
    | 3, _ => exact S11.s_139
    | 4, _ => exact S12.s_140
    | 5, _ => exact S13.s_141
    | 6, _ => exact S14.s_142
    | 7, _ => exact S15.s_143
    | 8, _ => exact S0.s_144
    | 9, _ => exact S1.s_145
    | 10, _ => exact S2.s_146
    | 11, _ => exact S3.s_147
    | 12, _ => exact S4.s_148
    | 13, _ => exact S5.s_149
    | 14, _ => cases hfree2
    | 15, _ => exact S3.s_163
    | 16, _ => exact S14.s_174
    | 17, _ => exact S9.s_185
    | 18, _ => exact S7.s_199
    | 19, _ => exact S6.s_214
    | 20, _ => exact S8.s_232
    | 21, _ => exact S11.s_251
    | 22, _ => exact S15.s_271
    | 23, _ => exact S4.s_292
    | 24, _ => exact S5.s_309
    | 25, _ => exact S3.s_323
    | 26, _ => exact S0.s_336
    | 27, _ => cases hfree2
    | 28, _ => exact S4.s_356
    | 29, _ => exact S14.s_382
    | 30, _ => exact S9.s_409
    | 31, _ => exact S5.s_437
    | 32, _ => exact S11.s_459
    | 33, _ => exact S10.s_474
    | 34, _ => exact S8.s_488
    | 35, _ => exact S6.s_502
    | 36, _ => cases hfree2
    | 37, _ => exact S12.s_524
    | 38, _ => exact S14.s_558
    | 39, _ => exact S1.s_593
    | 40, _ => exact S12.s_620
    | 41, _ => exact S10.s_634
    | 42, _ => exact S7.s_647
    | 43, _ => exact S4.s_660
    | 44, _ => exact S0.s_672
    | 45, _ => exact S5.s_693
    | 46, _ => exact S1.s_721
    | 47, _ => exact S12.s_764
    | 48, _ => exact S13.s_797
    | 49, _ => exact S8.s_808
    | 50, _ => exact not_wins_transpose_iff (opp' := 562949957615617) (defn' := 68853694464) (by decide) (by decide) S10.s_810
    | 51, _ => exact not_wins_transpose_iff (opp' := 562951027163137) (defn' := 68853694464) (by decide) (by decide) S12.s_812
    | 52, _ => exact not_wins_transpose_iff (opp' := 563224831328257) (defn' := 68853694464) (by decide) (by decide) S14.s_814
    | 53, _ => exact not_wins_transpose_iff (opp' := 633318697598977) (defn' := 68853694464) (by decide) (by decide) S0.s_816
    | 54, _ => exact S0.s_864
    | 55, _ => exact S15.s_895
    | 56, _ => exact not_wins_transpose_iff (opp' := 562949953421441) (defn' := 68853694464) (by decide) (by decide) S7.s_807
    | 57, _ => exact not_wins_transpose_iff (opp' := 562949953454081) (defn' := 68853694464) (by decide) (by decide) S9.s_809
    | 58, _ => exact not_wins_transpose_iff (opp' := 562949961809921) (defn' := 68853694464) (by decide) (by decide) S11.s_811
    | 59, _ => exact not_wins_transpose_iff (opp' := 562952100904961) (defn' := 68853694464) (by decide) (by decide) S13.s_813
    | 60, _ => exact not_wins_transpose_iff (opp' := 563499709235201) (defn' := 68853694464) (by decide) (by decide) S15.s_815
    | 61, _ => exact not_wins_transpose_iff (opp' := 703687441776641) (defn' := 68853694464) (by decide) (by decide) S1.s_817
    | 62, _ => exact not_wins_transpose_iff (opp' := 36591746972385281) (defn' := 68853694464) (by decide) (by decide) S0.s_928
    | 63, _ => exact S14.s_974
    | b2 + 64, hb2 => omega
  | 15, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) (by rfl) (by decide) (by rfl) (by rfl)
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => cases hfree2
    | 1, _ => exact S6.s_150
    | 2, _ => exact S7.s_151
    | 3, _ => exact S8.s_152
    | 4, _ => exact S9.s_153
    | 5, _ => exact S10.s_154
    | 6, _ => exact S11.s_155
    | 7, _ => exact S12.s_156
    | 8, _ => exact S13.s_157
    | 9, _ => exact S14.s_158
    | 10, _ => exact S15.s_159
    | 11, _ => exact S0.s_160
    | 12, _ => exact S1.s_161
    | 13, _ => exact S2.s_162
    | 14, _ => exact S3.s_163
    | 15, _ => cases hfree2
    | 16, _ => exact S15.s_175
    | 17, _ => exact S10.s_186
    | 18, _ => exact S8.s_200
    | 19, _ => exact S7.s_215
    | 20, _ => exact S9.s_233
    | 21, _ => exact S12.s_252
    | 22, _ => exact S0.s_272
    | 23, _ => exact S5.s_293
    | 24, _ => exact S6.s_310
    | 25, _ => exact S4.s_324
    | 26, _ => exact S1.s_337
    | 27, _ => cases hfree2
    | 28, _ => exact S5.s_357
    | 29, _ => exact S15.s_383
    | 30, _ => exact S10.s_410
    | 31, _ => exact S6.s_438
    | 32, _ => exact S12.s_460
    | 33, _ => exact S11.s_475
    | 34, _ => exact S9.s_489
    | 35, _ => exact S7.s_503
    | 36, _ => cases hfree2
    | 37, _ => exact S13.s_525
    | 38, _ => exact S15.s_559
    | 39, _ => exact S2.s_594
    | 40, _ => exact S13.s_621
    | 41, _ => exact S11.s_635
    | 42, _ => exact S8.s_648
    | 43, _ => exact S5.s_661
    | 44, _ => exact S1.s_673
    | 45, _ => exact S6.s_694
    | 46, _ => exact S2.s_722
    | 47, _ => exact S13.s_765
    | 48, _ => exact S14.s_798
    | 49, _ => exact S9.s_809
    | 50, _ => exact S3.s_819
    | 51, _ => exact S13.s_829
    | 52, _ => exact S6.s_838
    | 53, _ => exact S14.s_846
    | 54, _ => exact S1.s_865
    | 55, _ => exact S0.s_896
    | 56, _ => exact S7.s_935
    | 57, _ => exact S13.s_941
    | 58, _ => exact not_wins_transpose_iff (opp' := 144115188084244481) (defn' := 68853694464) (by decide) (by decide) S14.s_942
    | 59, _ => exact not_wins_transpose_iff (opp' := 144115190223339521) (defn' := 68853694464) (by decide) (by decide) S15.s_943
    | 60, _ => exact not_wins_transpose_iff (opp' := 144115737831669761) (defn' := 68853694464) (by decide) (by decide) S0.s_944
    | 61, _ => exact not_wins_transpose_iff (opp' := 144255925564211201) (defn' := 68853694464) (by decide) (by decide) S1.s_945
    | 62, _ => exact not_wins_transpose_iff (opp' := 180143985094819841) (defn' := 68853694464) (by decide) (by decide) S2.s_946
    | 63, _ => exact S15.s_975
    | b2 + 64, hb2 => omega
  | 16, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) (by rfl) (by decide) (by rfl) (by rfl)
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => cases hfree2
    | 1, _ => exact not_wins_transpose_iff (opp' := 261) (defn' := 68853694464) (by decide) (by decide) S2.s_82
    | 2, _ => exact S4.s_164
    | 3, _ => exact S5.s_165
    | 4, _ => exact S6.s_166
    | 5, _ => exact S7.s_167
    | 6, _ => exact S8.s_168
    | 7, _ => exact S9.s_169
    | 8, _ => exact not_wins_transpose_iff (opp' := 7) (defn' := 68853694464) (by decide) (by decide) S12.s_60
    | 9, _ => exact not_wins_transpose_iff (opp' := 517) (defn' := 68853694464) (by decide) (by decide) S9.s_89
    | 10, _ => exact S10.s_170
    | 11, _ => exact S11.s_171
    | 12, _ => exact S12.s_172
    | 13, _ => exact S13.s_173
    | 14, _ => exact S14.s_174
    | 15, _ => exact S15.s_175
    | 16, _ => cases hfree2
    | 17, _ => exact not_wins_transpose_iff (opp' := 1029) (defn' := 68853694464) (by decide) (by decide) S0.s_96
    | 18, _ => exact not_wins_transpose_iff (opp' := 262149) (defn' := 68853694464) (by decide) (by decide) S12.s_188
    | 19, _ => exact S8.s_216
    | 20, _ => exact S10.s_234
    | 21, _ => exact S13.s_253
    | 22, _ => exact S1.s_273
    | 23, _ => exact S6.s_294
    | 24, _ => exact not_wins_transpose_iff (opp' := 13) (defn' := 68853694464) (by decide) (by decide) S14.s_62
    | 25, _ => exact not_wins_transpose_iff (opp' := 2053) (defn' := 68853694464) (by decide) (by decide) S9.s_105
    | 26, _ => exact not_wins_transpose_iff (opp' := 524293) (defn' := 68853694464) (by decide) (by decide) S10.s_202
    | 27, _ => cases hfree2
    | 28, _ => exact S6.s_358
    | 29, _ => exact S0.s_384
    | 30, _ => exact S11.s_411
    | 31, _ => exact S7.s_439
    | 32, _ => exact not_wins_transpose_iff (opp' := 21) (defn' := 68853694464) (by decide) (by decide) S0.s_64
    | 33, _ => exact not_wins_transpose_iff (opp' := 4101) (defn' := 68853694464) (by decide) (by decide) S3.s_115
    | 34, _ => exact not_wins_transpose_iff (opp' := 1048581) (defn' := 68853694464) (by decide) (by decide) S12.s_220
    | 35, _ => exact not_wins_transpose_iff (opp' := 268435461) (defn' := 68853694464) (by decide) (by decide) S8.s_344
    | 36, _ => cases hfree2
    | 37, _ => exact S14.s_526
    | 38, _ => exact S0.s_560
    | 39, _ => exact S3.s_595
    | 40, _ => exact not_wins_transpose_iff (opp' := 37) (defn' := 68853694464) (by decide) (by decide) S3.s_67
    | 41, _ => exact not_wins_transpose_iff (opp' := 8197) (defn' := 68853694464) (by decide) (by decide) S14.s_126
    | 42, _ => exact not_wins_transpose_iff (opp' := 2097157) (defn' := 68853694464) (by decide) (by decide) S15.s_239
    | 43, _ => exact not_wins_transpose_iff (opp' := 536870917) (defn' := 68853694464) (by decide) (by decide) S2.s_370
    | 44, _ => exact not_wins_transpose_iff (opp' := 137438953477) (defn' := 68853694464) (by decide) (by decide) S0.s_512
    | 45, _ => exact not_wins_transpose_iff (opp' := 35184372088837) (defn' := 68853694464) (by decide) (by decide) S10.s_682
    | 46, _ => exact S3.s_723
    | 47, _ => exact S14.s_766
    | 48, _ => exact not_wins_transpose_iff (opp' := 69) (defn' := 68853694464) (by decide) (by decide) S7.s_71
    | 49, _ => exact not_wins_transpose_iff (opp' := 16389) (defn' := 68853694464) (by decide) (by decide) S10.s_138
    | 50, _ => exact not_wins_transpose_iff (opp' := 4194309) (defn' := 68853694464) (by decide) (by decide) S3.s_259
    | 51, _ => exact not_wins_transpose_iff (opp' := 1073741829) (defn' := 68853694464) (by decide) (by decide) S13.s_397
    | 52, _ => exact not_wins_transpose_iff (opp' := 274877906949) (defn' := 68853694464) (by decide) (by decide) S2.s_546
    | 53, _ => exact not_wins_transpose_iff (opp' := 70368744177669) (defn' := 68853694464) (by decide) (by decide) S5.s_709
    | 54, _ => exact not_wins_transpose_iff (opp' := 18014398509481989) (defn' := 68853694464) (by decide) (by decide) S5.s_853
    | 55, _ => exact S1.s_897
    | 56, _ => exact not_wins_transpose_iff (opp' := 133) (defn' := 68853694464) (by decide) (by decide) S12.s_76
    | 57, _ => exact not_wins_transpose_iff (opp' := 32773) (defn' := 68853694464) (by decide) (by decide) S7.s_151
    | 58, _ => exact not_wins_transpose_iff (opp' := 8388613) (defn' := 68853694464) (by decide) (by decide) S8.s_280
    | 59, _ => exact not_wins_transpose_iff (opp' := 2147483653) (defn' := 68853694464) (by decide) (by decide) S9.s_425
    | 60, _ => exact not_wins_transpose_iff (opp' := 549755813893) (defn' := 68853694464) (by decide) (by decide) S5.s_581
    | 61, _ => exact not_wins_transpose_iff (opp' := 140737488355333) (defn' := 68853694464) (by decide) (by decide) S0.s_752
    | 62, _ => exact not_wins_transpose_iff (opp' := 36028797018963973) (defn' := 68853694464) (by decide) (by decide) S3.s_883
    | 63, _ => exact not_wins_transpose_iff (opp' := 9223372036854775813) (defn' := 68853694464) (by decide) (by decide) S3.s_963
    | b2 + 64, hb2 => omega
  | 17, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) (by rfl) (by decide) (by rfl) (by rfl)
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => cases hfree2
    | 1, _ => exact not_wins_transpose_iff (opp' := 1281) (defn' := 68853694464) (by decide) (by decide) S6.s_102
    | 2, _ => exact not_wins_transpose_iff (opp' := 66561) (defn' := 68853694464) (by decide) (by decide) S10.s_170
    | 3, _ => exact S0.s_176
    | 4, _ => exact S1.s_177
    | 5, _ => exact S2.s_178
    | 6, _ => exact S3.s_179
    | 7, _ => exact S4.s_180
    | 8, _ => exact not_wins_transpose_iff (opp' := 1027) (defn' := 68853694464) (by decide) (by decide) S15.s_95
    | 9, _ => exact not_wins_transpose_iff (opp' := 1537) (defn' := 68853694464) (by decide) (by decide) S7.s_103
    | 10, _ => exact S5.s_181
    | 11, _ => exact S6.s_182
    | 12, _ => exact S7.s_183
    | 13, _ => exact S8.s_184
    | 14, _ => exact S9.s_185
    | 15, _ => exact S10.s_186
    | 16, _ => exact not_wins_transpose_iff (opp' := 1029) (defn' := 68853694464) (by decide) (by decide) S0.s_96
    | 17, _ => cases hfree2
    | 18, _ => exact not_wins_transpose_iff (opp' := 263169) (defn' := 68853694464) (by decide) (by decide) S3.s_195
    | 19, _ => exact S9.s_217
    | 20, _ => exact S11.s_235
    | 21, _ => exact S14.s_254
    | 22, _ => exact S2.s_274
    | 23, _ => exact S7.s_295
    | 24, _ => exact not_wins_transpose_iff (opp' := 1033) (defn' := 68853694464) (by decide) (by decide) S1.s_97
    | 25, _ => exact not_wins_transpose_iff (opp' := 3073) (defn' := 68853694464) (by decide) (by decide) S1.s_113
    | 26, _ => exact not_wins_transpose_iff (opp' := 525313) (defn' := 68853694464) (by decide) (by decide) S2.s_210
    | 27, _ => cases hfree2
    | 28, _ => exact S7.s_359
    | 29, _ => exact S1.s_385
    | 30, _ => exact S12.s_412
    | 31, _ => exact S8.s_440
    | 32, _ => exact not_wins_transpose_iff (opp' := 1041) (defn' := 68853694464) (by decide) (by decide) S2.s_98
    | 33, _ => exact not_wins_transpose_iff (opp' := 5121) (defn' := 68853694464) (by decide) (by decide) S11.s_123
    | 34, _ => exact not_wins_transpose_iff (opp' := 1049601) (defn' := 68853694464) (by decide) (by decide) S4.s_228
    | 35, _ => exact not_wins_transpose_iff (opp' := 268436481) (defn' := 68853694464) (by decide) (by decide) S0.s_352
    | 36, _ => cases hfree2
    | 37, _ => exact S15.s_527
    | 38, _ => exact S1.s_561
    | 39, _ => exact S4.s_596
    | 40, _ => exact not_wins_transpose_iff (opp' := 1057) (defn' := 68853694464) (by decide) (by decide) S3.s_99
    | 41, _ => exact not_wins_transpose_iff (opp' := 9217) (defn' := 68853694464) (by decide) (by decide) S6.s_134
    | 42, _ => exact not_wins_transpose_iff (opp' := 2098177) (defn' := 68853694464) (by decide) (by decide) S7.s_247
    | 43, _ => exact not_wins_transpose_iff (opp' := 536871937) (defn' := 68853694464) (by decide) (by decide) S10.s_378
    | 44, _ => exact not_wins_transpose_iff (opp' := 137438954497) (defn' := 68853694464) (by decide) (by decide) S8.s_520
    | 45, _ => exact not_wins_transpose_iff (opp' := 35184372089857) (defn' := 68853694464) (by decide) (by decide) S1.s_689
    | 46, _ => exact S4.s_724
    | 47, _ => exact S15.s_767
    | 48, _ => exact not_wins_transpose_iff (opp' := 1089) (defn' := 68853694464) (by decide) (by decide) S4.s_100
    | 49, _ => exact not_wins_transpose_iff (opp' := 17409) (defn' := 68853694464) (by decide) (by decide) S2.s_146
    | 50, _ => exact not_wins_transpose_iff (opp' := 4195329) (defn' := 68853694464) (by decide) (by decide) S11.s_267
    | 51, _ => exact not_wins_transpose_iff (opp' := 1073742849) (defn' := 68853694464) (by decide) (by decide) S5.s_405
    | 52, _ => exact not_wins_transpose_iff (opp' := 274877907969) (defn' := 68853694464) (by decide) (by decide) S10.s_554
    | 53, _ => exact not_wins_transpose_iff (opp' := 70368744178689) (defn' := 68853694464) (by decide) (by decide) S13.s_717
    | 54, _ => exact not_wins_transpose_iff (opp' := 18014398509483009) (defn' := 68853694464) (by decide) (by decide) S12.s_860
    | 55, _ => exact S2.s_898
    | 56, _ => exact not_wins_transpose_iff (opp' := 1153) (defn' := 68853694464) (by decide) (by decide) S5.s_101
    | 57, _ => exact not_wins_transpose_iff (opp' := 33793) (defn' := 68853694464) (by decide) (by decide) S15.s_159
    | 58, _ => exact not_wins_transpose_iff (opp' := 8389633) (defn' := 68853694464) (by decide) (by decide) S0.s_288
    | 59, _ => exact not_wins_transpose_iff (opp' := 2147484673) (defn' := 68853694464) (by decide) (by decide) S1.s_433
    | 60, _ => exact not_wins_transpose_iff (opp' := 549755814913) (defn' := 68853694464) (by decide) (by decide) S13.s_589
    | 61, _ => exact not_wins_transpose_iff (opp' := 140737488356353) (defn' := 68853694464) (by decide) (by decide) S8.s_760
    | 62, _ => exact not_wins_transpose_iff (opp' := 36028797018964993) (defn' := 68853694464) (by decide) (by decide) S11.s_891
    | 63, _ => exact not_wins_transpose_iff (opp' := 9223372036854776833) (defn' := 68853694464) (by decide) (by decide) S10.s_970
    | b2 + 64, hb2 => omega
  | 18, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) (by rfl) (by decide) (by rfl) (by rfl)
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => cases hfree2
    | 1, _ => exact S11.s_187
    | 2, _ => exact S12.s_188
    | 3, _ => exact S13.s_189
    | 4, _ => exact S14.s_190
    | 5, _ => exact S15.s_191
    | 6, _ => exact S0.s_192
    | 7, _ => exact S1.s_193
    | 8, _ => exact not_wins_transpose_iff (opp' := 262147) (defn' := 68853694464) (by decide) (by decide) S11.s_187
    | 9, _ => exact S2.s_194
    | 10, _ => exact S3.s_195
    | 11, _ => exact S4.s_196
    | 12, _ => exact S5.s_197
    | 13, _ => exact S6.s_198
    | 14, _ => exact S7.s_199
    | 15, _ => exact S8.s_200
    | 16, _ => exact not_wins_transpose_iff (opp' := 262149) (defn' := 68853694464) (by decide) (by decide) S12.s_188
    | 17, _ => exact not_wins_transpose_iff (opp' := 263169) (defn' := 68853694464) (by decide) (by decide) S3.s_195
    | 18, _ => cases hfree2
    | 19, _ => exact S10.s_218
    | 20, _ => exact S12.s_236
    | 21, _ => exact S15.s_255
    | 22, _ => exact S3.s_275
    | 23, _ => exact S8.s_296
    | 24, _ => exact not_wins_transpose_iff (opp' := 262153) (defn' := 68853694464) (by decide) (by decide) S13.s_189
    | 25, _ => exact not_wins_transpose_iff (opp' := 264193) (defn' := 68853694464) (by decide) (by decide) S4.s_196
    | 26, _ => exact not_wins_transpose_iff (opp' := 786433) (defn' := 68853694464) (by decide) (by decide) S10.s_218
    | 27, _ => cases hfree2
    | 28, _ => exact S8.s_360
    | 29, _ => exact S2.s_386
    | 30, _ => exact S13.s_413
    | 31, _ => exact S9.s_441
    | 32, _ => exact not_wins_transpose_iff (opp' := 262161) (defn' := 68853694464) (by decide) (by decide) S14.s_190
    | 33, _ => exact not_wins_transpose_iff (opp' := 266241) (defn' := 68853694464) (by decide) (by decide) S5.s_197
    | 34, _ => exact not_wins_transpose_iff (opp' := 1310721) (defn' := 68853694464) (by decide) (by decide) S12.s_236
    | 35, _ => exact not_wins_transpose_iff (opp' := 268697601) (defn' := 68853694464) (by decide) (by decide) S8.s_360
    | 36, _ => cases hfree2
    | 37, _ => exact S0.s_528
    | 38, _ => exact S2.s_562
    | 39, _ => exact S5.s_597
    | 40, _ => exact not_wins_transpose_iff (opp' := 262177) (defn' := 68853694464) (by decide) (by decide) S15.s_191
    | 41, _ => exact not_wins_transpose_iff (opp' := 270337) (defn' := 68853694464) (by decide) (by decide) S6.s_198
    | 42, _ => exact not_wins_transpose_iff (opp' := 2359297) (defn' := 68853694464) (by decide) (by decide) S15.s_255
    | 43, _ => exact not_wins_transpose_iff (opp' := 537133057) (defn' := 68853694464) (by decide) (by decide) S2.s_386
    | 44, _ => exact not_wins_transpose_iff (opp' := 137439215617) (defn' := 68853694464) (by decide) (by decide) S0.s_528
    | 45, _ => exact S7.s_695
    | 46, _ => exact S5.s_725
    | 47, _ => exact S0.s_768
    | 48, _ => exact not_wins_transpose_iff (opp' := 262209) (defn' := 68853694464) (by decide) (by decide) S0.s_192
    | 49, _ => exact not_wins_transpose_iff (opp' := 278529) (defn' := 68853694464) (by decide) (by decide) S7.s_199
    | 50, _ => exact not_wins_transpose_iff (opp' := 4456449) (defn' := 68853694464) (by decide) (by decide) S3.s_275
    | 51, _ => exact not_wins_transpose_iff (opp' := 1074003969) (defn' := 68853694464) (by decide) (by decide) S13.s_413
    | 52, _ => exact not_wins_transpose_iff (opp' := 274878169089) (defn' := 68853694464) (by decide) (by decide) S2.s_562
    | 53, _ => exact not_wins_transpose_iff (opp' := 70368744439809) (defn' := 68853694464) (by decide) (by decide) S5.s_725
    | 54, _ => exact S2.s_866
    | 55, _ => exact S3.s_899
    | 56, _ => exact not_wins_transpose_iff (opp' := 262273) (defn' := 68853694464) (by decide) (by decide) S1.s_193
    | 57, _ => exact not_wins_transpose_iff (opp' := 294913) (defn' := 68853694464) (by decide) (by decide) S8.s_200
    | 58, _ => exact not_wins_transpose_iff (opp' := 8650753) (defn' := 68853694464) (by decide) (by decide) S8.s_296
    | 59, _ => exact not_wins_transpose_iff (opp' := 2147745793) (defn' := 68853694464) (by decide) (by decide) S9.s_441
    | 60, _ => exact not_wins_transpose_iff (opp' := 549756076033) (defn' := 68853694464) (by decide) (by decide) S5.s_597
    | 61, _ => exact not_wins_transpose_iff (opp' := 140737488617473) (defn' := 68853694464) (by decide) (by decide) S0.s_768
    | 62, _ => exact not_wins_transpose_iff (opp' := 36028797019226113) (defn' := 68853694464) (by decide) (by decide) S3.s_899
    | 63, _ => exact S0.s_976
    | b2 + 64, hb2 => omega
  | 19, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) (by rfl) (by decide) (by rfl) (by rfl)
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => cases hfree2
    | 1, _ => exact S9.s_201
    | 2, _ => exact S10.s_202
    | 3, _ => exact S11.s_203
    | 4, _ => exact S12.s_204
    | 5, _ => exact S13.s_205
    | 6, _ => exact S14.s_206
    | 7, _ => exact S15.s_207
    | 8, _ => exact S0.s_208
    | 9, _ => exact S1.s_209
    | 10, _ => exact S2.s_210
    | 11, _ => exact S3.s_211
    | 12, _ => exact S4.s_212
    | 13, _ => exact S5.s_213
    | 14, _ => exact S6.s_214
    | 15, _ => exact S7.s_215
    | 16, _ => exact S8.s_216
    | 17, _ => exact S9.s_217
    | 18, _ => exact S10.s_218
    | 19, _ => cases hfree2
    | 20, _ => exact S13.s_237
    | 21, _ => exact S0.s_256
    | 22, _ => exact S4.s_276
    | 23, _ => exact S9.s_297
    | 24, _ => exact S7.s_311
    | 25, _ => exact S5.s_325
    | 26, _ => exact S2.s_338
    | 27, _ => cases hfree2
    | 28, _ => exact S9.s_361
    | 29, _ => exact S3.s_387
    | 30, _ => exact S14.s_414
    | 31, _ => exact S10.s_442
    | 32, _ => exact not_wins_transpose_iff (opp' := 67108881) (defn' := 68853694464) (by decide) (by decide) S10.s_330
    | 33, _ => exact not_wins_transpose_iff (opp' := 67112961) (defn' := 68853694464) (by decide) (by decide) S14.s_334
    | 34, _ => exact not_wins_transpose_iff (opp' := 68157441) (defn' := 68853694464) (by decide) (by decide) S3.s_339
    | 35, _ => exact not_wins_transpose_iff (opp' := 335544321) (defn' := 68853694464) (by decide) (by decide) S0.s_368
    | 36, _ => cases hfree2
    | 37, _ => exact S1.s_529
    | 38, _ => exact S3.s_563
    | 39, _ => exact S6.s_598
    | 40, _ => exact not_wins_transpose_iff (opp' := 67108897) (defn' := 68853694464) (by decide) (by decide) S11.s_331
    | 41, _ => exact not_wins_transpose_iff (opp' := 67117057) (defn' := 68853694464) (by decide) (by decide) S15.s_335
    | 42, _ => exact not_wins_transpose_iff (opp' := 69206017) (defn' := 68853694464) (by decide) (by decide) S4.s_340
    | 43, _ => exact not_wins_transpose_iff (opp' := 603979777) (defn' := 68853694464) (by decide) (by decide) S10.s_394
    | 44, _ => exact not_wins_transpose_iff (opp' := 137506062337) (defn' := 68853694464) (by decide) (by decide) S8.s_536
    | 45, _ => exact S8.s_696
    | 46, _ => exact S6.s_726
    | 47, _ => exact S1.s_769
    | 48, _ => exact not_wins_transpose_iff (opp' := 67108929) (defn' := 68853694464) (by decide) (by decide) S12.s_332
    | 49, _ => exact not_wins_transpose_iff (opp' := 67125249) (defn' := 68853694464) (by decide) (by decide) S0.s_336
    | 50, _ => exact not_wins_transpose_iff (opp' := 71303169) (defn' := 68853694464) (by decide) (by decide) S5.s_341
    | 51, _ => exact not_wins_transpose_iff (opp' := 1140850689) (defn' := 68853694464) (by decide) (by decide) S5.s_421
    | 52, _ => exact not_wins_transpose_iff (opp' := 274945015809) (defn' := 68853694464) (by decide) (by decide) S10.s_570
    | 53, _ => exact not_wins_transpose_iff (opp' := 70368811286529) (defn' := 68853694464) (by decide) (by decide) S13.s_733
    | 54, _ => exact S3.s_867
    | 55, _ => exact S4.s_900
    | 56, _ => exact not_wins_transpose_iff (opp' := 67108993) (defn' := 68853694464) (by decide) (by decide) S13.s_333
    | 57, _ => exact not_wins_transpose_iff (opp' := 67141633) (defn' := 68853694464) (by decide) (by decide) S1.s_337
    | 58, _ => exact not_wins_transpose_iff (opp' := 75497473) (defn' := 68853694464) (by decide) (by decide) S6.s_342
    | 59, _ => exact not_wins_transpose_iff (opp' := 2214592513) (defn' := 68853694464) (by decide) (by decide) S1.s_449
    | 60, _ => exact not_wins_transpose_iff (opp' := 549822922753) (defn' := 68853694464) (by decide) (by decide) S13.s_605
    | 61, _ => exact not_wins_transpose_iff (opp' := 140737555464193) (defn' := 68853694464) (by decide) (by decide) S8.s_776
    | 62, _ => exact not_wins_transpose_iff (opp' := 36028797086072833) (defn' := 68853694464) (by decide) (by decide) S11.s_907
    | 63, _ => exact S1.s_977
    | b2 + 64, hb2 => omega
  | 20, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) (by rfl) (by decide) (by rfl) (by rfl)
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => cases hfree2
    | 1, _ => exact S11.s_219
    | 2, _ => exact S12.s_220
    | 3, _ => exact S13.s_221
    | 4, _ => exact S14.s_222
    | 5, _ => exact S15.s_223
    | 6, _ => exact S0.s_224
    | 7, _ => exact S1.s_225
    | 8, _ => exact S2.s_226
    | 9, _ => exact S3.s_227
    | 10, _ => exact S4.s_228
    | 11, _ => exact S5.s_229
    | 12, _ => exact S6.s_230
    | 13, _ => exact S7.s_231
    | 14, _ => exact S8.s_232
    | 15, _ => exact S9.s_233
    | 16, _ => exact S10.s_234
    | 17, _ => exact S11.s_235
    | 18, _ => exact S12.s_236
    | 19, _ => exact S13.s_237
    | 20, _ => cases hfree2
    | 21, _ => exact S1.s_257
    | 22, _ => exact S5.s_277
    | 23, _ => exact S10.s_298
    | 24, _ => exact S8.s_312
    | 25, _ => exact S6.s_326
    | 26, _ => exact S3.s_339
    | 27, _ => cases hfree2
    | 28, _ => exact S10.s_362
    | 29, _ => exact S4.s_388
    | 30, _ => exact S15.s_415
    | 31, _ => exact S11.s_443
    | 32, _ => exact S13.s_461
    | 33, _ => exact S12.s_476
    | 34, _ => exact S10.s_490
    | 35, _ => exact not_wins_transpose_iff (opp' := 17448304641) (defn' := 68853694464) (by decide) (by decide) S14.s_494
    | 36, _ => cases hfree2
    | 37, _ => exact S2.s_530
    | 38, _ => exact S4.s_564
    | 39, _ => exact S7.s_599
    | 40, _ => exact not_wins_transpose_iff (opp' := 17179869217) (defn' := 68853694464) (by decide) (by decide) S4.s_484
    | 41, _ => exact not_wins_transpose_iff (opp' := 17179877377) (defn' := 68853694464) (by decide) (by decide) S7.s_487
    | 42, _ => exact not_wins_transpose_iff (opp' := 17181966337) (defn' := 68853694464) (by decide) (by decide) S11.s_491
    | 43, _ => exact not_wins_transpose_iff (opp' := 17716740097) (defn' := 68853694464) (by decide) (by decide) S15.s_495
    | 44, _ => exact not_wins_transpose_iff (opp' := 154618822657) (defn' := 68853694464) (by decide) (by decide) S15.s_543
    | 45, _ => exact S9.s_697
    | 46, _ => exact S7.s_727
    | 47, _ => exact S2.s_770
    | 48, _ => exact not_wins_transpose_iff (opp' := 17179869249) (defn' := 68853694464) (by decide) (by decide) S5.s_485
    | 49, _ => exact not_wins_transpose_iff (opp' := 17179885569) (defn' := 68853694464) (by decide) (by decide) S8.s_488
    | 50, _ => exact not_wins_transpose_iff (opp' := 17184063489) (defn' := 68853694464) (by decide) (by decide) S12.s_492
    | 51, _ => exact not_wins_transpose_iff (opp' := 18253611009) (defn' := 68853694464) (by decide) (by decide) S0.s_496
    | 52, _ => exact not_wins_transpose_iff (opp' := 292057776129) (defn' := 68853694464) (by decide) (by decide) S1.s_577
    | 53, _ => exact not_wins_transpose_iff (opp' := 70385924046849) (defn' := 68853694464) (by decide) (by decide) S4.s_740
    | 54, _ => exact S4.s_868
    | 55, _ => exact S5.s_901
    | 56, _ => exact not_wins_transpose_iff (opp' := 17179869313) (defn' := 68853694464) (by decide) (by decide) S6.s_486
    | 57, _ => exact not_wins_transpose_iff (opp' := 17179901953) (defn' := 68853694464) (by decide) (by decide) S9.s_489
    | 58, _ => exact not_wins_transpose_iff (opp' := 17188257793) (defn' := 68853694464) (by decide) (by decide) S13.s_493
    | 59, _ => exact not_wins_transpose_iff (opp' := 19327352833) (defn' := 68853694464) (by decide) (by decide) S1.s_497
    | 60, _ => exact not_wins_transpose_iff (opp' := 566935683073) (defn' := 68853694464) (by decide) (by decide) S4.s_612
    | 61, _ => exact not_wins_transpose_iff (opp' := 140754668224513) (defn' := 68853694464) (by decide) (by decide) S15.s_783
    | 62, _ => exact not_wins_transpose_iff (opp' := 36028814198833153) (defn' := 68853694464) (by decide) (by decide) S2.s_914
    | 63, _ => exact S2.s_978
    | b2 + 64, hb2 => omega
  | 21, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) (by rfl) (by decide) (by rfl) (by rfl)
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => cases hfree2
    | 1, _ => exact S14.s_238
    | 2, _ => exact S15.s_239
    | 3, _ => exact S0.s_240
    | 4, _ => exact S1.s_241
    | 5, _ => exact S2.s_242
    | 6, _ => exact S3.s_243
    | 7, _ => exact S4.s_244
    | 8, _ => exact S5.s_245
    | 9, _ => exact S6.s_246
    | 10, _ => exact S7.s_247
    | 11, _ => exact S8.s_248
    | 12, _ => exact S9.s_249
    | 13, _ => exact S10.s_250
    | 14, _ => exact S11.s_251
    | 15, _ => exact S12.s_252
    | 16, _ => exact S13.s_253
    | 17, _ => exact S14.s_254
    | 18, _ => exact S15.s_255
    | 19, _ => exact S0.s_256
    | 20, _ => exact S1.s_257
    | 21, _ => cases hfree2
    | 22, _ => exact S6.s_278
    | 23, _ => exact S11.s_299
    | 24, _ => exact S9.s_313
    | 25, _ => exact S7.s_327
    | 26, _ => exact S4.s_340
    | 27, _ => cases hfree2
    | 28, _ => exact S11.s_363
    | 29, _ => exact S5.s_389
    | 30, _ => exact S0.s_416
    | 31, _ => exact S12.s_444
    | 32, _ => exact S14.s_462
    | 33, _ => exact S13.s_477
    | 34, _ => exact S11.s_491
    | 35, _ => exact S8.s_504
    | 36, _ => cases hfree2
    | 37, _ => exact S3.s_531
    | 38, _ => exact S5.s_565
    | 39, _ => exact S8.s_600
    | 40, _ => exact S14.s_622
    | 41, _ => exact S12.s_636
    | 42, _ => exact S9.s_649
    | 43, _ => exact not_wins_transpose_iff (opp' := 4398583382017) (defn' := 68853694464) (by decide) (by decide) S12.s_652
    | 44, _ => exact not_wins_transpose_iff (opp' := 4535485464577) (defn' := 68853694464) (by decide) (by decide) S15.s_655
    | 45, _ => exact S10.s_698
    | 46, _ => exact S8.s_728
    | 47, _ => exact S3.s_771
    | 48, _ => exact not_wins_transpose_iff (opp' := 4398046511169) (defn' := 68853694464) (by decide) (by decide) S5.s_645
    | 49, _ => exact not_wins_transpose_iff (opp' := 4398046527489) (defn' := 68853694464) (by decide) (by decide) S7.s_647
    | 50, _ => exact not_wins_transpose_iff (opp' := 4398050705409) (defn' := 68853694464) (by decide) (by decide) S10.s_650
    | 51, _ => exact not_wins_transpose_iff (opp' := 4399120252929) (defn' := 68853694464) (by decide) (by decide) S13.s_653
    | 52, _ => exact not_wins_transpose_iff (opp' := 4672924418049) (defn' := 68853694464) (by decide) (by decide) S0.s_656
    | 53, _ => exact not_wins_transpose_iff (opp' := 74766790688769) (defn' := 68853694464) (by decide) (by decide) S11.s_747
    | 54, _ => exact S5.s_869
    | 55, _ => exact S6.s_902
    | 56, _ => exact not_wins_transpose_iff (opp' := 4398046511233) (defn' := 68853694464) (by decide) (by decide) S6.s_646
    | 57, _ => exact not_wins_transpose_iff (opp' := 4398046543873) (defn' := 68853694464) (by decide) (by decide) S8.s_648
    | 58, _ => exact not_wins_transpose_iff (opp' := 4398054899713) (defn' := 68853694464) (by decide) (by decide) S11.s_651
    | 59, _ => exact not_wins_transpose_iff (opp' := 4400193994753) (defn' := 68853694464) (by decide) (by decide) S14.s_654
    | 60, _ => exact not_wins_transpose_iff (opp' := 4947802324993) (defn' := 68853694464) (by decide) (by decide) S1.s_657
    | 61, _ => exact not_wins_transpose_iff (opp' := 145135534866433) (defn' := 68853694464) (by decide) (by decide) S6.s_790
    | 62, _ => exact not_wins_transpose_iff (opp' := 36033195065475073) (defn' := 68853694464) (by decide) (by decide) S9.s_921
    | 63, _ => exact S3.s_979
    | b2 + 64, hb2 => omega
  | 22, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) (by rfl) (by decide) (by rfl) (by rfl)
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => cases hfree2
    | 1, _ => exact S2.s_258
    | 2, _ => exact S3.s_259
    | 3, _ => exact S4.s_260
    | 4, _ => exact S5.s_261
    | 5, _ => exact S6.s_262
    | 6, _ => exact S7.s_263
    | 7, _ => exact S8.s_264
    | 8, _ => exact S9.s_265
    | 9, _ => exact S10.s_266
    | 10, _ => exact S11.s_267
    | 11, _ => exact S12.s_268
    | 12, _ => exact S13.s_269
    | 13, _ => exact S14.s_270
    | 14, _ => exact S15.s_271
    | 15, _ => exact S0.s_272
    | 16, _ => exact S1.s_273
    | 17, _ => exact S2.s_274
    | 18, _ => exact S3.s_275
    | 19, _ => exact S4.s_276
    | 20, _ => exact S5.s_277
    | 21, _ => exact S6.s_278
    | 22, _ => cases hfree2
    | 23, _ => exact S12.s_300
    | 24, _ => exact S10.s_314
    | 25, _ => exact S8.s_328
    | 26, _ => exact S5.s_341
    | 27, _ => cases hfree2
    | 28, _ => exact S12.s_364
    | 29, _ => exact S6.s_390
    | 30, _ => exact S1.s_417
    | 31, _ => exact S13.s_445
    | 32, _ => exact S15.s_463
    | 33, _ => exact S14.s_478
    | 34, _ => exact S12.s_492
    | 35, _ => exact S9.s_505
    | 36, _ => cases hfree2
    | 37, _ => exact S4.s_532
    | 38, _ => exact S6.s_566
    | 39, _ => exact S9.s_601
    | 40, _ => exact S15.s_623
    | 41, _ => exact S13.s_637
    | 42, _ => exact S10.s_650
    | 43, _ => exact S6.s_662
    | 44, _ => exact S2.s_674
    | 45, _ => exact S11.s_699
    | 46, _ => exact S9.s_729
    | 47, _ => exact S4.s_772
    | 48, _ => exact S15.s_799
    | 49, _ => exact S10.s_810
    | 50, _ => exact S4.s_820
    | 51, _ => exact not_wins_transpose_iff (opp' := 1125900980584449) (defn' := 68853694464) (by decide) (by decide) S6.s_822
    | 52, _ => exact not_wins_transpose_iff (opp' := 1126174784749569) (defn' := 68853694464) (by decide) (by decide) S8.s_824
    | 53, _ => exact not_wins_transpose_iff (opp' := 1196268651020289) (defn' := 68853694464) (by decide) (by decide) S10.s_826
    | 54, _ => exact S6.s_870
    | 55, _ => exact S7.s_903
    | 56, _ => exact not_wins_transpose_iff (opp' := 1125899906842753) (defn' := 68853694464) (by decide) (by decide) S2.s_818
    | 57, _ => exact not_wins_transpose_iff (opp' := 1125899906875393) (defn' := 68853694464) (by decide) (by decide) S3.s_819
    | 58, _ => exact not_wins_transpose_iff (opp' := 1125899915231233) (defn' := 68853694464) (by decide) (by decide) S5.s_821
    | 59, _ => exact not_wins_transpose_iff (opp' := 1125902054326273) (defn' := 68853694464) (by decide) (by decide) S7.s_823
    | 60, _ => exact not_wins_transpose_iff (opp' := 1126449662656513) (defn' := 68853694464) (by decide) (by decide) S9.s_825
    | 61, _ => exact not_wins_transpose_iff (opp' := 1266637395197953) (defn' := 68853694464) (by decide) (by decide) S11.s_827
    | 62, _ => exact not_wins_transpose_iff (opp' := 37154696925806593) (defn' := 68853694464) (by decide) (by decide) S1.s_929
    | 63, _ => exact S4.s_980
    | b2 + 64, hb2 => omega
  | 23, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) (by rfl) (by decide) (by rfl) (by rfl)
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => cases hfree2
    | 1, _ => exact S7.s_279
    | 2, _ => exact S8.s_280
    | 3, _ => exact S9.s_281
    | 4, _ => exact S10.s_282
    | 5, _ => exact S11.s_283
    | 6, _ => exact S12.s_284
    | 7, _ => exact S13.s_285
    | 8, _ => exact S14.s_286
    | 9, _ => exact S15.s_287
    | 10, _ => exact S0.s_288
    | 11, _ => exact S1.s_289
    | 12, _ => exact S2.s_290
    | 13, _ => exact S3.s_291
    | 14, _ => exact S4.s_292
    | 15, _ => exact S5.s_293
    | 16, _ => exact S6.s_294
    | 17, _ => exact S7.s_295
    | 18, _ => exact S8.s_296
    | 19, _ => exact S9.s_297
    | 20, _ => exact S10.s_298
    | 21, _ => exact S11.s_299
    | 22, _ => exact S12.s_300
    | 23, _ => cases hfree2
    | 24, _ => exact S11.s_315
    | 25, _ => exact S9.s_329
    | 26, _ => exact S6.s_342
    | 27, _ => cases hfree2
    | 28, _ => exact S13.s_365
    | 29, _ => exact S7.s_391
    | 30, _ => exact S2.s_418
    | 31, _ => exact S14.s_446
    | 32, _ => exact S0.s_464
    | 33, _ => exact S15.s_479
    | 34, _ => exact S13.s_493
    | 35, _ => exact S10.s_506
    | 36, _ => cases hfree2
    | 37, _ => exact S5.s_533
    | 38, _ => exact S7.s_567
    | 39, _ => exact S10.s_602
    | 40, _ => exact S0.s_624
    | 41, _ => exact S14.s_638
    | 42, _ => exact S11.s_651
    | 43, _ => exact S7.s_663
    | 44, _ => exact S3.s_675
    | 45, _ => exact S12.s_700
    | 46, _ => exact S10.s_730
    | 47, _ => exact S5.s_773
    | 48, _ => exact S0.s_800
    | 49, _ => exact S11.s_811
    | 50, _ => exact S5.s_821
    | 51, _ => exact S14.s_830
    | 52, _ => exact S7.s_839
    | 53, _ => exact S15.s_847
    | 54, _ => exact S7.s_871
    | 55, _ => exact S8.s_904
    | 56, _ => exact S8.s_936
    | 57, _ => exact S14.s_942
    | 58, _ => exact S3.s_947
    | 59, _ => exact not_wins_transpose_iff (opp' := 288230378299195393) (defn' := 68853694464) (by decide) (by decide) S4.s_948
    | 60, _ => exact not_wins_transpose_iff (opp' := 288230925907525633) (defn' := 68853694464) (by decide) (by decide) S5.s_949
    | 61, _ => exact not_wins_transpose_iff (opp' := 288371113640067073) (defn' := 68853694464) (by decide) (by decide) S6.s_950
    | 62, _ => exact not_wins_transpose_iff (opp' := 324259173170675713) (defn' := 68853694464) (by decide) (by decide) S7.s_951
    | 63, _ => exact S5.s_981
    | b2 + 64, hb2 => omega
  | 24, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) (by rfl) (by decide) (by rfl) (by rfl)
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => cases hfree2
    | 1, _ => exact not_wins_transpose_iff (opp' := 265) (defn' := 68853694464) (by decide) (by decide) S3.s_83
    | 2, _ => exact not_wins_transpose_iff (opp' := 65545) (defn' := 68853694464) (by decide) (by decide) S5.s_165
    | 3, _ => exact S13.s_301
    | 4, _ => exact S14.s_302
    | 5, _ => exact S15.s_303
    | 6, _ => exact S0.s_304
    | 7, _ => exact S1.s_305
    | 8, _ => exact not_wins_transpose_iff (opp' := 11) (defn' := 68853694464) (by decide) (by decide) S13.s_61
    | 9, _ => exact not_wins_transpose_iff (opp' := 521) (defn' := 68853694464) (by decide) (by decide) S10.s_90
    | 10, _ => exact not_wins_transpose_iff (opp' := 131081) (defn' := 68853694464) (by decide) (by decide) S0.s_176
    | 11, _ => exact S2.s_306
    | 12, _ => exact S3.s_307
    | 13, _ => exact S4.s_308
    | 14, _ => exact S5.s_309
    | 15, _ => exact S6.s_310
    | 16, _ => exact not_wins_transpose_iff (opp' := 13) (defn' := 68853694464) (by decide) (by decide) S14.s_62
    | 17, _ => exact not_wins_transpose_iff (opp' := 1033) (defn' := 68853694464) (by decide) (by decide) S1.s_97
    | 18, _ => exact not_wins_transpose_iff (opp' := 262153) (defn' := 68853694464) (by decide) (by decide) S13.s_189
    | 19, _ => exact S7.s_311
    | 20, _ => exact S8.s_312
    | 21, _ => exact S9.s_313
    | 22, _ => exact S10.s_314
    | 23, _ => exact S11.s_315
    | 24, _ => cases hfree2
    | 25, _ => exact not_wins_transpose_iff (opp' := 2057) (defn' := 68853694464) (by decide) (by decide) S10.s_106
    | 26, _ => exact not_wins_transpose_iff (opp' := 524297) (defn' := 68853694464) (by decide) (by decide) S11.s_203
    | 27, _ => cases hfree2
    | 28, _ => exact S14.s_366
    | 29, _ => exact S8.s_392
    | 30, _ => exact S3.s_419
    | 31, _ => exact S15.s_447
    | 32, _ => exact not_wins_transpose_iff (opp' := 25) (defn' := 68853694464) (by decide) (by decide) S1.s_65
    | 33, _ => exact not_wins_transpose_iff (opp' := 4105) (defn' := 68853694464) (by decide) (by decide) S4.s_116
    | 34, _ => exact not_wins_transpose_iff (opp' := 1048585) (defn' := 68853694464) (by decide) (by decide) S13.s_221
    | 35, _ => exact not_wins_transpose_iff (opp' := 268435465) (defn' := 68853694464) (by decide) (by decide) S9.s_345
    | 36, _ => cases hfree2
    | 37, _ => exact S6.s_534
    | 38, _ => exact S8.s_568
    | 39, _ => exact S11.s_603
    | 40, _ => exact not_wins_transpose_iff (opp' := 41) (defn' := 68853694464) (by decide) (by decide) S4.s_68
    | 41, _ => exact not_wins_transpose_iff (opp' := 8201) (defn' := 68853694464) (by decide) (by decide) S15.s_127
    | 42, _ => exact not_wins_transpose_iff (opp' := 2097161) (defn' := 68853694464) (by decide) (by decide) S0.s_240
    | 43, _ => exact not_wins_transpose_iff (opp' := 536870921) (defn' := 68853694464) (by decide) (by decide) S3.s_371
    | 44, _ => exact not_wins_transpose_iff (opp' := 137438953481) (defn' := 68853694464) (by decide) (by decide) S1.s_513
    | 45, _ => exact not_wins_transpose_iff (opp' := 35184372088841) (defn' := 68853694464) (by decide) (by decide) S11.s_683
    | 46, _ => exact S11.s_731
    | 47, _ => exact S6.s_774
    | 48, _ => exact not_wins_transpose_iff (opp' := 73) (defn' := 68853694464) (by decide) (by decide) S8.s_72
    | 49, _ => exact not_wins_transpose_iff (opp' := 16393) (defn' := 68853694464) (by decide) (by decide) S11.s_139
    | 50, _ => exact not_wins_transpose_iff (opp' := 4194313) (defn' := 68853694464) (by decide) (by decide) S4.s_260
    | 51, _ => exact not_wins_transpose_iff (opp' := 1073741833) (defn' := 68853694464) (by decide) (by decide) S14.s_398
    | 52, _ => exact not_wins_transpose_iff (opp' := 274877906953) (defn' := 68853694464) (by decide) (by decide) S3.s_547
    | 53, _ => exact not_wins_transpose_iff (opp' := 70368744177673) (defn' := 68853694464) (by decide) (by decide) S6.s_710
    | 54, _ => exact not_wins_transpose_iff (opp' := 18014398509481993) (defn' := 68853694464) (by decide) (by decide) S6.s_854
    | 55, _ => exact S9.s_905
    | 56, _ => exact not_wins_transpose_iff (opp' := 137) (defn' := 68853694464) (by decide) (by decide) S13.s_77
    | 57, _ => exact not_wins_transpose_iff (opp' := 32777) (defn' := 68853694464) (by decide) (by decide) S8.s_152
    | 58, _ => exact not_wins_transpose_iff (opp' := 8388617) (defn' := 68853694464) (by decide) (by decide) S9.s_281
    | 59, _ => exact not_wins_transpose_iff (opp' := 2147483657) (defn' := 68853694464) (by decide) (by decide) S10.s_426
    | 60, _ => exact not_wins_transpose_iff (opp' := 549755813897) (defn' := 68853694464) (by decide) (by decide) S6.s_582
    | 61, _ => exact not_wins_transpose_iff (opp' := 140737488355337) (defn' := 68853694464) (by decide) (by decide) S1.s_753
    | 62, _ => exact not_wins_transpose_iff (opp' := 36028797018963977) (defn' := 68853694464) (by decide) (by decide) S4.s_884
    | 63, _ => exact not_wins_transpose_iff (opp' := 9223372036854775817) (defn' := 68853694464) (by decide) (by decide) S4.s_964
    | b2 + 64, hb2 => omega
  | 25, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) (by rfl) (by decide) (by rfl) (by rfl)
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => cases hfree2
    | 1, _ => exact not_wins_transpose_iff (opp' := 2305) (defn' := 68853694464) (by decide) (by decide) S15.s_111
    | 2, _ => exact not_wins_transpose_iff (opp' := 67585) (defn' := 68853694464) (by decide) (by decide) S11.s_171
    | 3, _ => exact not_wins_transpose_iff (opp' := 16779265) (defn' := 68853694464) (by decide) (by decide) S2.s_306
    | 4, _ => exact S12.s_316
    | 5, _ => exact S13.s_317
    | 6, _ => exact S14.s_318
    | 7, _ => exact S15.s_319
    | 8, _ => exact not_wins_transpose_iff (opp' := 2051) (defn' := 68853694464) (by decide) (by decide) S8.s_104
    | 9, _ => exact not_wins_transpose_iff (opp' := 2561) (defn' := 68853694464) (by decide) (by decide) S0.s_112
    | 10, _ => exact not_wins_transpose_iff (opp' := 133121) (defn' := 68853694464) (by decide) (by decide) S6.s_182
    | 11, _ => exact S0.s_320
    | 12, _ => exact S1.s_321
    | 13, _ => exact S2.s_322
    | 14, _ => exact S3.s_323
    | 15, _ => exact S4.s_324
    | 16, _ => exact not_wins_transpose_iff (opp' := 2053) (defn' := 68853694464) (by decide) (by decide) S9.s_105
    | 17, _ => exact not_wins_transpose_iff (opp' := 3073) (defn' := 68853694464) (by decide) (by decide) S1.s_113
    | 18, _ => exact not_wins_transpose_iff (opp' := 264193) (defn' := 68853694464) (by decide) (by decide) S4.s_196
    | 19, _ => exact S5.s_325
    | 20, _ => exact S6.s_326
    | 21, _ => exact S7.s_327
    | 22, _ => exact S8.s_328
    | 23, _ => exact S9.s_329
    | 24, _ => exact not_wins_transpose_iff (opp' := 2057) (defn' := 68853694464) (by decide) (by decide) S10.s_106
    | 25, _ => cases hfree2
    | 26, _ => exact not_wins_transpose_iff (opp' := 526337) (defn' := 68853694464) (by decide) (by decide) S3.s_211
    | 27, _ => cases hfree2
    | 28, _ => exact S15.s_367
    | 29, _ => exact S9.s_393
    | 30, _ => exact S4.s_420
    | 31, _ => exact S0.s_448
    | 32, _ => exact not_wins_transpose_iff (opp' := 2065) (defn' := 68853694464) (by decide) (by decide) S11.s_107
    | 33, _ => exact not_wins_transpose_iff (opp' := 6145) (defn' := 68853694464) (by decide) (by decide) S12.s_124
    | 34, _ => exact not_wins_transpose_iff (opp' := 1050625) (defn' := 68853694464) (by decide) (by decide) S5.s_229
    | 35, _ => exact not_wins_transpose_iff (opp' := 268437505) (defn' := 68853694464) (by decide) (by decide) S1.s_353
    | 36, _ => cases hfree2
    | 37, _ => exact S7.s_535
    | 38, _ => exact S9.s_569
    | 39, _ => exact S12.s_604
    | 40, _ => exact not_wins_transpose_iff (opp' := 2081) (defn' := 68853694464) (by decide) (by decide) S12.s_108
    | 41, _ => exact not_wins_transpose_iff (opp' := 10241) (defn' := 68853694464) (by decide) (by decide) S7.s_135
    | 42, _ => exact not_wins_transpose_iff (opp' := 2099201) (defn' := 68853694464) (by decide) (by decide) S8.s_248
    | 43, _ => exact not_wins_transpose_iff (opp' := 536872961) (defn' := 68853694464) (by decide) (by decide) S11.s_379
    | 44, _ => exact not_wins_transpose_iff (opp' := 137438955521) (defn' := 68853694464) (by decide) (by decide) S9.s_521
    | 45, _ => exact not_wins_transpose_iff (opp' := 35184372090881) (defn' := 68853694464) (by decide) (by decide) S2.s_690
    | 46, _ => exact S12.s_732
    | 47, _ => exact S7.s_775
    | 48, _ => exact not_wins_transpose_iff (opp' := 2113) (defn' := 68853694464) (by decide) (by decide) S13.s_109
    | 49, _ => exact not_wins_transpose_iff (opp' := 18433) (defn' := 68853694464) (by decide) (by decide) S3.s_147
    | 50, _ => exact not_wins_transpose_iff (opp' := 4196353) (defn' := 68853694464) (by decide) (by decide) S12.s_268
    | 51, _ => exact not_wins_transpose_iff (opp' := 1073743873) (defn' := 68853694464) (by decide) (by decide) S6.s_406
    | 52, _ => exact not_wins_transpose_iff (opp' := 274877908993) (defn' := 68853694464) (by decide) (by decide) S11.s_555
    | 53, _ => exact not_wins_transpose_iff (opp' := 70368744179713) (defn' := 68853694464) (by decide) (by decide) S14.s_718
    | 54, _ => exact not_wins_transpose_iff (opp' := 18014398509484033) (defn' := 68853694464) (by decide) (by decide) S13.s_861
    | 55, _ => exact S10.s_906
    | 56, _ => exact not_wins_transpose_iff (opp' := 2177) (defn' := 68853694464) (by decide) (by decide) S14.s_110
    | 57, _ => exact not_wins_transpose_iff (opp' := 34817) (defn' := 68853694464) (by decide) (by decide) S0.s_160
    | 58, _ => exact not_wins_transpose_iff (opp' := 8390657) (defn' := 68853694464) (by decide) (by decide) S1.s_289
    | 59, _ => exact not_wins_transpose_iff (opp' := 2147485697) (defn' := 68853694464) (by decide) (by decide) S2.s_434
    | 60, _ => exact not_wins_transpose_iff (opp' := 549755815937) (defn' := 68853694464) (by decide) (by decide) S14.s_590
    | 61, _ => exact not_wins_transpose_iff (opp' := 140737488357377) (defn' := 68853694464) (by decide) (by decide) S9.s_761
    | 62, _ => exact not_wins_transpose_iff (opp' := 36028797018966017) (defn' := 68853694464) (by decide) (by decide) S12.s_892
    | 63, _ => exact not_wins_transpose_iff (opp' := 9223372036854777857) (defn' := 68853694464) (by decide) (by decide) S11.s_971
    | b2 + 64, hb2 => omega
  | 26, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) (by rfl) (by decide) (by rfl) (by rfl)
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => cases hfree2
    | 1, _ => exact not_wins_transpose_iff (opp' := 524545) (defn' := 68853694464) (by decide) (by decide) S0.s_208
    | 2, _ => exact not_wins_transpose_iff (opp' := 589825) (defn' := 68853694464) (by decide) (by decide) S8.s_216
    | 3, _ => exact not_wins_transpose_iff (opp' := 17301505) (defn' := 68853694464) (by decide) (by decide) S7.s_311
    | 4, _ => exact S10.s_330
    | 5, _ => exact S11.s_331
    | 6, _ => exact S12.s_332
    | 7, _ => exact S13.s_333
    | 8, _ => exact not_wins_transpose_iff (opp' := 524291) (defn' := 68853694464) (by decide) (by decide) S9.s_201
    | 9, _ => exact not_wins_transpose_iff (opp' := 524801) (defn' := 68853694464) (by decide) (by decide) S1.s_209
    | 10, _ => exact not_wins_transpose_iff (opp' := 655361) (defn' := 68853694464) (by decide) (by decide) S9.s_217
    | 11, _ => exact not_wins_transpose_iff (opp' := 34078721) (defn' := 68853694464) (by decide) (by decide) S5.s_325
    | 12, _ => exact S14.s_334
    | 13, _ => exact S15.s_335
    | 14, _ => exact S0.s_336
    | 15, _ => exact S1.s_337
    | 16, _ => exact not_wins_transpose_iff (opp' := 524293) (defn' := 68853694464) (by decide) (by decide) S10.s_202
    | 17, _ => exact not_wins_transpose_iff (opp' := 525313) (defn' := 68853694464) (by decide) (by decide) S2.s_210
    | 18, _ => exact not_wins_transpose_iff (opp' := 786433) (defn' := 68853694464) (by decide) (by decide) S10.s_218
    | 19, _ => exact S2.s_338
    | 20, _ => exact S3.s_339
    | 21, _ => exact S4.s_340
    | 22, _ => exact S5.s_341
    | 23, _ => exact S6.s_342
    | 24, _ => exact not_wins_transpose_iff (opp' := 524297) (defn' := 68853694464) (by decide) (by decide) S11.s_203
    | 25, _ => exact not_wins_transpose_iff (opp' := 526337) (defn' := 68853694464) (by decide) (by decide) S3.s_211
    | 26, _ => cases hfree2
    | 27, _ => cases hfree2
    | 28, _ => exact S0.s_368
    | 29, _ => exact S10.s_394
    | 30, _ => exact S5.s_421
    | 31, _ => exact S1.s_449
    | 32, _ => exact not_wins_transpose_iff (opp' := 524305) (defn' := 68853694464) (by decide) (by decide) S12.s_204
    | 33, _ => exact not_wins_transpose_iff (opp' := 528385) (defn' := 68853694464) (by decide) (by decide) S4.s_212
    | 34, _ => exact not_wins_transpose_iff (opp' := 1572865) (defn' := 68853694464) (by decide) (by decide) S13.s_237
    | 35, _ => exact not_wins_transpose_iff (opp' := 268959745) (defn' := 68853694464) (by decide) (by decide) S9.s_361
    | 36, _ => cases hfree2
    | 37, _ => exact S8.s_536
    | 38, _ => exact S10.s_570
    | 39, _ => exact S13.s_605
    | 40, _ => exact not_wins_transpose_iff (opp' := 524321) (defn' := 68853694464) (by decide) (by decide) S13.s_205
    | 41, _ => exact not_wins_transpose_iff (opp' := 532481) (defn' := 68853694464) (by decide) (by decide) S5.s_213
    | 42, _ => exact not_wins_transpose_iff (opp' := 2621441) (defn' := 68853694464) (by decide) (by decide) S0.s_256
    | 43, _ => exact not_wins_transpose_iff (opp' := 537395201) (defn' := 68853694464) (by decide) (by decide) S3.s_387
    | 44, _ => exact not_wins_transpose_iff (opp' := 137439477761) (defn' := 68853694464) (by decide) (by decide) S1.s_529
    | 45, _ => exact not_wins_transpose_iff (opp' := 35184372613121) (defn' := 68853694464) (by decide) (by decide) S8.s_696
    | 46, _ => exact S13.s_733
    | 47, _ => exact S8.s_776
    | 48, _ => exact not_wins_transpose_iff (opp' := 524353) (defn' := 68853694464) (by decide) (by decide) S14.s_206
    | 49, _ => exact not_wins_transpose_iff (opp' := 540673) (defn' := 68853694464) (by decide) (by decide) S6.s_214
    | 50, _ => exact not_wins_transpose_iff (opp' := 4718593) (defn' := 68853694464) (by decide) (by decide) S4.s_276
    | 51, _ => exact not_wins_transpose_iff (opp' := 1074266113) (defn' := 68853694464) (by decide) (by decide) S14.s_414
    | 52, _ => exact not_wins_transpose_iff (opp' := 274878431233) (defn' := 68853694464) (by decide) (by decide) S3.s_563
    | 53, _ => exact not_wins_transpose_iff (opp' := 70368744701953) (defn' := 68853694464) (by decide) (by decide) S6.s_726
    | 54, _ => exact not_wins_transpose_iff (opp' := 18014398510006273) (defn' := 68853694464) (by decide) (by decide) S3.s_867
    | 55, _ => exact S11.s_907
    | 56, _ => exact not_wins_transpose_iff (opp' := 524417) (defn' := 68853694464) (by decide) (by decide) S15.s_207
    | 57, _ => exact not_wins_transpose_iff (opp' := 557057) (defn' := 68853694464) (by decide) (by decide) S7.s_215
    | 58, _ => exact not_wins_transpose_iff (opp' := 8912897) (defn' := 68853694464) (by decide) (by decide) S9.s_297
    | 59, _ => exact not_wins_transpose_iff (opp' := 2148007937) (defn' := 68853694464) (by decide) (by decide) S10.s_442
    | 60, _ => exact not_wins_transpose_iff (opp' := 549756338177) (defn' := 68853694464) (by decide) (by decide) S6.s_598
    | 61, _ => exact not_wins_transpose_iff (opp' := 140737488879617) (defn' := 68853694464) (by decide) (by decide) S1.s_769
    | 62, _ => exact not_wins_transpose_iff (opp' := 36028797019488257) (defn' := 68853694464) (by decide) (by decide) S4.s_900
    | 63, _ => exact not_wins_transpose_iff (opp' := 9223372036855300097) (defn' := 68853694464) (by decide) (by decide) S1.s_977
    | b2 + 64, hb2 => omega
  | 27, _ => cases hfree1
  | 28, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) (by rfl) (by decide) (by rfl) (by rfl)
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => cases hfree2
    | 1, _ => exact S7.s_343
    | 2, _ => exact S8.s_344
    | 3, _ => exact S9.s_345
    | 4, _ => exact S10.s_346
    | 5, _ => exact S11.s_347
    | 6, _ => exact S12.s_348
    | 7, _ => exact S13.s_349
    | 8, _ => exact S14.s_350
    | 9, _ => exact S15.s_351
    | 10, _ => exact S0.s_352
    | 11, _ => exact S1.s_353
    | 12, _ => exact S2.s_354
    | 13, _ => exact S3.s_355
    | 14, _ => exact S4.s_356
    | 15, _ => exact S5.s_357
    | 16, _ => exact S6.s_358
    | 17, _ => exact S7.s_359
    | 18, _ => exact S8.s_360
    | 19, _ => exact S9.s_361
    | 20, _ => exact S10.s_362
    | 21, _ => exact S11.s_363
    | 22, _ => exact S12.s_364
    | 23, _ => exact S13.s_365
    | 24, _ => exact S14.s_366
    | 25, _ => exact S15.s_367
    | 26, _ => exact S0.s_368
    | 27, _ => cases hfree2
    | 28, _ => cases hfree2
    | 29, _ => exact S11.s_395
    | 30, _ => exact S6.s_422
    | 31, _ => exact S2.s_450
    | 32, _ => exact S1.s_465
    | 33, _ => exact S0.s_480
    | 34, _ => exact S14.s_494
    | 35, _ => exact S11.s_507
    | 36, _ => cases hfree2
    | 37, _ => exact S9.s_537
    | 38, _ => exact S11.s_571
    | 39, _ => exact S14.s_606
    | 40, _ => exact not_wins_transpose_iff (opp' := 34359738401) (defn' := 68853694464) (by decide) (by decide) S2.s_498
    | 41, _ => exact not_wins_transpose_iff (opp' := 34359746561) (defn' := 68853694464) (by decide) (by decide) S5.s_501
    | 42, _ => exact not_wins_transpose_iff (opp' := 34361835521) (defn' := 68853694464) (by decide) (by decide) S8.s_504
    | 43, _ => exact not_wins_transpose_iff (opp' := 34896609281) (defn' := 68853694464) (by decide) (by decide) S12.s_508
    | 44, _ => exact not_wins_transpose_iff (opp' := 171798691841) (defn' := 68853694464) (by decide) (by decide) S0.s_544
    | 45, _ => exact S13.s_701
    | 46, _ => exact S14.s_734
    | 47, _ => exact S9.s_777
    | 48, _ => exact not_wins_transpose_iff (opp' := 34359738433) (defn' := 68853694464) (by decide) (by decide) S3.s_499
    | 49, _ => exact not_wins_transpose_iff (opp' := 34359754753) (defn' := 68853694464) (by decide) (by decide) S6.s_502
    | 50, _ => exact not_wins_transpose_iff (opp' := 34363932673) (defn' := 68853694464) (by decide) (by decide) S9.s_505
    | 51, _ => exact not_wins_transpose_iff (opp' := 35433480193) (defn' := 68853694464) (by decide) (by decide) S13.s_509
    | 52, _ => exact not_wins_transpose_iff (opp' := 309237645313) (defn' := 68853694464) (by decide) (by decide) S2.s_578
    | 53, _ => exact not_wins_transpose_iff (opp' := 70403103916033) (defn' := 68853694464) (by decide) (by decide) S5.s_741
    | 54, _ => exact S8.s_872
    | 55, _ => exact S12.s_908
    | 56, _ => exact not_wins_transpose_iff (opp' := 34359738497) (defn' := 68853694464) (by decide) (by decide) S4.s_500
    | 57, _ => exact not_wins_transpose_iff (opp' := 34359771137) (defn' := 68853694464) (by decide) (by decide) S7.s_503
    | 58, _ => exact not_wins_transpose_iff (opp' := 34368126977) (defn' := 68853694464) (by decide) (by decide) S10.s_506
    | 59, _ => exact not_wins_transpose_iff (opp' := 36507222017) (defn' := 68853694464) (by decide) (by decide) S14.s_510
    | 60, _ => exact not_wins_transpose_iff (opp' := 584115552257) (defn' := 68853694464) (by decide) (by decide) S5.s_613
    | 61, _ => exact not_wins_transpose_iff (opp' := 140771848093697) (defn' := 68853694464) (by decide) (by decide) S0.s_784
    | 62, _ => exact not_wins_transpose_iff (opp' := 36028831378702337) (defn' := 68853694464) (by decide) (by decide) S3.s_915
    | 63, _ => exact S6.s_982
    | b2 + 64, hb2 => omega
  | 29, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) (by rfl) (by decide) (by rfl) (by rfl)
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => cases hfree2
    | 1, _ => exact S1.s_369
    | 2, _ => exact S2.s_370
    | 3, _ => exact S3.s_371
    | 4, _ => exact S4.s_372
    | 5, _ => exact S5.s_373
    | 6, _ => exact S6.s_374
    | 7, _ => exact S7.s_375
    | 8, _ => exact S8.s_376
    | 9, _ => exact S9.s_377
    | 10, _ => exact S10.s_378
    | 11, _ => exact S11.s_379
    | 12, _ => exact S12.s_380
    | 13, _ => exact S13.s_381
    | 14, _ => exact S14.s_382
    | 15, _ => exact S15.s_383
    | 16, _ => exact S0.s_384
    | 17, _ => exact S1.s_385
    | 18, _ => exact S2.s_386
    | 19, _ => exact S3.s_387
    | 20, _ => exact S4.s_388
    | 21, _ => exact S5.s_389
    | 22, _ => exact S6.s_390
    | 23, _ => exact S7.s_391
    | 24, _ => exact S8.s_392
    | 25, _ => exact S9.s_393
    | 26, _ => exact S10.s_394
    | 27, _ => cases hfree2
    | 28, _ => exact S11.s_395
    | 29, _ => cases hfree2
    | 30, _ => exact S7.s_423
    | 31, _ => exact S3.s_451
    | 32, _ => exact S2.s_466
    | 33, _ => exact S1.s_481
    | 34, _ => exact S15.s_495
    | 35, _ => exact S12.s_508
    | 36, _ => cases hfree2
    | 37, _ => exact S10.s_538
    | 38, _ => exact S12.s_572
    | 39, _ => exact S15.s_607
    | 40, _ => exact S1.s_625
    | 41, _ => exact S15.s_639
    | 42, _ => exact S12.s_652
    | 43, _ => exact S8.s_664
    | 44, _ => exact not_wins_transpose_iff (opp' := 8933531975681) (defn' := 68853694464) (by decide) (by decide) S11.s_667
    | 45, _ => exact S14.s_702
    | 46, _ => exact S15.s_735
    | 47, _ => exact S10.s_778
    | 48, _ => exact not_wins_transpose_iff (opp' := 8796093022273) (defn' := 68853694464) (by decide) (by decide) S2.s_658
    | 49, _ => exact not_wins_transpose_iff (opp' := 8796093038593) (defn' := 68853694464) (by decide) (by decide) S4.s_660
    | 50, _ => exact not_wins_transpose_iff (opp' := 8796097216513) (defn' := 68853694464) (by decide) (by decide) S6.s_662
    | 51, _ => exact not_wins_transpose_iff (opp' := 8797166764033) (defn' := 68853694464) (by decide) (by decide) S9.s_665
    | 52, _ => exact not_wins_transpose_iff (opp' := 9070970929153) (defn' := 68853694464) (by decide) (by decide) S12.s_668
    | 53, _ => exact not_wins_transpose_iff (opp' := 79164837199873) (defn' := 68853694464) (by decide) (by decide) S12.s_748
    | 54, _ => exact S9.s_873
    | 55, _ => exact S13.s_909
    | 56, _ => exact not_wins_transpose_iff (opp' := 8796093022337) (defn' := 68853694464) (by decide) (by decide) S3.s_659
    | 57, _ => exact not_wins_transpose_iff (opp' := 8796093054977) (defn' := 68853694464) (by decide) (by decide) S5.s_661
    | 58, _ => exact not_wins_transpose_iff (opp' := 8796101410817) (defn' := 68853694464) (by decide) (by decide) S7.s_663
    | 59, _ => exact not_wins_transpose_iff (opp' := 8798240505857) (defn' := 68853694464) (by decide) (by decide) S10.s_666
    | 60, _ => exact not_wins_transpose_iff (opp' := 9345848836097) (defn' := 68853694464) (by decide) (by decide) S13.s_669
    | 61, _ => exact not_wins_transpose_iff (opp' := 149533581377537) (defn' := 68853694464) (by decide) (by decide) S7.s_791
    | 62, _ => exact not_wins_transpose_iff (opp' := 36037593111986177) (defn' := 68853694464) (by decide) (by decide) S10.s_922
    | 63, _ => exact S7.s_983
    | b2 + 64, hb2 => omega
  | 30, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) (by rfl) (by decide) (by rfl) (by rfl)
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => cases hfree2
    | 1, _ => exact S12.s_396
    | 2, _ => exact S13.s_397
    | 3, _ => exact S14.s_398
    | 4, _ => exact S15.s_399
    | 5, _ => exact S0.s_400
    | 6, _ => exact S1.s_401
    | 7, _ => exact S2.s_402
    | 8, _ => exact S3.s_403
    | 9, _ => exact S4.s_404
    | 10, _ => exact S5.s_405
    | 11, _ => exact S6.s_406
    | 12, _ => exact S7.s_407
    | 13, _ => exact S8.s_408
    | 14, _ => exact S9.s_409
    | 15, _ => exact S10.s_410
    | 16, _ => exact S11.s_411
    | 17, _ => exact S12.s_412
    | 18, _ => exact S13.s_413
    | 19, _ => exact S14.s_414
    | 20, _ => exact S15.s_415
    | 21, _ => exact S0.s_416
    | 22, _ => exact S1.s_417
    | 23, _ => exact S2.s_418
    | 24, _ => exact S3.s_419
    | 25, _ => exact S4.s_420
    | 26, _ => exact S5.s_421
    | 27, _ => cases hfree2
    | 28, _ => exact S6.s_422
    | 29, _ => exact S7.s_423
    | 30, _ => cases hfree2
    | 31, _ => exact S4.s_452
    | 32, _ => exact S3.s_467
    | 33, _ => exact S2.s_482
    | 34, _ => exact S0.s_496
    | 35, _ => exact S13.s_509
    | 36, _ => cases hfree2
    | 37, _ => exact S11.s_539
    | 38, _ => exact S13.s_573
    | 39, _ => exact S0.s_608
    | 40, _ => exact S2.s_626
    | 41, _ => exact S0.s_640
    | 42, _ => exact S13.s_653
    | 43, _ => exact S9.s_665
    | 44, _ => exact S4.s_676
    | 45, _ => exact S15.s_703
    | 46, _ => exact S0.s_736
    | 47, _ => exact S11.s_779
    | 48, _ => exact S1.s_801
    | 49, _ => exact S12.s_812
    | 50, _ => exact S6.s_822
    | 51, _ => exact S15.s_831
    | 52, _ => exact not_wins_transpose_iff (opp' := 2252074691592193) (defn' := 68853694464) (by decide) (by decide) S1.s_833
    | 53, _ => exact not_wins_transpose_iff (opp' := 2322168557862913) (defn' := 68853694464) (by decide) (by decide) S3.s_835
    | 54, _ => exact S10.s_874
    | 55, _ => exact S14.s_910
    | 56, _ => exact not_wins_transpose_iff (opp' := 2251799813685377) (defn' := 68853694464) (by decide) (by decide) S12.s_828
    | 57, _ => exact not_wins_transpose_iff (opp' := 2251799813718017) (defn' := 68853694464) (by decide) (by decide) S13.s_829
    | 58, _ => exact not_wins_transpose_iff (opp' := 2251799822073857) (defn' := 68853694464) (by decide) (by decide) S14.s_830
    | 59, _ => exact not_wins_transpose_iff (opp' := 2251801961168897) (defn' := 68853694464) (by decide) (by decide) S0.s_832
    | 60, _ => exact not_wins_transpose_iff (opp' := 2252349569499137) (defn' := 68853694464) (by decide) (by decide) S2.s_834
    | 61, _ => exact not_wins_transpose_iff (opp' := 2392537302040577) (defn' := 68853694464) (by decide) (by decide) S4.s_836
    | 62, _ => exact not_wins_transpose_iff (opp' := 38280596832649217) (defn' := 68853694464) (by decide) (by decide) S2.s_930
    | 63, _ => exact S8.s_984
    | b2 + 64, hb2 => omega
  | 31, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) (by rfl) (by decide) (by rfl) (by rfl)
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => cases hfree2
    | 1, _ => exact S8.s_424
    | 2, _ => exact S9.s_425
    | 3, _ => exact S10.s_426
    | 4, _ => exact S11.s_427
    | 5, _ => exact S12.s_428
    | 6, _ => exact S13.s_429
    | 7, _ => exact S14.s_430
    | 8, _ => exact S15.s_431
    | 9, _ => exact S0.s_432
    | 10, _ => exact S1.s_433
    | 11, _ => exact S2.s_434
    | 12, _ => exact S3.s_435
    | 13, _ => exact S4.s_436
    | 14, _ => exact S5.s_437
    | 15, _ => exact S6.s_438
    | 16, _ => exact S7.s_439
    | 17, _ => exact S8.s_440
    | 18, _ => exact S9.s_441
    | 19, _ => exact S10.s_442
    | 20, _ => exact S11.s_443
    | 21, _ => exact S12.s_444
    | 22, _ => exact S13.s_445
    | 23, _ => exact S14.s_446
    | 24, _ => exact S15.s_447
    | 25, _ => exact S0.s_448
    | 26, _ => exact S1.s_449
    | 27, _ => cases hfree2
    | 28, _ => exact S2.s_450
    | 29, _ => exact S3.s_451
    | 30, _ => exact S4.s_452
    | 31, _ => cases hfree2
    | 32, _ => exact S4.s_468
    | 33, _ => exact S3.s_483
    | 34, _ => exact S1.s_497
    | 35, _ => exact S14.s_510
    | 36, _ => cases hfree2
    | 37, _ => exact S12.s_540
    | 38, _ => exact S14.s_574
    | 39, _ => exact S1.s_609
    | 40, _ => exact S3.s_627
    | 41, _ => exact S1.s_641
    | 42, _ => exact S14.s_654
    | 43, _ => exact S10.s_666
    | 44, _ => exact S5.s_677
    | 45, _ => exact S0.s_704
    | 46, _ => exact S1.s_737
    | 47, _ => exact S12.s_780
    | 48, _ => exact S2.s_802
    | 49, _ => exact S13.s_813
    | 50, _ => exact S7.s_823
    | 51, _ => exact S0.s_832
    | 52, _ => exact S8.s_840
    | 53, _ => exact S0.s_848
    | 54, _ => exact S11.s_875
    | 55, _ => exact S15.s_911
    | 56, _ => exact S9.s_937
    | 57, _ => exact S15.s_943
    | 58, _ => exact S4.s_948
    | 59, _ => exact S8.s_952
    | 60, _ => exact not_wins_transpose_iff (opp' := 576461302059237377) (defn' := 68853694464) (by decide) (by decide) S9.s_953
    | 61, _ => exact not_wins_transpose_iff (opp' := 576601489791778817) (defn' := 68853694464) (by decide) (by decide) S10.s_954
    | 62, _ => exact not_wins_transpose_iff (opp' := 612489549322387457) (defn' := 68853694464) (by decide) (by decide) S11.s_955
    | 63, _ => exact S9.s_985
    | b2 + 64, hb2 => omega
  | 32, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) (by rfl) (by decide) (by rfl) (by rfl)
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => cases hfree2
    | 1, _ => exact not_wins_transpose_iff (opp' := 273) (defn' := 68853694464) (by decide) (by decide) S4.s_84
    | 2, _ => exact not_wins_transpose_iff (opp' := 65553) (defn' := 68853694464) (by decide) (by decide) S6.s_166
    | 3, _ => exact not_wins_transpose_iff (opp' := 16777233) (defn' := 68853694464) (by decide) (by decide) S14.s_302
    | 4, _ => exact S5.s_453
    | 5, _ => exact S6.s_454
    | 6, _ => exact S7.s_455
    | 7, _ => exact S8.s_456
    | 8, _ => exact not_wins_transpose_iff (opp' := 19) (defn' := 68853694464) (by decide) (by decide) S15.s_63
    | 9, _ => exact not_wins_transpose_iff (opp' := 529) (defn' := 68853694464) (by decide) (by decide) S11.s_91
    | 10, _ => exact not_wins_transpose_iff (opp' := 131089) (defn' := 68853694464) (by decide) (by decide) S1.s_177
    | 11, _ => exact not_wins_transpose_iff (opp' := 33554449) (defn' := 68853694464) (by decide) (by decide) S12.s_316
    | 12, _ => exact S9.s_457
    | 13, _ => exact S10.s_458
    | 14, _ => exact S11.s_459
    | 15, _ => exact S12.s_460
    | 16, _ => exact not_wins_transpose_iff (opp' := 21) (defn' := 68853694464) (by decide) (by decide) S0.s_64
    | 17, _ => exact not_wins_transpose_iff (opp' := 1041) (defn' := 68853694464) (by decide) (by decide) S2.s_98
    | 18, _ => exact not_wins_transpose_iff (opp' := 262161) (defn' := 68853694464) (by decide) (by decide) S14.s_190
    | 19, _ => exact not_wins_transpose_iff (opp' := 67108881) (defn' := 68853694464) (by decide) (by decide) S10.s_330
    | 20, _ => exact S13.s_461
    | 21, _ => exact S14.s_462
    | 22, _ => exact S15.s_463
    | 23, _ => exact S0.s_464
    | 24, _ => exact not_wins_transpose_iff (opp' := 25) (defn' := 68853694464) (by decide) (by decide) S1.s_65
    | 25, _ => exact not_wins_transpose_iff (opp' := 2065) (defn' := 68853694464) (by decide) (by decide) S11.s_107
    | 26, _ => exact not_wins_transpose_iff (opp' := 524305) (defn' := 68853694464) (by decide) (by decide) S12.s_204
    | 27, _ => cases hfree2
    | 28, _ => exact S1.s_465
    | 29, _ => exact S2.s_466
    | 30, _ => exact S3.s_467
    | 31, _ => exact S4.s_468
    | 32, _ => cases hfree2
    | 33, _ => exact not_wins_transpose_iff (opp' := 4113) (defn' := 68853694464) (by decide) (by decide) S5.s_117
    | 34, _ => exact not_wins_transpose_iff (opp' := 1048593) (defn' := 68853694464) (by decide) (by decide) S14.s_222
    | 35, _ => exact not_wins_transpose_iff (opp' := 268435473) (defn' := 68853694464) (by decide) (by decide) S10.s_346
    | 36, _ => cases hfree2
    | 37, _ => exact S13.s_541
    | 38, _ => exact S15.s_575
    | 39, _ => exact S2.s_610
    | 40, _ => exact not_wins_transpose_iff (opp' := 49) (defn' := 68853694464) (by decide) (by decide) S5.s_69
    | 41, _ => exact not_wins_transpose_iff (opp' := 8209) (defn' := 68853694464) (by decide) (by decide) S0.s_128
    | 42, _ => exact not_wins_transpose_iff (opp' := 2097169) (defn' := 68853694464) (by decide) (by decide) S1.s_241
    | 43, _ => exact not_wins_transpose_iff (opp' := 536870929) (defn' := 68853694464) (by decide) (by decide) S4.s_372
    | 44, _ => exact not_wins_transpose_iff (opp' := 137438953489) (defn' := 68853694464) (by decide) (by decide) S2.s_514
    | 45, _ => exact not_wins_transpose_iff (opp' := 35184372088849) (defn' := 68853694464) (by decide) (by decide) S12.s_684
    | 46, _ => exact S2.s_738
    | 47, _ => exact S13.s_781
    | 48, _ => exact not_wins_transpose_iff (opp' := 81) (defn' := 68853694464) (by decide) (by decide) S9.s_73
    | 49, _ => exact not_wins_transpose_iff (opp' := 16401) (defn' := 68853694464) (by decide) (by decide) S12.s_140
    | 50, _ => exact not_wins_transpose_iff (opp' := 4194321) (defn' := 68853694464) (by decide) (by decide) S5.s_261
    | 51, _ => exact not_wins_transpose_iff (opp' := 1073741841) (defn' := 68853694464) (by decide) (by decide) S15.s_399
    | 52, _ => exact not_wins_transpose_iff (opp' := 274877906961) (defn' := 68853694464) (by decide) (by decide) S4.s_548
    | 53, _ => exact not_wins_transpose_iff (opp' := 70368744177681) (defn' := 68853694464) (by decide) (by decide) S7.s_711
    | 54, _ => exact not_wins_transpose_iff (opp' := 18014398509482001) (defn' := 68853694464) (by decide) (by decide) S7.s_855
    | 55, _ => exact S0.s_912
    | 56, _ => exact not_wins_transpose_iff (opp' := 145) (defn' := 68853694464) (by decide) (by decide) S14.s_78
    | 57, _ => exact not_wins_transpose_iff (opp' := 32785) (defn' := 68853694464) (by decide) (by decide) S9.s_153
    | 58, _ => exact not_wins_transpose_iff (opp' := 8388625) (defn' := 68853694464) (by decide) (by decide) S10.s_282
    | 59, _ => exact not_wins_transpose_iff (opp' := 2147483665) (defn' := 68853694464) (by decide) (by decide) S11.s_427
    | 60, _ => exact not_wins_transpose_iff (opp' := 549755813905) (defn' := 68853694464) (by decide) (by decide) S7.s_583
    | 61, _ => exact not_wins_transpose_iff (opp' := 140737488355345) (defn' := 68853694464) (by decide) (by decide) S2.s_754
    | 62, _ => exact not_wins_transpose_iff (opp' := 36028797018963985) (defn' := 68853694464) (by decide) (by decide) S5.s_885
    | 63, _ => exact not_wins_transpose_iff (opp' := 9223372036854775825) (defn' := 68853694464) (by decide) (by decide) S5.s_965
    | b2 + 64, hb2 => omega
  | 33, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) (by rfl) (by decide) (by rfl) (by rfl)
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => cases hfree2
    | 1, _ => exact not_wins_transpose_iff (opp' := 4353) (defn' := 68853694464) (by decide) (by decide) S9.s_121
    | 2, _ => exact not_wins_transpose_iff (opp' := 69633) (defn' := 68853694464) (by decide) (by decide) S12.s_172
    | 3, _ => exact not_wins_transpose_iff (opp' := 16781313) (defn' := 68853694464) (by decide) (by decide) S3.s_307
    | 4, _ => exact not_wins_transpose_iff (opp' := 4294971393) (defn' := 68853694464) (by decide) (by decide) S9.s_457
    | 5, _ => exact S5.s_469
    | 6, _ => exact S6.s_470
    | 7, _ => exact S7.s_471
    | 8, _ => exact not_wins_transpose_iff (opp' := 4099) (defn' := 68853694464) (by decide) (by decide) S2.s_114
    | 9, _ => exact not_wins_transpose_iff (opp' := 4609) (defn' := 68853694464) (by decide) (by decide) S10.s_122
    | 10, _ => exact not_wins_transpose_iff (opp' := 135169) (defn' := 68853694464) (by decide) (by decide) S7.s_183
    | 11, _ => exact not_wins_transpose_iff (opp' := 33558529) (defn' := 68853694464) (by decide) (by decide) S1.s_321
    | 12, _ => exact S8.s_472
    | 13, _ => exact S9.s_473
    | 14, _ => exact S10.s_474
    | 15, _ => exact S11.s_475
    | 16, _ => exact not_wins_transpose_iff (opp' := 4101) (defn' := 68853694464) (by decide) (by decide) S3.s_115
    | 17, _ => exact not_wins_transpose_iff (opp' := 5121) (defn' := 68853694464) (by decide) (by decide) S11.s_123
    | 18, _ => exact not_wins_transpose_iff (opp' := 266241) (defn' := 68853694464) (by decide) (by decide) S5.s_197
    | 19, _ => exact not_wins_transpose_iff (opp' := 67112961) (defn' := 68853694464) (by decide) (by decide) S14.s_334
    | 20, _ => exact S12.s_476
    | 21, _ => exact S13.s_477
    | 22, _ => exact S14.s_478
    | 23, _ => exact S15.s_479
    | 24, _ => exact not_wins_transpose_iff (opp' := 4105) (defn' := 68853694464) (by decide) (by decide) S4.s_116
    | 25, _ => exact not_wins_transpose_iff (opp' := 6145) (defn' := 68853694464) (by decide) (by decide) S12.s_124
    | 26, _ => exact not_wins_transpose_iff (opp' := 528385) (defn' := 68853694464) (by decide) (by decide) S4.s_212
    | 27, _ => cases hfree2
    | 28, _ => exact S0.s_480
    | 29, _ => exact S1.s_481
    | 30, _ => exact S2.s_482
    | 31, _ => exact S3.s_483
    | 32, _ => exact not_wins_transpose_iff (opp' := 4113) (defn' := 68853694464) (by decide) (by decide) S5.s_117
    | 33, _ => cases hfree2
    | 34, _ => exact not_wins_transpose_iff (opp' := 1052673) (defn' := 68853694464) (by decide) (by decide) S6.s_230
    | 35, _ => exact not_wins_transpose_iff (opp' := 268439553) (defn' := 68853694464) (by decide) (by decide) S2.s_354
    | 36, _ => cases hfree2
    | 37, _ => exact S14.s_542
    | 38, _ => exact S0.s_576
    | 39, _ => exact S3.s_611
    | 40, _ => exact not_wins_transpose_iff (opp' := 4129) (defn' := 68853694464) (by decide) (by decide) S6.s_118
    | 41, _ => exact not_wins_transpose_iff (opp' := 12289) (defn' := 68853694464) (by decide) (by decide) S8.s_136
    | 42, _ => exact not_wins_transpose_iff (opp' := 2101249) (defn' := 68853694464) (by decide) (by decide) S9.s_249
    | 43, _ => exact not_wins_transpose_iff (opp' := 536875009) (defn' := 68853694464) (by decide) (by decide) S12.s_380
    | 44, _ => exact not_wins_transpose_iff (opp' := 137438957569) (defn' := 68853694464) (by decide) (by decide) S10.s_522
    | 45, _ => exact not_wins_transpose_iff (opp' := 35184372092929) (defn' := 68853694464) (by decide) (by decide) S3.s_691
    | 46, _ => exact S3.s_739
    | 47, _ => exact S14.s_782
    | 48, _ => exact not_wins_transpose_iff (opp' := 4161) (defn' := 68853694464) (by decide) (by decide) S7.s_119
    | 49, _ => exact not_wins_transpose_iff (opp' := 20481) (defn' := 68853694464) (by decide) (by decide) S4.s_148
    | 50, _ => exact not_wins_transpose_iff (opp' := 4198401) (defn' := 68853694464) (by decide) (by decide) S13.s_269
    | 51, _ => exact not_wins_transpose_iff (opp' := 1073745921) (defn' := 68853694464) (by decide) (by decide) S7.s_407
    | 52, _ => exact not_wins_transpose_iff (opp' := 274877911041) (defn' := 68853694464) (by decide) (by decide) S12.s_556
    | 53, _ => exact not_wins_transpose_iff (opp' := 70368744181761) (defn' := 68853694464) (by decide) (by decide) S15.s_719
    | 54, _ => exact not_wins_transpose_iff (opp' := 18014398509486081) (defn' := 68853694464) (by decide) (by decide) S14.s_862
    | 55, _ => exact S1.s_913
    | 56, _ => exact not_wins_transpose_iff (opp' := 4225) (defn' := 68853694464) (by decide) (by decide) S8.s_120
    | 57, _ => exact not_wins_transpose_iff (opp' := 36865) (defn' := 68853694464) (by decide) (by decide) S1.s_161
    | 58, _ => exact not_wins_transpose_iff (opp' := 8392705) (defn' := 68853694464) (by decide) (by decide) S2.s_290
    | 59, _ => exact not_wins_transpose_iff (opp' := 2147487745) (defn' := 68853694464) (by decide) (by decide) S3.s_435
    | 60, _ => exact not_wins_transpose_iff (opp' := 549755817985) (defn' := 68853694464) (by decide) (by decide) S15.s_591
    | 61, _ => exact not_wins_transpose_iff (opp' := 140737488359425) (defn' := 68853694464) (by decide) (by decide) S10.s_762
    | 62, _ => exact not_wins_transpose_iff (opp' := 36028797018968065) (defn' := 68853694464) (by decide) (by decide) S13.s_893
    | 63, _ => exact not_wins_transpose_iff (opp' := 9223372036854779905) (defn' := 68853694464) (by decide) (by decide) S12.s_972
    | b2 + 64, hb2 => omega
  | 34, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) (by rfl) (by decide) (by rfl) (by rfl)
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => cases hfree2
    | 1, _ => exact not_wins_transpose_iff (opp' := 1048833) (defn' := 68853694464) (by decide) (by decide) S2.s_226
    | 2, _ => exact not_wins_transpose_iff (opp' := 1114113) (defn' := 68853694464) (by decide) (by decide) S10.s_234
    | 3, _ => exact not_wins_transpose_iff (opp' := 17825793) (defn' := 68853694464) (by decide) (by decide) S8.s_312
    | 4, _ => exact not_wins_transpose_iff (opp' := 4296015873) (defn' := 68853694464) (by decide) (by decide) S13.s_461
    | 5, _ => exact S4.s_484
    | 6, _ => exact S5.s_485
    | 7, _ => exact S6.s_486
    | 8, _ => exact not_wins_transpose_iff (opp' := 1048579) (defn' := 68853694464) (by decide) (by decide) S11.s_219
    | 9, _ => exact not_wins_transpose_iff (opp' := 1049089) (defn' := 68853694464) (by decide) (by decide) S3.s_227
    | 10, _ => exact not_wins_transpose_iff (opp' := 1179649) (defn' := 68853694464) (by decide) (by decide) S11.s_235
    | 11, _ => exact not_wins_transpose_iff (opp' := 34603009) (defn' := 68853694464) (by decide) (by decide) S6.s_326
    | 12, _ => exact not_wins_transpose_iff (opp' := 8590983169) (defn' := 68853694464) (by decide) (by decide) S12.s_476
    | 13, _ => exact S7.s_487
    | 14, _ => exact S8.s_488
    | 15, _ => exact S9.s_489
    | 16, _ => exact not_wins_transpose_iff (opp' := 1048581) (defn' := 68853694464) (by decide) (by decide) S12.s_220
    | 17, _ => exact not_wins_transpose_iff (opp' := 1049601) (defn' := 68853694464) (by decide) (by decide) S4.s_228
    | 18, _ => exact not_wins_transpose_iff (opp' := 1310721) (defn' := 68853694464) (by decide) (by decide) S12.s_236
    | 19, _ => exact not_wins_transpose_iff (opp' := 68157441) (defn' := 68853694464) (by decide) (by decide) S3.s_339
    | 20, _ => exact S10.s_490
    | 21, _ => exact S11.s_491
    | 22, _ => exact S12.s_492
    | 23, _ => exact S13.s_493
    | 24, _ => exact not_wins_transpose_iff (opp' := 1048585) (defn' := 68853694464) (by decide) (by decide) S13.s_221
    | 25, _ => exact not_wins_transpose_iff (opp' := 1050625) (defn' := 68853694464) (by decide) (by decide) S5.s_229
    | 26, _ => exact not_wins_transpose_iff (opp' := 1572865) (defn' := 68853694464) (by decide) (by decide) S13.s_237
    | 27, _ => cases hfree2
    | 28, _ => exact S14.s_494
    | 29, _ => exact S15.s_495
    | 30, _ => exact S0.s_496
    | 31, _ => exact S1.s_497
    | 32, _ => exact not_wins_transpose_iff (opp' := 1048593) (defn' := 68853694464) (by decide) (by decide) S14.s_222
    | 33, _ => exact not_wins_transpose_iff (opp' := 1052673) (defn' := 68853694464) (by decide) (by decide) S6.s_230
    | 34, _ => cases hfree2
    | 35, _ => exact not_wins_transpose_iff (opp' := 269484033) (defn' := 68853694464) (by decide) (by decide) S10.s_362
    | 36, _ => cases hfree2
    | 37, _ => exact S15.s_543
    | 38, _ => exact S1.s_577
    | 39, _ => exact S4.s_612
    | 40, _ => exact not_wins_transpose_iff (opp' := 1048609) (defn' := 68853694464) (by decide) (by decide) S15.s_223
    | 41, _ => exact not_wins_transpose_iff (opp' := 1056769) (defn' := 68853694464) (by decide) (by decide) S7.s_231
    | 42, _ => exact not_wins_transpose_iff (opp' := 3145729) (defn' := 68853694464) (by decide) (by decide) S1.s_257
    | 43, _ => exact not_wins_transpose_iff (opp' := 537919489) (defn' := 68853694464) (by decide) (by decide) S4.s_388
    | 44, _ => exact not_wins_transpose_iff (opp' := 137440002049) (defn' := 68853694464) (by decide) (by decide) S2.s_530
    | 45, _ => exact not_wins_transpose_iff (opp' := 35184373137409) (defn' := 68853694464) (by decide) (by decide) S9.s_697
    | 46, _ => exact S4.s_740
    | 47, _ => exact S15.s_783
    | 48, _ => exact not_wins_transpose_iff (opp' := 1048641) (defn' := 68853694464) (by decide) (by decide) S0.s_224
    | 49, _ => exact not_wins_transpose_iff (opp' := 1064961) (defn' := 68853694464) (by decide) (by decide) S8.s_232
    | 50, _ => exact not_wins_transpose_iff (opp' := 5242881) (defn' := 68853694464) (by decide) (by decide) S5.s_277
    | 51, _ => exact not_wins_transpose_iff (opp' := 1074790401) (defn' := 68853694464) (by decide) (by decide) S15.s_415
    | 52, _ => exact not_wins_transpose_iff (opp' := 274878955521) (defn' := 68853694464) (by decide) (by decide) S4.s_564
    | 53, _ => exact not_wins_transpose_iff (opp' := 70368745226241) (defn' := 68853694464) (by decide) (by decide) S7.s_727
    | 54, _ => exact not_wins_transpose_iff (opp' := 18014398510530561) (defn' := 68853694464) (by decide) (by decide) S4.s_868
    | 55, _ => exact S2.s_914
    | 56, _ => exact not_wins_transpose_iff (opp' := 1048705) (defn' := 68853694464) (by decide) (by decide) S1.s_225
    | 57, _ => exact not_wins_transpose_iff (opp' := 1081345) (defn' := 68853694464) (by decide) (by decide) S9.s_233
    | 58, _ => exact not_wins_transpose_iff (opp' := 9437185) (defn' := 68853694464) (by decide) (by decide) S10.s_298
    | 59, _ => exact not_wins_transpose_iff (opp' := 2148532225) (defn' := 68853694464) (by decide) (by decide) S11.s_443
    | 60, _ => exact not_wins_transpose_iff (opp' := 549756862465) (defn' := 68853694464) (by decide) (by decide) S7.s_599
    | 61, _ => exact not_wins_transpose_iff (opp' := 140737489403905) (defn' := 68853694464) (by decide) (by decide) S2.s_770
    | 62, _ => exact not_wins_transpose_iff (opp' := 36028797020012545) (defn' := 68853694464) (by decide) (by decide) S5.s_901
    | 63, _ => exact not_wins_transpose_iff (opp' := 9223372036855824385) (defn' := 68853694464) (by decide) (by decide) S2.s_978
    | b2 + 64, hb2 => omega
  | 35, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) (by rfl) (by decide) (by rfl) (by rfl)
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => cases hfree2
    | 1, _ => exact not_wins_transpose_iff (opp' := 268435713) (defn' := 68853694464) (by decide) (by decide) S14.s_350
    | 2, _ => exact not_wins_transpose_iff (opp' := 268500993) (defn' := 68853694464) (by decide) (by decide) S6.s_358
    | 3, _ => exact not_wins_transpose_iff (opp' := 285212673) (defn' := 68853694464) (by decide) (by decide) S14.s_366
    | 4, _ => exact not_wins_transpose_iff (opp' := 4563402753) (defn' := 68853694464) (by decide) (by decide) S1.s_465
    | 5, _ => exact S2.s_498
    | 6, _ => exact S3.s_499
    | 7, _ => exact S4.s_500
    | 8, _ => exact not_wins_transpose_iff (opp' := 268435459) (defn' := 68853694464) (by decide) (by decide) S7.s_343
    | 9, _ => exact not_wins_transpose_iff (opp' := 268435969) (defn' := 68853694464) (by decide) (by decide) S15.s_351
    | 10, _ => exact not_wins_transpose_iff (opp' := 268566529) (defn' := 68853694464) (by decide) (by decide) S7.s_359
    | 11, _ => exact not_wins_transpose_iff (opp' := 301989889) (defn' := 68853694464) (by decide) (by decide) S15.s_367
    | 12, _ => exact not_wins_transpose_iff (opp' := 8858370049) (defn' := 68853694464) (by decide) (by decide) S0.s_480
    | 13, _ => exact S5.s_501
    | 14, _ => exact S6.s_502
    | 15, _ => exact S7.s_503
    | 16, _ => exact not_wins_transpose_iff (opp' := 268435461) (defn' := 68853694464) (by decide) (by decide) S8.s_344
    | 17, _ => exact not_wins_transpose_iff (opp' := 268436481) (defn' := 68853694464) (by decide) (by decide) S0.s_352
    | 18, _ => exact not_wins_transpose_iff (opp' := 268697601) (defn' := 68853694464) (by decide) (by decide) S8.s_360
    | 19, _ => exact not_wins_transpose_iff (opp' := 335544321) (defn' := 68853694464) (by decide) (by decide) S0.s_368
    | 20, _ => exact not_wins_transpose_iff (opp' := 17448304641) (defn' := 68853694464) (by decide) (by decide) S14.s_494
    | 21, _ => exact S8.s_504
    | 22, _ => exact S9.s_505
    | 23, _ => exact S10.s_506
    | 24, _ => exact not_wins_transpose_iff (opp' := 268435465) (defn' := 68853694464) (by decide) (by decide) S9.s_345
    | 25, _ => exact not_wins_transpose_iff (opp' := 268437505) (defn' := 68853694464) (by decide) (by decide) S1.s_353
    | 26, _ => exact not_wins_transpose_iff (opp' := 268959745) (defn' := 68853694464) (by decide) (by decide) S9.s_361
    | 27, _ => cases hfree2
    | 28, _ => exact S11.s_507
    | 29, _ => exact S12.s_508
    | 30, _ => exact S13.s_509
    | 31, _ => exact S14.s_510
    | 32, _ => exact not_wins_transpose_iff (opp' := 268435473) (defn' := 68853694464) (by decide) (by decide) S10.s_346
    | 33, _ => exact not_wins_transpose_iff (opp' := 268439553) (defn' := 68853694464) (by decide) (by decide) S2.s_354
    | 34, _ => exact not_wins_transpose_iff (opp' := 269484033) (defn' := 68853694464) (by decide) (by decide) S10.s_362
    | 35, _ => cases hfree2
    | 36, _ => cases hfree2
    | 37, _ => exact S0.s_544
    | 38, _ => exact S2.s_578
    | 39, _ => exact S5.s_613
    | 40, _ => exact not_wins_transpose_iff (opp' := 268435489) (defn' := 68853694464) (by decide) (by decide) S11.s_347
    | 41, _ => exact not_wins_transpose_iff (opp' := 268443649) (defn' := 68853694464) (by decide) (by decide) S3.s_355
    | 42, _ => exact not_wins_transpose_iff (opp' := 270532609) (defn' := 68853694464) (by decide) (by decide) S11.s_363
    | 43, _ => exact not_wins_transpose_iff (opp' := 805306369) (defn' := 68853694464) (by decide) (by decide) S11.s_395
    | 44, _ => exact not_wins_transpose_iff (opp' := 137707388929) (defn' := 68853694464) (by decide) (by decide) S9.s_537
    | 45, _ => exact not_wins_transpose_iff (opp' := 35184640524289) (defn' := 68853694464) (by decide) (by decide) S13.s_701
    | 46, _ => exact S5.s_741
    | 47, _ => exact S0.s_784
    | 48, _ => exact not_wins_transpose_iff (opp' := 268435521) (defn' := 68853694464) (by decide) (by decide) S12.s_348
    | 49, _ => exact not_wins_transpose_iff (opp' := 268451841) (defn' := 68853694464) (by decide) (by decide) S4.s_356
    | 50, _ => exact not_wins_transpose_iff (opp' := 272629761) (defn' := 68853694464) (by decide) (by decide) S12.s_364
    | 51, _ => exact not_wins_transpose_iff (opp' := 1342177281) (defn' := 68853694464) (by decide) (by decide) S6.s_422
    | 52, _ => exact not_wins_transpose_iff (opp' := 275146342401) (defn' := 68853694464) (by decide) (by decide) S11.s_571
    | 53, _ => exact not_wins_transpose_iff (opp' := 70369012613121) (defn' := 68853694464) (by decide) (by decide) S14.s_734
    | 54, _ => exact not_wins_transpose_iff (opp' := 18014398777917441) (defn' := 68853694464) (by decide) (by decide) S8.s_872
    | 55, _ => exact S3.s_915
    | 56, _ => exact not_wins_transpose_iff (opp' := 268435585) (defn' := 68853694464) (by decide) (by decide) S13.s_349
    | 57, _ => exact not_wins_transpose_iff (opp' := 268468225) (defn' := 68853694464) (by decide) (by decide) S5.s_357
    | 58, _ => exact not_wins_transpose_iff (opp' := 276824065) (defn' := 68853694464) (by decide) (by decide) S13.s_365
    | 59, _ => exact not_wins_transpose_iff (opp' := 2415919105) (defn' := 68853694464) (by decide) (by decide) S2.s_450
    | 60, _ => exact not_wins_transpose_iff (opp' := 550024249345) (defn' := 68853694464) (by decide) (by decide) S14.s_606
    | 61, _ => exact not_wins_transpose_iff (opp' := 140737756790785) (defn' := 68853694464) (by decide) (by decide) S9.s_777
    | 62, _ => exact not_wins_transpose_iff (opp' := 36028797287399425) (defn' := 68853694464) (by decide) (by decide) S12.s_908
    | 63, _ => exact not_wins_transpose_iff (opp' := 9223372037123211265) (defn' := 68853694464) (by decide) (by decide) S6.s_982
    | b2 + 64, hb2 => omega
  | 36, _ =>
    apply step_sound lineMasks8Lit_eq (d := 28) (by rfl) (by decide) (by rfl) (by rfl)
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => cases hfree2
    | 1, _ => exact S0.s_0
    | 2, _ => exact S1.s_1
    | 3, _ => exact S2.s_2
    | 4, _ => exact S3.s_3
    | 5, _ => exact S4.s_4
    | 6, _ => exact S5.s_5
    | 7, _ => exact S6.s_6
    | 8, _ => exact S7.s_7
    | 9, _ => exact S8.s_8
    | 10, _ => exact S9.s_9
    | 11, _ => exact S10.s_10
    | 12, _ => exact S11.s_11
    | 13, _ => exact S12.s_12
    | 14, _ => exact S13.s_13
    | 15, _ => exact S14.s_14
    | 16, _ => exact S15.s_15
    | 17, _ => exact S0.s_16
    | 18, _ => exact S1.s_17
    | 19, _ => exact S2.s_18
    | 20, _ => exact S3.s_19
    | 21, _ => exact S4.s_20
    | 22, _ => exact S5.s_21
    | 23, _ => exact S6.s_22
    | 24, _ => exact S7.s_23
    | 25, _ => exact S8.s_24
    | 26, _ => exact S9.s_25
    | 27, _ => cases hfree2
    | 28, _ => cases hfree2
    | 29, _ => exact S10.s_26
    | 30, _ => exact S11.s_27
    | 31, _ => exact S12.s_28
    | 32, _ => exact S13.s_29
    | 33, _ => exact S14.s_30
    | 34, _ => exact S15.s_31
    | 35, _ => exact S0.s_32
    | 36, _ => cases hfree2
    | 37, _ => exact S1.s_33
    | 38, _ => exact S2.s_34
    | 39, _ => exact S3.s_35
    | 40, _ => exact S4.s_36
    | 41, _ => exact S5.s_37
    | 42, _ => exact S6.s_38
    | 43, _ => exact S7.s_39
    | 44, _ => exact S8.s_40
    | 45, _ => exact S9.s_41
    | 46, _ => exact S10.s_42
    | 47, _ => exact S11.s_43
    | 48, _ => exact S12.s_44
    | 49, _ => exact S13.s_45
    | 50, _ => exact S14.s_46
    | 51, _ => exact S15.s_47
    | 52, _ => exact S0.s_48
    | 53, _ => exact S1.s_49
    | 54, _ => exact S2.s_50
    | 55, _ => exact S3.s_51
    | 56, _ => exact S4.s_52
    | 57, _ => exact S5.s_53
    | 58, _ => exact S6.s_54
    | 59, _ => exact S7.s_55
    | 60, _ => exact S8.s_56
    | 61, _ => exact S9.s_57
    | 62, _ => exact S10.s_58
    | 63, _ => exact S11.s_59
    | b2 + 64, hb2 => omega
  | 37, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) (by rfl) (by decide) (by rfl) (by rfl)
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => cases hfree2
    | 1, _ => exact S15.s_511
    | 2, _ => exact S0.s_512
    | 3, _ => exact S1.s_513
    | 4, _ => exact S2.s_514
    | 5, _ => exact S3.s_515
    | 6, _ => exact S4.s_516
    | 7, _ => exact S5.s_517
    | 8, _ => exact S6.s_518
    | 9, _ => exact S7.s_519
    | 10, _ => exact S8.s_520
    | 11, _ => exact S9.s_521
    | 12, _ => exact S10.s_522
    | 13, _ => exact S11.s_523
    | 14, _ => exact S12.s_524
    | 15, _ => exact S13.s_525
    | 16, _ => exact S14.s_526
    | 17, _ => exact S15.s_527
    | 18, _ => exact S0.s_528
    | 19, _ => exact S1.s_529
    | 20, _ => exact S2.s_530
    | 21, _ => exact S3.s_531
    | 22, _ => exact S4.s_532
    | 23, _ => exact S5.s_533
    | 24, _ => exact S6.s_534
    | 25, _ => exact S7.s_535
    | 26, _ => exact S8.s_536
    | 27, _ => cases hfree2
    | 28, _ => exact S9.s_537
    | 29, _ => exact S10.s_538
    | 30, _ => exact S11.s_539
    | 31, _ => exact S12.s_540
    | 32, _ => exact S13.s_541
    | 33, _ => exact S14.s_542
    | 34, _ => exact S15.s_543
    | 35, _ => exact S0.s_544
    | 36, _ => cases hfree2
    | 37, _ => cases hfree2
    | 38, _ => exact S3.s_579
    | 39, _ => exact S6.s_614
    | 40, _ => exact S4.s_628
    | 41, _ => exact S2.s_642
    | 42, _ => exact S15.s_655
    | 43, _ => exact S11.s_667
    | 44, _ => exact S6.s_678
    | 45, _ => exact S1.s_705
    | 46, _ => exact S6.s_742
    | 47, _ => exact S1.s_785
    | 48, _ => exact not_wins_transpose_iff (opp' := 17592186044481) (defn' := 68853694464) (by decide) (by decide) S14.s_670
    | 49, _ => exact not_wins_transpose_iff (opp' := 17592186060801) (defn' := 68853694464) (by decide) (by decide) S0.s_672
    | 50, _ => exact not_wins_transpose_iff (opp' := 17592190238721) (defn' := 68853694464) (by decide) (by decide) S2.s_674
    | 51, _ => exact not_wins_transpose_iff (opp' := 17593259786241) (defn' := 68853694464) (by decide) (by decide) S4.s_676
    | 52, _ => exact not_wins_transpose_iff (opp' := 17867063951361) (defn' := 68853694464) (by decide) (by decide) S7.s_679
    | 53, _ => exact not_wins_transpose_iff (opp' := 87960930222081) (defn' := 68853694464) (by decide) (by decide) S13.s_749
    | 54, _ => exact S12.s_876
    | 55, _ => exact S4.s_916
    | 56, _ => exact not_wins_transpose_iff (opp' := 17592186044545) (defn' := 68853694464) (by decide) (by decide) S15.s_671
    | 57, _ => exact not_wins_transpose_iff (opp' := 17592186077185) (defn' := 68853694464) (by decide) (by decide) S1.s_673
    | 58, _ => exact not_wins_transpose_iff (opp' := 17592194433025) (defn' := 68853694464) (by decide) (by decide) S3.s_675
    | 59, _ => exact not_wins_transpose_iff (opp' := 17594333528065) (defn' := 68853694464) (by decide) (by decide) S5.s_677
    | 60, _ => exact not_wins_transpose_iff (opp' := 18141941858305) (defn' := 68853694464) (by decide) (by decide) S8.s_680
    | 61, _ => exact not_wins_transpose_iff (opp' := 158329674399745) (defn' := 68853694464) (by decide) (by decide) S8.s_792
    | 62, _ => exact not_wins_transpose_iff (opp' := 36046389205008385) (defn' := 68853694464) (by decide) (by decide) S11.s_923
    | 63, _ => exact S10.s_986
    | b2 + 64, hb2 => omega
  | 38, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) (by rfl) (by decide) (by rfl) (by rfl)
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => cases hfree2
    | 1, _ => exact S1.s_545
    | 2, _ => exact S2.s_546
    | 3, _ => exact S3.s_547
    | 4, _ => exact S4.s_548
    | 5, _ => exact S5.s_549
    | 6, _ => exact S6.s_550
    | 7, _ => exact S7.s_551
    | 8, _ => exact S8.s_552
    | 9, _ => exact S9.s_553
    | 10, _ => exact S10.s_554
    | 11, _ => exact S11.s_555
    | 12, _ => exact S12.s_556
    | 13, _ => exact S13.s_557
    | 14, _ => exact S14.s_558
    | 15, _ => exact S15.s_559
    | 16, _ => exact S0.s_560
    | 17, _ => exact S1.s_561
    | 18, _ => exact S2.s_562
    | 19, _ => exact S3.s_563
    | 20, _ => exact S4.s_564
    | 21, _ => exact S5.s_565
    | 22, _ => exact S6.s_566
    | 23, _ => exact S7.s_567
    | 24, _ => exact S8.s_568
    | 25, _ => exact S9.s_569
    | 26, _ => exact S10.s_570
    | 27, _ => cases hfree2
    | 28, _ => exact S11.s_571
    | 29, _ => exact S12.s_572
    | 30, _ => exact S13.s_573
    | 31, _ => exact S14.s_574
    | 32, _ => exact S15.s_575
    | 33, _ => exact S0.s_576
    | 34, _ => exact S1.s_577
    | 35, _ => exact S2.s_578
    | 36, _ => cases hfree2
    | 37, _ => exact S3.s_579
    | 38, _ => cases hfree2
    | 39, _ => exact S7.s_615
    | 40, _ => exact S5.s_629
    | 41, _ => exact S3.s_643
    | 42, _ => exact S0.s_656
    | 43, _ => exact S12.s_668
    | 44, _ => exact S7.s_679
    | 45, _ => exact S2.s_706
    | 46, _ => exact S7.s_743
    | 47, _ => exact S2.s_786
    | 48, _ => exact S3.s_803
    | 49, _ => exact S14.s_814
    | 50, _ => exact S8.s_824
    | 51, _ => exact S1.s_833
    | 52, _ => exact S9.s_841
    | 53, _ => exact not_wins_transpose_iff (opp' := 4573968371548161) (defn' := 68853694464) (by decide) (by decide) S11.s_843
    | 54, _ => exact S13.s_877
    | 55, _ => exact S5.s_917
    | 56, _ => exact not_wins_transpose_iff (opp' := 4503599627370625) (defn' := 68853694464) (by decide) (by decide) S5.s_837
    | 57, _ => exact not_wins_transpose_iff (opp' := 4503599627403265) (defn' := 68853694464) (by decide) (by decide) S6.s_838
    | 58, _ => exact not_wins_transpose_iff (opp' := 4503599635759105) (defn' := 68853694464) (by decide) (by decide) S7.s_839
    | 59, _ => exact not_wins_transpose_iff (opp' := 4503601774854145) (defn' := 68853694464) (by decide) (by decide) S8.s_840
    | 60, _ => exact not_wins_transpose_iff (opp' := 4504149383184385) (defn' := 68853694464) (by decide) (by decide) S10.s_842
    | 61, _ => exact not_wins_transpose_iff (opp' := 4644337115725825) (defn' := 68853694464) (by decide) (by decide) S12.s_844
    | 62, _ => exact not_wins_transpose_iff (opp' := 40532396646334465) (defn' := 68853694464) (by decide) (by decide) S3.s_931
    | 63, _ => exact S11.s_987
    | b2 + 64, hb2 => omega
  | 39, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) (by rfl) (by decide) (by rfl) (by rfl)
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => cases hfree2
    | 1, _ => exact S4.s_580
    | 2, _ => exact S5.s_581
    | 3, _ => exact S6.s_582
    | 4, _ => exact S7.s_583
    | 5, _ => exact S8.s_584
    | 6, _ => exact S9.s_585
    | 7, _ => exact S10.s_586
    | 8, _ => exact S11.s_587
    | 9, _ => exact S12.s_588
    | 10, _ => exact S13.s_589
    | 11, _ => exact S14.s_590
    | 12, _ => exact S15.s_591
    | 13, _ => exact S0.s_592
    | 14, _ => exact S1.s_593
    | 15, _ => exact S2.s_594
    | 16, _ => exact S3.s_595
    | 17, _ => exact S4.s_596
    | 18, _ => exact S5.s_597
    | 19, _ => exact S6.s_598
    | 20, _ => exact S7.s_599
    | 21, _ => exact S8.s_600
    | 22, _ => exact S9.s_601
    | 23, _ => exact S10.s_602
    | 24, _ => exact S11.s_603
    | 25, _ => exact S12.s_604
    | 26, _ => exact S13.s_605
    | 27, _ => cases hfree2
    | 28, _ => exact S14.s_606
    | 29, _ => exact S15.s_607
    | 30, _ => exact S0.s_608
    | 31, _ => exact S1.s_609
    | 32, _ => exact S2.s_610
    | 33, _ => exact S3.s_611
    | 34, _ => exact S4.s_612
    | 35, _ => exact S5.s_613
    | 36, _ => cases hfree2
    | 37, _ => exact S6.s_614
    | 38, _ => exact S7.s_615
    | 39, _ => cases hfree2
    | 40, _ => exact S6.s_630
    | 41, _ => exact S4.s_644
    | 42, _ => exact S1.s_657
    | 43, _ => exact S13.s_669
    | 44, _ => exact S8.s_680
    | 45, _ => exact S3.s_707
    | 46, _ => exact S8.s_744
    | 47, _ => exact S3.s_787
    | 48, _ => exact S4.s_804
    | 49, _ => exact S15.s_815
    | 50, _ => exact S9.s_825
    | 51, _ => exact S2.s_834
    | 52, _ => exact S10.s_842
    | 53, _ => exact S1.s_849
    | 54, _ => exact S14.s_878
    | 55, _ => exact S6.s_918
    | 56, _ => exact S10.s_938
    | 57, _ => exact S0.s_944
    | 58, _ => exact S5.s_949
    | 59, _ => exact S9.s_953
    | 60, _ => exact S12.s_956
    | 61, _ => exact not_wins_transpose_iff (opp' := 1153062242095202305) (defn' := 68853694464) (by decide) (by decide) S13.s_957
    | 62, _ => exact not_wins_transpose_iff (opp' := 1188950301625810945) (defn' := 68853694464) (by decide) (by decide) S14.s_958
    | 63, _ => exact S12.s_988
    | b2 + 64, hb2 => omega
  | 40, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) (by rfl) (by decide) (by rfl) (by rfl)
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => cases hfree2
    | 1, _ => exact not_wins_transpose_iff (opp' := 289) (defn' := 68853694464) (by decide) (by decide) S5.s_85
    | 2, _ => exact not_wins_transpose_iff (opp' := 65569) (defn' := 68853694464) (by decide) (by decide) S7.s_167
    | 3, _ => exact not_wins_transpose_iff (opp' := 16777249) (defn' := 68853694464) (by decide) (by decide) S15.s_303
    | 4, _ => exact not_wins_transpose_iff (opp' := 4294967329) (defn' := 68853694464) (by decide) (by decide) S6.s_454
    | 5, _ => exact S8.s_616
    | 6, _ => exact S9.s_617
    | 7, _ => exact S10.s_618
    | 8, _ => exact not_wins_transpose_iff (opp' := 35) (defn' := 68853694464) (by decide) (by decide) S2.s_66
    | 9, _ => exact not_wins_transpose_iff (opp' := 545) (defn' := 68853694464) (by decide) (by decide) S12.s_92
    | 10, _ => exact not_wins_transpose_iff (opp' := 131105) (defn' := 68853694464) (by decide) (by decide) S2.s_178
    | 11, _ => exact not_wins_transpose_iff (opp' := 33554465) (defn' := 68853694464) (by decide) (by decide) S13.s_317
    | 12, _ => exact not_wins_transpose_iff (opp' := 8589934625) (defn' := 68853694464) (by decide) (by decide) S5.s_469
    | 13, _ => exact S11.s_619
    | 14, _ => exact S12.s_620
    | 15, _ => exact S13.s_621
    | 16, _ => exact not_wins_transpose_iff (opp' := 37) (defn' := 68853694464) (by decide) (by decide) S3.s_67
    | 17, _ => exact not_wins_transpose_iff (opp' := 1057) (defn' := 68853694464) (by decide) (by decide) S3.s_99
    | 18, _ => exact not_wins_transpose_iff (opp' := 262177) (defn' := 68853694464) (by decide) (by decide) S15.s_191
    | 19, _ => exact not_wins_transpose_iff (opp' := 67108897) (defn' := 68853694464) (by decide) (by decide) S11.s_331
    | 20, _ => exact not_wins_transpose_iff (opp' := 17179869217) (defn' := 68853694464) (by decide) (by decide) S4.s_484
    | 21, _ => exact S14.s_622
    | 22, _ => exact S15.s_623
    | 23, _ => exact S0.s_624
    | 24, _ => exact not_wins_transpose_iff (opp' := 41) (defn' := 68853694464) (by decide) (by decide) S4.s_68
    | 25, _ => exact not_wins_transpose_iff (opp' := 2081) (defn' := 68853694464) (by decide) (by decide) S12.s_108
    | 26, _ => exact not_wins_transpose_iff (opp' := 524321) (defn' := 68853694464) (by decide) (by decide) S13.s_205
    | 27, _ => cases hfree2
    | 28, _ => exact not_wins_transpose_iff (opp' := 34359738401) (defn' := 68853694464) (by decide) (by decide) S2.s_498
    | 29, _ => exact S1.s_625
    | 30, _ => exact S2.s_626
    | 31, _ => exact S3.s_627
    | 32, _ => exact not_wins_transpose_iff (opp' := 49) (defn' := 68853694464) (by decide) (by decide) S5.s_69
    | 33, _ => exact not_wins_transpose_iff (opp' := 4129) (defn' := 68853694464) (by decide) (by decide) S6.s_118
    | 34, _ => exact not_wins_transpose_iff (opp' := 1048609) (defn' := 68853694464) (by decide) (by decide) S15.s_223
    | 35, _ => exact not_wins_transpose_iff (opp' := 268435489) (defn' := 68853694464) (by decide) (by decide) S11.s_347
    | 36, _ => cases hfree2
    | 37, _ => exact S4.s_628
    | 38, _ => exact S5.s_629
    | 39, _ => exact S6.s_630
    | 40, _ => cases hfree2
    | 41, _ => exact not_wins_transpose_iff (opp' := 8225) (defn' := 68853694464) (by decide) (by decide) S1.s_129
    | 42, _ => exact not_wins_transpose_iff (opp' := 2097185) (defn' := 68853694464) (by decide) (by decide) S2.s_242
    | 43, _ => exact not_wins_transpose_iff (opp' := 536870945) (defn' := 68853694464) (by decide) (by decide) S5.s_373
    | 44, _ => exact not_wins_transpose_iff (opp' := 137438953505) (defn' := 68853694464) (by decide) (by decide) S3.s_515
    | 45, _ => exact not_wins_transpose_iff (opp' := 35184372088865) (defn' := 68853694464) (by decide) (by decide) S13.s_685
    | 46, _ => exact S9.s_745
    | 47, _ => exact S4.s_788
    | 48, _ => exact not_wins_transpose_iff (opp' := 97) (defn' := 68853694464) (by decide) (by decide) S10.s_74
    | 49, _ => exact not_wins_transpose_iff (opp' := 16417) (defn' := 68853694464) (by decide) (by decide) S13.s_141
    | 50, _ => exact not_wins_transpose_iff (opp' := 4194337) (defn' := 68853694464) (by decide) (by decide) S6.s_262
    | 51, _ => exact not_wins_transpose_iff (opp' := 1073741857) (defn' := 68853694464) (by decide) (by decide) S0.s_400
    | 52, _ => exact not_wins_transpose_iff (opp' := 274877906977) (defn' := 68853694464) (by decide) (by decide) S5.s_549
    | 53, _ => exact not_wins_transpose_iff (opp' := 70368744177697) (defn' := 68853694464) (by decide) (by decide) S8.s_712
    | 54, _ => exact not_wins_transpose_iff (opp' := 18014398509482017) (defn' := 68853694464) (by decide) (by decide) S8.s_856
    | 55, _ => exact S7.s_919
    | 56, _ => exact not_wins_transpose_iff (opp' := 161) (defn' := 68853694464) (by decide) (by decide) S15.s_79
    | 57, _ => exact not_wins_transpose_iff (opp' := 32801) (defn' := 68853694464) (by decide) (by decide) S10.s_154
    | 58, _ => exact not_wins_transpose_iff (opp' := 8388641) (defn' := 68853694464) (by decide) (by decide) S11.s_283
    | 59, _ => exact not_wins_transpose_iff (opp' := 2147483681) (defn' := 68853694464) (by decide) (by decide) S12.s_428
    | 60, _ => exact not_wins_transpose_iff (opp' := 549755813921) (defn' := 68853694464) (by decide) (by decide) S8.s_584
    | 61, _ => exact not_wins_transpose_iff (opp' := 140737488355361) (defn' := 68853694464) (by decide) (by decide) S3.s_755
    | 62, _ => exact not_wins_transpose_iff (opp' := 36028797018964001) (defn' := 68853694464) (by decide) (by decide) S6.s_886
    | 63, _ => exact not_wins_transpose_iff (opp' := 9223372036854775841) (defn' := 68853694464) (by decide) (by decide) S6.s_966
    | b2 + 64, hb2 => omega
  | 41, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) (by rfl) (by decide) (by rfl) (by rfl)
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => cases hfree2
    | 1, _ => exact not_wins_transpose_iff (opp' := 8449) (defn' := 68853694464) (by decide) (by decide) S4.s_132
    | 2, _ => exact not_wins_transpose_iff (opp' := 73729) (defn' := 68853694464) (by decide) (by decide) S13.s_173
    | 3, _ => exact not_wins_transpose_iff (opp' := 16785409) (defn' := 68853694464) (by decide) (by decide) S4.s_308
    | 4, _ => exact not_wins_transpose_iff (opp' := 4294975489) (defn' := 68853694464) (by decide) (by decide) S10.s_458
    | 5, _ => exact not_wins_transpose_iff (opp' := 1099511635969) (defn' := 68853694464) (by decide) (by decide) S11.s_619
    | 6, _ => exact S7.s_631
    | 7, _ => exact S8.s_632
    | 8, _ => exact not_wins_transpose_iff (opp' := 8195) (defn' := 68853694464) (by decide) (by decide) S13.s_125
    | 9, _ => exact not_wins_transpose_iff (opp' := 8705) (defn' := 68853694464) (by decide) (by decide) S5.s_133
    | 10, _ => exact not_wins_transpose_iff (opp' := 139265) (defn' := 68853694464) (by decide) (by decide) S8.s_184
    | 11, _ => exact not_wins_transpose_iff (opp' := 33562625) (defn' := 68853694464) (by decide) (by decide) S2.s_322
    | 12, _ => exact not_wins_transpose_iff (opp' := 8589942785) (defn' := 68853694464) (by decide) (by decide) S9.s_473
    | 13, _ => exact S9.s_633
    | 14, _ => exact S10.s_634
    | 15, _ => exact S11.s_635
    | 16, _ => exact not_wins_transpose_iff (opp' := 8197) (defn' := 68853694464) (by decide) (by decide) S14.s_126
    | 17, _ => exact not_wins_transpose_iff (opp' := 9217) (defn' := 68853694464) (by decide) (by decide) S6.s_134
    | 18, _ => exact not_wins_transpose_iff (opp' := 270337) (defn' := 68853694464) (by decide) (by decide) S6.s_198
    | 19, _ => exact not_wins_transpose_iff (opp' := 67117057) (defn' := 68853694464) (by decide) (by decide) S15.s_335
    | 20, _ => exact not_wins_transpose_iff (opp' := 17179877377) (defn' := 68853694464) (by decide) (by decide) S7.s_487
    | 21, _ => exact S12.s_636
    | 22, _ => exact S13.s_637
    | 23, _ => exact S14.s_638
    | 24, _ => exact not_wins_transpose_iff (opp' := 8201) (defn' := 68853694464) (by decide) (by decide) S15.s_127
    | 25, _ => exact not_wins_transpose_iff (opp' := 10241) (defn' := 68853694464) (by decide) (by decide) S7.s_135
    | 26, _ => exact not_wins_transpose_iff (opp' := 532481) (defn' := 68853694464) (by decide) (by decide) S5.s_213
    | 27, _ => cases hfree2
    | 28, _ => exact not_wins_transpose_iff (opp' := 34359746561) (defn' := 68853694464) (by decide) (by decide) S5.s_501
    | 29, _ => exact S15.s_639
    | 30, _ => exact S0.s_640
    | 31, _ => exact S1.s_641
    | 32, _ => exact not_wins_transpose_iff (opp' := 8209) (defn' := 68853694464) (by decide) (by decide) S0.s_128
    | 33, _ => exact not_wins_transpose_iff (opp' := 12289) (defn' := 68853694464) (by decide) (by decide) S8.s_136
    | 34, _ => exact not_wins_transpose_iff (opp' := 1056769) (defn' := 68853694464) (by decide) (by decide) S7.s_231
    | 35, _ => exact not_wins_transpose_iff (opp' := 268443649) (defn' := 68853694464) (by decide) (by decide) S3.s_355
    | 36, _ => cases hfree2
    | 37, _ => exact S2.s_642
    | 38, _ => exact S3.s_643
    | 39, _ => exact S4.s_644
    | 40, _ => exact not_wins_transpose_iff (opp' := 8225) (defn' := 68853694464) (by decide) (by decide) S1.s_129
    | 41, _ => cases hfree2
    | 42, _ => exact not_wins_transpose_iff (opp' := 2105345) (defn' := 68853694464) (by decide) (by decide) S10.s_250
    | 43, _ => exact not_wins_transpose_iff (opp' := 536879105) (defn' := 68853694464) (by decide) (by decide) S13.s_381
    | 44, _ => exact not_wins_transpose_iff (opp' := 137438961665) (defn' := 68853694464) (by decide) (by decide) S11.s_523
    | 45, _ => exact not_wins_transpose_iff (opp' := 35184372097025) (defn' := 68853694464) (by decide) (by decide) S4.s_692
    | 46, _ => exact S10.s_746
    | 47, _ => exact S5.s_789
    | 48, _ => exact not_wins_transpose_iff (opp' := 8257) (defn' := 68853694464) (by decide) (by decide) S2.s_130
    | 49, _ => exact not_wins_transpose_iff (opp' := 24577) (defn' := 68853694464) (by decide) (by decide) S5.s_149
    | 50, _ => exact not_wins_transpose_iff (opp' := 4202497) (defn' := 68853694464) (by decide) (by decide) S14.s_270
    | 51, _ => exact not_wins_transpose_iff (opp' := 1073750017) (defn' := 68853694464) (by decide) (by decide) S8.s_408
    | 52, _ => exact not_wins_transpose_iff (opp' := 274877915137) (defn' := 68853694464) (by decide) (by decide) S13.s_557
    | 53, _ => exact not_wins_transpose_iff (opp' := 70368744185857) (defn' := 68853694464) (by decide) (by decide) S0.s_720
    | 54, _ => exact not_wins_transpose_iff (opp' := 18014398509490177) (defn' := 68853694464) (by decide) (by decide) S15.s_863
    | 55, _ => exact S8.s_920
    | 56, _ => exact not_wins_transpose_iff (opp' := 8321) (defn' := 68853694464) (by decide) (by decide) S3.s_131
    | 57, _ => exact not_wins_transpose_iff (opp' := 40961) (defn' := 68853694464) (by decide) (by decide) S2.s_162
    | 58, _ => exact not_wins_transpose_iff (opp' := 8396801) (defn' := 68853694464) (by decide) (by decide) S3.s_291
    | 59, _ => exact not_wins_transpose_iff (opp' := 2147491841) (defn' := 68853694464) (by decide) (by decide) S4.s_436
    | 60, _ => exact not_wins_transpose_iff (opp' := 549755822081) (defn' := 68853694464) (by decide) (by decide) S0.s_592
    | 61, _ => exact not_wins_transpose_iff (opp' := 140737488363521) (defn' := 68853694464) (by decide) (by decide) S11.s_763
    | 62, _ => exact not_wins_transpose_iff (opp' := 36028797018972161) (defn' := 68853694464) (by decide) (by decide) S14.s_894
    | 63, _ => exact not_wins_transpose_iff (opp' := 9223372036854784001) (defn' := 68853694464) (by decide) (by decide) S13.s_973
    | b2 + 64, hb2 => omega
  | 42, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) (by rfl) (by decide) (by rfl) (by rfl)
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => cases hfree2
    | 1, _ => exact not_wins_transpose_iff (opp' := 2097409) (defn' := 68853694464) (by decide) (by decide) S5.s_245
    | 2, _ => exact not_wins_transpose_iff (opp' := 2162689) (defn' := 68853694464) (by decide) (by decide) S13.s_253
    | 3, _ => exact not_wins_transpose_iff (opp' := 18874369) (defn' := 68853694464) (by decide) (by decide) S9.s_313
    | 4, _ => exact not_wins_transpose_iff (opp' := 4297064449) (defn' := 68853694464) (by decide) (by decide) S14.s_462
    | 5, _ => exact not_wins_transpose_iff (opp' := 1099513724929) (defn' := 68853694464) (by decide) (by decide) S14.s_622
    | 6, _ => exact S5.s_645
    | 7, _ => exact S6.s_646
    | 8, _ => exact not_wins_transpose_iff (opp' := 2097155) (defn' := 68853694464) (by decide) (by decide) S14.s_238
    | 9, _ => exact not_wins_transpose_iff (opp' := 2097665) (defn' := 68853694464) (by decide) (by decide) S6.s_246
    | 10, _ => exact not_wins_transpose_iff (opp' := 2228225) (defn' := 68853694464) (by decide) (by decide) S14.s_254
    | 11, _ => exact not_wins_transpose_iff (opp' := 35651585) (defn' := 68853694464) (by decide) (by decide) S7.s_327
    | 12, _ => exact not_wins_transpose_iff (opp' := 8592031745) (defn' := 68853694464) (by decide) (by decide) S13.s_477
    | 13, _ => exact not_wins_transpose_iff (opp' := 2199025352705) (defn' := 68853694464) (by decide) (by decide) S12.s_636
    | 14, _ => exact S7.s_647
    | 15, _ => exact S8.s_648
    | 16, _ => exact not_wins_transpose_iff (opp' := 2097157) (defn' := 68853694464) (by decide) (by decide) S15.s_239
    | 17, _ => exact not_wins_transpose_iff (opp' := 2098177) (defn' := 68853694464) (by decide) (by decide) S7.s_247
    | 18, _ => exact not_wins_transpose_iff (opp' := 2359297) (defn' := 68853694464) (by decide) (by decide) S15.s_255
    | 19, _ => exact not_wins_transpose_iff (opp' := 69206017) (defn' := 68853694464) (by decide) (by decide) S4.s_340
    | 20, _ => exact not_wins_transpose_iff (opp' := 17181966337) (defn' := 68853694464) (by decide) (by decide) S11.s_491
    | 21, _ => exact S9.s_649
    | 22, _ => exact S10.s_650
    | 23, _ => exact S11.s_651
    | 24, _ => exact not_wins_transpose_iff (opp' := 2097161) (defn' := 68853694464) (by decide) (by decide) S0.s_240
    | 25, _ => exact not_wins_transpose_iff (opp' := 2099201) (defn' := 68853694464) (by decide) (by decide) S8.s_248
    | 26, _ => exact not_wins_transpose_iff (opp' := 2621441) (defn' := 68853694464) (by decide) (by decide) S0.s_256
    | 27, _ => cases hfree2
    | 28, _ => exact not_wins_transpose_iff (opp' := 34361835521) (defn' := 68853694464) (by decide) (by decide) S8.s_504
    | 29, _ => exact S12.s_652
    | 30, _ => exact S13.s_653
    | 31, _ => exact S14.s_654
    | 32, _ => exact not_wins_transpose_iff (opp' := 2097169) (defn' := 68853694464) (by decide) (by decide) S1.s_241
    | 33, _ => exact not_wins_transpose_iff (opp' := 2101249) (defn' := 68853694464) (by decide) (by decide) S9.s_249
    | 34, _ => exact not_wins_transpose_iff (opp' := 3145729) (defn' := 68853694464) (by decide) (by decide) S1.s_257
    | 35, _ => exact not_wins_transpose_iff (opp' := 270532609) (defn' := 68853694464) (by decide) (by decide) S11.s_363
    | 36, _ => cases hfree2
    | 37, _ => exact S15.s_655
    | 38, _ => exact S0.s_656
    | 39, _ => exact S1.s_657
    | 40, _ => exact not_wins_transpose_iff (opp' := 2097185) (defn' := 68853694464) (by decide) (by decide) S2.s_242
    | 41, _ => exact not_wins_transpose_iff (opp' := 2105345) (defn' := 68853694464) (by decide) (by decide) S10.s_250
    | 42, _ => cases hfree2
    | 43, _ => exact not_wins_transpose_iff (opp' := 538968065) (defn' := 68853694464) (by decide) (by decide) S5.s_389
    | 44, _ => exact not_wins_transpose_iff (opp' := 137441050625) (defn' := 68853694464) (by decide) (by decide) S3.s_531
    | 45, _ => exact not_wins_transpose_iff (opp' := 35184374185985) (defn' := 68853694464) (by decide) (by decide) S10.s_698
    | 46, _ => exact S11.s_747
    | 47, _ => exact S6.s_790
    | 48, _ => exact not_wins_transpose_iff (opp' := 2097217) (defn' := 68853694464) (by decide) (by decide) S3.s_243
    | 49, _ => exact not_wins_transpose_iff (opp' := 2113537) (defn' := 68853694464) (by decide) (by decide) S11.s_251
    | 50, _ => exact not_wins_transpose_iff (opp' := 6291457) (defn' := 68853694464) (by decide) (by decide) S6.s_278
    | 51, _ => exact not_wins_transpose_iff (opp' := 1075838977) (defn' := 68853694464) (by decide) (by decide) S0.s_416
    | 52, _ => exact not_wins_transpose_iff (opp' := 274880004097) (defn' := 68853694464) (by decide) (by decide) S5.s_565
    | 53, _ => exact not_wins_transpose_iff (opp' := 70368746274817) (defn' := 68853694464) (by decide) (by decide) S8.s_728
    | 54, _ => exact not_wins_transpose_iff (opp' := 18014398511579137) (defn' := 68853694464) (by decide) (by decide) S5.s_869
    | 55, _ => exact S9.s_921
    | 56, _ => exact not_wins_transpose_iff (opp' := 2097281) (defn' := 68853694464) (by decide) (by decide) S4.s_244
    | 57, _ => exact not_wins_transpose_iff (opp' := 2129921) (defn' := 68853694464) (by decide) (by decide) S12.s_252
    | 58, _ => exact not_wins_transpose_iff (opp' := 10485761) (defn' := 68853694464) (by decide) (by decide) S11.s_299
    | 59, _ => exact not_wins_transpose_iff (opp' := 2149580801) (defn' := 68853694464) (by decide) (by decide) S12.s_444
    | 60, _ => exact not_wins_transpose_iff (opp' := 549757911041) (defn' := 68853694464) (by decide) (by decide) S8.s_600
    | 61, _ => exact not_wins_transpose_iff (opp' := 140737490452481) (defn' := 68853694464) (by decide) (by decide) S3.s_771
    | 62, _ => exact not_wins_transpose_iff (opp' := 36028797021061121) (defn' := 68853694464) (by decide) (by decide) S6.s_902
    | 63, _ => exact not_wins_transpose_iff (opp' := 9223372036856872961) (defn' := 68853694464) (by decide) (by decide) S3.s_979
    | b2 + 64, hb2 => omega
  | 43, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) (by rfl) (by decide) (by rfl) (by rfl)
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => cases hfree2
    | 1, _ => exact not_wins_transpose_iff (opp' := 536871169) (defn' := 68853694464) (by decide) (by decide) S8.s_376
    | 2, _ => exact not_wins_transpose_iff (opp' := 536936449) (defn' := 68853694464) (by decide) (by decide) S0.s_384
    | 3, _ => exact not_wins_transpose_iff (opp' := 553648129) (defn' := 68853694464) (by decide) (by decide) S8.s_392
    | 4, _ => exact not_wins_transpose_iff (opp' := 4831838209) (defn' := 68853694464) (by decide) (by decide) S2.s_466
    | 5, _ => exact not_wins_transpose_iff (opp' := 1100048498689) (defn' := 68853694464) (by decide) (by decide) S1.s_625
    | 6, _ => exact S2.s_658
    | 7, _ => exact S3.s_659
    | 8, _ => exact not_wins_transpose_iff (opp' := 536870915) (defn' := 68853694464) (by decide) (by decide) S1.s_369
    | 9, _ => exact not_wins_transpose_iff (opp' := 536871425) (defn' := 68853694464) (by decide) (by decide) S9.s_377
    | 10, _ => exact not_wins_transpose_iff (opp' := 537001985) (defn' := 68853694464) (by decide) (by decide) S1.s_385
    | 11, _ => exact not_wins_transpose_iff (opp' := 570425345) (defn' := 68853694464) (by decide) (by decide) S9.s_393
    | 12, _ => exact not_wins_transpose_iff (opp' := 9126805505) (defn' := 68853694464) (by decide) (by decide) S1.s_481
    | 13, _ => exact not_wins_transpose_iff (opp' := 2199560126465) (defn' := 68853694464) (by decide) (by decide) S15.s_639
    | 14, _ => exact S4.s_660
    | 15, _ => exact S5.s_661
    | 16, _ => exact not_wins_transpose_iff (opp' := 536870917) (defn' := 68853694464) (by decide) (by decide) S2.s_370
    | 17, _ => exact not_wins_transpose_iff (opp' := 536871937) (defn' := 68853694464) (by decide) (by decide) S10.s_378
    | 18, _ => exact not_wins_transpose_iff (opp' := 537133057) (defn' := 68853694464) (by decide) (by decide) S2.s_386
    | 19, _ => exact not_wins_transpose_iff (opp' := 603979777) (defn' := 68853694464) (by decide) (by decide) S10.s_394
    | 20, _ => exact not_wins_transpose_iff (opp' := 17716740097) (defn' := 68853694464) (by decide) (by decide) S15.s_495
    | 21, _ => exact not_wins_transpose_iff (opp' := 4398583382017) (defn' := 68853694464) (by decide) (by decide) S12.s_652
    | 22, _ => exact S6.s_662
    | 23, _ => exact S7.s_663
    | 24, _ => exact not_wins_transpose_iff (opp' := 536870921) (defn' := 68853694464) (by decide) (by decide) S3.s_371
    | 25, _ => exact not_wins_transpose_iff (opp' := 536872961) (defn' := 68853694464) (by decide) (by decide) S11.s_379
    | 26, _ => exact not_wins_transpose_iff (opp' := 537395201) (defn' := 68853694464) (by decide) (by decide) S3.s_387
    | 27, _ => cases hfree2
    | 28, _ => exact not_wins_transpose_iff (opp' := 34896609281) (defn' := 68853694464) (by decide) (by decide) S12.s_508
    | 29, _ => exact S8.s_664
    | 30, _ => exact S9.s_665
    | 31, _ => exact S10.s_666
    | 32, _ => exact not_wins_transpose_iff (opp' := 536870929) (defn' := 68853694464) (by decide) (by decide) S4.s_372
    | 33, _ => exact not_wins_transpose_iff (opp' := 536875009) (defn' := 68853694464) (by decide) (by decide) S12.s_380
    | 34, _ => exact not_wins_transpose_iff (opp' := 537919489) (defn' := 68853694464) (by decide) (by decide) S4.s_388
    | 35, _ => exact not_wins_transpose_iff (opp' := 805306369) (defn' := 68853694464) (by decide) (by decide) S11.s_395
    | 36, _ => cases hfree2
    | 37, _ => exact S11.s_667
    | 38, _ => exact S12.s_668
    | 39, _ => exact S13.s_669
    | 40, _ => exact not_wins_transpose_iff (opp' := 536870945) (defn' := 68853694464) (by decide) (by decide) S5.s_373
    | 41, _ => exact not_wins_transpose_iff (opp' := 536879105) (defn' := 68853694464) (by decide) (by decide) S13.s_381
    | 42, _ => exact not_wins_transpose_iff (opp' := 538968065) (defn' := 68853694464) (by decide) (by decide) S5.s_389
    | 43, _ => cases hfree2
    | 44, _ => exact not_wins_transpose_iff (opp' := 137975824385) (defn' := 68853694464) (by decide) (by decide) S10.s_538
    | 45, _ => exact not_wins_transpose_iff (opp' := 35184908959745) (defn' := 68853694464) (by decide) (by decide) S14.s_702
    | 46, _ => exact S12.s_748
    | 47, _ => exact S7.s_791
    | 48, _ => exact not_wins_transpose_iff (opp' := 536870977) (defn' := 68853694464) (by decide) (by decide) S6.s_374
    | 49, _ => exact not_wins_transpose_iff (opp' := 536887297) (defn' := 68853694464) (by decide) (by decide) S14.s_382
    | 50, _ => exact not_wins_transpose_iff (opp' := 541065217) (defn' := 68853694464) (by decide) (by decide) S6.s_390
    | 51, _ => exact not_wins_transpose_iff (opp' := 1610612737) (defn' := 68853694464) (by decide) (by decide) S7.s_423
    | 52, _ => exact not_wins_transpose_iff (opp' := 275414777857) (defn' := 68853694464) (by decide) (by decide) S12.s_572
    | 53, _ => exact not_wins_transpose_iff (opp' := 70369281048577) (defn' := 68853694464) (by decide) (by decide) S15.s_735
    | 54, _ => exact not_wins_transpose_iff (opp' := 18014399046352897) (defn' := 68853694464) (by decide) (by decide) S9.s_873
    | 55, _ => exact S10.s_922
    | 56, _ => exact not_wins_transpose_iff (opp' := 536871041) (defn' := 68853694464) (by decide) (by decide) S7.s_375
    | 57, _ => exact not_wins_transpose_iff (opp' := 536903681) (defn' := 68853694464) (by decide) (by decide) S15.s_383
    | 58, _ => exact not_wins_transpose_iff (opp' := 545259521) (defn' := 68853694464) (by decide) (by decide) S7.s_391
    | 59, _ => exact not_wins_transpose_iff (opp' := 2684354561) (defn' := 68853694464) (by decide) (by decide) S3.s_451
    | 60, _ => exact not_wins_transpose_iff (opp' := 550292684801) (defn' := 68853694464) (by decide) (by decide) S15.s_607
    | 61, _ => exact not_wins_transpose_iff (opp' := 140738025226241) (defn' := 68853694464) (by decide) (by decide) S10.s_778
    | 62, _ => exact not_wins_transpose_iff (opp' := 36028797555834881) (defn' := 68853694464) (by decide) (by decide) S13.s_909
    | 63, _ => exact not_wins_transpose_iff (opp' := 9223372037391646721) (defn' := 68853694464) (by decide) (by decide) S7.s_983
    | b2 + 64, hb2 => omega
  | 44, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) (by rfl) (by decide) (by rfl) (by rfl)
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => cases hfree2
    | 1, _ => exact not_wins_transpose_iff (opp' := 137438953729) (defn' := 68853694464) (by decide) (by decide) S6.s_518
    | 2, _ => exact not_wins_transpose_iff (opp' := 137439019009) (defn' := 68853694464) (by decide) (by decide) S14.s_526
    | 3, _ => exact not_wins_transpose_iff (opp' := 137455730689) (defn' := 68853694464) (by decide) (by decide) S6.s_534
    | 4, _ => exact not_wins_transpose_iff (opp' := 141733920769) (defn' := 68853694464) (by decide) (by decide) S13.s_541
    | 5, _ => exact not_wins_transpose_iff (opp' := 1236950581249) (defn' := 68853694464) (by decide) (by decide) S4.s_628
    | 6, _ => exact S14.s_670
    | 7, _ => exact S15.s_671
    | 8, _ => exact not_wins_transpose_iff (opp' := 137438953475) (defn' := 68853694464) (by decide) (by decide) S15.s_511
    | 9, _ => exact not_wins_transpose_iff (opp' := 137438953985) (defn' := 68853694464) (by decide) (by decide) S7.s_519
    | 10, _ => exact not_wins_transpose_iff (opp' := 137439084545) (defn' := 68853694464) (by decide) (by decide) S15.s_527
    | 11, _ => exact not_wins_transpose_iff (opp' := 137472507905) (defn' := 68853694464) (by decide) (by decide) S7.s_535
    | 12, _ => exact not_wins_transpose_iff (opp' := 146028888065) (defn' := 68853694464) (by decide) (by decide) S14.s_542
    | 13, _ => exact not_wins_transpose_iff (opp' := 2336462209025) (defn' := 68853694464) (by decide) (by decide) S2.s_642
    | 14, _ => exact S0.s_672
    | 15, _ => exact S1.s_673
    | 16, _ => exact not_wins_transpose_iff (opp' := 137438953477) (defn' := 68853694464) (by decide) (by decide) S0.s_512
    | 17, _ => exact not_wins_transpose_iff (opp' := 137438954497) (defn' := 68853694464) (by decide) (by decide) S8.s_520
    | 18, _ => exact not_wins_transpose_iff (opp' := 137439215617) (defn' := 68853694464) (by decide) (by decide) S0.s_528
    | 19, _ => exact not_wins_transpose_iff (opp' := 137506062337) (defn' := 68853694464) (by decide) (by decide) S8.s_536
    | 20, _ => exact not_wins_transpose_iff (opp' := 154618822657) (defn' := 68853694464) (by decide) (by decide) S15.s_543
    | 21, _ => exact not_wins_transpose_iff (opp' := 4535485464577) (defn' := 68853694464) (by decide) (by decide) S15.s_655
    | 22, _ => exact S2.s_674
    | 23, _ => exact S3.s_675
    | 24, _ => exact not_wins_transpose_iff (opp' := 137438953481) (defn' := 68853694464) (by decide) (by decide) S1.s_513
    | 25, _ => exact not_wins_transpose_iff (opp' := 137438955521) (defn' := 68853694464) (by decide) (by decide) S9.s_521
    | 26, _ => exact not_wins_transpose_iff (opp' := 137439477761) (defn' := 68853694464) (by decide) (by decide) S1.s_529
    | 27, _ => cases hfree2
    | 28, _ => exact not_wins_transpose_iff (opp' := 171798691841) (defn' := 68853694464) (by decide) (by decide) S0.s_544
    | 29, _ => exact not_wins_transpose_iff (opp' := 8933531975681) (defn' := 68853694464) (by decide) (by decide) S11.s_667
    | 30, _ => exact S4.s_676
    | 31, _ => exact S5.s_677
    | 32, _ => exact not_wins_transpose_iff (opp' := 137438953489) (defn' := 68853694464) (by decide) (by decide) S2.s_514
    | 33, _ => exact not_wins_transpose_iff (opp' := 137438957569) (defn' := 68853694464) (by decide) (by decide) S10.s_522
    | 34, _ => exact not_wins_transpose_iff (opp' := 137440002049) (defn' := 68853694464) (by decide) (by decide) S2.s_530
    | 35, _ => exact not_wins_transpose_iff (opp' := 137707388929) (defn' := 68853694464) (by decide) (by decide) S9.s_537
    | 36, _ => cases hfree2
    | 37, _ => exact S6.s_678
    | 38, _ => exact S7.s_679
    | 39, _ => exact S8.s_680
    | 40, _ => exact not_wins_transpose_iff (opp' := 137438953505) (defn' := 68853694464) (by decide) (by decide) S3.s_515
    | 41, _ => exact not_wins_transpose_iff (opp' := 137438961665) (defn' := 68853694464) (by decide) (by decide) S11.s_523
    | 42, _ => exact not_wins_transpose_iff (opp' := 137441050625) (defn' := 68853694464) (by decide) (by decide) S3.s_531
    | 43, _ => exact not_wins_transpose_iff (opp' := 137975824385) (defn' := 68853694464) (by decide) (by decide) S10.s_538
    | 44, _ => cases hfree2
    | 45, _ => exact not_wins_transpose_iff (opp' := 35321811042305) (defn' := 68853694464) (by decide) (by decide) S1.s_705
    | 46, _ => exact S13.s_749
    | 47, _ => exact S8.s_792
    | 48, _ => exact not_wins_transpose_iff (opp' := 137438953537) (defn' := 68853694464) (by decide) (by decide) S4.s_516
    | 49, _ => exact not_wins_transpose_iff (opp' := 137438969857) (defn' := 68853694464) (by decide) (by decide) S12.s_524
    | 50, _ => exact not_wins_transpose_iff (opp' := 137443147777) (defn' := 68853694464) (by decide) (by decide) S4.s_532
    | 51, _ => exact not_wins_transpose_iff (opp' := 138512695297) (defn' := 68853694464) (by decide) (by decide) S11.s_539
    | 52, _ => exact not_wins_transpose_iff (opp' := 412316860417) (defn' := 68853694464) (by decide) (by decide) S3.s_579
    | 53, _ => exact not_wins_transpose_iff (opp' := 70506183131137) (defn' := 68853694464) (by decide) (by decide) S6.s_742
    | 54, _ => exact not_wins_transpose_iff (opp' := 18014535948435457) (defn' := 68853694464) (by decide) (by decide) S12.s_876
    | 55, _ => exact S11.s_923
    | 56, _ => exact not_wins_transpose_iff (opp' := 137438953601) (defn' := 68853694464) (by decide) (by decide) S5.s_517
    | 57, _ => exact not_wins_transpose_iff (opp' := 137438986241) (defn' := 68853694464) (by decide) (by decide) S13.s_525
    | 58, _ => exact not_wins_transpose_iff (opp' := 137447342081) (defn' := 68853694464) (by decide) (by decide) S5.s_533
    | 59, _ => exact not_wins_transpose_iff (opp' := 139586437121) (defn' := 68853694464) (by decide) (by decide) S12.s_540
    | 60, _ => exact not_wins_transpose_iff (opp' := 687194767361) (defn' := 68853694464) (by decide) (by decide) S6.s_614
    | 61, _ => exact not_wins_transpose_iff (opp' := 140874927308801) (defn' := 68853694464) (by decide) (by decide) S1.s_785
    | 62, _ => exact not_wins_transpose_iff (opp' := 36028934457917441) (defn' := 68853694464) (by decide) (by decide) S4.s_916
    | 63, _ => exact not_wins_transpose_iff (opp' := 9223372174293729281) (defn' := 68853694464) (by decide) (by decide) S10.s_986
    | b2 + 64, hb2 => omega
  | 45, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) (by rfl) (by decide) (by rfl) (by rfl)
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => cases hfree2
    | 1, _ => exact S9.s_681
    | 2, _ => exact S10.s_682
    | 3, _ => exact S11.s_683
    | 4, _ => exact S12.s_684
    | 5, _ => exact S13.s_685
    | 6, _ => exact S14.s_686
    | 7, _ => exact S15.s_687
    | 8, _ => exact not_wins_transpose_iff (opp' := 35184372088835) (defn' := 68853694464) (by decide) (by decide) S9.s_681
    | 9, _ => exact S0.s_688
    | 10, _ => exact S1.s_689
    | 11, _ => exact S2.s_690
    | 12, _ => exact S3.s_691
    | 13, _ => exact S4.s_692
    | 14, _ => exact S5.s_693
    | 15, _ => exact S6.s_694
    | 16, _ => exact not_wins_transpose_iff (opp' := 35184372088837) (defn' := 68853694464) (by decide) (by decide) S10.s_682
    | 17, _ => exact not_wins_transpose_iff (opp' := 35184372089857) (defn' := 68853694464) (by decide) (by decide) S1.s_689
    | 18, _ => exact S7.s_695
    | 19, _ => exact S8.s_696
    | 20, _ => exact S9.s_697
    | 21, _ => exact S10.s_698
    | 22, _ => exact S11.s_699
    | 23, _ => exact S12.s_700
    | 24, _ => exact not_wins_transpose_iff (opp' := 35184372088841) (defn' := 68853694464) (by decide) (by decide) S11.s_683
    | 25, _ => exact not_wins_transpose_iff (opp' := 35184372090881) (defn' := 68853694464) (by decide) (by decide) S2.s_690
    | 26, _ => exact not_wins_transpose_iff (opp' := 35184372613121) (defn' := 68853694464) (by decide) (by decide) S8.s_696
    | 27, _ => cases hfree2
    | 28, _ => exact S13.s_701
    | 29, _ => exact S14.s_702
    | 30, _ => exact S15.s_703
    | 31, _ => exact S0.s_704
    | 32, _ => exact not_wins_transpose_iff (opp' := 35184372088849) (defn' := 68853694464) (by decide) (by decide) S12.s_684
    | 33, _ => exact not_wins_transpose_iff (opp' := 35184372092929) (defn' := 68853694464) (by decide) (by decide) S3.s_691
    | 34, _ => exact not_wins_transpose_iff (opp' := 35184373137409) (defn' := 68853694464) (by decide) (by decide) S9.s_697
    | 35, _ => exact not_wins_transpose_iff (opp' := 35184640524289) (defn' := 68853694464) (by decide) (by decide) S13.s_701
    | 36, _ => cases hfree2
    | 37, _ => exact S1.s_705
    | 38, _ => exact S2.s_706
    | 39, _ => exact S3.s_707
    | 40, _ => exact not_wins_transpose_iff (opp' := 35184372088865) (defn' := 68853694464) (by decide) (by decide) S13.s_685
    | 41, _ => exact not_wins_transpose_iff (opp' := 35184372097025) (defn' := 68853694464) (by decide) (by decide) S4.s_692
    | 42, _ => exact not_wins_transpose_iff (opp' := 35184374185985) (defn' := 68853694464) (by decide) (by decide) S10.s_698
    | 43, _ => exact not_wins_transpose_iff (opp' := 35184908959745) (defn' := 68853694464) (by decide) (by decide) S14.s_702
    | 44, _ => exact not_wins_transpose_iff (opp' := 35321811042305) (defn' := 68853694464) (by decide) (by decide) S1.s_705
    | 45, _ => cases hfree2
    | 46, _ => exact S14.s_750
    | 47, _ => exact S9.s_793
    | 48, _ => exact not_wins_transpose_iff (opp' := 35184372088897) (defn' := 68853694464) (by decide) (by decide) S14.s_686
    | 49, _ => exact not_wins_transpose_iff (opp' := 35184372105217) (defn' := 68853694464) (by decide) (by decide) S5.s_693
    | 50, _ => exact not_wins_transpose_iff (opp' := 35184376283137) (defn' := 68853694464) (by decide) (by decide) S11.s_699
    | 51, _ => exact not_wins_transpose_iff (opp' := 35185445830657) (defn' := 68853694464) (by decide) (by decide) S15.s_703
    | 52, _ => exact not_wins_transpose_iff (opp' := 35459249995777) (defn' := 68853694464) (by decide) (by decide) S2.s_706
    | 53, _ => exact not_wins_transpose_iff (opp' := 105553116266497) (defn' := 68853694464) (by decide) (by decide) S14.s_750
    | 54, _ => exact S15.s_879
    | 55, _ => exact S12.s_924
    | 56, _ => exact not_wins_transpose_iff (opp' := 35184372088961) (defn' := 68853694464) (by decide) (by decide) S15.s_687
    | 57, _ => exact not_wins_transpose_iff (opp' := 35184372121601) (defn' := 68853694464) (by decide) (by decide) S6.s_694
    | 58, _ => exact not_wins_transpose_iff (opp' := 35184380477441) (defn' := 68853694464) (by decide) (by decide) S12.s_700
    | 59, _ => exact not_wins_transpose_iff (opp' := 35186519572481) (defn' := 68853694464) (by decide) (by decide) S0.s_704
    | 60, _ => exact not_wins_transpose_iff (opp' := 35734127902721) (defn' := 68853694464) (by decide) (by decide) S3.s_707
    | 61, _ => exact not_wins_transpose_iff (opp' := 175921860444161) (defn' := 68853694464) (by decide) (by decide) S9.s_793
    | 62, _ => exact not_wins_transpose_iff (opp' := 36063981391052801) (defn' := 68853694464) (by decide) (by decide) S12.s_924
    | 63, _ => exact S13.s_989
    | b2 + 64, hb2 => omega
  | 46, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) (by rfl) (by decide) (by rfl) (by rfl)
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => cases hfree2
    | 1, _ => exact S4.s_708
    | 2, _ => exact S5.s_709
    | 3, _ => exact S6.s_710
    | 4, _ => exact S7.s_711
    | 5, _ => exact S8.s_712
    | 6, _ => exact S9.s_713
    | 7, _ => exact S10.s_714
    | 8, _ => exact S11.s_715
    | 9, _ => exact S12.s_716
    | 10, _ => exact S13.s_717
    | 11, _ => exact S14.s_718
    | 12, _ => exact S15.s_719
    | 13, _ => exact S0.s_720
    | 14, _ => exact S1.s_721
    | 15, _ => exact S2.s_722
    | 16, _ => exact S3.s_723
    | 17, _ => exact S4.s_724
    | 18, _ => exact S5.s_725
    | 19, _ => exact S6.s_726
    | 20, _ => exact S7.s_727
    | 21, _ => exact S8.s_728
    | 22, _ => exact S9.s_729
    | 23, _ => exact S10.s_730
    | 24, _ => exact S11.s_731
    | 25, _ => exact S12.s_732
    | 26, _ => exact S13.s_733
    | 27, _ => cases hfree2
    | 28, _ => exact S14.s_734
    | 29, _ => exact S15.s_735
    | 30, _ => exact S0.s_736
    | 31, _ => exact S1.s_737
    | 32, _ => exact S2.s_738
    | 33, _ => exact S3.s_739
    | 34, _ => exact S4.s_740
    | 35, _ => exact S5.s_741
    | 36, _ => cases hfree2
    | 37, _ => exact S6.s_742
    | 38, _ => exact S7.s_743
    | 39, _ => exact S8.s_744
    | 40, _ => exact S9.s_745
    | 41, _ => exact S10.s_746
    | 42, _ => exact S11.s_747
    | 43, _ => exact S12.s_748
    | 44, _ => exact S13.s_749
    | 45, _ => exact S14.s_750
    | 46, _ => cases hfree2
    | 47, _ => exact S10.s_794
    | 48, _ => exact S5.s_805
    | 49, _ => exact S0.s_816
    | 50, _ => exact S10.s_826
    | 51, _ => exact S3.s_835
    | 52, _ => exact S11.s_843
    | 53, _ => exact S2.s_850
    | 54, _ => exact S0.s_880
    | 55, _ => exact S13.s_925
    | 56, _ => exact not_wins_transpose_iff (opp' := 9007199254741121) (defn' := 68853694464) (by decide) (by decide) S13.s_845
    | 57, _ => exact not_wins_transpose_iff (opp' := 9007199254773761) (defn' := 68853694464) (by decide) (by decide) S14.s_846
    | 58, _ => exact not_wins_transpose_iff (opp' := 9007199263129601) (defn' := 68853694464) (by decide) (by decide) S15.s_847
    | 59, _ => exact not_wins_transpose_iff (opp' := 9007201402224641) (defn' := 68853694464) (by decide) (by decide) S0.s_848
    | 60, _ => exact not_wins_transpose_iff (opp' := 9007749010554881) (defn' := 68853694464) (by decide) (by decide) S1.s_849
    | 61, _ => exact not_wins_transpose_iff (opp' := 9147936743096321) (defn' := 68853694464) (by decide) (by decide) S3.s_851
    | 62, _ => exact not_wins_transpose_iff (opp' := 45035996273704961) (defn' := 68853694464) (by decide) (by decide) S4.s_932
    | 63, _ => exact S14.s_990
    | b2 + 64, hb2 => omega
  | 47, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) (by rfl) (by decide) (by rfl) (by rfl)
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => cases hfree2
    | 1, _ => exact S15.s_751
    | 2, _ => exact S0.s_752
    | 3, _ => exact S1.s_753
    | 4, _ => exact S2.s_754
    | 5, _ => exact S3.s_755
    | 6, _ => exact S4.s_756
    | 7, _ => exact S5.s_757
    | 8, _ => exact S6.s_758
    | 9, _ => exact S7.s_759
    | 10, _ => exact S8.s_760
    | 11, _ => exact S9.s_761
    | 12, _ => exact S10.s_762
    | 13, _ => exact S11.s_763
    | 14, _ => exact S12.s_764
    | 15, _ => exact S13.s_765
    | 16, _ => exact S14.s_766
    | 17, _ => exact S15.s_767
    | 18, _ => exact S0.s_768
    | 19, _ => exact S1.s_769
    | 20, _ => exact S2.s_770
    | 21, _ => exact S3.s_771
    | 22, _ => exact S4.s_772
    | 23, _ => exact S5.s_773
    | 24, _ => exact S6.s_774
    | 25, _ => exact S7.s_775
    | 26, _ => exact S8.s_776
    | 27, _ => cases hfree2
    | 28, _ => exact S9.s_777
    | 29, _ => exact S10.s_778
    | 30, _ => exact S11.s_779
    | 31, _ => exact S12.s_780
    | 32, _ => exact S13.s_781
    | 33, _ => exact S14.s_782
    | 34, _ => exact S15.s_783
    | 35, _ => exact S0.s_784
    | 36, _ => cases hfree2
    | 37, _ => exact S1.s_785
    | 38, _ => exact S2.s_786
    | 39, _ => exact S3.s_787
    | 40, _ => exact S4.s_788
    | 41, _ => exact S5.s_789
    | 42, _ => exact S6.s_790
    | 43, _ => exact S7.s_791
    | 44, _ => exact S8.s_792
    | 45, _ => exact S9.s_793
    | 46, _ => exact S10.s_794
    | 47, _ => cases hfree2
    | 48, _ => exact S6.s_806
    | 49, _ => exact S1.s_817
    | 50, _ => exact S11.s_827
    | 51, _ => exact S4.s_836
    | 52, _ => exact S12.s_844
    | 53, _ => exact S3.s_851
    | 54, _ => exact S1.s_881
    | 55, _ => exact S14.s_926
    | 56, _ => exact S11.s_939
    | 57, _ => exact S1.s_945
    | 58, _ => exact S6.s_950
    | 59, _ => exact S10.s_954
    | 60, _ => exact S13.s_957
    | 61, _ => exact S15.s_959
    | 62, _ => exact not_wins_transpose_iff (opp' := 2341871806232657921) (defn' := 68853694464) (by decide) (by decide) S0.s_960
    | 63, _ => exact S15.s_991
    | b2 + 64, hb2 => omega
  | 48, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) (by rfl) (by decide) (by rfl) (by rfl)
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => cases hfree2
    | 1, _ => exact not_wins_transpose_iff (opp' := 321) (defn' := 68853694464) (by decide) (by decide) S6.s_86
    | 2, _ => exact not_wins_transpose_iff (opp' := 65601) (defn' := 68853694464) (by decide) (by decide) S8.s_168
    | 3, _ => exact not_wins_transpose_iff (opp' := 16777281) (defn' := 68853694464) (by decide) (by decide) S0.s_304
    | 4, _ => exact not_wins_transpose_iff (opp' := 4294967361) (defn' := 68853694464) (by decide) (by decide) S7.s_455
    | 5, _ => exact not_wins_transpose_iff (opp' := 1099511627841) (defn' := 68853694464) (by decide) (by decide) S9.s_617
    | 6, _ => exact S11.s_795
    | 7, _ => exact S12.s_796
    | 8, _ => exact not_wins_transpose_iff (opp' := 67) (defn' := 68853694464) (by decide) (by decide) S6.s_70
    | 9, _ => exact not_wins_transpose_iff (opp' := 577) (defn' := 68853694464) (by decide) (by decide) S13.s_93
    | 10, _ => exact not_wins_transpose_iff (opp' := 131137) (defn' := 68853694464) (by decide) (by decide) S3.s_179
    | 11, _ => exact not_wins_transpose_iff (opp' := 33554497) (defn' := 68853694464) (by decide) (by decide) S14.s_318
    | 12, _ => exact not_wins_transpose_iff (opp' := 8589934657) (defn' := 68853694464) (by decide) (by decide) S6.s_470
    | 13, _ => exact not_wins_transpose_iff (opp' := 2199023255617) (defn' := 68853694464) (by decide) (by decide) S7.s_631
    | 14, _ => exact S13.s_797
    | 15, _ => exact S14.s_798
    | 16, _ => exact not_wins_transpose_iff (opp' := 69) (defn' := 68853694464) (by decide) (by decide) S7.s_71
    | 17, _ => exact not_wins_transpose_iff (opp' := 1089) (defn' := 68853694464) (by decide) (by decide) S4.s_100
    | 18, _ => exact not_wins_transpose_iff (opp' := 262209) (defn' := 68853694464) (by decide) (by decide) S0.s_192
    | 19, _ => exact not_wins_transpose_iff (opp' := 67108929) (defn' := 68853694464) (by decide) (by decide) S12.s_332
    | 20, _ => exact not_wins_transpose_iff (opp' := 17179869249) (defn' := 68853694464) (by decide) (by decide) S5.s_485
    | 21, _ => exact not_wins_transpose_iff (opp' := 4398046511169) (defn' := 68853694464) (by decide) (by decide) S5.s_645
    | 22, _ => exact S15.s_799
    | 23, _ => exact S0.s_800
    | 24, _ => exact not_wins_transpose_iff (opp' := 73) (defn' := 68853694464) (by decide) (by decide) S8.s_72
    | 25, _ => exact not_wins_transpose_iff (opp' := 2113) (defn' := 68853694464) (by decide) (by decide) S13.s_109
    | 26, _ => exact not_wins_transpose_iff (opp' := 524353) (defn' := 68853694464) (by decide) (by decide) S14.s_206
    | 27, _ => cases hfree2
    | 28, _ => exact not_wins_transpose_iff (opp' := 34359738433) (defn' := 68853694464) (by decide) (by decide) S3.s_499
    | 29, _ => exact not_wins_transpose_iff (opp' := 8796093022273) (defn' := 68853694464) (by decide) (by decide) S2.s_658
    | 30, _ => exact S1.s_801
    | 31, _ => exact S2.s_802
    | 32, _ => exact not_wins_transpose_iff (opp' := 81) (defn' := 68853694464) (by decide) (by decide) S9.s_73
    | 33, _ => exact not_wins_transpose_iff (opp' := 4161) (defn' := 68853694464) (by decide) (by decide) S7.s_119
    | 34, _ => exact not_wins_transpose_iff (opp' := 1048641) (defn' := 68853694464) (by decide) (by decide) S0.s_224
    | 35, _ => exact not_wins_transpose_iff (opp' := 268435521) (defn' := 68853694464) (by decide) (by decide) S12.s_348
    | 36, _ => cases hfree2
    | 37, _ => exact not_wins_transpose_iff (opp' := 17592186044481) (defn' := 68853694464) (by decide) (by decide) S14.s_670
    | 38, _ => exact S3.s_803
    | 39, _ => exact S4.s_804
    | 40, _ => exact not_wins_transpose_iff (opp' := 97) (defn' := 68853694464) (by decide) (by decide) S10.s_74
    | 41, _ => exact not_wins_transpose_iff (opp' := 8257) (defn' := 68853694464) (by decide) (by decide) S2.s_130
    | 42, _ => exact not_wins_transpose_iff (opp' := 2097217) (defn' := 68853694464) (by decide) (by decide) S3.s_243
    | 43, _ => exact not_wins_transpose_iff (opp' := 536870977) (defn' := 68853694464) (by decide) (by decide) S6.s_374
    | 44, _ => exact not_wins_transpose_iff (opp' := 137438953537) (defn' := 68853694464) (by decide) (by decide) S4.s_516
    | 45, _ => exact not_wins_transpose_iff (opp' := 35184372088897) (defn' := 68853694464) (by decide) (by decide) S14.s_686
    | 46, _ => exact S5.s_805
    | 47, _ => exact S6.s_806
    | 48, _ => cases hfree2
    | 49, _ => exact not_wins_transpose_iff (opp' := 16449) (defn' := 68853694464) (by decide) (by decide) S14.s_142
    | 50, _ => exact not_wins_transpose_iff (opp' := 4194369) (defn' := 68853694464) (by decide) (by decide) S7.s_263
    | 51, _ => exact not_wins_transpose_iff (opp' := 1073741889) (defn' := 68853694464) (by decide) (by decide) S1.s_401
    | 52, _ => exact not_wins_transpose_iff (opp' := 274877907009) (defn' := 68853694464) (by decide) (by decide) S6.s_550
    | 53, _ => exact not_wins_transpose_iff (opp' := 70368744177729) (defn' := 68853694464) (by decide) (by decide) S9.s_713
    | 54, _ => exact not_wins_transpose_iff (opp' := 18014398509482049) (defn' := 68853694464) (by decide) (by decide) S9.s_857
    | 55, _ => exact S15.s_927
    | 56, _ => exact not_wins_transpose_iff (opp' := 193) (defn' := 68853694464) (by decide) (by decide) S0.s_80
    | 57, _ => exact not_wins_transpose_iff (opp' := 32833) (defn' := 68853694464) (by decide) (by decide) S11.s_155
    | 58, _ => exact not_wins_transpose_iff (opp' := 8388673) (defn' := 68853694464) (by decide) (by decide) S12.s_284
    | 59, _ => exact not_wins_transpose_iff (opp' := 2147483713) (defn' := 68853694464) (by decide) (by decide) S13.s_429
    | 60, _ => exact not_wins_transpose_iff (opp' := 549755813953) (defn' := 68853694464) (by decide) (by decide) S9.s_585
    | 61, _ => exact not_wins_transpose_iff (opp' := 140737488355393) (defn' := 68853694464) (by decide) (by decide) S4.s_756
    | 62, _ => exact not_wins_transpose_iff (opp' := 36028797018964033) (defn' := 68853694464) (by decide) (by decide) S7.s_887
    | 63, _ => exact not_wins_transpose_iff (opp' := 9223372036854775873) (defn' := 68853694464) (by decide) (by decide) S7.s_967
    | b2 + 64, hb2 => omega
  | 49, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) (by rfl) (by decide) (by rfl) (by rfl)
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => cases hfree2
    | 1, _ => exact not_wins_transpose_iff (opp' := 16641) (defn' := 68853694464) (by decide) (by decide) S0.s_144
    | 2, _ => exact not_wins_transpose_iff (opp' := 81921) (defn' := 68853694464) (by decide) (by decide) S14.s_174
    | 3, _ => exact not_wins_transpose_iff (opp' := 16793601) (defn' := 68853694464) (by decide) (by decide) S5.s_309
    | 4, _ => exact not_wins_transpose_iff (opp' := 4294983681) (defn' := 68853694464) (by decide) (by decide) S11.s_459
    | 5, _ => exact not_wins_transpose_iff (opp' := 1099511644161) (defn' := 68853694464) (by decide) (by decide) S12.s_620
    | 6, _ => exact not_wins_transpose_iff (opp' := 281474976727041) (defn' := 68853694464) (by decide) (by decide) S13.s_797
    | 7, _ => exact S7.s_807
    | 8, _ => exact not_wins_transpose_iff (opp' := 16387) (defn' := 68853694464) (by decide) (by decide) S9.s_137
    | 9, _ => exact not_wins_transpose_iff (opp' := 16897) (defn' := 68853694464) (by decide) (by decide) S1.s_145
    | 10, _ => exact not_wins_transpose_iff (opp' := 147457) (defn' := 68853694464) (by decide) (by decide) S9.s_185
    | 11, _ => exact not_wins_transpose_iff (opp' := 33570817) (defn' := 68853694464) (by decide) (by decide) S3.s_323
    | 12, _ => exact not_wins_transpose_iff (opp' := 8589950977) (defn' := 68853694464) (by decide) (by decide) S10.s_474
    | 13, _ => exact not_wins_transpose_iff (opp' := 2199023271937) (defn' := 68853694464) (by decide) (by decide) S10.s_634
    | 14, _ => exact S8.s_808
    | 15, _ => exact S9.s_809
    | 16, _ => exact not_wins_transpose_iff (opp' := 16389) (defn' := 68853694464) (by decide) (by decide) S10.s_138
    | 17, _ => exact not_wins_transpose_iff (opp' := 17409) (defn' := 68853694464) (by decide) (by decide) S2.s_146
    | 18, _ => exact not_wins_transpose_iff (opp' := 278529) (defn' := 68853694464) (by decide) (by decide) S7.s_199
    | 19, _ => exact not_wins_transpose_iff (opp' := 67125249) (defn' := 68853694464) (by decide) (by decide) S0.s_336
    | 20, _ => exact not_wins_transpose_iff (opp' := 17179885569) (defn' := 68853694464) (by decide) (by decide) S8.s_488
    | 21, _ => exact not_wins_transpose_iff (opp' := 4398046527489) (defn' := 68853694464) (by decide) (by decide) S7.s_647
    | 22, _ => exact S10.s_810
    | 23, _ => exact S11.s_811
    | 24, _ => exact not_wins_transpose_iff (opp' := 16393) (defn' := 68853694464) (by decide) (by decide) S11.s_139
    | 25, _ => exact not_wins_transpose_iff (opp' := 18433) (defn' := 68853694464) (by decide) (by decide) S3.s_147
    | 26, _ => exact not_wins_transpose_iff (opp' := 540673) (defn' := 68853694464) (by decide) (by decide) S6.s_214
    | 27, _ => cases hfree2
    | 28, _ => exact not_wins_transpose_iff (opp' := 34359754753) (defn' := 68853694464) (by decide) (by decide) S6.s_502
    | 29, _ => exact not_wins_transpose_iff (opp' := 8796093038593) (defn' := 68853694464) (by decide) (by decide) S4.s_660
    | 30, _ => exact S12.s_812
    | 31, _ => exact S13.s_813
    | 32, _ => exact not_wins_transpose_iff (opp' := 16401) (defn' := 68853694464) (by decide) (by decide) S12.s_140
    | 33, _ => exact not_wins_transpose_iff (opp' := 20481) (defn' := 68853694464) (by decide) (by decide) S4.s_148
    | 34, _ => exact not_wins_transpose_iff (opp' := 1064961) (defn' := 68853694464) (by decide) (by decide) S8.s_232
    | 35, _ => exact not_wins_transpose_iff (opp' := 268451841) (defn' := 68853694464) (by decide) (by decide) S4.s_356
    | 36, _ => cases hfree2
    | 37, _ => exact not_wins_transpose_iff (opp' := 17592186060801) (defn' := 68853694464) (by decide) (by decide) S0.s_672
    | 38, _ => exact S14.s_814
    | 39, _ => exact S15.s_815
    | 40, _ => exact not_wins_transpose_iff (opp' := 16417) (defn' := 68853694464) (by decide) (by decide) S13.s_141
    | 41, _ => exact not_wins_transpose_iff (opp' := 24577) (defn' := 68853694464) (by decide) (by decide) S5.s_149
    | 42, _ => exact not_wins_transpose_iff (opp' := 2113537) (defn' := 68853694464) (by decide) (by decide) S11.s_251
    | 43, _ => exact not_wins_transpose_iff (opp' := 536887297) (defn' := 68853694464) (by decide) (by decide) S14.s_382
    | 44, _ => exact not_wins_transpose_iff (opp' := 137438969857) (defn' := 68853694464) (by decide) (by decide) S12.s_524
    | 45, _ => exact not_wins_transpose_iff (opp' := 35184372105217) (defn' := 68853694464) (by decide) (by decide) S5.s_693
    | 46, _ => exact S0.s_816
    | 47, _ => exact S1.s_817
    | 48, _ => exact not_wins_transpose_iff (opp' := 16449) (defn' := 68853694464) (by decide) (by decide) S14.s_142
    | 49, _ => cases hfree2
    | 50, _ => exact not_wins_transpose_iff (opp' := 4210689) (defn' := 68853694464) (by decide) (by decide) S15.s_271
    | 51, _ => exact not_wins_transpose_iff (opp' := 1073758209) (defn' := 68853694464) (by decide) (by decide) S9.s_409
    | 52, _ => exact not_wins_transpose_iff (opp' := 274877923329) (defn' := 68853694464) (by decide) (by decide) S14.s_558
    | 53, _ => exact not_wins_transpose_iff (opp' := 70368744194049) (defn' := 68853694464) (by decide) (by decide) S1.s_721
    | 54, _ => exact not_wins_transpose_iff (opp' := 18014398509498369) (defn' := 68853694464) (by decide) (by decide) S0.s_864
    | 55, _ => exact S0.s_928
    | 56, _ => exact not_wins_transpose_iff (opp' := 16513) (defn' := 68853694464) (by decide) (by decide) S15.s_143
    | 57, _ => exact not_wins_transpose_iff (opp' := 49153) (defn' := 68853694464) (by decide) (by decide) S3.s_163
    | 58, _ => exact not_wins_transpose_iff (opp' := 8404993) (defn' := 68853694464) (by decide) (by decide) S4.s_292
    | 59, _ => exact not_wins_transpose_iff (opp' := 2147500033) (defn' := 68853694464) (by decide) (by decide) S5.s_437
    | 60, _ => exact not_wins_transpose_iff (opp' := 549755830273) (defn' := 68853694464) (by decide) (by decide) S1.s_593
    | 61, _ => exact not_wins_transpose_iff (opp' := 140737488371713) (defn' := 68853694464) (by decide) (by decide) S12.s_764
    | 62, _ => exact not_wins_transpose_iff (opp' := 36028797018980353) (defn' := 68853694464) (by decide) (by decide) S15.s_895
    | 63, _ => exact not_wins_transpose_iff (opp' := 9223372036854792193) (defn' := 68853694464) (by decide) (by decide) S14.s_974
    | b2 + 64, hb2 => omega
  | 50, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) (by rfl) (by decide) (by rfl) (by rfl)
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => cases hfree2
    | 1, _ => exact not_wins_transpose_iff (opp' := 4194561) (defn' := 68853694464) (by decide) (by decide) S9.s_265
    | 2, _ => exact not_wins_transpose_iff (opp' := 4259841) (defn' := 68853694464) (by decide) (by decide) S1.s_273
    | 3, _ => exact not_wins_transpose_iff (opp' := 20971521) (defn' := 68853694464) (by decide) (by decide) S10.s_314
    | 4, _ => exact not_wins_transpose_iff (opp' := 4299161601) (defn' := 68853694464) (by decide) (by decide) S15.s_463
    | 5, _ => exact not_wins_transpose_iff (opp' := 1099515822081) (defn' := 68853694464) (by decide) (by decide) S15.s_623
    | 6, _ => exact not_wins_transpose_iff (opp' := 281474980904961) (defn' := 68853694464) (by decide) (by decide) S15.s_799
    | 7, _ => exact S2.s_818
    | 8, _ => exact not_wins_transpose_iff (opp' := 4194307) (defn' := 68853694464) (by decide) (by decide) S2.s_258
    | 9, _ => exact not_wins_transpose_iff (opp' := 4194817) (defn' := 68853694464) (by decide) (by decide) S10.s_266
    | 10, _ => exact not_wins_transpose_iff (opp' := 4325377) (defn' := 68853694464) (by decide) (by decide) S2.s_274
    | 11, _ => exact not_wins_transpose_iff (opp' := 37748737) (defn' := 68853694464) (by decide) (by decide) S8.s_328
    | 12, _ => exact not_wins_transpose_iff (opp' := 8594128897) (defn' := 68853694464) (by decide) (by decide) S14.s_478
    | 13, _ => exact not_wins_transpose_iff (opp' := 2199027449857) (defn' := 68853694464) (by decide) (by decide) S13.s_637
    | 14, _ => exact not_wins_transpose_iff (opp' := 562949957615617) (defn' := 68853694464) (by decide) (by decide) S10.s_810
    | 15, _ => exact S3.s_819
    | 16, _ => exact not_wins_transpose_iff (opp' := 4194309) (defn' := 68853694464) (by decide) (by decide) S3.s_259
    | 17, _ => exact not_wins_transpose_iff (opp' := 4195329) (defn' := 68853694464) (by decide) (by decide) S11.s_267
    | 18, _ => exact not_wins_transpose_iff (opp' := 4456449) (defn' := 68853694464) (by decide) (by decide) S3.s_275
    | 19, _ => exact not_wins_transpose_iff (opp' := 71303169) (defn' := 68853694464) (by decide) (by decide) S5.s_341
    | 20, _ => exact not_wins_transpose_iff (opp' := 17184063489) (defn' := 68853694464) (by decide) (by decide) S12.s_492
    | 21, _ => exact not_wins_transpose_iff (opp' := 4398050705409) (defn' := 68853694464) (by decide) (by decide) S10.s_650
    | 22, _ => exact S4.s_820
    | 23, _ => exact S5.s_821
    | 24, _ => exact not_wins_transpose_iff (opp' := 4194313) (defn' := 68853694464) (by decide) (by decide) S4.s_260
    | 25, _ => exact not_wins_transpose_iff (opp' := 4196353) (defn' := 68853694464) (by decide) (by decide) S12.s_268
    | 26, _ => exact not_wins_transpose_iff (opp' := 4718593) (defn' := 68853694464) (by decide) (by decide) S4.s_276
    | 27, _ => cases hfree2
    | 28, _ => exact not_wins_transpose_iff (opp' := 34363932673) (defn' := 68853694464) (by decide) (by decide) S9.s_505
    | 29, _ => exact not_wins_transpose_iff (opp' := 8796097216513) (defn' := 68853694464) (by decide) (by decide) S6.s_662
    | 30, _ => exact S6.s_822
    | 31, _ => exact S7.s_823
    | 32, _ => exact not_wins_transpose_iff (opp' := 4194321) (defn' := 68853694464) (by decide) (by decide) S5.s_261
    | 33, _ => exact not_wins_transpose_iff (opp' := 4198401) (defn' := 68853694464) (by decide) (by decide) S13.s_269
    | 34, _ => exact not_wins_transpose_iff (opp' := 5242881) (defn' := 68853694464) (by decide) (by decide) S5.s_277
    | 35, _ => exact not_wins_transpose_iff (opp' := 272629761) (defn' := 68853694464) (by decide) (by decide) S12.s_364
    | 36, _ => cases hfree2
    | 37, _ => exact not_wins_transpose_iff (opp' := 17592190238721) (defn' := 68853694464) (by decide) (by decide) S2.s_674
    | 38, _ => exact S8.s_824
    | 39, _ => exact S9.s_825
    | 40, _ => exact not_wins_transpose_iff (opp' := 4194337) (defn' := 68853694464) (by decide) (by decide) S6.s_262
    | 41, _ => exact not_wins_transpose_iff (opp' := 4202497) (defn' := 68853694464) (by decide) (by decide) S14.s_270
    | 42, _ => exact not_wins_transpose_iff (opp' := 6291457) (defn' := 68853694464) (by decide) (by decide) S6.s_278
    | 43, _ => exact not_wins_transpose_iff (opp' := 541065217) (defn' := 68853694464) (by decide) (by decide) S6.s_390
    | 44, _ => exact not_wins_transpose_iff (opp' := 137443147777) (defn' := 68853694464) (by decide) (by decide) S4.s_532
    | 45, _ => exact not_wins_transpose_iff (opp' := 35184376283137) (defn' := 68853694464) (by decide) (by decide) S11.s_699
    | 46, _ => exact S10.s_826
    | 47, _ => exact S11.s_827
    | 48, _ => exact not_wins_transpose_iff (opp' := 4194369) (defn' := 68853694464) (by decide) (by decide) S7.s_263
    | 49, _ => exact not_wins_transpose_iff (opp' := 4210689) (defn' := 68853694464) (by decide) (by decide) S15.s_271
    | 50, _ => cases hfree2
    | 51, _ => exact not_wins_transpose_iff (opp' := 1077936129) (defn' := 68853694464) (by decide) (by decide) S1.s_417
    | 52, _ => exact not_wins_transpose_iff (opp' := 274882101249) (defn' := 68853694464) (by decide) (by decide) S6.s_566
    | 53, _ => exact not_wins_transpose_iff (opp' := 70368748371969) (defn' := 68853694464) (by decide) (by decide) S9.s_729
    | 54, _ => exact not_wins_transpose_iff (opp' := 18014398513676289) (defn' := 68853694464) (by decide) (by decide) S6.s_870
    | 55, _ => exact S1.s_929
    | 56, _ => exact not_wins_transpose_iff (opp' := 4194433) (defn' := 68853694464) (by decide) (by decide) S8.s_264
    | 57, _ => exact not_wins_transpose_iff (opp' := 4227073) (defn' := 68853694464) (by decide) (by decide) S0.s_272
    | 58, _ => exact not_wins_transpose_iff (opp' := 12582913) (defn' := 68853694464) (by decide) (by decide) S12.s_300
    | 59, _ => exact not_wins_transpose_iff (opp' := 2151677953) (defn' := 68853694464) (by decide) (by decide) S13.s_445
    | 60, _ => exact not_wins_transpose_iff (opp' := 549760008193) (defn' := 68853694464) (by decide) (by decide) S9.s_601
    | 61, _ => exact not_wins_transpose_iff (opp' := 140737492549633) (defn' := 68853694464) (by decide) (by decide) S4.s_772
    | 62, _ => exact not_wins_transpose_iff (opp' := 36028797023158273) (defn' := 68853694464) (by decide) (by decide) S7.s_903
    | 63, _ => exact not_wins_transpose_iff (opp' := 9223372036858970113) (defn' := 68853694464) (by decide) (by decide) S4.s_980
    | b2 + 64, hb2 => omega
  | 51, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) (by rfl) (by decide) (by rfl) (by rfl)
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => cases hfree2
    | 1, _ => exact not_wins_transpose_iff (opp' := 1073742081) (defn' := 68853694464) (by decide) (by decide) S3.s_403
    | 2, _ => exact not_wins_transpose_iff (opp' := 1073807361) (defn' := 68853694464) (by decide) (by decide) S11.s_411
    | 3, _ => exact not_wins_transpose_iff (opp' := 1090519041) (defn' := 68853694464) (by decide) (by decide) S3.s_419
    | 4, _ => exact not_wins_transpose_iff (opp' := 5368709121) (defn' := 68853694464) (by decide) (by decide) S3.s_467
    | 5, _ => exact not_wins_transpose_iff (opp' := 1100585369601) (defn' := 68853694464) (by decide) (by decide) S2.s_626
    | 6, _ => exact not_wins_transpose_iff (opp' := 281476050452481) (defn' := 68853694464) (by decide) (by decide) S1.s_801
    | 7, _ => exact S12.s_828
    | 8, _ => exact not_wins_transpose_iff (opp' := 1073741827) (defn' := 68853694464) (by decide) (by decide) S12.s_396
    | 9, _ => exact not_wins_transpose_iff (opp' := 1073742337) (defn' := 68853694464) (by decide) (by decide) S4.s_404
    | 10, _ => exact not_wins_transpose_iff (opp' := 1073872897) (defn' := 68853694464) (by decide) (by decide) S12.s_412
    | 11, _ => exact not_wins_transpose_iff (opp' := 1107296257) (defn' := 68853694464) (by decide) (by decide) S4.s_420
    | 12, _ => exact not_wins_transpose_iff (opp' := 9663676417) (defn' := 68853694464) (by decide) (by decide) S2.s_482
    | 13, _ => exact not_wins_transpose_iff (opp' := 2200096997377) (defn' := 68853694464) (by decide) (by decide) S0.s_640
    | 14, _ => exact not_wins_transpose_iff (opp' := 562951027163137) (defn' := 68853694464) (by decide) (by decide) S12.s_812
    | 15, _ => exact S13.s_829
    | 16, _ => exact not_wins_transpose_iff (opp' := 1073741829) (defn' := 68853694464) (by decide) (by decide) S13.s_397
    | 17, _ => exact not_wins_transpose_iff (opp' := 1073742849) (defn' := 68853694464) (by decide) (by decide) S5.s_405
    | 18, _ => exact not_wins_transpose_iff (opp' := 1074003969) (defn' := 68853694464) (by decide) (by decide) S13.s_413
    | 19, _ => exact not_wins_transpose_iff (opp' := 1140850689) (defn' := 68853694464) (by decide) (by decide) S5.s_421
    | 20, _ => exact not_wins_transpose_iff (opp' := 18253611009) (defn' := 68853694464) (by decide) (by decide) S0.s_496
    | 21, _ => exact not_wins_transpose_iff (opp' := 4399120252929) (defn' := 68853694464) (by decide) (by decide) S13.s_653
    | 22, _ => exact not_wins_transpose_iff (opp' := 1125900980584449) (defn' := 68853694464) (by decide) (by decide) S6.s_822
    | 23, _ => exact S14.s_830
    | 24, _ => exact not_wins_transpose_iff (opp' := 1073741833) (defn' := 68853694464) (by decide) (by decide) S14.s_398
    | 25, _ => exact not_wins_transpose_iff (opp' := 1073743873) (defn' := 68853694464) (by decide) (by decide) S6.s_406
    | 26, _ => exact not_wins_transpose_iff (opp' := 1074266113) (defn' := 68853694464) (by decide) (by decide) S14.s_414
    | 27, _ => cases hfree2
    | 28, _ => exact not_wins_transpose_iff (opp' := 35433480193) (defn' := 68853694464) (by decide) (by decide) S13.s_509
    | 29, _ => exact not_wins_transpose_iff (opp' := 8797166764033) (defn' := 68853694464) (by decide) (by decide) S9.s_665
    | 30, _ => exact S15.s_831
    | 31, _ => exact S0.s_832
    | 32, _ => exact not_wins_transpose_iff (opp' := 1073741841) (defn' := 68853694464) (by decide) (by decide) S15.s_399
    | 33, _ => exact not_wins_transpose_iff (opp' := 1073745921) (defn' := 68853694464) (by decide) (by decide) S7.s_407
    | 34, _ => exact not_wins_transpose_iff (opp' := 1074790401) (defn' := 68853694464) (by decide) (by decide) S15.s_415
    | 35, _ => exact not_wins_transpose_iff (opp' := 1342177281) (defn' := 68853694464) (by decide) (by decide) S6.s_422
    | 36, _ => cases hfree2
    | 37, _ => exact not_wins_transpose_iff (opp' := 17593259786241) (defn' := 68853694464) (by decide) (by decide) S4.s_676
    | 38, _ => exact S1.s_833
    | 39, _ => exact S2.s_834
    | 40, _ => exact not_wins_transpose_iff (opp' := 1073741857) (defn' := 68853694464) (by decide) (by decide) S0.s_400
    | 41, _ => exact not_wins_transpose_iff (opp' := 1073750017) (defn' := 68853694464) (by decide) (by decide) S8.s_408
    | 42, _ => exact not_wins_transpose_iff (opp' := 1075838977) (defn' := 68853694464) (by decide) (by decide) S0.s_416
    | 43, _ => exact not_wins_transpose_iff (opp' := 1610612737) (defn' := 68853694464) (by decide) (by decide) S7.s_423
    | 44, _ => exact not_wins_transpose_iff (opp' := 138512695297) (defn' := 68853694464) (by decide) (by decide) S11.s_539
    | 45, _ => exact not_wins_transpose_iff (opp' := 35185445830657) (defn' := 68853694464) (by decide) (by decide) S15.s_703
    | 46, _ => exact S3.s_835
    | 47, _ => exact S4.s_836
    | 48, _ => exact not_wins_transpose_iff (opp' := 1073741889) (defn' := 68853694464) (by decide) (by decide) S1.s_401
    | 49, _ => exact not_wins_transpose_iff (opp' := 1073758209) (defn' := 68853694464) (by decide) (by decide) S9.s_409
    | 50, _ => exact not_wins_transpose_iff (opp' := 1077936129) (defn' := 68853694464) (by decide) (by decide) S1.s_417
    | 51, _ => cases hfree2
    | 52, _ => exact not_wins_transpose_iff (opp' := 275951648769) (defn' := 68853694464) (by decide) (by decide) S13.s_573
    | 53, _ => exact not_wins_transpose_iff (opp' := 70369817919489) (defn' := 68853694464) (by decide) (by decide) S0.s_736
    | 54, _ => exact not_wins_transpose_iff (opp' := 18014399583223809) (defn' := 68853694464) (by decide) (by decide) S10.s_874
    | 55, _ => exact S2.s_930
    | 56, _ => exact not_wins_transpose_iff (opp' := 1073741953) (defn' := 68853694464) (by decide) (by decide) S2.s_402
    | 57, _ => exact not_wins_transpose_iff (opp' := 1073774593) (defn' := 68853694464) (by decide) (by decide) S10.s_410
    | 58, _ => exact not_wins_transpose_iff (opp' := 1082130433) (defn' := 68853694464) (by decide) (by decide) S2.s_418
    | 59, _ => exact not_wins_transpose_iff (opp' := 3221225473) (defn' := 68853694464) (by decide) (by decide) S4.s_452
    | 60, _ => exact not_wins_transpose_iff (opp' := 550829555713) (defn' := 68853694464) (by decide) (by decide) S0.s_608
    | 61, _ => exact not_wins_transpose_iff (opp' := 140738562097153) (defn' := 68853694464) (by decide) (by decide) S11.s_779
    | 62, _ => exact not_wins_transpose_iff (opp' := 36028798092705793) (defn' := 68853694464) (by decide) (by decide) S14.s_910
    | 63, _ => exact not_wins_transpose_iff (opp' := 9223372037928517633) (defn' := 68853694464) (by decide) (by decide) S8.s_984
    | b2 + 64, hb2 => omega
  | 52, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) (by rfl) (by decide) (by rfl) (by rfl)
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => cases hfree2
    | 1, _ => exact not_wins_transpose_iff (opp' := 274877907201) (defn' := 68853694464) (by decide) (by decide) S8.s_552
    | 2, _ => exact not_wins_transpose_iff (opp' := 274877972481) (defn' := 68853694464) (by decide) (by decide) S0.s_560
    | 3, _ => exact not_wins_transpose_iff (opp' := 274894684161) (defn' := 68853694464) (by decide) (by decide) S8.s_568
    | 4, _ => exact not_wins_transpose_iff (opp' := 279172874241) (defn' := 68853694464) (by decide) (by decide) S15.s_575
    | 5, _ => exact not_wins_transpose_iff (opp' := 1374389534721) (defn' := 68853694464) (by decide) (by decide) S5.s_629
    | 6, _ => exact not_wins_transpose_iff (opp' := 281749854617601) (defn' := 68853694464) (by decide) (by decide) S3.s_803
    | 7, _ => exact S5.s_837
    | 8, _ => exact not_wins_transpose_iff (opp' := 274877906947) (defn' := 68853694464) (by decide) (by decide) S1.s_545
    | 9, _ => exact not_wins_transpose_iff (opp' := 274877907457) (defn' := 68853694464) (by decide) (by decide) S9.s_553
    | 10, _ => exact not_wins_transpose_iff (opp' := 274878038017) (defn' := 68853694464) (by decide) (by decide) S1.s_561
    | 11, _ => exact not_wins_transpose_iff (opp' := 274911461377) (defn' := 68853694464) (by decide) (by decide) S9.s_569
    | 12, _ => exact not_wins_transpose_iff (opp' := 283467841537) (defn' := 68853694464) (by decide) (by decide) S0.s_576
    | 13, _ => exact not_wins_transpose_iff (opp' := 2473901162497) (defn' := 68853694464) (by decide) (by decide) S3.s_643
    | 14, _ => exact not_wins_transpose_iff (opp' := 563224831328257) (defn' := 68853694464) (by decide) (by decide) S14.s_814
    | 15, _ => exact S6.s_838
    | 16, _ => exact not_wins_transpose_iff (opp' := 274877906949) (defn' := 68853694464) (by decide) (by decide) S2.s_546
    | 17, _ => exact not_wins_transpose_iff (opp' := 274877907969) (defn' := 68853694464) (by decide) (by decide) S10.s_554
    | 18, _ => exact not_wins_transpose_iff (opp' := 274878169089) (defn' := 68853694464) (by decide) (by decide) S2.s_562
    | 19, _ => exact not_wins_transpose_iff (opp' := 274945015809) (defn' := 68853694464) (by decide) (by decide) S10.s_570
    | 20, _ => exact not_wins_transpose_iff (opp' := 292057776129) (defn' := 68853694464) (by decide) (by decide) S1.s_577
    | 21, _ => exact not_wins_transpose_iff (opp' := 4672924418049) (defn' := 68853694464) (by decide) (by decide) S0.s_656
    | 22, _ => exact not_wins_transpose_iff (opp' := 1126174784749569) (defn' := 68853694464) (by decide) (by decide) S8.s_824
    | 23, _ => exact S7.s_839
    | 24, _ => exact not_wins_transpose_iff (opp' := 274877906953) (defn' := 68853694464) (by decide) (by decide) S3.s_547
    | 25, _ => exact not_wins_transpose_iff (opp' := 274877908993) (defn' := 68853694464) (by decide) (by decide) S11.s_555
    | 26, _ => exact not_wins_transpose_iff (opp' := 274878431233) (defn' := 68853694464) (by decide) (by decide) S3.s_563
    | 27, _ => cases hfree2
    | 28, _ => exact not_wins_transpose_iff (opp' := 309237645313) (defn' := 68853694464) (by decide) (by decide) S2.s_578
    | 29, _ => exact not_wins_transpose_iff (opp' := 9070970929153) (defn' := 68853694464) (by decide) (by decide) S12.s_668
    | 30, _ => exact not_wins_transpose_iff (opp' := 2252074691592193) (defn' := 68853694464) (by decide) (by decide) S1.s_833
    | 31, _ => exact S8.s_840
    | 32, _ => exact not_wins_transpose_iff (opp' := 274877906961) (defn' := 68853694464) (by decide) (by decide) S4.s_548
    | 33, _ => exact not_wins_transpose_iff (opp' := 274877911041) (defn' := 68853694464) (by decide) (by decide) S12.s_556
    | 34, _ => exact not_wins_transpose_iff (opp' := 274878955521) (defn' := 68853694464) (by decide) (by decide) S4.s_564
    | 35, _ => exact not_wins_transpose_iff (opp' := 275146342401) (defn' := 68853694464) (by decide) (by decide) S11.s_571
    | 36, _ => cases hfree2
    | 37, _ => exact not_wins_transpose_iff (opp' := 17867063951361) (defn' := 68853694464) (by decide) (by decide) S7.s_679
    | 38, _ => exact S9.s_841
    | 39, _ => exact S10.s_842
    | 40, _ => exact not_wins_transpose_iff (opp' := 274877906977) (defn' := 68853694464) (by decide) (by decide) S5.s_549
    | 41, _ => exact not_wins_transpose_iff (opp' := 274877915137) (defn' := 68853694464) (by decide) (by decide) S13.s_557
    | 42, _ => exact not_wins_transpose_iff (opp' := 274880004097) (defn' := 68853694464) (by decide) (by decide) S5.s_565
    | 43, _ => exact not_wins_transpose_iff (opp' := 275414777857) (defn' := 68853694464) (by decide) (by decide) S12.s_572
    | 44, _ => exact not_wins_transpose_iff (opp' := 412316860417) (defn' := 68853694464) (by decide) (by decide) S3.s_579
    | 45, _ => exact not_wins_transpose_iff (opp' := 35459249995777) (defn' := 68853694464) (by decide) (by decide) S2.s_706
    | 46, _ => exact S11.s_843
    | 47, _ => exact S12.s_844
    | 48, _ => exact not_wins_transpose_iff (opp' := 274877907009) (defn' := 68853694464) (by decide) (by decide) S6.s_550
    | 49, _ => exact not_wins_transpose_iff (opp' := 274877923329) (defn' := 68853694464) (by decide) (by decide) S14.s_558
    | 50, _ => exact not_wins_transpose_iff (opp' := 274882101249) (defn' := 68853694464) (by decide) (by decide) S6.s_566
    | 51, _ => exact not_wins_transpose_iff (opp' := 275951648769) (defn' := 68853694464) (by decide) (by decide) S13.s_573
    | 52, _ => cases hfree2
    | 53, _ => exact not_wins_transpose_iff (opp' := 70643622084609) (defn' := 68853694464) (by decide) (by decide) S7.s_743
    | 54, _ => exact not_wins_transpose_iff (opp' := 18014673387388929) (defn' := 68853694464) (by decide) (by decide) S13.s_877
    | 55, _ => exact S3.s_931
    | 56, _ => exact not_wins_transpose_iff (opp' := 274877907073) (defn' := 68853694464) (by decide) (by decide) S7.s_551
    | 57, _ => exact not_wins_transpose_iff (opp' := 274877939713) (defn' := 68853694464) (by decide) (by decide) S15.s_559
    | 58, _ => exact not_wins_transpose_iff (opp' := 274886295553) (defn' := 68853694464) (by decide) (by decide) S7.s_567
    | 59, _ => exact not_wins_transpose_iff (opp' := 277025390593) (defn' := 68853694464) (by decide) (by decide) S14.s_574
    | 60, _ => exact not_wins_transpose_iff (opp' := 824633720833) (defn' := 68853694464) (by decide) (by decide) S7.s_615
    | 61, _ => exact not_wins_transpose_iff (opp' := 141012366262273) (defn' := 68853694464) (by decide) (by decide) S2.s_786
    | 62, _ => exact not_wins_transpose_iff (opp' := 36029071896870913) (defn' := 68853694464) (by decide) (by decide) S5.s_917
    | 63, _ => exact not_wins_transpose_iff (opp' := 9223372311732682753) (defn' := 68853694464) (by decide) (by decide) S11.s_987
    | b2 + 64, hb2 => omega
  | 53, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) (by rfl) (by decide) (by rfl) (by rfl)
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => cases hfree2
    | 1, _ => exact not_wins_transpose_iff (opp' := 70368744177921) (defn' := 68853694464) (by decide) (by decide) S11.s_715
    | 2, _ => exact not_wins_transpose_iff (opp' := 70368744243201) (defn' := 68853694464) (by decide) (by decide) S3.s_723
    | 3, _ => exact not_wins_transpose_iff (opp' := 70368760954881) (defn' := 68853694464) (by decide) (by decide) S11.s_731
    | 4, _ => exact not_wins_transpose_iff (opp' := 70373039144961) (defn' := 68853694464) (by decide) (by decide) S2.s_738
    | 5, _ => exact not_wins_transpose_iff (opp' := 71468255805441) (defn' := 68853694464) (by decide) (by decide) S9.s_745
    | 6, _ => exact not_wins_transpose_iff (opp' := 351843720888321) (defn' := 68853694464) (by decide) (by decide) S5.s_805
    | 7, _ => exact S13.s_845
    | 8, _ => exact not_wins_transpose_iff (opp' := 70368744177667) (defn' := 68853694464) (by decide) (by decide) S4.s_708
    | 9, _ => exact not_wins_transpose_iff (opp' := 70368744178177) (defn' := 68853694464) (by decide) (by decide) S12.s_716
    | 10, _ => exact not_wins_transpose_iff (opp' := 70368744308737) (defn' := 68853694464) (by decide) (by decide) S4.s_724
    | 11, _ => exact not_wins_transpose_iff (opp' := 70368777732097) (defn' := 68853694464) (by decide) (by decide) S12.s_732
    | 12, _ => exact not_wins_transpose_iff (opp' := 70377334112257) (defn' := 68853694464) (by decide) (by decide) S3.s_739
    | 13, _ => exact not_wins_transpose_iff (opp' := 72567767433217) (defn' := 68853694464) (by decide) (by decide) S10.s_746
    | 14, _ => exact not_wins_transpose_iff (opp' := 633318697598977) (defn' := 68853694464) (by decide) (by decide) S0.s_816
    | 15, _ => exact S14.s_846
    | 16, _ => exact not_wins_transpose_iff (opp' := 70368744177669) (defn' := 68853694464) (by decide) (by decide) S5.s_709
    | 17, _ => exact not_wins_transpose_iff (opp' := 70368744178689) (defn' := 68853694464) (by decide) (by decide) S13.s_717
    | 18, _ => exact not_wins_transpose_iff (opp' := 70368744439809) (defn' := 68853694464) (by decide) (by decide) S5.s_725
    | 19, _ => exact not_wins_transpose_iff (opp' := 70368811286529) (defn' := 68853694464) (by decide) (by decide) S13.s_733
    | 20, _ => exact not_wins_transpose_iff (opp' := 70385924046849) (defn' := 68853694464) (by decide) (by decide) S4.s_740
    | 21, _ => exact not_wins_transpose_iff (opp' := 74766790688769) (defn' := 68853694464) (by decide) (by decide) S11.s_747
    | 22, _ => exact not_wins_transpose_iff (opp' := 1196268651020289) (defn' := 68853694464) (by decide) (by decide) S10.s_826
    | 23, _ => exact S15.s_847
    | 24, _ => exact not_wins_transpose_iff (opp' := 70368744177673) (defn' := 68853694464) (by decide) (by decide) S6.s_710
    | 25, _ => exact not_wins_transpose_iff (opp' := 70368744179713) (defn' := 68853694464) (by decide) (by decide) S14.s_718
    | 26, _ => exact not_wins_transpose_iff (opp' := 70368744701953) (defn' := 68853694464) (by decide) (by decide) S6.s_726
    | 27, _ => cases hfree2
    | 28, _ => exact not_wins_transpose_iff (opp' := 70403103916033) (defn' := 68853694464) (by decide) (by decide) S5.s_741
    | 29, _ => exact not_wins_transpose_iff (opp' := 79164837199873) (defn' := 68853694464) (by decide) (by decide) S12.s_748
    | 30, _ => exact not_wins_transpose_iff (opp' := 2322168557862913) (defn' := 68853694464) (by decide) (by decide) S3.s_835
    | 31, _ => exact S0.s_848
    | 32, _ => exact not_wins_transpose_iff (opp' := 70368744177681) (defn' := 68853694464) (by decide) (by decide) S7.s_711
    | 33, _ => exact not_wins_transpose_iff (opp' := 70368744181761) (defn' := 68853694464) (by decide) (by decide) S15.s_719
    | 34, _ => exact not_wins_transpose_iff (opp' := 70368745226241) (defn' := 68853694464) (by decide) (by decide) S7.s_727
    | 35, _ => exact not_wins_transpose_iff (opp' := 70369012613121) (defn' := 68853694464) (by decide) (by decide) S14.s_734
    | 36, _ => cases hfree2
    | 37, _ => exact not_wins_transpose_iff (opp' := 87960930222081) (defn' := 68853694464) (by decide) (by decide) S13.s_749
    | 38, _ => exact not_wins_transpose_iff (opp' := 4573968371548161) (defn' := 68853694464) (by decide) (by decide) S11.s_843
    | 39, _ => exact S1.s_849
    | 40, _ => exact not_wins_transpose_iff (opp' := 70368744177697) (defn' := 68853694464) (by decide) (by decide) S8.s_712
    | 41, _ => exact not_wins_transpose_iff (opp' := 70368744185857) (defn' := 68853694464) (by decide) (by decide) S0.s_720
    | 42, _ => exact not_wins_transpose_iff (opp' := 70368746274817) (defn' := 68853694464) (by decide) (by decide) S8.s_728
    | 43, _ => exact not_wins_transpose_iff (opp' := 70369281048577) (defn' := 68853694464) (by decide) (by decide) S15.s_735
    | 44, _ => exact not_wins_transpose_iff (opp' := 70506183131137) (defn' := 68853694464) (by decide) (by decide) S6.s_742
    | 45, _ => exact not_wins_transpose_iff (opp' := 105553116266497) (defn' := 68853694464) (by decide) (by decide) S14.s_750
    | 46, _ => exact S2.s_850
    | 47, _ => exact S3.s_851
    | 48, _ => exact not_wins_transpose_iff (opp' := 70368744177729) (defn' := 68853694464) (by decide) (by decide) S9.s_713
    | 49, _ => exact not_wins_transpose_iff (opp' := 70368744194049) (defn' := 68853694464) (by decide) (by decide) S1.s_721
    | 50, _ => exact not_wins_transpose_iff (opp' := 70368748371969) (defn' := 68853694464) (by decide) (by decide) S9.s_729
    | 51, _ => exact not_wins_transpose_iff (opp' := 70369817919489) (defn' := 68853694464) (by decide) (by decide) S0.s_736
    | 52, _ => exact not_wins_transpose_iff (opp' := 70643622084609) (defn' := 68853694464) (by decide) (by decide) S7.s_743
    | 53, _ => cases hfree2
    | 54, _ => exact not_wins_transpose_iff (opp' := 18084767253659649) (defn' := 68853694464) (by decide) (by decide) S0.s_880
    | 55, _ => exact S4.s_932
    | 56, _ => exact not_wins_transpose_iff (opp' := 70368744177793) (defn' := 68853694464) (by decide) (by decide) S10.s_714
    | 57, _ => exact not_wins_transpose_iff (opp' := 70368744210433) (defn' := 68853694464) (by decide) (by decide) S2.s_722
    | 58, _ => exact not_wins_transpose_iff (opp' := 70368752566273) (defn' := 68853694464) (by decide) (by decide) S10.s_730
    | 59, _ => exact not_wins_transpose_iff (opp' := 70370891661313) (defn' := 68853694464) (by decide) (by decide) S1.s_737
    | 60, _ => exact not_wins_transpose_iff (opp' := 70918499991553) (defn' := 68853694464) (by decide) (by decide) S8.s_744
    | 61, _ => exact not_wins_transpose_iff (opp' := 211106232532993) (defn' := 68853694464) (by decide) (by decide) S10.s_794
    | 62, _ => exact not_wins_transpose_iff (opp' := 36099165763141633) (defn' := 68853694464) (by decide) (by decide) S13.s_925
    | 63, _ => exact not_wins_transpose_iff (opp' := 9223442405598953473) (defn' := 68853694464) (by decide) (by decide) S14.s_990
    | b2 + 64, hb2 => omega
  | 54, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) (by rfl) (by decide) (by rfl) (by rfl)
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => cases hfree2
    | 1, _ => exact S4.s_852
    | 2, _ => exact S5.s_853
    | 3, _ => exact S6.s_854
    | 4, _ => exact S7.s_855
    | 5, _ => exact S8.s_856
    | 6, _ => exact S9.s_857
    | 7, _ => exact S10.s_858
    | 8, _ => exact not_wins_transpose_iff (opp' := 18014398509481987) (defn' := 68853694464) (by decide) (by decide) S4.s_852
    | 9, _ => exact S11.s_859
    | 10, _ => exact S12.s_860
    | 11, _ => exact S13.s_861
    | 12, _ => exact S14.s_862
    | 13, _ => exact S15.s_863
    | 14, _ => exact S0.s_864
    | 15, _ => exact S1.s_865
    | 16, _ => exact not_wins_transpose_iff (opp' := 18014398509481989) (defn' := 68853694464) (by decide) (by decide) S5.s_853
    | 17, _ => exact not_wins_transpose_iff (opp' := 18014398509483009) (defn' := 68853694464) (by decide) (by decide) S12.s_860
    | 18, _ => exact S2.s_866
    | 19, _ => exact S3.s_867
    | 20, _ => exact S4.s_868
    | 21, _ => exact S5.s_869
    | 22, _ => exact S6.s_870
    | 23, _ => exact S7.s_871
    | 24, _ => exact not_wins_transpose_iff (opp' := 18014398509481993) (defn' := 68853694464) (by decide) (by decide) S6.s_854
    | 25, _ => exact not_wins_transpose_iff (opp' := 18014398509484033) (defn' := 68853694464) (by decide) (by decide) S13.s_861
    | 26, _ => exact not_wins_transpose_iff (opp' := 18014398510006273) (defn' := 68853694464) (by decide) (by decide) S3.s_867
    | 27, _ => cases hfree2
    | 28, _ => exact S8.s_872
    | 29, _ => exact S9.s_873
    | 30, _ => exact S10.s_874
    | 31, _ => exact S11.s_875
    | 32, _ => exact not_wins_transpose_iff (opp' := 18014398509482001) (defn' := 68853694464) (by decide) (by decide) S7.s_855
    | 33, _ => exact not_wins_transpose_iff (opp' := 18014398509486081) (defn' := 68853694464) (by decide) (by decide) S14.s_862
    | 34, _ => exact not_wins_transpose_iff (opp' := 18014398510530561) (defn' := 68853694464) (by decide) (by decide) S4.s_868
    | 35, _ => exact not_wins_transpose_iff (opp' := 18014398777917441) (defn' := 68853694464) (by decide) (by decide) S8.s_872
    | 36, _ => cases hfree2
    | 37, _ => exact S12.s_876
    | 38, _ => exact S13.s_877
    | 39, _ => exact S14.s_878
    | 40, _ => exact not_wins_transpose_iff (opp' := 18014398509482017) (defn' := 68853694464) (by decide) (by decide) S8.s_856
    | 41, _ => exact not_wins_transpose_iff (opp' := 18014398509490177) (defn' := 68853694464) (by decide) (by decide) S15.s_863
    | 42, _ => exact not_wins_transpose_iff (opp' := 18014398511579137) (defn' := 68853694464) (by decide) (by decide) S5.s_869
    | 43, _ => exact not_wins_transpose_iff (opp' := 18014399046352897) (defn' := 68853694464) (by decide) (by decide) S9.s_873
    | 44, _ => exact not_wins_transpose_iff (opp' := 18014535948435457) (defn' := 68853694464) (by decide) (by decide) S12.s_876
    | 45, _ => exact S15.s_879
    | 46, _ => exact S0.s_880
    | 47, _ => exact S1.s_881
    | 48, _ => exact not_wins_transpose_iff (opp' := 18014398509482049) (defn' := 68853694464) (by decide) (by decide) S9.s_857
    | 49, _ => exact not_wins_transpose_iff (opp' := 18014398509498369) (defn' := 68853694464) (by decide) (by decide) S0.s_864
    | 50, _ => exact not_wins_transpose_iff (opp' := 18014398513676289) (defn' := 68853694464) (by decide) (by decide) S6.s_870
    | 51, _ => exact not_wins_transpose_iff (opp' := 18014399583223809) (defn' := 68853694464) (by decide) (by decide) S10.s_874
    | 52, _ => exact not_wins_transpose_iff (opp' := 18014673387388929) (defn' := 68853694464) (by decide) (by decide) S13.s_877
    | 53, _ => exact not_wins_transpose_iff (opp' := 18084767253659649) (defn' := 68853694464) (by decide) (by decide) S0.s_880
    | 54, _ => cases hfree2
    | 55, _ => exact S5.s_933
    | 56, _ => exact not_wins_transpose_iff (opp' := 18014398509482113) (defn' := 68853694464) (by decide) (by decide) S10.s_858
    | 57, _ => exact not_wins_transpose_iff (opp' := 18014398509514753) (defn' := 68853694464) (by decide) (by decide) S1.s_865
    | 58, _ => exact not_wins_transpose_iff (opp' := 18014398517870593) (defn' := 68853694464) (by decide) (by decide) S7.s_871
    | 59, _ => exact not_wins_transpose_iff (opp' := 18014400656965633) (defn' := 68853694464) (by decide) (by decide) S11.s_875
    | 60, _ => exact not_wins_transpose_iff (opp' := 18014948265295873) (defn' := 68853694464) (by decide) (by decide) S14.s_878
    | 61, _ => exact not_wins_transpose_iff (opp' := 18155135997837313) (defn' := 68853694464) (by decide) (by decide) S1.s_881
    | 62, _ => exact not_wins_transpose_iff (opp' := 54043195528445953) (defn' := 68853694464) (by decide) (by decide) S5.s_933
    | 63, _ => exact S0.s_992
    | b2 + 64, hb2 => omega
  | 55, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) (by rfl) (by decide) (by rfl) (by rfl)
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => cases hfree2
    | 1, _ => exact S2.s_882
    | 2, _ => exact S3.s_883
    | 3, _ => exact S4.s_884
    | 4, _ => exact S5.s_885
    | 5, _ => exact S6.s_886
    | 6, _ => exact S7.s_887
    | 7, _ => exact S8.s_888
    | 8, _ => exact S9.s_889
    | 9, _ => exact S10.s_890
    | 10, _ => exact S11.s_891
    | 11, _ => exact S12.s_892
    | 12, _ => exact S13.s_893
    | 13, _ => exact S14.s_894
    | 14, _ => exact S15.s_895
    | 15, _ => exact S0.s_896
    | 16, _ => exact S1.s_897
    | 17, _ => exact S2.s_898
    | 18, _ => exact S3.s_899
    | 19, _ => exact S4.s_900
    | 20, _ => exact S5.s_901
    | 21, _ => exact S6.s_902
    | 22, _ => exact S7.s_903
    | 23, _ => exact S8.s_904
    | 24, _ => exact S9.s_905
    | 25, _ => exact S10.s_906
    | 26, _ => exact S11.s_907
    | 27, _ => cases hfree2
    | 28, _ => exact S12.s_908
    | 29, _ => exact S13.s_909
    | 30, _ => exact S14.s_910
    | 31, _ => exact S15.s_911
    | 32, _ => exact S0.s_912
    | 33, _ => exact S1.s_913
    | 34, _ => exact S2.s_914
    | 35, _ => exact S3.s_915
    | 36, _ => cases hfree2
    | 37, _ => exact S4.s_916
    | 38, _ => exact S5.s_917
    | 39, _ => exact S6.s_918
    | 40, _ => exact S7.s_919
    | 41, _ => exact S8.s_920
    | 42, _ => exact S9.s_921
    | 43, _ => exact S10.s_922
    | 44, _ => exact S11.s_923
    | 45, _ => exact S12.s_924
    | 46, _ => exact S13.s_925
    | 47, _ => exact S14.s_926
    | 48, _ => exact S15.s_927
    | 49, _ => exact S0.s_928
    | 50, _ => exact S1.s_929
    | 51, _ => exact S2.s_930
    | 52, _ => exact S3.s_931
    | 53, _ => exact S4.s_932
    | 54, _ => exact S5.s_933
    | 55, _ => cases hfree2
    | 56, _ => exact S12.s_940
    | 57, _ => exact S2.s_946
    | 58, _ => exact S7.s_951
    | 59, _ => exact S11.s_955
    | 60, _ => exact S14.s_958
    | 61, _ => exact S0.s_960
    | 62, _ => exact S1.s_961
    | 63, _ => exact S1.s_993
    | b2 + 64, hb2 => omega
  | 56, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) (by rfl) (by decide) (by rfl) (by rfl)
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => cases hfree2
    | 1, _ => exact not_wins_transpose_iff (opp' := 385) (defn' := 68853694464) (by decide) (by decide) S7.s_87
    | 2, _ => exact not_wins_transpose_iff (opp' := 65665) (defn' := 68853694464) (by decide) (by decide) S9.s_169
    | 3, _ => exact not_wins_transpose_iff (opp' := 16777345) (defn' := 68853694464) (by decide) (by decide) S1.s_305
    | 4, _ => exact not_wins_transpose_iff (opp' := 4294967425) (defn' := 68853694464) (by decide) (by decide) S8.s_456
    | 5, _ => exact not_wins_transpose_iff (opp' := 1099511627905) (defn' := 68853694464) (by decide) (by decide) S10.s_618
    | 6, _ => exact not_wins_transpose_iff (opp' := 281474976710785) (defn' := 68853694464) (by decide) (by decide) S12.s_796
    | 7, _ => exact S6.s_934
    | 8, _ => exact not_wins_transpose_iff (opp' := 131) (defn' := 68853694464) (by decide) (by decide) S11.s_75
    | 9, _ => exact not_wins_transpose_iff (opp' := 641) (defn' := 68853694464) (by decide) (by decide) S14.s_94
    | 10, _ => exact not_wins_transpose_iff (opp' := 131201) (defn' := 68853694464) (by decide) (by decide) S4.s_180
    | 11, _ => exact not_wins_transpose_iff (opp' := 33554561) (defn' := 68853694464) (by decide) (by decide) S15.s_319
    | 12, _ => exact not_wins_transpose_iff (opp' := 8589934721) (defn' := 68853694464) (by decide) (by decide) S7.s_471
    | 13, _ => exact not_wins_transpose_iff (opp' := 2199023255681) (defn' := 68853694464) (by decide) (by decide) S8.s_632
    | 14, _ => exact not_wins_transpose_iff (opp' := 562949953421441) (defn' := 68853694464) (by decide) (by decide) S7.s_807
    | 15, _ => exact S7.s_935
    | 16, _ => exact not_wins_transpose_iff (opp' := 133) (defn' := 68853694464) (by decide) (by decide) S12.s_76
    | 17, _ => exact not_wins_transpose_iff (opp' := 1153) (defn' := 68853694464) (by decide) (by decide) S5.s_101
    | 18, _ => exact not_wins_transpose_iff (opp' := 262273) (defn' := 68853694464) (by decide) (by decide) S1.s_193
    | 19, _ => exact not_wins_transpose_iff (opp' := 67108993) (defn' := 68853694464) (by decide) (by decide) S13.s_333
    | 20, _ => exact not_wins_transpose_iff (opp' := 17179869313) (defn' := 68853694464) (by decide) (by decide) S6.s_486
    | 21, _ => exact not_wins_transpose_iff (opp' := 4398046511233) (defn' := 68853694464) (by decide) (by decide) S6.s_646
    | 22, _ => exact not_wins_transpose_iff (opp' := 1125899906842753) (defn' := 68853694464) (by decide) (by decide) S2.s_818
    | 23, _ => exact S8.s_936
    | 24, _ => exact not_wins_transpose_iff (opp' := 137) (defn' := 68853694464) (by decide) (by decide) S13.s_77
    | 25, _ => exact not_wins_transpose_iff (opp' := 2177) (defn' := 68853694464) (by decide) (by decide) S14.s_110
    | 26, _ => exact not_wins_transpose_iff (opp' := 524417) (defn' := 68853694464) (by decide) (by decide) S15.s_207
    | 27, _ => cases hfree2
    | 28, _ => exact not_wins_transpose_iff (opp' := 34359738497) (defn' := 68853694464) (by decide) (by decide) S4.s_500
    | 29, _ => exact not_wins_transpose_iff (opp' := 8796093022337) (defn' := 68853694464) (by decide) (by decide) S3.s_659
    | 30, _ => exact not_wins_transpose_iff (opp' := 2251799813685377) (defn' := 68853694464) (by decide) (by decide) S12.s_828
    | 31, _ => exact S9.s_937
    | 32, _ => exact not_wins_transpose_iff (opp' := 145) (defn' := 68853694464) (by decide) (by decide) S14.s_78
    | 33, _ => exact not_wins_transpose_iff (opp' := 4225) (defn' := 68853694464) (by decide) (by decide) S8.s_120
    | 34, _ => exact not_wins_transpose_iff (opp' := 1048705) (defn' := 68853694464) (by decide) (by decide) S1.s_225
    | 35, _ => exact not_wins_transpose_iff (opp' := 268435585) (defn' := 68853694464) (by decide) (by decide) S13.s_349
    | 36, _ => cases hfree2
    | 37, _ => exact not_wins_transpose_iff (opp' := 17592186044545) (defn' := 68853694464) (by decide) (by decide) S15.s_671
    | 38, _ => exact not_wins_transpose_iff (opp' := 4503599627370625) (defn' := 68853694464) (by decide) (by decide) S5.s_837
    | 39, _ => exact S10.s_938
    | 40, _ => exact not_wins_transpose_iff (opp' := 161) (defn' := 68853694464) (by decide) (by decide) S15.s_79
    | 41, _ => exact not_wins_transpose_iff (opp' := 8321) (defn' := 68853694464) (by decide) (by decide) S3.s_131
    | 42, _ => exact not_wins_transpose_iff (opp' := 2097281) (defn' := 68853694464) (by decide) (by decide) S4.s_244
    | 43, _ => exact not_wins_transpose_iff (opp' := 536871041) (defn' := 68853694464) (by decide) (by decide) S7.s_375
    | 44, _ => exact not_wins_transpose_iff (opp' := 137438953601) (defn' := 68853694464) (by decide) (by decide) S5.s_517
    | 45, _ => exact not_wins_transpose_iff (opp' := 35184372088961) (defn' := 68853694464) (by decide) (by decide) S15.s_687
    | 46, _ => exact not_wins_transpose_iff (opp' := 9007199254741121) (defn' := 68853694464) (by decide) (by decide) S13.s_845
    | 47, _ => exact S11.s_939
    | 48, _ => exact not_wins_transpose_iff (opp' := 193) (defn' := 68853694464) (by decide) (by decide) S0.s_80
    | 49, _ => exact not_wins_transpose_iff (opp' := 16513) (defn' := 68853694464) (by decide) (by decide) S15.s_143
    | 50, _ => exact not_wins_transpose_iff (opp' := 4194433) (defn' := 68853694464) (by decide) (by decide) S8.s_264
    | 51, _ => exact not_wins_transpose_iff (opp' := 1073741953) (defn' := 68853694464) (by decide) (by decide) S2.s_402
    | 52, _ => exact not_wins_transpose_iff (opp' := 274877907073) (defn' := 68853694464) (by decide) (by decide) S7.s_551
    | 53, _ => exact not_wins_transpose_iff (opp' := 70368744177793) (defn' := 68853694464) (by decide) (by decide) S10.s_714
    | 54, _ => exact not_wins_transpose_iff (opp' := 18014398509482113) (defn' := 68853694464) (by decide) (by decide) S10.s_858
    | 55, _ => exact S12.s_940
    | 56, _ => cases hfree2
    | 57, _ => exact not_wins_transpose_iff (opp' := 32897) (defn' := 68853694464) (by decide) (by decide) S12.s_156
    | 58, _ => exact not_wins_transpose_iff (opp' := 8388737) (defn' := 68853694464) (by decide) (by decide) S13.s_285
    | 59, _ => exact not_wins_transpose_iff (opp' := 2147483777) (defn' := 68853694464) (by decide) (by decide) S14.s_430
    | 60, _ => exact not_wins_transpose_iff (opp' := 549755814017) (defn' := 68853694464) (by decide) (by decide) S10.s_586
    | 61, _ => exact not_wins_transpose_iff (opp' := 140737488355457) (defn' := 68853694464) (by decide) (by decide) S5.s_757
    | 62, _ => exact not_wins_transpose_iff (opp' := 36028797018964097) (defn' := 68853694464) (by decide) (by decide) S8.s_888
    | 63, _ => exact not_wins_transpose_iff (opp' := 9223372036854775937) (defn' := 68853694464) (by decide) (by decide) S8.s_968
    | b2 + 64, hb2 => omega
  | 57, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) (by rfl) (by decide) (by rfl) (by rfl)
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => cases hfree2
    | 1, _ => exact not_wins_transpose_iff (opp' := 33025) (defn' := 68853694464) (by decide) (by decide) S13.s_157
    | 2, _ => exact not_wins_transpose_iff (opp' := 98305) (defn' := 68853694464) (by decide) (by decide) S15.s_175
    | 3, _ => exact not_wins_transpose_iff (opp' := 16809985) (defn' := 68853694464) (by decide) (by decide) S6.s_310
    | 4, _ => exact not_wins_transpose_iff (opp' := 4295000065) (defn' := 68853694464) (by decide) (by decide) S12.s_460
    | 5, _ => exact not_wins_transpose_iff (opp' := 1099511660545) (defn' := 68853694464) (by decide) (by decide) S13.s_621
    | 6, _ => exact not_wins_transpose_iff (opp' := 281474976743425) (defn' := 68853694464) (by decide) (by decide) S14.s_798
    | 7, _ => exact not_wins_transpose_iff (opp' := 72057594037960705) (defn' := 68853694464) (by decide) (by decide) S7.s_935
    | 8, _ => exact not_wins_transpose_iff (opp' := 32771) (defn' := 68853694464) (by decide) (by decide) S6.s_150
    | 9, _ => exact not_wins_transpose_iff (opp' := 33281) (defn' := 68853694464) (by decide) (by decide) S14.s_158
    | 10, _ => exact not_wins_transpose_iff (opp' := 163841) (defn' := 68853694464) (by decide) (by decide) S10.s_186
    | 11, _ => exact not_wins_transpose_iff (opp' := 33587201) (defn' := 68853694464) (by decide) (by decide) S4.s_324
    | 12, _ => exact not_wins_transpose_iff (opp' := 8589967361) (defn' := 68853694464) (by decide) (by decide) S11.s_475
    | 13, _ => exact not_wins_transpose_iff (opp' := 2199023288321) (defn' := 68853694464) (by decide) (by decide) S11.s_635
    | 14, _ => exact not_wins_transpose_iff (opp' := 562949953454081) (defn' := 68853694464) (by decide) (by decide) S9.s_809
    | 15, _ => exact S13.s_941
    | 16, _ => exact not_wins_transpose_iff (opp' := 32773) (defn' := 68853694464) (by decide) (by decide) S7.s_151
    | 17, _ => exact not_wins_transpose_iff (opp' := 33793) (defn' := 68853694464) (by decide) (by decide) S15.s_159
    | 18, _ => exact not_wins_transpose_iff (opp' := 294913) (defn' := 68853694464) (by decide) (by decide) S8.s_200
    | 19, _ => exact not_wins_transpose_iff (opp' := 67141633) (defn' := 68853694464) (by decide) (by decide) S1.s_337
    | 20, _ => exact not_wins_transpose_iff (opp' := 17179901953) (defn' := 68853694464) (by decide) (by decide) S9.s_489
    | 21, _ => exact not_wins_transpose_iff (opp' := 4398046543873) (defn' := 68853694464) (by decide) (by decide) S8.s_648
    | 22, _ => exact not_wins_transpose_iff (opp' := 1125899906875393) (defn' := 68853694464) (by decide) (by decide) S3.s_819
    | 23, _ => exact S14.s_942
    | 24, _ => exact not_wins_transpose_iff (opp' := 32777) (defn' := 68853694464) (by decide) (by decide) S8.s_152
    | 25, _ => exact not_wins_transpose_iff (opp' := 34817) (defn' := 68853694464) (by decide) (by decide) S0.s_160
    | 26, _ => exact not_wins_transpose_iff (opp' := 557057) (defn' := 68853694464) (by decide) (by decide) S7.s_215
    | 27, _ => cases hfree2
    | 28, _ => exact not_wins_transpose_iff (opp' := 34359771137) (defn' := 68853694464) (by decide) (by decide) S7.s_503
    | 29, _ => exact not_wins_transpose_iff (opp' := 8796093054977) (defn' := 68853694464) (by decide) (by decide) S5.s_661
    | 30, _ => exact not_wins_transpose_iff (opp' := 2251799813718017) (defn' := 68853694464) (by decide) (by decide) S13.s_829
    | 31, _ => exact S15.s_943
    | 32, _ => exact not_wins_transpose_iff (opp' := 32785) (defn' := 68853694464) (by decide) (by decide) S9.s_153
    | 33, _ => exact not_wins_transpose_iff (opp' := 36865) (defn' := 68853694464) (by decide) (by decide) S1.s_161
    | 34, _ => exact not_wins_transpose_iff (opp' := 1081345) (defn' := 68853694464) (by decide) (by decide) S9.s_233
    | 35, _ => exact not_wins_transpose_iff (opp' := 268468225) (defn' := 68853694464) (by decide) (by decide) S5.s_357
    | 36, _ => cases hfree2
    | 37, _ => exact not_wins_transpose_iff (opp' := 17592186077185) (defn' := 68853694464) (by decide) (by decide) S1.s_673
    | 38, _ => exact not_wins_transpose_iff (opp' := 4503599627403265) (defn' := 68853694464) (by decide) (by decide) S6.s_838
    | 39, _ => exact S0.s_944
    | 40, _ => exact not_wins_transpose_iff (opp' := 32801) (defn' := 68853694464) (by decide) (by decide) S10.s_154
    | 41, _ => exact not_wins_transpose_iff (opp' := 40961) (defn' := 68853694464) (by decide) (by decide) S2.s_162
    | 42, _ => exact not_wins_transpose_iff (opp' := 2129921) (defn' := 68853694464) (by decide) (by decide) S12.s_252
    | 43, _ => exact not_wins_transpose_iff (opp' := 536903681) (defn' := 68853694464) (by decide) (by decide) S15.s_383
    | 44, _ => exact not_wins_transpose_iff (opp' := 137438986241) (defn' := 68853694464) (by decide) (by decide) S13.s_525
    | 45, _ => exact not_wins_transpose_iff (opp' := 35184372121601) (defn' := 68853694464) (by decide) (by decide) S6.s_694
    | 46, _ => exact not_wins_transpose_iff (opp' := 9007199254773761) (defn' := 68853694464) (by decide) (by decide) S14.s_846
    | 47, _ => exact S1.s_945
    | 48, _ => exact not_wins_transpose_iff (opp' := 32833) (defn' := 68853694464) (by decide) (by decide) S11.s_155
    | 49, _ => exact not_wins_transpose_iff (opp' := 49153) (defn' := 68853694464) (by decide) (by decide) S3.s_163
    | 50, _ => exact not_wins_transpose_iff (opp' := 4227073) (defn' := 68853694464) (by decide) (by decide) S0.s_272
    | 51, _ => exact not_wins_transpose_iff (opp' := 1073774593) (defn' := 68853694464) (by decide) (by decide) S10.s_410
    | 52, _ => exact not_wins_transpose_iff (opp' := 274877939713) (defn' := 68853694464) (by decide) (by decide) S15.s_559
    | 53, _ => exact not_wins_transpose_iff (opp' := 70368744210433) (defn' := 68853694464) (by decide) (by decide) S2.s_722
    | 54, _ => exact not_wins_transpose_iff (opp' := 18014398509514753) (defn' := 68853694464) (by decide) (by decide) S1.s_865
    | 55, _ => exact S2.s_946
    | 56, _ => exact not_wins_transpose_iff (opp' := 32897) (defn' := 68853694464) (by decide) (by decide) S12.s_156
    | 57, _ => cases hfree2
    | 58, _ => exact not_wins_transpose_iff (opp' := 8421377) (defn' := 68853694464) (by decide) (by decide) S5.s_293
    | 59, _ => exact not_wins_transpose_iff (opp' := 2147516417) (defn' := 68853694464) (by decide) (by decide) S6.s_438
    | 60, _ => exact not_wins_transpose_iff (opp' := 549755846657) (defn' := 68853694464) (by decide) (by decide) S2.s_594
    | 61, _ => exact not_wins_transpose_iff (opp' := 140737488388097) (defn' := 68853694464) (by decide) (by decide) S13.s_765
    | 62, _ => exact not_wins_transpose_iff (opp' := 36028797018996737) (defn' := 68853694464) (by decide) (by decide) S0.s_896
    | 63, _ => exact not_wins_transpose_iff (opp' := 9223372036854808577) (defn' := 68853694464) (by decide) (by decide) S15.s_975
    | b2 + 64, hb2 => omega
  | 58, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) (by rfl) (by decide) (by rfl) (by rfl)
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => cases hfree2
    | 1, _ => exact not_wins_transpose_iff (opp' := 8388865) (defn' := 68853694464) (by decide) (by decide) S14.s_286
    | 2, _ => exact not_wins_transpose_iff (opp' := 8454145) (defn' := 68853694464) (by decide) (by decide) S6.s_294
    | 3, _ => exact not_wins_transpose_iff (opp' := 25165825) (defn' := 68853694464) (by decide) (by decide) S11.s_315
    | 4, _ => exact not_wins_transpose_iff (opp' := 4303355905) (defn' := 68853694464) (by decide) (by decide) S0.s_464
    | 5, _ => exact not_wins_transpose_iff (opp' := 1099520016385) (defn' := 68853694464) (by decide) (by decide) S0.s_624
    | 6, _ => exact not_wins_transpose_iff (opp' := 281474985099265) (defn' := 68853694464) (by decide) (by decide) S0.s_800
    | 7, _ => exact not_wins_transpose_iff (opp' := 72057594046316545) (defn' := 68853694464) (by decide) (by decide) S8.s_936
    | 8, _ => exact not_wins_transpose_iff (opp' := 8388611) (defn' := 68853694464) (by decide) (by decide) S7.s_279
    | 9, _ => exact not_wins_transpose_iff (opp' := 8389121) (defn' := 68853694464) (by decide) (by decide) S15.s_287
    | 10, _ => exact not_wins_transpose_iff (opp' := 8519681) (defn' := 68853694464) (by decide) (by decide) S7.s_295
    | 11, _ => exact not_wins_transpose_iff (opp' := 41943041) (defn' := 68853694464) (by decide) (by decide) S9.s_329
    | 12, _ => exact not_wins_transpose_iff (opp' := 8598323201) (defn' := 68853694464) (by decide) (by decide) S15.s_479
    | 13, _ => exact not_wins_transpose_iff (opp' := 2199031644161) (defn' := 68853694464) (by decide) (by decide) S14.s_638
    | 14, _ => exact not_wins_transpose_iff (opp' := 562949961809921) (defn' := 68853694464) (by decide) (by decide) S11.s_811
    | 15, _ => exact not_wins_transpose_iff (opp' := 144115188084244481) (defn' := 68853694464) (by decide) (by decide) S14.s_942
    | 16, _ => exact not_wins_transpose_iff (opp' := 8388613) (defn' := 68853694464) (by decide) (by decide) S8.s_280
    | 17, _ => exact not_wins_transpose_iff (opp' := 8389633) (defn' := 68853694464) (by decide) (by decide) S0.s_288
    | 18, _ => exact not_wins_transpose_iff (opp' := 8650753) (defn' := 68853694464) (by decide) (by decide) S8.s_296
    | 19, _ => exact not_wins_transpose_iff (opp' := 75497473) (defn' := 68853694464) (by decide) (by decide) S6.s_342
    | 20, _ => exact not_wins_transpose_iff (opp' := 17188257793) (defn' := 68853694464) (by decide) (by decide) S13.s_493
    | 21, _ => exact not_wins_transpose_iff (opp' := 4398054899713) (defn' := 68853694464) (by decide) (by decide) S11.s_651
    | 22, _ => exact not_wins_transpose_iff (opp' := 1125899915231233) (defn' := 68853694464) (by decide) (by decide) S5.s_821
    | 23, _ => exact S3.s_947
    | 24, _ => exact not_wins_transpose_iff (opp' := 8388617) (defn' := 68853694464) (by decide) (by decide) S9.s_281
    | 25, _ => exact not_wins_transpose_iff (opp' := 8390657) (defn' := 68853694464) (by decide) (by decide) S1.s_289
    | 26, _ => exact not_wins_transpose_iff (opp' := 8912897) (defn' := 68853694464) (by decide) (by decide) S9.s_297
    | 27, _ => cases hfree2
    | 28, _ => exact not_wins_transpose_iff (opp' := 34368126977) (defn' := 68853694464) (by decide) (by decide) S10.s_506
    | 29, _ => exact not_wins_transpose_iff (opp' := 8796101410817) (defn' := 68853694464) (by decide) (by decide) S7.s_663
    | 30, _ => exact not_wins_transpose_iff (opp' := 2251799822073857) (defn' := 68853694464) (by decide) (by decide) S14.s_830
    | 31, _ => exact S4.s_948
    | 32, _ => exact not_wins_transpose_iff (opp' := 8388625) (defn' := 68853694464) (by decide) (by decide) S10.s_282
    | 33, _ => exact not_wins_transpose_iff (opp' := 8392705) (defn' := 68853694464) (by decide) (by decide) S2.s_290
    | 34, _ => exact not_wins_transpose_iff (opp' := 9437185) (defn' := 68853694464) (by decide) (by decide) S10.s_298
    | 35, _ => exact not_wins_transpose_iff (opp' := 276824065) (defn' := 68853694464) (by decide) (by decide) S13.s_365
    | 36, _ => cases hfree2
    | 37, _ => exact not_wins_transpose_iff (opp' := 17592194433025) (defn' := 68853694464) (by decide) (by decide) S3.s_675
    | 38, _ => exact not_wins_transpose_iff (opp' := 4503599635759105) (defn' := 68853694464) (by decide) (by decide) S7.s_839
    | 39, _ => exact S5.s_949
    | 40, _ => exact not_wins_transpose_iff (opp' := 8388641) (defn' := 68853694464) (by decide) (by decide) S11.s_283
    | 41, _ => exact not_wins_transpose_iff (opp' := 8396801) (defn' := 68853694464) (by decide) (by decide) S3.s_291
    | 42, _ => exact not_wins_transpose_iff (opp' := 10485761) (defn' := 68853694464) (by decide) (by decide) S11.s_299
    | 43, _ => exact not_wins_transpose_iff (opp' := 545259521) (defn' := 68853694464) (by decide) (by decide) S7.s_391
    | 44, _ => exact not_wins_transpose_iff (opp' := 137447342081) (defn' := 68853694464) (by decide) (by decide) S5.s_533
    | 45, _ => exact not_wins_transpose_iff (opp' := 35184380477441) (defn' := 68853694464) (by decide) (by decide) S12.s_700
    | 46, _ => exact not_wins_transpose_iff (opp' := 9007199263129601) (defn' := 68853694464) (by decide) (by decide) S15.s_847
    | 47, _ => exact S6.s_950
    | 48, _ => exact not_wins_transpose_iff (opp' := 8388673) (defn' := 68853694464) (by decide) (by decide) S12.s_284
    | 49, _ => exact not_wins_transpose_iff (opp' := 8404993) (defn' := 68853694464) (by decide) (by decide) S4.s_292
    | 50, _ => exact not_wins_transpose_iff (opp' := 12582913) (defn' := 68853694464) (by decide) (by decide) S12.s_300
    | 51, _ => exact not_wins_transpose_iff (opp' := 1082130433) (defn' := 68853694464) (by decide) (by decide) S2.s_418
    | 52, _ => exact not_wins_transpose_iff (opp' := 274886295553) (defn' := 68853694464) (by decide) (by decide) S7.s_567
    | 53, _ => exact not_wins_transpose_iff (opp' := 70368752566273) (defn' := 68853694464) (by decide) (by decide) S10.s_730
    | 54, _ => exact not_wins_transpose_iff (opp' := 18014398517870593) (defn' := 68853694464) (by decide) (by decide) S7.s_871
    | 55, _ => exact S7.s_951
    | 56, _ => exact not_wins_transpose_iff (opp' := 8388737) (defn' := 68853694464) (by decide) (by decide) S13.s_285
    | 57, _ => exact not_wins_transpose_iff (opp' := 8421377) (defn' := 68853694464) (by decide) (by decide) S5.s_293
    | 58, _ => cases hfree2
    | 59, _ => exact not_wins_transpose_iff (opp' := 2155872257) (defn' := 68853694464) (by decide) (by decide) S14.s_446
    | 60, _ => exact not_wins_transpose_iff (opp' := 549764202497) (defn' := 68853694464) (by decide) (by decide) S10.s_602
    | 61, _ => exact not_wins_transpose_iff (opp' := 140737496743937) (defn' := 68853694464) (by decide) (by decide) S5.s_773
    | 62, _ => exact not_wins_transpose_iff (opp' := 36028797027352577) (defn' := 68853694464) (by decide) (by decide) S8.s_904
    | 63, _ => exact not_wins_transpose_iff (opp' := 9223372036863164417) (defn' := 68853694464) (by decide) (by decide) S5.s_981
    | b2 + 64, hb2 => omega
  | 59, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) (by rfl) (by decide) (by rfl) (by rfl)
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => cases hfree2
    | 1, _ => exact not_wins_transpose_iff (opp' := 2147483905) (defn' := 68853694464) (by decide) (by decide) S15.s_431
    | 2, _ => exact not_wins_transpose_iff (opp' := 2147549185) (defn' := 68853694464) (by decide) (by decide) S7.s_439
    | 3, _ => exact not_wins_transpose_iff (opp' := 2164260865) (defn' := 68853694464) (by decide) (by decide) S15.s_447
    | 4, _ => exact not_wins_transpose_iff (opp' := 6442450945) (defn' := 68853694464) (by decide) (by decide) S4.s_468
    | 5, _ => exact not_wins_transpose_iff (opp' := 1101659111425) (defn' := 68853694464) (by decide) (by decide) S3.s_627
    | 6, _ => exact not_wins_transpose_iff (opp' := 281477124194305) (defn' := 68853694464) (by decide) (by decide) S2.s_802
    | 7, _ => exact not_wins_transpose_iff (opp' := 72057596185411585) (defn' := 68853694464) (by decide) (by decide) S9.s_937
    | 8, _ => exact not_wins_transpose_iff (opp' := 2147483651) (defn' := 68853694464) (by decide) (by decide) S8.s_424
    | 9, _ => exact not_wins_transpose_iff (opp' := 2147484161) (defn' := 68853694464) (by decide) (by decide) S0.s_432
    | 10, _ => exact not_wins_transpose_iff (opp' := 2147614721) (defn' := 68853694464) (by decide) (by decide) S8.s_440
    | 11, _ => exact not_wins_transpose_iff (opp' := 2181038081) (defn' := 68853694464) (by decide) (by decide) S0.s_448
    | 12, _ => exact not_wins_transpose_iff (opp' := 10737418241) (defn' := 68853694464) (by decide) (by decide) S3.s_483
    | 13, _ => exact not_wins_transpose_iff (opp' := 2201170739201) (defn' := 68853694464) (by decide) (by decide) S1.s_641
    | 14, _ => exact not_wins_transpose_iff (opp' := 562952100904961) (defn' := 68853694464) (by decide) (by decide) S13.s_813
    | 15, _ => exact not_wins_transpose_iff (opp' := 144115190223339521) (defn' := 68853694464) (by decide) (by decide) S15.s_943
    | 16, _ => exact not_wins_transpose_iff (opp' := 2147483653) (defn' := 68853694464) (by decide) (by decide) S9.s_425
    | 17, _ => exact not_wins_transpose_iff (opp' := 2147484673) (defn' := 68853694464) (by decide) (by decide) S1.s_433
    | 18, _ => exact not_wins_transpose_iff (opp' := 2147745793) (defn' := 68853694464) (by decide) (by decide) S9.s_441
    | 19, _ => exact not_wins_transpose_iff (opp' := 2214592513) (defn' := 68853694464) (by decide) (by decide) S1.s_449
    | 20, _ => exact not_wins_transpose_iff (opp' := 19327352833) (defn' := 68853694464) (by decide) (by decide) S1.s_497
    | 21, _ => exact not_wins_transpose_iff (opp' := 4400193994753) (defn' := 68853694464) (by decide) (by decide) S14.s_654
    | 22, _ => exact not_wins_transpose_iff (opp' := 1125902054326273) (defn' := 68853694464) (by decide) (by decide) S7.s_823
    | 23, _ => exact not_wins_transpose_iff (opp' := 288230378299195393) (defn' := 68853694464) (by decide) (by decide) S4.s_948
    | 24, _ => exact not_wins_transpose_iff (opp' := 2147483657) (defn' := 68853694464) (by decide) (by decide) S10.s_426
    | 25, _ => exact not_wins_transpose_iff (opp' := 2147485697) (defn' := 68853694464) (by decide) (by decide) S2.s_434
    | 26, _ => exact not_wins_transpose_iff (opp' := 2148007937) (defn' := 68853694464) (by decide) (by decide) S10.s_442
    | 27, _ => cases hfree2
    | 28, _ => exact not_wins_transpose_iff (opp' := 36507222017) (defn' := 68853694464) (by decide) (by decide) S14.s_510
    | 29, _ => exact not_wins_transpose_iff (opp' := 8798240505857) (defn' := 68853694464) (by decide) (by decide) S10.s_666
    | 30, _ => exact not_wins_transpose_iff (opp' := 2251801961168897) (defn' := 68853694464) (by decide) (by decide) S0.s_832
    | 31, _ => exact S8.s_952
    | 32, _ => exact not_wins_transpose_iff (opp' := 2147483665) (defn' := 68853694464) (by decide) (by decide) S11.s_427
    | 33, _ => exact not_wins_transpose_iff (opp' := 2147487745) (defn' := 68853694464) (by decide) (by decide) S3.s_435
    | 34, _ => exact not_wins_transpose_iff (opp' := 2148532225) (defn' := 68853694464) (by decide) (by decide) S11.s_443
    | 35, _ => exact not_wins_transpose_iff (opp' := 2415919105) (defn' := 68853694464) (by decide) (by decide) S2.s_450
    | 36, _ => cases hfree2
    | 37, _ => exact not_wins_transpose_iff (opp' := 17594333528065) (defn' := 68853694464) (by decide) (by decide) S5.s_677
    | 38, _ => exact not_wins_transpose_iff (opp' := 4503601774854145) (defn' := 68853694464) (by decide) (by decide) S8.s_840
    | 39, _ => exact S9.s_953
    | 40, _ => exact not_wins_transpose_iff (opp' := 2147483681) (defn' := 68853694464) (by decide) (by decide) S12.s_428
    | 41, _ => exact not_wins_transpose_iff (opp' := 2147491841) (defn' := 68853694464) (by decide) (by decide) S4.s_436
    | 42, _ => exact not_wins_transpose_iff (opp' := 2149580801) (defn' := 68853694464) (by decide) (by decide) S12.s_444
    | 43, _ => exact not_wins_transpose_iff (opp' := 2684354561) (defn' := 68853694464) (by decide) (by decide) S3.s_451
    | 44, _ => exact not_wins_transpose_iff (opp' := 139586437121) (defn' := 68853694464) (by decide) (by decide) S12.s_540
    | 45, _ => exact not_wins_transpose_iff (opp' := 35186519572481) (defn' := 68853694464) (by decide) (by decide) S0.s_704
    | 46, _ => exact not_wins_transpose_iff (opp' := 9007201402224641) (defn' := 68853694464) (by decide) (by decide) S0.s_848
    | 47, _ => exact S10.s_954
    | 48, _ => exact not_wins_transpose_iff (opp' := 2147483713) (defn' := 68853694464) (by decide) (by decide) S13.s_429
    | 49, _ => exact not_wins_transpose_iff (opp' := 2147500033) (defn' := 68853694464) (by decide) (by decide) S5.s_437
    | 50, _ => exact not_wins_transpose_iff (opp' := 2151677953) (defn' := 68853694464) (by decide) (by decide) S13.s_445
    | 51, _ => exact not_wins_transpose_iff (opp' := 3221225473) (defn' := 68853694464) (by decide) (by decide) S4.s_452
    | 52, _ => exact not_wins_transpose_iff (opp' := 277025390593) (defn' := 68853694464) (by decide) (by decide) S14.s_574
    | 53, _ => exact not_wins_transpose_iff (opp' := 70370891661313) (defn' := 68853694464) (by decide) (by decide) S1.s_737
    | 54, _ => exact not_wins_transpose_iff (opp' := 18014400656965633) (defn' := 68853694464) (by decide) (by decide) S11.s_875
    | 55, _ => exact S11.s_955
    | 56, _ => exact not_wins_transpose_iff (opp' := 2147483777) (defn' := 68853694464) (by decide) (by decide) S14.s_430
    | 57, _ => exact not_wins_transpose_iff (opp' := 2147516417) (defn' := 68853694464) (by decide) (by decide) S6.s_438
    | 58, _ => exact not_wins_transpose_iff (opp' := 2155872257) (defn' := 68853694464) (by decide) (by decide) S14.s_446
    | 59, _ => cases hfree2
    | 60, _ => exact not_wins_transpose_iff (opp' := 551903297537) (defn' := 68853694464) (by decide) (by decide) S1.s_609
    | 61, _ => exact not_wins_transpose_iff (opp' := 140739635838977) (defn' := 68853694464) (by decide) (by decide) S12.s_780
    | 62, _ => exact not_wins_transpose_iff (opp' := 36028799166447617) (defn' := 68853694464) (by decide) (by decide) S15.s_911
    | 63, _ => exact not_wins_transpose_iff (opp' := 9223372039002259457) (defn' := 68853694464) (by decide) (by decide) S9.s_985
    | b2 + 64, hb2 => omega
  | 60, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) (by rfl) (by decide) (by rfl) (by rfl)
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => cases hfree2
    | 1, _ => exact not_wins_transpose_iff (opp' := 549755814145) (defn' := 68853694464) (by decide) (by decide) S11.s_587
    | 2, _ => exact not_wins_transpose_iff (opp' := 549755879425) (defn' := 68853694464) (by decide) (by decide) S3.s_595
    | 3, _ => exact not_wins_transpose_iff (opp' := 549772591105) (defn' := 68853694464) (by decide) (by decide) S11.s_603
    | 4, _ => exact not_wins_transpose_iff (opp' := 554050781185) (defn' := 68853694464) (by decide) (by decide) S2.s_610
    | 5, _ => exact not_wins_transpose_iff (opp' := 1649267441665) (defn' := 68853694464) (by decide) (by decide) S6.s_630
    | 6, _ => exact not_wins_transpose_iff (opp' := 282024732524545) (defn' := 68853694464) (by decide) (by decide) S4.s_804
    | 7, _ => exact not_wins_transpose_iff (opp' := 72058143793741825) (defn' := 68853694464) (by decide) (by decide) S10.s_938
    | 8, _ => exact not_wins_transpose_iff (opp' := 549755813891) (defn' := 68853694464) (by decide) (by decide) S4.s_580
    | 9, _ => exact not_wins_transpose_iff (opp' := 549755814401) (defn' := 68853694464) (by decide) (by decide) S12.s_588
    | 10, _ => exact not_wins_transpose_iff (opp' := 549755944961) (defn' := 68853694464) (by decide) (by decide) S4.s_596
    | 11, _ => exact not_wins_transpose_iff (opp' := 549789368321) (defn' := 68853694464) (by decide) (by decide) S12.s_604
    | 12, _ => exact not_wins_transpose_iff (opp' := 558345748481) (defn' := 68853694464) (by decide) (by decide) S3.s_611
    | 13, _ => exact not_wins_transpose_iff (opp' := 2748779069441) (defn' := 68853694464) (by decide) (by decide) S4.s_644
    | 14, _ => exact not_wins_transpose_iff (opp' := 563499709235201) (defn' := 68853694464) (by decide) (by decide) S15.s_815
    | 15, _ => exact not_wins_transpose_iff (opp' := 144115737831669761) (defn' := 68853694464) (by decide) (by decide) S0.s_944
    | 16, _ => exact not_wins_transpose_iff (opp' := 549755813893) (defn' := 68853694464) (by decide) (by decide) S5.s_581
    | 17, _ => exact not_wins_transpose_iff (opp' := 549755814913) (defn' := 68853694464) (by decide) (by decide) S13.s_589
    | 18, _ => exact not_wins_transpose_iff (opp' := 549756076033) (defn' := 68853694464) (by decide) (by decide) S5.s_597
    | 19, _ => exact not_wins_transpose_iff (opp' := 549822922753) (defn' := 68853694464) (by decide) (by decide) S13.s_605
    | 20, _ => exact not_wins_transpose_iff (opp' := 566935683073) (defn' := 68853694464) (by decide) (by decide) S4.s_612
    | 21, _ => exact not_wins_transpose_iff (opp' := 4947802324993) (defn' := 68853694464) (by decide) (by decide) S1.s_657
    | 22, _ => exact not_wins_transpose_iff (opp' := 1126449662656513) (defn' := 68853694464) (by decide) (by decide) S9.s_825
    | 23, _ => exact not_wins_transpose_iff (opp' := 288230925907525633) (defn' := 68853694464) (by decide) (by decide) S5.s_949
    | 24, _ => exact not_wins_transpose_iff (opp' := 549755813897) (defn' := 68853694464) (by decide) (by decide) S6.s_582
    | 25, _ => exact not_wins_transpose_iff (opp' := 549755815937) (defn' := 68853694464) (by decide) (by decide) S14.s_590
    | 26, _ => exact not_wins_transpose_iff (opp' := 549756338177) (defn' := 68853694464) (by decide) (by decide) S6.s_598
    | 27, _ => cases hfree2
    | 28, _ => exact not_wins_transpose_iff (opp' := 584115552257) (defn' := 68853694464) (by decide) (by decide) S5.s_613
    | 29, _ => exact not_wins_transpose_iff (opp' := 9345848836097) (defn' := 68853694464) (by decide) (by decide) S13.s_669
    | 30, _ => exact not_wins_transpose_iff (opp' := 2252349569499137) (defn' := 68853694464) (by decide) (by decide) S2.s_834
    | 31, _ => exact not_wins_transpose_iff (opp' := 576461302059237377) (defn' := 68853694464) (by decide) (by decide) S9.s_953
    | 32, _ => exact not_wins_transpose_iff (opp' := 549755813905) (defn' := 68853694464) (by decide) (by decide) S7.s_583
    | 33, _ => exact not_wins_transpose_iff (opp' := 549755817985) (defn' := 68853694464) (by decide) (by decide) S15.s_591
    | 34, _ => exact not_wins_transpose_iff (opp' := 549756862465) (defn' := 68853694464) (by decide) (by decide) S7.s_599
    | 35, _ => exact not_wins_transpose_iff (opp' := 550024249345) (defn' := 68853694464) (by decide) (by decide) S14.s_606
    | 36, _ => cases hfree2
    | 37, _ => exact not_wins_transpose_iff (opp' := 18141941858305) (defn' := 68853694464) (by decide) (by decide) S8.s_680
    | 38, _ => exact not_wins_transpose_iff (opp' := 4504149383184385) (defn' := 68853694464) (by decide) (by decide) S10.s_842
    | 39, _ => exact S12.s_956
    | 40, _ => exact not_wins_transpose_iff (opp' := 549755813921) (defn' := 68853694464) (by decide) (by decide) S8.s_584
    | 41, _ => exact not_wins_transpose_iff (opp' := 549755822081) (defn' := 68853694464) (by decide) (by decide) S0.s_592
    | 42, _ => exact not_wins_transpose_iff (opp' := 549757911041) (defn' := 68853694464) (by decide) (by decide) S8.s_600
    | 43, _ => exact not_wins_transpose_iff (opp' := 550292684801) (defn' := 68853694464) (by decide) (by decide) S15.s_607
    | 44, _ => exact not_wins_transpose_iff (opp' := 687194767361) (defn' := 68853694464) (by decide) (by decide) S6.s_614
    | 45, _ => exact not_wins_transpose_iff (opp' := 35734127902721) (defn' := 68853694464) (by decide) (by decide) S3.s_707
    | 46, _ => exact not_wins_transpose_iff (opp' := 9007749010554881) (defn' := 68853694464) (by decide) (by decide) S1.s_849
    | 47, _ => exact S13.s_957
    | 48, _ => exact not_wins_transpose_iff (opp' := 549755813953) (defn' := 68853694464) (by decide) (by decide) S9.s_585
    | 49, _ => exact not_wins_transpose_iff (opp' := 549755830273) (defn' := 68853694464) (by decide) (by decide) S1.s_593
    | 50, _ => exact not_wins_transpose_iff (opp' := 549760008193) (defn' := 68853694464) (by decide) (by decide) S9.s_601
    | 51, _ => exact not_wins_transpose_iff (opp' := 550829555713) (defn' := 68853694464) (by decide) (by decide) S0.s_608
    | 52, _ => exact not_wins_transpose_iff (opp' := 824633720833) (defn' := 68853694464) (by decide) (by decide) S7.s_615
    | 53, _ => exact not_wins_transpose_iff (opp' := 70918499991553) (defn' := 68853694464) (by decide) (by decide) S8.s_744
    | 54, _ => exact not_wins_transpose_iff (opp' := 18014948265295873) (defn' := 68853694464) (by decide) (by decide) S14.s_878
    | 55, _ => exact S14.s_958
    | 56, _ => exact not_wins_transpose_iff (opp' := 549755814017) (defn' := 68853694464) (by decide) (by decide) S10.s_586
    | 57, _ => exact not_wins_transpose_iff (opp' := 549755846657) (defn' := 68853694464) (by decide) (by decide) S2.s_594
    | 58, _ => exact not_wins_transpose_iff (opp' := 549764202497) (defn' := 68853694464) (by decide) (by decide) S10.s_602
    | 59, _ => exact not_wins_transpose_iff (opp' := 551903297537) (defn' := 68853694464) (by decide) (by decide) S1.s_609
    | 60, _ => cases hfree2
    | 61, _ => exact not_wins_transpose_iff (opp' := 141287244169217) (defn' := 68853694464) (by decide) (by decide) S3.s_787
    | 62, _ => exact not_wins_transpose_iff (opp' := 36029346774777857) (defn' := 68853694464) (by decide) (by decide) S6.s_918
    | 63, _ => exact not_wins_transpose_iff (opp' := 9223372586610589697) (defn' := 68853694464) (by decide) (by decide) S12.s_988
    | b2 + 64, hb2 => omega
  | 61, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) (by rfl) (by decide) (by rfl) (by rfl)
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => cases hfree2
    | 1, _ => exact not_wins_transpose_iff (opp' := 140737488355585) (defn' := 68853694464) (by decide) (by decide) S6.s_758
    | 2, _ => exact not_wins_transpose_iff (opp' := 140737488420865) (defn' := 68853694464) (by decide) (by decide) S14.s_766
    | 3, _ => exact not_wins_transpose_iff (opp' := 140737505132545) (defn' := 68853694464) (by decide) (by decide) S6.s_774
    | 4, _ => exact not_wins_transpose_iff (opp' := 140741783322625) (defn' := 68853694464) (by decide) (by decide) S13.s_781
    | 5, _ => exact not_wins_transpose_iff (opp' := 141836999983105) (defn' := 68853694464) (by decide) (by decide) S4.s_788
    | 6, _ => exact not_wins_transpose_iff (opp' := 422212465065985) (defn' := 68853694464) (by decide) (by decide) S6.s_806
    | 7, _ => exact not_wins_transpose_iff (opp' := 72198331526283265) (defn' := 68853694464) (by decide) (by decide) S11.s_939
    | 8, _ => exact not_wins_transpose_iff (opp' := 140737488355331) (defn' := 68853694464) (by decide) (by decide) S15.s_751
    | 9, _ => exact not_wins_transpose_iff (opp' := 140737488355841) (defn' := 68853694464) (by decide) (by decide) S7.s_759
    | 10, _ => exact not_wins_transpose_iff (opp' := 140737488486401) (defn' := 68853694464) (by decide) (by decide) S15.s_767
    | 11, _ => exact not_wins_transpose_iff (opp' := 140737521909761) (defn' := 68853694464) (by decide) (by decide) S7.s_775
    | 12, _ => exact not_wins_transpose_iff (opp' := 140746078289921) (defn' := 68853694464) (by decide) (by decide) S14.s_782
    | 13, _ => exact not_wins_transpose_iff (opp' := 142936511610881) (defn' := 68853694464) (by decide) (by decide) S5.s_789
    | 14, _ => exact not_wins_transpose_iff (opp' := 703687441776641) (defn' := 68853694464) (by decide) (by decide) S1.s_817
    | 15, _ => exact not_wins_transpose_iff (opp' := 144255925564211201) (defn' := 68853694464) (by decide) (by decide) S1.s_945
    | 16, _ => exact not_wins_transpose_iff (opp' := 140737488355333) (defn' := 68853694464) (by decide) (by decide) S0.s_752
    | 17, _ => exact not_wins_transpose_iff (opp' := 140737488356353) (defn' := 68853694464) (by decide) (by decide) S8.s_760
    | 18, _ => exact not_wins_transpose_iff (opp' := 140737488617473) (defn' := 68853694464) (by decide) (by decide) S0.s_768
    | 19, _ => exact not_wins_transpose_iff (opp' := 140737555464193) (defn' := 68853694464) (by decide) (by decide) S8.s_776
    | 20, _ => exact not_wins_transpose_iff (opp' := 140754668224513) (defn' := 68853694464) (by decide) (by decide) S15.s_783
    | 21, _ => exact not_wins_transpose_iff (opp' := 145135534866433) (defn' := 68853694464) (by decide) (by decide) S6.s_790
    | 22, _ => exact not_wins_transpose_iff (opp' := 1266637395197953) (defn' := 68853694464) (by decide) (by decide) S11.s_827
    | 23, _ => exact not_wins_transpose_iff (opp' := 288371113640067073) (defn' := 68853694464) (by decide) (by decide) S6.s_950
    | 24, _ => exact not_wins_transpose_iff (opp' := 140737488355337) (defn' := 68853694464) (by decide) (by decide) S1.s_753
    | 25, _ => exact not_wins_transpose_iff (opp' := 140737488357377) (defn' := 68853694464) (by decide) (by decide) S9.s_761
    | 26, _ => exact not_wins_transpose_iff (opp' := 140737488879617) (defn' := 68853694464) (by decide) (by decide) S1.s_769
    | 27, _ => cases hfree2
    | 28, _ => exact not_wins_transpose_iff (opp' := 140771848093697) (defn' := 68853694464) (by decide) (by decide) S0.s_784
    | 29, _ => exact not_wins_transpose_iff (opp' := 149533581377537) (defn' := 68853694464) (by decide) (by decide) S7.s_791
    | 30, _ => exact not_wins_transpose_iff (opp' := 2392537302040577) (defn' := 68853694464) (by decide) (by decide) S4.s_836
    | 31, _ => exact not_wins_transpose_iff (opp' := 576601489791778817) (defn' := 68853694464) (by decide) (by decide) S10.s_954
    | 32, _ => exact not_wins_transpose_iff (opp' := 140737488355345) (defn' := 68853694464) (by decide) (by decide) S2.s_754
    | 33, _ => exact not_wins_transpose_iff (opp' := 140737488359425) (defn' := 68853694464) (by decide) (by decide) S10.s_762
    | 34, _ => exact not_wins_transpose_iff (opp' := 140737489403905) (defn' := 68853694464) (by decide) (by decide) S2.s_770
    | 35, _ => exact not_wins_transpose_iff (opp' := 140737756790785) (defn' := 68853694464) (by decide) (by decide) S9.s_777
    | 36, _ => cases hfree2
    | 37, _ => exact not_wins_transpose_iff (opp' := 158329674399745) (defn' := 68853694464) (by decide) (by decide) S8.s_792
    | 38, _ => exact not_wins_transpose_iff (opp' := 4644337115725825) (defn' := 68853694464) (by decide) (by decide) S12.s_844
    | 39, _ => exact not_wins_transpose_iff (opp' := 1153062242095202305) (defn' := 68853694464) (by decide) (by decide) S13.s_957
    | 40, _ => exact not_wins_transpose_iff (opp' := 140737488355361) (defn' := 68853694464) (by decide) (by decide) S3.s_755
    | 41, _ => exact not_wins_transpose_iff (opp' := 140737488363521) (defn' := 68853694464) (by decide) (by decide) S11.s_763
    | 42, _ => exact not_wins_transpose_iff (opp' := 140737490452481) (defn' := 68853694464) (by decide) (by decide) S3.s_771
    | 43, _ => exact not_wins_transpose_iff (opp' := 140738025226241) (defn' := 68853694464) (by decide) (by decide) S10.s_778
    | 44, _ => exact not_wins_transpose_iff (opp' := 140874927308801) (defn' := 68853694464) (by decide) (by decide) S1.s_785
    | 45, _ => exact not_wins_transpose_iff (opp' := 175921860444161) (defn' := 68853694464) (by decide) (by decide) S9.s_793
    | 46, _ => exact not_wins_transpose_iff (opp' := 9147936743096321) (defn' := 68853694464) (by decide) (by decide) S3.s_851
    | 47, _ => exact S15.s_959
    | 48, _ => exact not_wins_transpose_iff (opp' := 140737488355393) (defn' := 68853694464) (by decide) (by decide) S4.s_756
    | 49, _ => exact not_wins_transpose_iff (opp' := 140737488371713) (defn' := 68853694464) (by decide) (by decide) S12.s_764
    | 50, _ => exact not_wins_transpose_iff (opp' := 140737492549633) (defn' := 68853694464) (by decide) (by decide) S4.s_772
    | 51, _ => exact not_wins_transpose_iff (opp' := 140738562097153) (defn' := 68853694464) (by decide) (by decide) S11.s_779
    | 52, _ => exact not_wins_transpose_iff (opp' := 141012366262273) (defn' := 68853694464) (by decide) (by decide) S2.s_786
    | 53, _ => exact not_wins_transpose_iff (opp' := 211106232532993) (defn' := 68853694464) (by decide) (by decide) S10.s_794
    | 54, _ => exact not_wins_transpose_iff (opp' := 18155135997837313) (defn' := 68853694464) (by decide) (by decide) S1.s_881
    | 55, _ => exact S0.s_960
    | 56, _ => exact not_wins_transpose_iff (opp' := 140737488355457) (defn' := 68853694464) (by decide) (by decide) S5.s_757
    | 57, _ => exact not_wins_transpose_iff (opp' := 140737488388097) (defn' := 68853694464) (by decide) (by decide) S13.s_765
    | 58, _ => exact not_wins_transpose_iff (opp' := 140737496743937) (defn' := 68853694464) (by decide) (by decide) S5.s_773
    | 59, _ => exact not_wins_transpose_iff (opp' := 140739635838977) (defn' := 68853694464) (by decide) (by decide) S12.s_780
    | 60, _ => exact not_wins_transpose_iff (opp' := 141287244169217) (defn' := 68853694464) (by decide) (by decide) S3.s_787
    | 61, _ => cases hfree2
    | 62, _ => exact not_wins_transpose_iff (opp' := 36169534507319297) (defn' := 68853694464) (by decide) (by decide) S14.s_926
    | 63, _ => exact not_wins_transpose_iff (opp' := 9223512774343131137) (defn' := 68853694464) (by decide) (by decide) S15.s_991
    | b2 + 64, hb2 => omega
  | 62, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) (by rfl) (by decide) (by rfl) (by rfl)
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => cases hfree2
    | 1, _ => exact not_wins_transpose_iff (opp' := 36028797018964225) (defn' := 68853694464) (by decide) (by decide) S9.s_889
    | 2, _ => exact not_wins_transpose_iff (opp' := 36028797019029505) (defn' := 68853694464) (by decide) (by decide) S1.s_897
    | 3, _ => exact not_wins_transpose_iff (opp' := 36028797035741185) (defn' := 68853694464) (by decide) (by decide) S9.s_905
    | 4, _ => exact not_wins_transpose_iff (opp' := 36028801313931265) (defn' := 68853694464) (by decide) (by decide) S0.s_912
    | 5, _ => exact not_wins_transpose_iff (opp' := 36029896530591745) (defn' := 68853694464) (by decide) (by decide) S7.s_919
    | 6, _ => exact not_wins_transpose_iff (opp' := 36310271995674625) (defn' := 68853694464) (by decide) (by decide) S15.s_927
    | 7, _ => exact not_wins_transpose_iff (opp' := 108086391056891905) (defn' := 68853694464) (by decide) (by decide) S12.s_940
    | 8, _ => exact not_wins_transpose_iff (opp' := 36028797018963971) (defn' := 68853694464) (by decide) (by decide) S2.s_882
    | 9, _ => exact not_wins_transpose_iff (opp' := 36028797018964481) (defn' := 68853694464) (by decide) (by decide) S10.s_890
    | 10, _ => exact not_wins_transpose_iff (opp' := 36028797019095041) (defn' := 68853694464) (by decide) (by decide) S2.s_898
    | 11, _ => exact not_wins_transpose_iff (opp' := 36028797052518401) (defn' := 68853694464) (by decide) (by decide) S10.s_906
    | 12, _ => exact not_wins_transpose_iff (opp' := 36028805608898561) (defn' := 68853694464) (by decide) (by decide) S1.s_913
    | 13, _ => exact not_wins_transpose_iff (opp' := 36030996042219521) (defn' := 68853694464) (by decide) (by decide) S8.s_920
    | 14, _ => exact not_wins_transpose_iff (opp' := 36591746972385281) (defn' := 68853694464) (by decide) (by decide) S0.s_928
    | 15, _ => exact not_wins_transpose_iff (opp' := 180143985094819841) (defn' := 68853694464) (by decide) (by decide) S2.s_946
    | 16, _ => exact not_wins_transpose_iff (opp' := 36028797018963973) (defn' := 68853694464) (by decide) (by decide) S3.s_883
    | 17, _ => exact not_wins_transpose_iff (opp' := 36028797018964993) (defn' := 68853694464) (by decide) (by decide) S11.s_891
    | 18, _ => exact not_wins_transpose_iff (opp' := 36028797019226113) (defn' := 68853694464) (by decide) (by decide) S3.s_899
    | 19, _ => exact not_wins_transpose_iff (opp' := 36028797086072833) (defn' := 68853694464) (by decide) (by decide) S11.s_907
    | 20, _ => exact not_wins_transpose_iff (opp' := 36028814198833153) (defn' := 68853694464) (by decide) (by decide) S2.s_914
    | 21, _ => exact not_wins_transpose_iff (opp' := 36033195065475073) (defn' := 68853694464) (by decide) (by decide) S9.s_921
    | 22, _ => exact not_wins_transpose_iff (opp' := 37154696925806593) (defn' := 68853694464) (by decide) (by decide) S1.s_929
    | 23, _ => exact not_wins_transpose_iff (opp' := 324259173170675713) (defn' := 68853694464) (by decide) (by decide) S7.s_951
    | 24, _ => exact not_wins_transpose_iff (opp' := 36028797018963977) (defn' := 68853694464) (by decide) (by decide) S4.s_884
    | 25, _ => exact not_wins_transpose_iff (opp' := 36028797018966017) (defn' := 68853694464) (by decide) (by decide) S12.s_892
    | 26, _ => exact not_wins_transpose_iff (opp' := 36028797019488257) (defn' := 68853694464) (by decide) (by decide) S4.s_900
    | 27, _ => cases hfree2
    | 28, _ => exact not_wins_transpose_iff (opp' := 36028831378702337) (defn' := 68853694464) (by decide) (by decide) S3.s_915
    | 29, _ => exact not_wins_transpose_iff (opp' := 36037593111986177) (defn' := 68853694464) (by decide) (by decide) S10.s_922
    | 30, _ => exact not_wins_transpose_iff (opp' := 38280596832649217) (defn' := 68853694464) (by decide) (by decide) S2.s_930
    | 31, _ => exact not_wins_transpose_iff (opp' := 612489549322387457) (defn' := 68853694464) (by decide) (by decide) S11.s_955
    | 32, _ => exact not_wins_transpose_iff (opp' := 36028797018963985) (defn' := 68853694464) (by decide) (by decide) S5.s_885
    | 33, _ => exact not_wins_transpose_iff (opp' := 36028797018968065) (defn' := 68853694464) (by decide) (by decide) S13.s_893
    | 34, _ => exact not_wins_transpose_iff (opp' := 36028797020012545) (defn' := 68853694464) (by decide) (by decide) S5.s_901
    | 35, _ => exact not_wins_transpose_iff (opp' := 36028797287399425) (defn' := 68853694464) (by decide) (by decide) S12.s_908
    | 36, _ => cases hfree2
    | 37, _ => exact not_wins_transpose_iff (opp' := 36046389205008385) (defn' := 68853694464) (by decide) (by decide) S11.s_923
    | 38, _ => exact not_wins_transpose_iff (opp' := 40532396646334465) (defn' := 68853694464) (by decide) (by decide) S3.s_931
    | 39, _ => exact not_wins_transpose_iff (opp' := 1188950301625810945) (defn' := 68853694464) (by decide) (by decide) S14.s_958
    | 40, _ => exact not_wins_transpose_iff (opp' := 36028797018964001) (defn' := 68853694464) (by decide) (by decide) S6.s_886
    | 41, _ => exact not_wins_transpose_iff (opp' := 36028797018972161) (defn' := 68853694464) (by decide) (by decide) S14.s_894
    | 42, _ => exact not_wins_transpose_iff (opp' := 36028797021061121) (defn' := 68853694464) (by decide) (by decide) S6.s_902
    | 43, _ => exact not_wins_transpose_iff (opp' := 36028797555834881) (defn' := 68853694464) (by decide) (by decide) S13.s_909
    | 44, _ => exact not_wins_transpose_iff (opp' := 36028934457917441) (defn' := 68853694464) (by decide) (by decide) S4.s_916
    | 45, _ => exact not_wins_transpose_iff (opp' := 36063981391052801) (defn' := 68853694464) (by decide) (by decide) S12.s_924
    | 46, _ => exact not_wins_transpose_iff (opp' := 45035996273704961) (defn' := 68853694464) (by decide) (by decide) S4.s_932
    | 47, _ => exact not_wins_transpose_iff (opp' := 2341871806232657921) (defn' := 68853694464) (by decide) (by decide) S0.s_960
    | 48, _ => exact not_wins_transpose_iff (opp' := 36028797018964033) (defn' := 68853694464) (by decide) (by decide) S7.s_887
    | 49, _ => exact not_wins_transpose_iff (opp' := 36028797018980353) (defn' := 68853694464) (by decide) (by decide) S15.s_895
    | 50, _ => exact not_wins_transpose_iff (opp' := 36028797023158273) (defn' := 68853694464) (by decide) (by decide) S7.s_903
    | 51, _ => exact not_wins_transpose_iff (opp' := 36028798092705793) (defn' := 68853694464) (by decide) (by decide) S14.s_910
    | 52, _ => exact not_wins_transpose_iff (opp' := 36029071896870913) (defn' := 68853694464) (by decide) (by decide) S5.s_917
    | 53, _ => exact not_wins_transpose_iff (opp' := 36099165763141633) (defn' := 68853694464) (by decide) (by decide) S13.s_925
    | 54, _ => exact not_wins_transpose_iff (opp' := 54043195528445953) (defn' := 68853694464) (by decide) (by decide) S5.s_933
    | 55, _ => exact S1.s_961
    | 56, _ => exact not_wins_transpose_iff (opp' := 36028797018964097) (defn' := 68853694464) (by decide) (by decide) S8.s_888
    | 57, _ => exact not_wins_transpose_iff (opp' := 36028797018996737) (defn' := 68853694464) (by decide) (by decide) S0.s_896
    | 58, _ => exact not_wins_transpose_iff (opp' := 36028797027352577) (defn' := 68853694464) (by decide) (by decide) S8.s_904
    | 59, _ => exact not_wins_transpose_iff (opp' := 36028799166447617) (defn' := 68853694464) (by decide) (by decide) S15.s_911
    | 60, _ => exact not_wins_transpose_iff (opp' := 36029346774777857) (defn' := 68853694464) (by decide) (by decide) S6.s_918
    | 61, _ => exact not_wins_transpose_iff (opp' := 36169534507319297) (defn' := 68853694464) (by decide) (by decide) S14.s_926
    | 62, _ => cases hfree2
    | 63, _ => exact not_wins_transpose_iff (opp' := 9259400833873739777) (defn' := 68853694464) (by decide) (by decide) S1.s_993
    | b2 + 64, hb2 => omega
  | 63, _ =>
    apply step_sound lineMasks8Lit_eq (d := 36) (by rfl) (by decide) (by rfl) (by rfl)
    intro b2 hb2 hfree2
    match b2, hb2 with
    | 0, _ => cases hfree2
    | 1, _ => exact S2.s_962
    | 2, _ => exact S3.s_963
    | 3, _ => exact S4.s_964
    | 4, _ => exact S5.s_965
    | 5, _ => exact S6.s_966
    | 6, _ => exact S7.s_967
    | 7, _ => exact S8.s_968
    | 8, _ => exact not_wins_transpose_iff (opp' := 9223372036854775811) (defn' := 68853694464) (by decide) (by decide) S2.s_962
    | 9, _ => exact S9.s_969
    | 10, _ => exact S10.s_970
    | 11, _ => exact S11.s_971
    | 12, _ => exact S12.s_972
    | 13, _ => exact S13.s_973
    | 14, _ => exact S14.s_974
    | 15, _ => exact S15.s_975
    | 16, _ => exact not_wins_transpose_iff (opp' := 9223372036854775813) (defn' := 68853694464) (by decide) (by decide) S3.s_963
    | 17, _ => exact not_wins_transpose_iff (opp' := 9223372036854776833) (defn' := 68853694464) (by decide) (by decide) S10.s_970
    | 18, _ => exact S0.s_976
    | 19, _ => exact S1.s_977
    | 20, _ => exact S2.s_978
    | 21, _ => exact S3.s_979
    | 22, _ => exact S4.s_980
    | 23, _ => exact S5.s_981
    | 24, _ => exact not_wins_transpose_iff (opp' := 9223372036854775817) (defn' := 68853694464) (by decide) (by decide) S4.s_964
    | 25, _ => exact not_wins_transpose_iff (opp' := 9223372036854777857) (defn' := 68853694464) (by decide) (by decide) S11.s_971
    | 26, _ => exact not_wins_transpose_iff (opp' := 9223372036855300097) (defn' := 68853694464) (by decide) (by decide) S1.s_977
    | 27, _ => cases hfree2
    | 28, _ => exact S6.s_982
    | 29, _ => exact S7.s_983
    | 30, _ => exact S8.s_984
    | 31, _ => exact S9.s_985
    | 32, _ => exact not_wins_transpose_iff (opp' := 9223372036854775825) (defn' := 68853694464) (by decide) (by decide) S5.s_965
    | 33, _ => exact not_wins_transpose_iff (opp' := 9223372036854779905) (defn' := 68853694464) (by decide) (by decide) S12.s_972
    | 34, _ => exact not_wins_transpose_iff (opp' := 9223372036855824385) (defn' := 68853694464) (by decide) (by decide) S2.s_978
    | 35, _ => exact not_wins_transpose_iff (opp' := 9223372037123211265) (defn' := 68853694464) (by decide) (by decide) S6.s_982
    | 36, _ => cases hfree2
    | 37, _ => exact S10.s_986
    | 38, _ => exact S11.s_987
    | 39, _ => exact S12.s_988
    | 40, _ => exact not_wins_transpose_iff (opp' := 9223372036854775841) (defn' := 68853694464) (by decide) (by decide) S6.s_966
    | 41, _ => exact not_wins_transpose_iff (opp' := 9223372036854784001) (defn' := 68853694464) (by decide) (by decide) S13.s_973
    | 42, _ => exact not_wins_transpose_iff (opp' := 9223372036856872961) (defn' := 68853694464) (by decide) (by decide) S3.s_979
    | 43, _ => exact not_wins_transpose_iff (opp' := 9223372037391646721) (defn' := 68853694464) (by decide) (by decide) S7.s_983
    | 44, _ => exact not_wins_transpose_iff (opp' := 9223372174293729281) (defn' := 68853694464) (by decide) (by decide) S10.s_986
    | 45, _ => exact S13.s_989
    | 46, _ => exact S14.s_990
    | 47, _ => exact S15.s_991
    | 48, _ => exact not_wins_transpose_iff (opp' := 9223372036854775873) (defn' := 68853694464) (by decide) (by decide) S7.s_967
    | 49, _ => exact not_wins_transpose_iff (opp' := 9223372036854792193) (defn' := 68853694464) (by decide) (by decide) S14.s_974
    | 50, _ => exact not_wins_transpose_iff (opp' := 9223372036858970113) (defn' := 68853694464) (by decide) (by decide) S4.s_980
    | 51, _ => exact not_wins_transpose_iff (opp' := 9223372037928517633) (defn' := 68853694464) (by decide) (by decide) S8.s_984
    | 52, _ => exact not_wins_transpose_iff (opp' := 9223372311732682753) (defn' := 68853694464) (by decide) (by decide) S11.s_987
    | 53, _ => exact not_wins_transpose_iff (opp' := 9223442405598953473) (defn' := 68853694464) (by decide) (by decide) S14.s_990
    | 54, _ => exact S0.s_992
    | 55, _ => exact S1.s_993
    | 56, _ => exact not_wins_transpose_iff (opp' := 9223372036854775937) (defn' := 68853694464) (by decide) (by decide) S8.s_968
    | 57, _ => exact not_wins_transpose_iff (opp' := 9223372036854808577) (defn' := 68853694464) (by decide) (by decide) S15.s_975
    | 58, _ => exact not_wins_transpose_iff (opp' := 9223372036863164417) (defn' := 68853694464) (by decide) (by decide) S5.s_981
    | 59, _ => exact not_wins_transpose_iff (opp' := 9223372039002259457) (defn' := 68853694464) (by decide) (by decide) S9.s_985
    | 60, _ => exact not_wins_transpose_iff (opp' := 9223372586610589697) (defn' := 68853694464) (by decide) (by decide) S12.s_988
    | 61, _ => exact not_wins_transpose_iff (opp' := 9223512774343131137) (defn' := 68853694464) (by decide) (by decide) S15.s_991
    | 62, _ => exact not_wins_transpose_iff (opp' := 9259400833873739777) (defn' := 68853694464) (by decide) (by decide) S1.s_993
    | 63, _ => cases hfree2
    | b2 + 64, hb2 => omega
  | b1 + 64, hb1 => omega

end Wuziqi.EightByEightPure.W00
