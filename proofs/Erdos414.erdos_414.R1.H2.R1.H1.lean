import OMAReductions.R_Erdos414_erdos_414_R1_H2_R1

-- Step Erdos414.erdos_414.R1.H2.R1.H1: hypothesis H1 of reduction Erdos414.erdos_414.R1.H2.R1
-- Credit: @dogaozden

/-!
Kernel computation with shared paths. `M v` says that the orbit of `v` meets the orbit of `1`.
`M` is closed under one step of `h` in both directions, so it suffices to check one value
`h v` for each value `v` on the orbit of `1` (up to the latest meeting point) and on the
paths of the starts `200 < n ≤ 1000` until they meet that orbit.
-/

namespace OMA.R414b
open Erdos414

def M (v : ℕ) : Prop := ∃ i j : ℕ, h^[i] v = h^[j] 1

theorem m1 : M 1 := ⟨0, 0, rfl⟩

theorem fwd {v w : ℕ} (e : h v = w) (hv : M v) : M w := by
  obtain ⟨i, j, hij⟩ := hv
  refine ⟨i, j + 1, ?_⟩
  rw [← e, ← Function.iterate_succ_apply, Function.iterate_succ_apply', hij,
    Function.iterate_succ_apply']

theorem bwd {v w : ℕ} (e : h v = w) (hw : M w) : M v := by
  obtain ⟨i, j, hij⟩ := hw
  exact ⟨i + 1, j, by rw [Function.iterate_succ_apply, e, hij]⟩

/-- `cnt n k` counts the `d < k` with `d ∣ n` (a plain recursion the kernel evaluates cheaply). -/
def cnt (n k : ℕ) : ℕ := Nat.rec 0 (fun d acc => acc + if n % d = 0 then 1 else 0) k

theorem cnt_sum (n k : ℕ) : cnt n k = ∑ i ∈ Finset.range k, if n % i = 0 then 1 else 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]
    rfl

theorem h_cnt (v : ℕ) (hv : v ≠ 0) : h v = v + cnt v (v + 1) := by
  rw [h, ← Nat.filter_dvd_eq_divisors hv, Finset.card_filter, cnt_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Nat.dvd_iff_mod_eq_zero]

theorem ev {v w : ℕ} (hv : v ≠ 0) (e : v + cnt v (v + 1) = w) : h v = w := (h_cnt v hv).trans e

theorem m2 : M 2 := fwd (ev (v := 1) (by decide) (by decide +kernel)) m1

theorem m4 : M 4 := fwd (ev (v := 2) (by decide) (by decide +kernel)) m2

theorem m7 : M 7 := fwd (ev (v := 4) (by decide) (by decide +kernel)) m4

theorem m9 : M 9 := fwd (ev (v := 7) (by decide) (by decide +kernel)) m7

theorem m12 : M 12 := fwd (ev (v := 9) (by decide) (by decide +kernel)) m9

theorem m18 : M 18 := fwd (ev (v := 12) (by decide) (by decide +kernel)) m12

theorem m24 : M 24 := fwd (ev (v := 18) (by decide) (by decide +kernel)) m18

theorem m32 : M 32 := fwd (ev (v := 24) (by decide) (by decide +kernel)) m24

theorem m38 : M 38 := fwd (ev (v := 32) (by decide) (by decide +kernel)) m32

theorem m42 : M 42 := fwd (ev (v := 38) (by decide) (by decide +kernel)) m38

theorem m50 : M 50 := fwd (ev (v := 42) (by decide) (by decide +kernel)) m42

theorem m56 : M 56 := fwd (ev (v := 50) (by decide) (by decide +kernel)) m50

theorem m64 : M 64 := fwd (ev (v := 56) (by decide) (by decide +kernel)) m56

theorem m71 : M 71 := fwd (ev (v := 64) (by decide) (by decide +kernel)) m64

theorem m73 : M 73 := fwd (ev (v := 71) (by decide) (by decide +kernel)) m71

theorem m75 : M 75 := fwd (ev (v := 73) (by decide) (by decide +kernel)) m73

theorem m81 : M 81 := fwd (ev (v := 75) (by decide) (by decide +kernel)) m75

theorem m86 : M 86 := fwd (ev (v := 81) (by decide) (by decide +kernel)) m81

theorem m90 : M 90 := fwd (ev (v := 86) (by decide) (by decide +kernel)) m86

theorem m102 : M 102 := fwd (ev (v := 90) (by decide) (by decide +kernel)) m90

theorem m110 : M 110 := fwd (ev (v := 102) (by decide) (by decide +kernel)) m102

theorem m118 : M 118 := fwd (ev (v := 110) (by decide) (by decide +kernel)) m110

theorem m122 : M 122 := fwd (ev (v := 118) (by decide) (by decide +kernel)) m118

theorem m126 : M 126 := fwd (ev (v := 122) (by decide) (by decide +kernel)) m122

theorem m138 : M 138 := fwd (ev (v := 126) (by decide) (by decide +kernel)) m126

theorem m146 : M 146 := fwd (ev (v := 138) (by decide) (by decide +kernel)) m138

theorem m150 : M 150 := fwd (ev (v := 146) (by decide) (by decide +kernel)) m146

theorem m162 : M 162 := fwd (ev (v := 150) (by decide) (by decide +kernel)) m150

theorem m172 : M 172 := fwd (ev (v := 162) (by decide) (by decide +kernel)) m162

theorem m178 : M 178 := fwd (ev (v := 172) (by decide) (by decide +kernel)) m172

theorem m182 : M 182 := fwd (ev (v := 178) (by decide) (by decide +kernel)) m178

theorem m190 : M 190 := fwd (ev (v := 182) (by decide) (by decide +kernel)) m182

theorem m198 : M 198 := fwd (ev (v := 190) (by decide) (by decide +kernel)) m190

theorem m210 : M 210 := fwd (ev (v := 198) (by decide) (by decide +kernel)) m198

theorem m226 : M 226 := fwd (ev (v := 210) (by decide) (by decide +kernel)) m210

theorem m230 : M 230 := fwd (ev (v := 226) (by decide) (by decide +kernel)) m226

theorem m238 : M 238 := fwd (ev (v := 230) (by decide) (by decide +kernel)) m230

theorem m246 : M 246 := fwd (ev (v := 238) (by decide) (by decide +kernel)) m238

theorem m254 : M 254 := fwd (ev (v := 246) (by decide) (by decide +kernel)) m246

theorem m258 : M 258 := fwd (ev (v := 254) (by decide) (by decide +kernel)) m254

theorem m266 : M 266 := fwd (ev (v := 258) (by decide) (by decide +kernel)) m258

theorem m274 : M 274 := fwd (ev (v := 266) (by decide) (by decide +kernel)) m266

theorem m278 : M 278 := fwd (ev (v := 274) (by decide) (by decide +kernel)) m274

theorem m282 : M 282 := fwd (ev (v := 278) (by decide) (by decide +kernel)) m278

theorem m290 : M 290 := fwd (ev (v := 282) (by decide) (by decide +kernel)) m282

theorem m298 : M 298 := fwd (ev (v := 290) (by decide) (by decide +kernel)) m290

theorem m302 : M 302 := fwd (ev (v := 298) (by decide) (by decide +kernel)) m298

theorem m306 : M 306 := fwd (ev (v := 302) (by decide) (by decide +kernel)) m302

theorem m318 : M 318 := fwd (ev (v := 306) (by decide) (by decide +kernel)) m306

theorem m326 : M 326 := fwd (ev (v := 318) (by decide) (by decide +kernel)) m318

theorem m330 : M 330 := fwd (ev (v := 326) (by decide) (by decide +kernel)) m326

theorem m346 : M 346 := fwd (ev (v := 330) (by decide) (by decide +kernel)) m330

theorem m350 : M 350 := fwd (ev (v := 346) (by decide) (by decide +kernel)) m346

theorem m362 : M 362 := fwd (ev (v := 350) (by decide) (by decide +kernel)) m350

theorem m366 : M 366 := fwd (ev (v := 362) (by decide) (by decide +kernel)) m362

theorem m374 : M 374 := fwd (ev (v := 366) (by decide) (by decide +kernel)) m366

theorem m382 : M 382 := fwd (ev (v := 374) (by decide) (by decide +kernel)) m374

theorem m386 : M 386 := fwd (ev (v := 382) (by decide) (by decide +kernel)) m382

theorem m390 : M 390 := fwd (ev (v := 386) (by decide) (by decide +kernel)) m386

theorem m406 : M 406 := fwd (ev (v := 390) (by decide) (by decide +kernel)) m390

theorem m414 : M 414 := fwd (ev (v := 406) (by decide) (by decide +kernel)) m406

theorem m426 : M 426 := fwd (ev (v := 414) (by decide) (by decide +kernel)) m414

theorem m434 : M 434 := fwd (ev (v := 426) (by decide) (by decide +kernel)) m426

theorem m442 : M 442 := fwd (ev (v := 434) (by decide) (by decide +kernel)) m434

theorem m450 : M 450 := fwd (ev (v := 442) (by decide) (by decide +kernel)) m442

theorem m468 : M 468 := fwd (ev (v := 450) (by decide) (by decide +kernel)) m450

theorem m486 : M 486 := fwd (ev (v := 468) (by decide) (by decide +kernel)) m468

theorem m498 : M 498 := fwd (ev (v := 486) (by decide) (by decide +kernel)) m486

theorem m506 : M 506 := fwd (ev (v := 498) (by decide) (by decide +kernel)) m498

theorem m514 : M 514 := fwd (ev (v := 506) (by decide) (by decide +kernel)) m506

theorem m518 : M 518 := fwd (ev (v := 514) (by decide) (by decide +kernel)) m514

theorem m526 : M 526 := fwd (ev (v := 518) (by decide) (by decide +kernel)) m518

theorem m530 : M 530 := fwd (ev (v := 526) (by decide) (by decide +kernel)) m526

theorem m538 : M 538 := fwd (ev (v := 530) (by decide) (by decide +kernel)) m530

theorem m542 : M 542 := fwd (ev (v := 538) (by decide) (by decide +kernel)) m538

theorem m546 : M 546 := fwd (ev (v := 542) (by decide) (by decide +kernel)) m542

theorem m562 : M 562 := fwd (ev (v := 546) (by decide) (by decide +kernel)) m546

theorem m566 : M 566 := fwd (ev (v := 562) (by decide) (by decide +kernel)) m562

theorem m570 : M 570 := fwd (ev (v := 566) (by decide) (by decide +kernel)) m566

theorem m586 : M 586 := fwd (ev (v := 570) (by decide) (by decide +kernel)) m570

theorem m590 : M 590 := fwd (ev (v := 586) (by decide) (by decide +kernel)) m586

theorem m598 : M 598 := fwd (ev (v := 590) (by decide) (by decide +kernel)) m590

theorem m606 : M 606 := fwd (ev (v := 598) (by decide) (by decide +kernel)) m598

theorem m614 : M 614 := fwd (ev (v := 606) (by decide) (by decide +kernel)) m606

theorem m618 : M 618 := fwd (ev (v := 614) (by decide) (by decide +kernel)) m614

theorem m626 : M 626 := fwd (ev (v := 618) (by decide) (by decide +kernel)) m618

theorem m630 : M 630 := fwd (ev (v := 626) (by decide) (by decide +kernel)) m626

theorem m654 : M 654 := fwd (ev (v := 630) (by decide) (by decide +kernel)) m630

theorem m662 : M 662 := fwd (ev (v := 654) (by decide) (by decide +kernel)) m654

theorem m666 : M 666 := fwd (ev (v := 662) (by decide) (by decide +kernel)) m662

theorem m678 : M 678 := fwd (ev (v := 666) (by decide) (by decide +kernel)) m666

theorem m686 : M 686 := fwd (ev (v := 678) (by decide) (by decide +kernel)) m678

theorem m694 : M 694 := fwd (ev (v := 686) (by decide) (by decide +kernel)) m686

theorem m698 : M 698 := fwd (ev (v := 694) (by decide) (by decide +kernel)) m694

theorem m702 : M 702 := fwd (ev (v := 698) (by decide) (by decide +kernel)) m698

theorem m718 : M 718 := fwd (ev (v := 702) (by decide) (by decide +kernel)) m702

theorem m722 : M 722 := fwd (ev (v := 718) (by decide) (by decide +kernel)) m718

theorem m728 : M 728 := fwd (ev (v := 722) (by decide) (by decide +kernel)) m722

theorem m744 : M 744 := fwd (ev (v := 728) (by decide) (by decide +kernel)) m728

theorem m760 : M 760 := fwd (ev (v := 744) (by decide) (by decide +kernel)) m744

theorem m776 : M 776 := fwd (ev (v := 760) (by decide) (by decide +kernel)) m760

theorem m784 : M 784 := fwd (ev (v := 776) (by decide) (by decide +kernel)) m776

theorem m799 : M 799 := fwd (ev (v := 784) (by decide) (by decide +kernel)) m784

theorem m803 : M 803 := fwd (ev (v := 799) (by decide) (by decide +kernel)) m799

theorem m807 : M 807 := fwd (ev (v := 803) (by decide) (by decide +kernel)) m803

theorem m811 : M 811 := fwd (ev (v := 807) (by decide) (by decide +kernel)) m807

theorem m813 : M 813 := fwd (ev (v := 811) (by decide) (by decide +kernel)) m811

theorem m817 : M 817 := fwd (ev (v := 813) (by decide) (by decide +kernel)) m813

theorem m821 : M 821 := fwd (ev (v := 817) (by decide) (by decide +kernel)) m817

theorem m823 : M 823 := fwd (ev (v := 821) (by decide) (by decide +kernel)) m821

theorem m825 : M 825 := fwd (ev (v := 823) (by decide) (by decide +kernel)) m823

theorem m837 : M 837 := fwd (ev (v := 825) (by decide) (by decide +kernel)) m825

theorem m845 : M 845 := fwd (ev (v := 837) (by decide) (by decide +kernel)) m837

theorem m851 : M 851 := fwd (ev (v := 845) (by decide) (by decide +kernel)) m845

theorem m855 : M 855 := fwd (ev (v := 851) (by decide) (by decide +kernel)) m851

theorem m867 : M 867 := fwd (ev (v := 855) (by decide) (by decide +kernel)) m855

theorem m873 : M 873 := fwd (ev (v := 867) (by decide) (by decide +kernel)) m867

theorem m879 : M 879 := fwd (ev (v := 873) (by decide) (by decide +kernel)) m873

theorem m883 : M 883 := fwd (ev (v := 879) (by decide) (by decide +kernel)) m879

theorem m885 : M 885 := fwd (ev (v := 883) (by decide) (by decide +kernel)) m883

theorem m893 : M 893 := fwd (ev (v := 885) (by decide) (by decide +kernel)) m885

theorem m897 : M 897 := fwd (ev (v := 893) (by decide) (by decide +kernel)) m893

theorem m905 : M 905 := fwd (ev (v := 897) (by decide) (by decide +kernel)) m897

theorem m909 : M 909 := fwd (ev (v := 905) (by decide) (by decide +kernel)) m905

theorem m915 : M 915 := fwd (ev (v := 909) (by decide) (by decide +kernel)) m909

theorem m923 : M 923 := fwd (ev (v := 915) (by decide) (by decide +kernel)) m915

theorem m927 : M 927 := fwd (ev (v := 923) (by decide) (by decide +kernel)) m923

theorem m933 : M 933 := fwd (ev (v := 927) (by decide) (by decide +kernel)) m927

theorem m937 : M 937 := fwd (ev (v := 933) (by decide) (by decide +kernel)) m933

theorem m939 : M 939 := fwd (ev (v := 937) (by decide) (by decide +kernel)) m937

theorem m943 : M 943 := fwd (ev (v := 939) (by decide) (by decide +kernel)) m939

theorem m947 : M 947 := fwd (ev (v := 943) (by decide) (by decide +kernel)) m943

theorem m949 : M 949 := fwd (ev (v := 947) (by decide) (by decide +kernel)) m947

theorem m953 : M 953 := fwd (ev (v := 949) (by decide) (by decide +kernel)) m949

theorem m955 : M 955 := fwd (ev (v := 953) (by decide) (by decide +kernel)) m953

theorem m959 : M 959 := fwd (ev (v := 955) (by decide) (by decide +kernel)) m955

theorem m963 : M 963 := fwd (ev (v := 959) (by decide) (by decide +kernel)) m959

theorem m969 : M 969 := fwd (ev (v := 963) (by decide) (by decide +kernel)) m963

theorem m977 : M 977 := fwd (ev (v := 969) (by decide) (by decide +kernel)) m969

theorem m979 : M 979 := fwd (ev (v := 977) (by decide) (by decide +kernel)) m977

theorem m983 : M 983 := fwd (ev (v := 979) (by decide) (by decide +kernel)) m979

theorem m985 : M 985 := fwd (ev (v := 983) (by decide) (by decide +kernel)) m983

theorem m989 : M 989 := fwd (ev (v := 985) (by decide) (by decide +kernel)) m985

theorem m993 : M 993 := fwd (ev (v := 989) (by decide) (by decide +kernel)) m989

theorem m997 : M 997 := fwd (ev (v := 993) (by decide) (by decide +kernel)) m993

theorem m999 : M 999 := fwd (ev (v := 997) (by decide) (by decide +kernel)) m997

theorem m1007 : M 1007 := fwd (ev (v := 999) (by decide) (by decide +kernel)) m999

theorem m1011 : M 1011 := fwd (ev (v := 1007) (by decide) (by decide +kernel)) m1007

theorem m1015 : M 1015 := fwd (ev (v := 1011) (by decide) (by decide +kernel)) m1011

theorem m1023 : M 1023 := fwd (ev (v := 1015) (by decide) (by decide +kernel)) m1015

theorem m1031 : M 1031 := fwd (ev (v := 1023) (by decide) (by decide +kernel)) m1023

theorem m1033 : M 1033 := fwd (ev (v := 1031) (by decide) (by decide +kernel)) m1031

theorem m1035 : M 1035 := fwd (ev (v := 1033) (by decide) (by decide +kernel)) m1033

theorem m1047 : M 1047 := fwd (ev (v := 1035) (by decide) (by decide +kernel)) m1035

theorem m1051 : M 1051 := fwd (ev (v := 1047) (by decide) (by decide +kernel)) m1047

theorem m1053 : M 1053 := fwd (ev (v := 1051) (by decide) (by decide +kernel)) m1051

theorem m1063 : M 1063 := fwd (ev (v := 1053) (by decide) (by decide +kernel)) m1053

theorem m1065 : M 1065 := fwd (ev (v := 1063) (by decide) (by decide +kernel)) m1063

theorem m1073 : M 1073 := fwd (ev (v := 1065) (by decide) (by decide +kernel)) m1065

theorem m1077 : M 1077 := fwd (ev (v := 1073) (by decide) (by decide +kernel)) m1073

theorem m1081 : M 1081 := fwd (ev (v := 1077) (by decide) (by decide +kernel)) m1077

theorem m1085 : M 1085 := fwd (ev (v := 1081) (by decide) (by decide +kernel)) m1081

theorem m1093 : M 1093 := fwd (ev (v := 1085) (by decide) (by decide +kernel)) m1085

theorem m1095 : M 1095 := fwd (ev (v := 1093) (by decide) (by decide +kernel)) m1093

theorem m1103 : M 1103 := fwd (ev (v := 1095) (by decide) (by decide +kernel)) m1095

theorem m1105 : M 1105 := fwd (ev (v := 1103) (by decide) (by decide +kernel)) m1103

theorem m1113 : M 1113 := fwd (ev (v := 1105) (by decide) (by decide +kernel)) m1105

theorem m1121 : M 1121 := fwd (ev (v := 1113) (by decide) (by decide +kernel)) m1113

theorem m1125 : M 1125 := fwd (ev (v := 1121) (by decide) (by decide +kernel)) m1121

theorem m1137 : M 1137 := fwd (ev (v := 1125) (by decide) (by decide +kernel)) m1125

theorem m1141 : M 1141 := fwd (ev (v := 1137) (by decide) (by decide +kernel)) m1137

theorem m1145 : M 1145 := fwd (ev (v := 1141) (by decide) (by decide +kernel)) m1141

theorem m1149 : M 1149 := fwd (ev (v := 1145) (by decide) (by decide +kernel)) m1145

theorem m1153 : M 1153 := fwd (ev (v := 1149) (by decide) (by decide +kernel)) m1149

theorem m1155 : M 1155 := fwd (ev (v := 1153) (by decide) (by decide +kernel)) m1153

theorem m1171 : M 1171 := fwd (ev (v := 1155) (by decide) (by decide +kernel)) m1155

theorem m1173 : M 1173 := fwd (ev (v := 1171) (by decide) (by decide +kernel)) m1171

theorem m1181 : M 1181 := fwd (ev (v := 1173) (by decide) (by decide +kernel)) m1173

theorem m1183 : M 1183 := fwd (ev (v := 1181) (by decide) (by decide +kernel)) m1181

theorem m1189 : M 1189 := fwd (ev (v := 1183) (by decide) (by decide +kernel)) m1183

theorem m1193 : M 1193 := fwd (ev (v := 1189) (by decide) (by decide +kernel)) m1189

theorem m1195 : M 1195 := fwd (ev (v := 1193) (by decide) (by decide +kernel)) m1193

theorem m1199 : M 1199 := fwd (ev (v := 1195) (by decide) (by decide +kernel)) m1195

theorem m1203 : M 1203 := fwd (ev (v := 1199) (by decide) (by decide +kernel)) m1199

theorem m1207 : M 1207 := fwd (ev (v := 1203) (by decide) (by decide +kernel)) m1203

theorem m1211 : M 1211 := fwd (ev (v := 1207) (by decide) (by decide +kernel)) m1207

theorem m1215 : M 1215 := fwd (ev (v := 1211) (by decide) (by decide +kernel)) m1211

theorem m1227 : M 1227 := fwd (ev (v := 1215) (by decide) (by decide +kernel)) m1215

theorem m1231 : M 1231 := fwd (ev (v := 1227) (by decide) (by decide +kernel)) m1227

theorem m1233 : M 1233 := fwd (ev (v := 1231) (by decide) (by decide +kernel)) m1231

theorem m1239 : M 1239 := fwd (ev (v := 1233) (by decide) (by decide +kernel)) m1233

theorem m1247 : M 1247 := fwd (ev (v := 1239) (by decide) (by decide +kernel)) m1239

theorem m1251 : M 1251 := fwd (ev (v := 1247) (by decide) (by decide +kernel)) m1247

theorem m1257 : M 1257 := fwd (ev (v := 1251) (by decide) (by decide +kernel)) m1251

theorem m1261 : M 1261 := fwd (ev (v := 1257) (by decide) (by decide +kernel)) m1257

theorem m1265 : M 1265 := fwd (ev (v := 1261) (by decide) (by decide +kernel)) m1261

theorem m1273 : M 1273 := fwd (ev (v := 1265) (by decide) (by decide +kernel)) m1265

theorem m1277 : M 1277 := fwd (ev (v := 1273) (by decide) (by decide +kernel)) m1273

theorem m1279 : M 1279 := fwd (ev (v := 1277) (by decide) (by decide +kernel)) m1277

theorem m1281 : M 1281 := fwd (ev (v := 1279) (by decide) (by decide +kernel)) m1279

theorem m1289 : M 1289 := fwd (ev (v := 1281) (by decide) (by decide +kernel)) m1281

theorem m1291 : M 1291 := fwd (ev (v := 1289) (by decide) (by decide +kernel)) m1289

theorem m1293 : M 1293 := fwd (ev (v := 1291) (by decide) (by decide +kernel)) m1291

theorem m1297 : M 1297 := fwd (ev (v := 1293) (by decide) (by decide +kernel)) m1293

theorem m1299 : M 1299 := fwd (ev (v := 1297) (by decide) (by decide +kernel)) m1297

theorem m1303 : M 1303 := fwd (ev (v := 1299) (by decide) (by decide +kernel)) m1299

theorem m1305 : M 1305 := fwd (ev (v := 1303) (by decide) (by decide +kernel)) m1303

theorem m1317 : M 1317 := fwd (ev (v := 1305) (by decide) (by decide +kernel)) m1305

theorem m1321 : M 1321 := fwd (ev (v := 1317) (by decide) (by decide +kernel)) m1317

theorem m1323 : M 1323 := fwd (ev (v := 1321) (by decide) (by decide +kernel)) m1321

theorem m1335 : M 1335 := fwd (ev (v := 1323) (by decide) (by decide +kernel)) m1323

theorem m1343 : M 1343 := fwd (ev (v := 1335) (by decide) (by decide +kernel)) m1335

theorem m1347 : M 1347 := fwd (ev (v := 1343) (by decide) (by decide +kernel)) m1343

theorem m1351 : M 1351 := fwd (ev (v := 1347) (by decide) (by decide +kernel)) m1347

theorem m1355 : M 1355 := fwd (ev (v := 1351) (by decide) (by decide +kernel)) m1351

theorem m1359 : M 1359 := fwd (ev (v := 1355) (by decide) (by decide +kernel)) m1355

theorem m1365 : M 1365 := fwd (ev (v := 1359) (by decide) (by decide +kernel)) m1359

theorem m1381 : M 1381 := fwd (ev (v := 1365) (by decide) (by decide +kernel)) m1365

theorem m1383 : M 1383 := fwd (ev (v := 1381) (by decide) (by decide +kernel)) m1381

theorem m1387 : M 1387 := fwd (ev (v := 1383) (by decide) (by decide +kernel)) m1383

theorem m1391 : M 1391 := fwd (ev (v := 1387) (by decide) (by decide +kernel)) m1387

theorem m1395 : M 1395 := fwd (ev (v := 1391) (by decide) (by decide +kernel)) m1391

theorem m1407 : M 1407 := fwd (ev (v := 1395) (by decide) (by decide +kernel)) m1395

theorem m1415 : M 1415 := fwd (ev (v := 1407) (by decide) (by decide +kernel)) m1407

theorem m1419 : M 1419 := fwd (ev (v := 1415) (by decide) (by decide +kernel)) m1415

theorem m1427 : M 1427 := fwd (ev (v := 1419) (by decide) (by decide +kernel)) m1419

theorem m1429 : M 1429 := fwd (ev (v := 1427) (by decide) (by decide +kernel)) m1427

theorem m1431 : M 1431 := fwd (ev (v := 1429) (by decide) (by decide +kernel)) m1429

theorem m1439 : M 1439 := fwd (ev (v := 1431) (by decide) (by decide +kernel)) m1431

theorem m1441 : M 1441 := fwd (ev (v := 1439) (by decide) (by decide +kernel)) m1439

theorem m1445 : M 1445 := fwd (ev (v := 1441) (by decide) (by decide +kernel)) m1441

theorem m1451 : M 1451 := fwd (ev (v := 1445) (by decide) (by decide +kernel)) m1445

theorem m1453 : M 1453 := fwd (ev (v := 1451) (by decide) (by decide +kernel)) m1451

theorem m1455 : M 1455 := fwd (ev (v := 1453) (by decide) (by decide +kernel)) m1453

theorem m1463 : M 1463 := fwd (ev (v := 1455) (by decide) (by decide +kernel)) m1455

theorem m1471 : M 1471 := fwd (ev (v := 1463) (by decide) (by decide +kernel)) m1463

theorem m1473 : M 1473 := fwd (ev (v := 1471) (by decide) (by decide +kernel)) m1471

theorem m1477 : M 1477 := fwd (ev (v := 1473) (by decide) (by decide +kernel)) m1473

theorem m1481 : M 1481 := fwd (ev (v := 1477) (by decide) (by decide +kernel)) m1477

theorem m1483 : M 1483 := fwd (ev (v := 1481) (by decide) (by decide +kernel)) m1481

theorem m1485 : M 1485 := fwd (ev (v := 1483) (by decide) (by decide +kernel)) m1483

theorem m1501 : M 1501 := fwd (ev (v := 1485) (by decide) (by decide +kernel)) m1485

theorem m1505 : M 1505 := fwd (ev (v := 1501) (by decide) (by decide +kernel)) m1501

theorem m1513 : M 1513 := fwd (ev (v := 1505) (by decide) (by decide +kernel)) m1505

theorem m1517 : M 1517 := fwd (ev (v := 1513) (by decide) (by decide +kernel)) m1513

theorem m1521 : M 1521 := fwd (ev (v := 1517) (by decide) (by decide +kernel)) m1517

theorem m1530 : M 1530 := fwd (ev (v := 1521) (by decide) (by decide +kernel)) m1521

theorem m1554 : M 1554 := fwd (ev (v := 1530) (by decide) (by decide +kernel)) m1530

theorem m1570 : M 1570 := fwd (ev (v := 1554) (by decide) (by decide +kernel)) m1554

theorem m1562 : M 1562 := bwd (ev (w := 1570) (by decide) (by decide +kernel)) m1570

theorem m1550 : M 1550 := bwd (ev (w := 1562) (by decide) (by decide +kernel)) m1562

theorem m1542 : M 1542 := bwd (ev (w := 1550) (by decide) (by decide +kernel)) m1550

theorem m1534 : M 1534 := bwd (ev (w := 1542) (by decide) (by decide +kernel)) m1542

theorem m1518 : M 1518 := bwd (ev (w := 1534) (by decide) (by decide +kernel)) m1534

theorem m1514 : M 1514 := bwd (ev (w := 1518) (by decide) (by decide +kernel)) m1518

theorem m1506 : M 1506 := bwd (ev (w := 1514) (by decide) (by decide +kernel)) m1514

theorem m1494 : M 1494 := bwd (ev (w := 1506) (by decide) (by decide +kernel)) m1506

theorem m1470 : M 1470 := bwd (ev (w := 1494) (by decide) (by decide +kernel)) m1494

theorem m1462 : M 1462 := bwd (ev (w := 1470) (by decide) (by decide +kernel)) m1470

theorem m1450 : M 1450 := bwd (ev (w := 1462) (by decide) (by decide +kernel)) m1462

theorem m1442 : M 1442 := bwd (ev (w := 1450) (by decide) (by decide +kernel)) m1450

theorem m1434 : M 1434 := bwd (ev (w := 1442) (by decide) (by decide +kernel)) m1442

theorem m1426 : M 1426 := bwd (ev (w := 1434) (by decide) (by decide +kernel)) m1434

theorem m1410 : M 1410 := bwd (ev (w := 1426) (by decide) (by decide +kernel)) m1426

theorem m1386 : M 1386 := bwd (ev (w := 1410) (by decide) (by decide +kernel)) m1410

theorem m1382 : M 1382 := bwd (ev (w := 1386) (by decide) (by decide +kernel)) m1386

theorem m1374 : M 1374 := bwd (ev (w := 1382) (by decide) (by decide +kernel)) m1382

theorem m1350 : M 1350 := bwd (ev (w := 1374) (by decide) (by decide +kernel)) m1374

theorem m1342 : M 1342 := bwd (ev (w := 1350) (by decide) (by decide +kernel)) m1350

theorem m1326 : M 1326 := bwd (ev (w := 1342) (by decide) (by decide +kernel)) m1342

theorem m1322 : M 1322 := bwd (ev (w := 1326) (by decide) (by decide +kernel)) m1326

theorem m1318 : M 1318 := bwd (ev (w := 1322) (by decide) (by decide +kernel)) m1322

theorem m1310 : M 1310 := bwd (ev (w := 1318) (by decide) (by decide +kernel)) m1318

theorem m1306 : M 1306 := bwd (ev (w := 1310) (by decide) (by decide +kernel)) m1310

theorem m1290 : M 1290 := bwd (ev (w := 1306) (by decide) (by decide +kernel)) m1306

theorem m1286 : M 1286 := bwd (ev (w := 1290) (by decide) (by decide +kernel)) m1290

theorem m1274 : M 1274 := bwd (ev (w := 1286) (by decide) (by decide +kernel)) m1286

theorem m1266 : M 1266 := bwd (ev (w := 1274) (by decide) (by decide +kernel)) m1274

theorem m1258 : M 1258 := bwd (ev (w := 1266) (by decide) (by decide +kernel)) m1266

theorem m1242 : M 1242 := bwd (ev (w := 1258) (by decide) (by decide +kernel)) m1258

theorem m1238 : M 1238 := bwd (ev (w := 1242) (by decide) (by decide +kernel)) m1242

theorem m1234 : M 1234 := bwd (ev (w := 1238) (by decide) (by decide +kernel)) m1238

theorem m1218 : M 1218 := bwd (ev (w := 1234) (by decide) (by decide +kernel)) m1234

theorem m1206 : M 1206 := bwd (ev (w := 1218) (by decide) (by decide +kernel)) m1218

theorem m1190 : M 1190 := bwd (ev (w := 1206) (by decide) (by decide +kernel)) m1206

theorem m1186 : M 1186 := bwd (ev (w := 1190) (by decide) (by decide +kernel)) m1190

theorem m1178 : M 1178 := bwd (ev (w := 1186) (by decide) (by decide +kernel)) m1186

theorem m1174 : M 1174 := bwd (ev (w := 1178) (by decide) (by decide +kernel)) m1178

theorem m1166 : M 1166 := bwd (ev (w := 1174) (by decide) (by decide +kernel)) m1174

theorem m1158 : M 1158 := bwd (ev (w := 1166) (by decide) (by decide +kernel)) m1166

theorem m1154 : M 1154 := bwd (ev (w := 1158) (by decide) (by decide +kernel)) m1158

theorem m1146 : M 1146 := bwd (ev (w := 1154) (by decide) (by decide +kernel)) m1154

theorem m1142 : M 1142 := bwd (ev (w := 1146) (by decide) (by decide +kernel)) m1146

theorem m1138 : M 1138 := bwd (ev (w := 1142) (by decide) (by decide +kernel)) m1142

theorem m1130 : M 1130 := bwd (ev (w := 1138) (by decide) (by decide +kernel)) m1138

theorem m1126 : M 1126 := bwd (ev (w := 1130) (by decide) (by decide +kernel)) m1130

theorem m1110 : M 1110 := bwd (ev (w := 1126) (by decide) (by decide +kernel)) m1126

theorem m1098 : M 1098 := bwd (ev (w := 1110) (by decide) (by decide +kernel)) m1110

theorem m1094 : M 1094 := bwd (ev (w := 1098) (by decide) (by decide +kernel)) m1098

theorem m1086 : M 1086 := bwd (ev (w := 1094) (by decide) (by decide +kernel)) m1094

theorem m1082 : M 1082 := bwd (ev (w := 1086) (by decide) (by decide +kernel)) m1086

theorem m1074 : M 1074 := bwd (ev (w := 1082) (by decide) (by decide +kernel)) m1082

theorem m1050 : M 1050 := bwd (ev (w := 1074) (by decide) (by decide +kernel)) m1074

theorem m1046 : M 1046 := bwd (ev (w := 1050) (by decide) (by decide +kernel)) m1050

theorem m1042 : M 1042 := bwd (ev (w := 1046) (by decide) (by decide +kernel)) m1046

theorem m1038 : M 1038 := bwd (ev (w := 1046) (by decide) (by decide +kernel)) m1046

theorem m1030 : M 1030 := bwd (ev (w := 1038) (by decide) (by decide +kernel)) m1038

theorem m1026 : M 1026 := bwd (ev (w := 1042) (by decide) (by decide +kernel)) m1042

theorem m1024 : M 1024 := bwd (ev (w := 1035) (by decide) (by decide +kernel)) m1035

theorem m1022 : M 1022 := bwd (ev (w := 1030) (by decide) (by decide +kernel)) m1030

theorem m1018 : M 1018 := bwd (ev (w := 1022) (by decide) (by decide +kernel)) m1022

theorem m1016 : M 1016 := bwd (ev (w := 1024) (by decide) (by decide +kernel)) m1024

theorem m1014 : M 1014 := bwd (ev (w := 1026) (by decide) (by decide +kernel)) m1026

theorem m1010 : M 1010 := bwd (ev (w := 1018) (by decide) (by decide +kernel)) m1018

theorem m1008 : M 1008 := bwd (ev (w := 1038) (by decide) (by decide +kernel)) m1038

theorem m1004 : M 1004 := bwd (ev (w := 1010) (by decide) (by decide +kernel)) m1010

theorem m1002 : M 1002 := bwd (ev (w := 1010) (by decide) (by decide +kernel)) m1010

theorem m1000 : M 1000 := bwd (ev (w := 1016) (by decide) (by decide +kernel)) m1016

theorem m998 : M 998 := bwd (ev (w := 1002) (by decide) (by decide +kernel)) m1002

theorem m996 : M 996 := bwd (ev (w := 1008) (by decide) (by decide +kernel)) m1008

theorem m995 : M 995 := bwd (ev (w := 999) (by decide) (by decide +kernel)) m999

theorem m994 : M 994 := bwd (ev (w := 1002) (by decide) (by decide +kernel)) m1002

theorem m992 : M 992 := bwd (ev (w := 1004) (by decide) (by decide +kernel)) m1004

theorem m991 : M 991 := bwd (ev (w := 993) (by decide) (by decide +kernel)) m993

theorem m990 : M 990 := bwd (ev (w := 1014) (by decide) (by decide +kernel)) m1014

theorem m988 : M 988 := bwd (ev (w := 1000) (by decide) (by decide +kernel)) m1000

theorem m987 : M 987 := bwd (ev (w := 995) (by decide) (by decide +kernel)) m995

theorem m986 : M 986 := bwd (ev (w := 994) (by decide) (by decide +kernel)) m994

theorem m984 : M 984 := bwd (ev (w := 1000) (by decide) (by decide +kernel)) m1000

theorem m982 : M 982 := bwd (ev (w := 986) (by decide) (by decide +kernel)) m986

theorem m981 : M 981 := bwd (ev (w := 987) (by decide) (by decide +kernel)) m987

theorem m980 : M 980 := bwd (ev (w := 998) (by decide) (by decide +kernel)) m998

theorem m978 : M 978 := bwd (ev (w := 986) (by decide) (by decide +kernel)) m986

theorem m976 : M 976 := bwd (ev (w := 986) (by decide) (by decide +kernel)) m986

theorem m975 : M 975 := bwd (ev (w := 987) (by decide) (by decide +kernel)) m987

theorem m974 : M 974 := bwd (ev (w := 978) (by decide) (by decide +kernel)) m978

theorem m973 : M 973 := bwd (ev (w := 977) (by decide) (by decide +kernel)) m977

theorem m972 : M 972 := bwd (ev (w := 990) (by decide) (by decide +kernel)) m990

theorem m971 : M 971 := bwd (ev (w := 973) (by decide) (by decide +kernel)) m973

theorem m970 : M 970 := bwd (ev (w := 978) (by decide) (by decide +kernel)) m978

theorem m968 : M 968 := bwd (ev (w := 980) (by decide) (by decide +kernel)) m980

theorem m967 : M 967 := bwd (ev (w := 969) (by decide) (by decide +kernel)) m969

theorem m966 : M 966 := bwd (ev (w := 982) (by decide) (by decide +kernel)) m982

theorem m965 : M 965 := bwd (ev (w := 969) (by decide) (by decide +kernel)) m969

theorem m964 : M 964 := bwd (ev (w := 970) (by decide) (by decide +kernel)) m970

theorem m962 : M 962 := bwd (ev (w := 970) (by decide) (by decide +kernel)) m970

theorem m961 : M 961 := bwd (ev (w := 964) (by decide) (by decide +kernel)) m964

theorem m960 : M 960 := bwd (ev (w := 988) (by decide) (by decide +kernel)) m988

theorem m958 : M 958 := bwd (ev (w := 962) (by decide) (by decide +kernel)) m962

theorem m957 : M 957 := bwd (ev (w := 965) (by decide) (by decide +kernel)) m965

theorem m956 : M 956 := bwd (ev (w := 962) (by decide) (by decide +kernel)) m962

theorem m954 : M 954 := bwd (ev (w := 966) (by decide) (by decide +kernel)) m966

theorem m952 : M 952 := bwd (ev (w := 968) (by decide) (by decide +kernel)) m968

theorem m951 : M 951 := bwd (ev (w := 955) (by decide) (by decide +kernel)) m955

theorem m950 : M 950 := bwd (ev (w := 962) (by decide) (by decide +kernel)) m962

theorem m948 : M 948 := bwd (ev (w := 960) (by decide) (by decide +kernel)) m960

theorem m946 : M 946 := bwd (ev (w := 954) (by decide) (by decide +kernel)) m954

theorem m945 : M 945 := bwd (ev (w := 961) (by decide) (by decide +kernel)) m961

theorem m944 : M 944 := bwd (ev (w := 954) (by decide) (by decide +kernel)) m954

theorem m942 : M 942 := bwd (ev (w := 950) (by decide) (by decide +kernel)) m950

theorem m941 : M 941 := bwd (ev (w := 943) (by decide) (by decide +kernel)) m943

theorem m940 : M 940 := bwd (ev (w := 952) (by decide) (by decide +kernel)) m952

theorem m938 : M 938 := bwd (ev (w := 946) (by decide) (by decide +kernel)) m946

theorem m936 : M 936 := bwd (ev (w := 960) (by decide) (by decide +kernel)) m960

theorem m935 : M 935 := bwd (ev (w := 943) (by decide) (by decide +kernel)) m943

theorem m934 : M 934 := bwd (ev (w := 938) (by decide) (by decide +kernel)) m938

theorem m932 : M 932 := bwd (ev (w := 938) (by decide) (by decide +kernel)) m938

theorem m931 : M 931 := bwd (ev (w := 937) (by decide) (by decide +kernel)) m937

theorem m930 : M 930 := bwd (ev (w := 946) (by decide) (by decide +kernel)) m946

theorem m929 : M 929 := bwd (ev (w := 931) (by decide) (by decide +kernel)) m931

theorem m928 : M 928 := bwd (ev (w := 940) (by decide) (by decide +kernel)) m940

theorem m926 : M 926 := bwd (ev (w := 930) (by decide) (by decide +kernel)) m930

theorem m925 : M 925 := bwd (ev (w := 931) (by decide) (by decide +kernel)) m931

theorem m924 : M 924 := bwd (ev (w := 948) (by decide) (by decide +kernel)) m948

theorem m922 : M 922 := bwd (ev (w := 926) (by decide) (by decide +kernel)) m926

theorem m921 : M 921 := bwd (ev (w := 925) (by decide) (by decide +kernel)) m925

theorem m920 : M 920 := bwd (ev (w := 936) (by decide) (by decide +kernel)) m936

theorem m919 : M 919 := bwd (ev (w := 921) (by decide) (by decide +kernel)) m921

theorem m918 : M 918 := bwd (ev (w := 934) (by decide) (by decide +kernel)) m934

theorem m917 : M 917 := bwd (ev (w := 921) (by decide) (by decide +kernel)) m921

theorem m916 : M 916 := bwd (ev (w := 922) (by decide) (by decide +kernel)) m922

theorem m914 : M 914 := bwd (ev (w := 918) (by decide) (by decide +kernel)) m918

theorem m913 : M 913 := bwd (ev (w := 917) (by decide) (by decide +kernel)) m917

theorem m912 : M 912 := bwd (ev (w := 932) (by decide) (by decide +kernel)) m932

theorem m911 : M 911 := bwd (ev (w := 913) (by decide) (by decide +kernel)) m913

theorem m910 : M 910 := bwd (ev (w := 926) (by decide) (by decide +kernel)) m926

theorem m908 : M 908 := bwd (ev (w := 914) (by decide) (by decide +kernel)) m914

theorem m907 : M 907 := bwd (ev (w := 909) (by decide) (by decide +kernel)) m909

theorem m906 : M 906 := bwd (ev (w := 914) (by decide) (by decide +kernel)) m914

theorem m904 : M 904 := bwd (ev (w := 912) (by decide) (by decide +kernel)) m912

theorem m903 : M 903 := bwd (ev (w := 911) (by decide) (by decide +kernel)) m911

theorem m902 : M 902 := bwd (ev (w := 910) (by decide) (by decide +kernel)) m910

theorem m901 : M 901 := bwd (ev (w := 905) (by decide) (by decide +kernel)) m905

theorem m900 : M 900 := bwd (ev (w := 927) (by decide) (by decide +kernel)) m927

theorem m899 : M 899 := bwd (ev (w := 903) (by decide) (by decide +kernel)) m903

theorem m898 : M 898 := bwd (ev (w := 902) (by decide) (by decide +kernel)) m902

theorem m896 : M 896 := bwd (ev (w := 912) (by decide) (by decide +kernel)) m912

theorem m895 : M 895 := bwd (ev (w := 899) (by decide) (by decide +kernel)) m899

theorem m894 : M 894 := bwd (ev (w := 902) (by decide) (by decide +kernel)) m902

theorem m892 : M 892 := bwd (ev (w := 898) (by decide) (by decide +kernel)) m898

theorem m891 : M 891 := bwd (ev (w := 901) (by decide) (by decide +kernel)) m901

theorem m890 : M 890 := bwd (ev (w := 898) (by decide) (by decide +kernel)) m898

theorem m889 : M 889 := bwd (ev (w := 893) (by decide) (by decide +kernel)) m893

theorem m888 : M 888 := bwd (ev (w := 904) (by decide) (by decide +kernel)) m904

theorem m887 : M 887 := bwd (ev (w := 889) (by decide) (by decide +kernel)) m889

theorem m886 : M 886 := bwd (ev (w := 890) (by decide) (by decide +kernel)) m890

theorem m884 : M 884 := bwd (ev (w := 896) (by decide) (by decide +kernel)) m896

theorem m882 : M 882 := bwd (ev (w := 900) (by decide) (by decide +kernel)) m900

theorem m881 : M 881 := bwd (ev (w := 883) (by decide) (by decide +kernel)) m883

theorem m880 : M 880 := bwd (ev (w := 900) (by decide) (by decide +kernel)) m900

theorem m878 : M 878 := bwd (ev (w := 882) (by decide) (by decide +kernel)) m882

theorem m877 : M 877 := bwd (ev (w := 879) (by decide) (by decide +kernel)) m879

theorem m876 : M 876 := bwd (ev (w := 888) (by decide) (by decide +kernel)) m888

theorem m875 : M 875 := bwd (ev (w := 883) (by decide) (by decide +kernel)) m883

theorem m874 : M 874 := bwd (ev (w := 882) (by decide) (by decide +kernel)) m882

theorem m872 : M 872 := bwd (ev (w := 880) (by decide) (by decide +kernel)) m880

theorem m871 : M 871 := bwd (ev (w := 875) (by decide) (by decide +kernel)) m875

theorem m870 : M 870 := bwd (ev (w := 886) (by decide) (by decide +kernel)) m886

theorem m869 : M 869 := bwd (ev (w := 873) (by decide) (by decide +kernel)) m873

theorem m868 : M 868 := bwd (ev (w := 880) (by decide) (by decide +kernel)) m880

theorem m866 : M 866 := bwd (ev (w := 870) (by decide) (by decide +kernel)) m870

theorem m865 : M 865 := bwd (ev (w := 869) (by decide) (by decide +kernel)) m869

theorem m864 : M 864 := bwd (ev (w := 888) (by decide) (by decide +kernel)) m888

theorem m863 : M 863 := bwd (ev (w := 865) (by decide) (by decide +kernel)) m865

theorem m862 : M 862 := bwd (ev (w := 866) (by decide) (by decide +kernel)) m866

theorem m861 : M 861 := bwd (ev (w := 869) (by decide) (by decide +kernel)) m869

theorem m860 : M 860 := bwd (ev (w := 872) (by decide) (by decide +kernel)) m872

theorem m859 : M 859 := bwd (ev (w := 861) (by decide) (by decide +kernel)) m861

theorem m858 : M 858 := bwd (ev (w := 874) (by decide) (by decide +kernel)) m874

theorem m857 : M 857 := bwd (ev (w := 859) (by decide) (by decide +kernel)) m859

theorem m856 : M 856 := bwd (ev (w := 864) (by decide) (by decide +kernel)) m864

theorem m854 : M 854 := bwd (ev (w := 862) (by decide) (by decide +kernel)) m862

theorem m853 : M 853 := bwd (ev (w := 855) (by decide) (by decide +kernel)) m855

theorem m852 : M 852 := bwd (ev (w := 864) (by decide) (by decide +kernel)) m864

theorem m850 : M 850 := bwd (ev (w := 862) (by decide) (by decide +kernel)) m862

theorem m849 : M 849 := bwd (ev (w := 853) (by decide) (by decide +kernel)) m853

theorem m848 : M 848 := bwd (ev (w := 858) (by decide) (by decide +kernel)) m858

theorem m847 : M 847 := bwd (ev (w := 853) (by decide) (by decide +kernel)) m853

theorem m846 : M 846 := bwd (ev (w := 858) (by decide) (by decide +kernel)) m858

theorem m844 : M 844 := bwd (ev (w := 850) (by decide) (by decide +kernel)) m850

theorem m843 : M 843 := bwd (ev (w := 847) (by decide) (by decide +kernel)) m847

theorem m842 : M 842 := bwd (ev (w := 846) (by decide) (by decide +kernel)) m846

theorem m841 : M 841 := bwd (ev (w := 844) (by decide) (by decide +kernel)) m844

theorem m840 : M 840 := bwd (ev (w := 872) (by decide) (by decide +kernel)) m872

theorem m839 : M 839 := bwd (ev (w := 841) (by decide) (by decide +kernel)) m841

theorem m838 : M 838 := bwd (ev (w := 842) (by decide) (by decide +kernel)) m842

theorem m836 : M 836 := bwd (ev (w := 848) (by decide) (by decide +kernel)) m848

theorem m835 : M 835 := bwd (ev (w := 839) (by decide) (by decide +kernel)) m839

theorem m834 : M 834 := bwd (ev (w := 842) (by decide) (by decide +kernel)) m842

theorem m833 : M 833 := bwd (ev (w := 839) (by decide) (by decide +kernel)) m839

theorem m832 : M 832 := bwd (ev (w := 846) (by decide) (by decide +kernel)) m846

theorem m831 : M 831 := bwd (ev (w := 835) (by decide) (by decide +kernel)) m835

theorem m830 : M 830 := bwd (ev (w := 838) (by decide) (by decide +kernel)) m838

theorem m829 : M 829 := bwd (ev (w := 831) (by decide) (by decide +kernel)) m831

theorem m828 : M 828 := bwd (ev (w := 846) (by decide) (by decide +kernel)) m846

theorem m827 : M 827 := bwd (ev (w := 829) (by decide) (by decide +kernel)) m829

theorem m826 : M 826 := bwd (ev (w := 834) (by decide) (by decide +kernel)) m834

theorem m824 : M 824 := bwd (ev (w := 832) (by decide) (by decide +kernel)) m832

theorem m822 : M 822 := bwd (ev (w := 830) (by decide) (by decide +kernel)) m830

theorem m820 : M 820 := bwd (ev (w := 832) (by decide) (by decide +kernel)) m832

theorem m819 : M 819 := bwd (ev (w := 831) (by decide) (by decide +kernel)) m831

theorem m818 : M 818 := bwd (ev (w := 822) (by decide) (by decide +kernel)) m822

theorem m816 : M 816 := bwd (ev (w := 836) (by decide) (by decide +kernel)) m836

theorem m815 : M 815 := bwd (ev (w := 819) (by decide) (by decide +kernel)) m819

theorem m814 : M 814 := bwd (ev (w := 822) (by decide) (by decide +kernel)) m822

theorem m812 : M 812 := bwd (ev (w := 824) (by decide) (by decide +kernel)) m824

theorem m810 : M 810 := bwd (ev (w := 830) (by decide) (by decide +kernel)) m830

theorem m809 : M 809 := bwd (ev (w := 811) (by decide) (by decide +kernel)) m811

theorem m808 : M 808 := bwd (ev (w := 816) (by decide) (by decide +kernel)) m816

theorem m806 : M 806 := bwd (ev (w := 814) (by decide) (by decide +kernel)) m814

theorem m805 : M 805 := bwd (ev (w := 813) (by decide) (by decide +kernel)) m813

theorem m804 : M 804 := bwd (ev (w := 816) (by decide) (by decide +kernel)) m816

theorem m802 : M 802 := bwd (ev (w := 806) (by decide) (by decide +kernel)) m806

theorem m801 : M 801 := bwd (ev (w := 807) (by decide) (by decide +kernel)) m807

theorem m800 : M 800 := bwd (ev (w := 818) (by decide) (by decide +kernel)) m818

theorem m798 : M 798 := bwd (ev (w := 814) (by decide) (by decide +kernel)) m814

theorem m797 : M 797 := bwd (ev (w := 799) (by decide) (by decide +kernel)) m799

theorem m796 : M 796 := bwd (ev (w := 802) (by decide) (by decide +kernel)) m802

theorem m795 : M 795 := bwd (ev (w := 803) (by decide) (by decide +kernel)) m803

theorem m794 : M 794 := bwd (ev (w := 798) (by decide) (by decide +kernel)) m798

theorem m793 : M 793 := bwd (ev (w := 797) (by decide) (by decide +kernel)) m797

theorem m792 : M 792 := bwd (ev (w := 816) (by decide) (by decide +kernel)) m816

theorem m791 : M 791 := bwd (ev (w := 795) (by decide) (by decide +kernel)) m795

theorem m790 : M 790 := bwd (ev (w := 798) (by decide) (by decide +kernel)) m798

theorem m789 : M 789 := bwd (ev (w := 793) (by decide) (by decide +kernel)) m793

theorem m788 : M 788 := bwd (ev (w := 794) (by decide) (by decide +kernel)) m794

theorem m787 : M 787 := bwd (ev (w := 789) (by decide) (by decide +kernel)) m789

theorem m786 : M 786 := bwd (ev (w := 794) (by decide) (by decide +kernel)) m794

theorem m785 : M 785 := bwd (ev (w := 789) (by decide) (by decide +kernel)) m789

theorem m783 : M 783 := bwd (ev (w := 791) (by decide) (by decide +kernel)) m791

theorem m782 : M 782 := bwd (ev (w := 790) (by decide) (by decide +kernel)) m790

theorem m781 : M 781 := bwd (ev (w := 785) (by decide) (by decide +kernel)) m785

theorem m780 : M 780 := bwd (ev (w := 804) (by decide) (by decide +kernel)) m804

theorem m779 : M 779 := bwd (ev (w := 783) (by decide) (by decide +kernel)) m783

theorem m778 : M 778 := bwd (ev (w := 782) (by decide) (by decide +kernel)) m782

theorem m777 : M 777 := bwd (ev (w := 785) (by decide) (by decide +kernel)) m785

theorem m775 : M 775 := bwd (ev (w := 781) (by decide) (by decide +kernel)) m781

theorem m774 : M 774 := bwd (ev (w := 786) (by decide) (by decide +kernel)) m786

theorem m773 : M 773 := bwd (ev (w := 775) (by decide) (by decide +kernel)) m775

theorem m772 : M 772 := bwd (ev (w := 778) (by decide) (by decide +kernel)) m778

theorem m771 : M 771 := bwd (ev (w := 775) (by decide) (by decide +kernel)) m775

theorem m770 : M 770 := bwd (ev (w := 786) (by decide) (by decide +kernel)) m786

theorem m769 : M 769 := bwd (ev (w := 771) (by decide) (by decide +kernel)) m771

theorem m768 : M 768 := bwd (ev (w := 786) (by decide) (by decide +kernel)) m786

theorem m767 : M 767 := bwd (ev (w := 771) (by decide) (by decide +kernel)) m771

theorem m766 : M 766 := bwd (ev (w := 770) (by decide) (by decide +kernel)) m770

theorem m765 : M 765 := bwd (ev (w := 777) (by decide) (by decide +kernel)) m777

theorem m764 : M 764 := bwd (ev (w := 770) (by decide) (by decide +kernel)) m770

theorem m763 : M 763 := bwd (ev (w := 767) (by decide) (by decide +kernel)) m767

theorem m762 : M 762 := bwd (ev (w := 770) (by decide) (by decide +kernel)) m770

theorem m761 : M 761 := bwd (ev (w := 763) (by decide) (by decide +kernel)) m763

theorem m759 : M 759 := bwd (ev (w := 767) (by decide) (by decide +kernel)) m767

theorem m758 : M 758 := bwd (ev (w := 762) (by decide) (by decide +kernel)) m762

theorem m757 : M 757 := bwd (ev (w := 759) (by decide) (by decide +kernel)) m759

theorem m756 : M 756 := bwd (ev (w := 780) (by decide) (by decide +kernel)) m780

theorem m755 : M 755 := bwd (ev (w := 759) (by decide) (by decide +kernel)) m759

theorem m754 : M 754 := bwd (ev (w := 762) (by decide) (by decide +kernel)) m762

theorem m753 : M 753 := bwd (ev (w := 757) (by decide) (by decide +kernel)) m757

theorem m752 : M 752 := bwd (ev (w := 762) (by decide) (by decide +kernel)) m762

theorem m751 : M 751 := bwd (ev (w := 753) (by decide) (by decide +kernel)) m753

theorem m750 : M 750 := bwd (ev (w := 766) (by decide) (by decide +kernel)) m766

theorem m749 : M 749 := bwd (ev (w := 753) (by decide) (by decide +kernel)) m753

theorem m748 : M 748 := bwd (ev (w := 760) (by decide) (by decide +kernel)) m760

theorem m747 : M 747 := bwd (ev (w := 753) (by decide) (by decide +kernel)) m753

theorem m746 : M 746 := bwd (ev (w := 750) (by decide) (by decide +kernel)) m750

theorem m745 : M 745 := bwd (ev (w := 749) (by decide) (by decide +kernel)) m749

theorem m743 : M 743 := bwd (ev (w := 745) (by decide) (by decide +kernel)) m745

theorem m742 : M 742 := bwd (ev (w := 750) (by decide) (by decide +kernel)) m750

theorem m741 : M 741 := bwd (ev (w := 749) (by decide) (by decide +kernel)) m749

theorem m740 : M 740 := bwd (ev (w := 752) (by decide) (by decide +kernel)) m752

theorem m739 : M 739 := bwd (ev (w := 741) (by decide) (by decide +kernel)) m741

theorem m738 : M 738 := bwd (ev (w := 750) (by decide) (by decide +kernel)) m750

theorem m737 : M 737 := bwd (ev (w := 741) (by decide) (by decide +kernel)) m741

theorem m736 : M 736 := bwd (ev (w := 748) (by decide) (by decide +kernel)) m748

theorem m735 : M 735 := bwd (ev (w := 747) (by decide) (by decide +kernel)) m747

theorem m734 : M 734 := bwd (ev (w := 738) (by decide) (by decide +kernel)) m738

theorem m733 : M 733 := bwd (ev (w := 735) (by decide) (by decide +kernel)) m735

theorem m732 : M 732 := bwd (ev (w := 744) (by decide) (by decide +kernel)) m744

theorem m731 : M 731 := bwd (ev (w := 735) (by decide) (by decide +kernel)) m735

theorem m730 : M 730 := bwd (ev (w := 738) (by decide) (by decide +kernel)) m738

theorem m729 : M 729 := bwd (ev (w := 736) (by decide) (by decide +kernel)) m736

theorem m727 : M 727 := bwd (ev (w := 729) (by decide) (by decide +kernel)) m729

theorem m726 : M 726 := bwd (ev (w := 738) (by decide) (by decide +kernel)) m738

theorem m725 : M 725 := bwd (ev (w := 731) (by decide) (by decide +kernel)) m731

theorem m724 : M 724 := bwd (ev (w := 730) (by decide) (by decide +kernel)) m730

theorem m723 : M 723 := bwd (ev (w := 727) (by decide) (by decide +kernel)) m727

theorem m721 : M 721 := bwd (ev (w := 725) (by decide) (by decide +kernel)) m725

theorem m720 : M 720 := bwd (ev (w := 750) (by decide) (by decide +kernel)) m750

theorem m719 : M 719 := bwd (ev (w := 721) (by decide) (by decide +kernel)) m721

theorem m717 : M 717 := bwd (ev (w := 721) (by decide) (by decide +kernel)) m721

theorem m716 : M 716 := bwd (ev (w := 722) (by decide) (by decide +kernel)) m722

theorem m715 : M 715 := bwd (ev (w := 723) (by decide) (by decide +kernel)) m723

theorem m714 : M 714 := bwd (ev (w := 730) (by decide) (by decide +kernel)) m730

theorem m713 : M 713 := bwd (ev (w := 717) (by decide) (by decide +kernel)) m717

theorem m712 : M 712 := bwd (ev (w := 720) (by decide) (by decide +kernel)) m720

theorem m711 : M 711 := bwd (ev (w := 717) (by decide) (by decide +kernel)) m717

theorem m710 : M 710 := bwd (ev (w := 718) (by decide) (by decide +kernel)) m718

theorem m709 : M 709 := bwd (ev (w := 711) (by decide) (by decide +kernel)) m711

theorem m708 : M 708 := bwd (ev (w := 720) (by decide) (by decide +kernel)) m720

theorem m707 : M 707 := bwd (ev (w := 711) (by decide) (by decide +kernel)) m711

theorem m706 : M 706 := bwd (ev (w := 710) (by decide) (by decide +kernel)) m710

theorem m705 : M 705 := bwd (ev (w := 713) (by decide) (by decide +kernel)) m713

theorem m704 : M 704 := bwd (ev (w := 718) (by decide) (by decide +kernel)) m718

theorem m703 : M 703 := bwd (ev (w := 707) (by decide) (by decide +kernel)) m707

theorem m701 : M 701 := bwd (ev (w := 703) (by decide) (by decide +kernel)) m703

theorem m700 : M 700 := bwd (ev (w := 718) (by decide) (by decide +kernel)) m718

theorem m699 : M 699 := bwd (ev (w := 703) (by decide) (by decide +kernel)) m703

theorem m697 : M 697 := bwd (ev (w := 701) (by decide) (by decide +kernel)) m701

theorem m696 : M 696 := bwd (ev (w := 712) (by decide) (by decide +kernel)) m712

theorem m695 : M 695 := bwd (ev (w := 699) (by decide) (by decide +kernel)) m699

theorem m693 : M 693 := bwd (ev (w := 705) (by decide) (by decide +kernel)) m705

theorem m692 : M 692 := bwd (ev (w := 698) (by decide) (by decide +kernel)) m698

theorem m691 : M 691 := bwd (ev (w := 693) (by decide) (by decide +kernel)) m693

theorem m690 : M 690 := bwd (ev (w := 706) (by decide) (by decide +kernel)) m706

theorem m689 : M 689 := bwd (ev (w := 693) (by decide) (by decide +kernel)) m693

theorem m688 : M 688 := bwd (ev (w := 698) (by decide) (by decide +kernel)) m698

theorem m687 : M 687 := bwd (ev (w := 691) (by decide) (by decide +kernel)) m691

theorem m685 : M 685 := bwd (ev (w := 689) (by decide) (by decide +kernel)) m689

theorem m684 : M 684 := bwd (ev (w := 702) (by decide) (by decide +kernel)) m702

theorem m683 : M 683 := bwd (ev (w := 685) (by decide) (by decide +kernel)) m685

theorem m682 : M 682 := bwd (ev (w := 690) (by decide) (by decide +kernel)) m690

theorem m681 : M 681 := bwd (ev (w := 685) (by decide) (by decide +kernel)) m685

theorem m680 : M 680 := bwd (ev (w := 696) (by decide) (by decide +kernel)) m696

theorem m679 : M 679 := bwd (ev (w := 683) (by decide) (by decide +kernel)) m683

theorem m677 : M 677 := bwd (ev (w := 679) (by decide) (by decide +kernel)) m679

theorem m676 : M 676 := bwd (ev (w := 685) (by decide) (by decide +kernel)) m685

theorem m675 : M 675 := bwd (ev (w := 687) (by decide) (by decide +kernel)) m687

theorem m674 : M 674 := bwd (ev (w := 678) (by decide) (by decide +kernel)) m678

theorem m673 : M 673 := bwd (ev (w := 675) (by decide) (by decide +kernel)) m675

theorem m672 : M 672 := bwd (ev (w := 696) (by decide) (by decide +kernel)) m696

theorem m671 : M 671 := bwd (ev (w := 675) (by decide) (by decide +kernel)) m675

theorem m670 : M 670 := bwd (ev (w := 678) (by decide) (by decide +kernel)) m678

theorem m669 : M 669 := bwd (ev (w := 673) (by decide) (by decide +kernel)) m673

theorem m668 : M 668 := bwd (ev (w := 674) (by decide) (by decide +kernel)) m674

theorem m667 : M 667 := bwd (ev (w := 671) (by decide) (by decide +kernel)) m671

theorem m665 : M 665 := bwd (ev (w := 673) (by decide) (by decide +kernel)) m673

theorem m664 : M 664 := bwd (ev (w := 672) (by decide) (by decide +kernel)) m672

theorem m663 : M 663 := bwd (ev (w := 671) (by decide) (by decide +kernel)) m671

theorem m661 : M 661 := bwd (ev (w := 663) (by decide) (by decide +kernel)) m663

theorem m660 : M 660 := bwd (ev (w := 684) (by decide) (by decide +kernel)) m684

theorem m659 : M 659 := bwd (ev (w := 661) (by decide) (by decide +kernel)) m661

theorem m658 : M 658 := bwd (ev (w := 666) (by decide) (by decide +kernel)) m666

theorem m657 : M 657 := bwd (ev (w := 663) (by decide) (by decide +kernel)) m663

theorem m656 : M 656 := bwd (ev (w := 666) (by decide) (by decide +kernel)) m666

theorem m655 : M 655 := bwd (ev (w := 659) (by decide) (by decide +kernel)) m659

theorem m653 : M 653 := bwd (ev (w := 655) (by decide) (by decide +kernel)) m655

theorem m652 : M 652 := bwd (ev (w := 658) (by decide) (by decide +kernel)) m658

theorem m651 : M 651 := bwd (ev (w := 659) (by decide) (by decide +kernel)) m659

theorem m650 : M 650 := bwd (ev (w := 662) (by decide) (by decide +kernel)) m662

theorem m649 : M 649 := bwd (ev (w := 653) (by decide) (by decide +kernel)) m653

theorem m648 : M 648 := bwd (ev (w := 668) (by decide) (by decide +kernel)) m668

theorem m647 : M 647 := bwd (ev (w := 649) (by decide) (by decide +kernel)) m649

theorem m646 : M 646 := bwd (ev (w := 654) (by decide) (by decide +kernel)) m654

theorem m645 : M 645 := bwd (ev (w := 653) (by decide) (by decide +kernel)) m653

theorem m644 : M 644 := bwd (ev (w := 656) (by decide) (by decide +kernel)) m656

theorem m643 : M 643 := bwd (ev (w := 645) (by decide) (by decide +kernel)) m645

theorem m642 : M 642 := bwd (ev (w := 650) (by decide) (by decide +kernel)) m650

theorem m641 : M 641 := bwd (ev (w := 643) (by decide) (by decide +kernel)) m643

theorem m640 : M 640 := bwd (ev (w := 656) (by decide) (by decide +kernel)) m656

theorem m639 : M 639 := bwd (ev (w := 645) (by decide) (by decide +kernel)) m645

theorem m638 : M 638 := bwd (ev (w := 646) (by decide) (by decide +kernel)) m646

theorem m637 : M 637 := bwd (ev (w := 643) (by decide) (by decide +kernel)) m643

theorem m636 : M 636 := bwd (ev (w := 648) (by decide) (by decide +kernel)) m648

theorem m635 : M 635 := bwd (ev (w := 639) (by decide) (by decide +kernel)) m639

theorem m634 : M 634 := bwd (ev (w := 638) (by decide) (by decide +kernel)) m638

theorem m633 : M 633 := bwd (ev (w := 637) (by decide) (by decide +kernel)) m637

theorem m632 : M 632 := bwd (ev (w := 640) (by decide) (by decide +kernel)) m640

theorem m631 : M 631 := bwd (ev (w := 633) (by decide) (by decide +kernel)) m633

theorem m629 : M 629 := bwd (ev (w := 633) (by decide) (by decide +kernel)) m633

theorem m628 : M 628 := bwd (ev (w := 634) (by decide) (by decide +kernel)) m634

theorem m627 : M 627 := bwd (ev (w := 635) (by decide) (by decide +kernel)) m635

theorem m625 : M 625 := bwd (ev (w := 630) (by decide) (by decide +kernel)) m630

theorem m624 : M 624 := bwd (ev (w := 644) (by decide) (by decide +kernel)) m644

theorem m623 : M 623 := bwd (ev (w := 627) (by decide) (by decide +kernel)) m627

theorem m622 : M 622 := bwd (ev (w := 626) (by decide) (by decide +kernel)) m626

theorem m621 : M 621 := bwd (ev (w := 629) (by decide) (by decide +kernel)) m629

theorem m620 : M 620 := bwd (ev (w := 632) (by decide) (by decide +kernel)) m632

theorem m619 : M 619 := bwd (ev (w := 621) (by decide) (by decide +kernel)) m621

theorem m617 : M 617 := bwd (ev (w := 619) (by decide) (by decide +kernel)) m619

theorem m616 : M 616 := bwd (ev (w := 632) (by decide) (by decide +kernel)) m632

theorem m615 : M 615 := bwd (ev (w := 623) (by decide) (by decide +kernel)) m623

theorem m613 : M 613 := bwd (ev (w := 615) (by decide) (by decide +kernel)) m615

theorem m612 : M 612 := bwd (ev (w := 630) (by decide) (by decide +kernel)) m630

theorem m611 : M 611 := bwd (ev (w := 615) (by decide) (by decide +kernel)) m615

theorem m610 : M 610 := bwd (ev (w := 618) (by decide) (by decide +kernel)) m618

theorem m609 : M 609 := bwd (ev (w := 617) (by decide) (by decide +kernel)) m617

theorem m608 : M 608 := bwd (ev (w := 620) (by decide) (by decide +kernel)) m620

theorem m607 : M 607 := bwd (ev (w := 609) (by decide) (by decide +kernel)) m609

theorem m605 : M 605 := bwd (ev (w := 611) (by decide) (by decide +kernel)) m611

theorem m604 : M 604 := bwd (ev (w := 610) (by decide) (by decide +kernel)) m610

theorem m603 : M 603 := bwd (ev (w := 609) (by decide) (by decide +kernel)) m609

theorem m602 : M 602 := bwd (ev (w := 610) (by decide) (by decide +kernel)) m610

theorem m601 : M 601 := bwd (ev (w := 603) (by decide) (by decide +kernel)) m603

theorem m600 : M 600 := bwd (ev (w := 624) (by decide) (by decide +kernel)) m624

theorem m599 : M 599 := bwd (ev (w := 601) (by decide) (by decide +kernel)) m601

theorem m597 : M 597 := bwd (ev (w := 601) (by decide) (by decide +kernel)) m601

theorem m596 : M 596 := bwd (ev (w := 602) (by decide) (by decide +kernel)) m602

theorem m595 : M 595 := bwd (ev (w := 603) (by decide) (by decide +kernel)) m603

theorem m594 : M 594 := bwd (ev (w := 610) (by decide) (by decide +kernel)) m610

theorem m593 : M 593 := bwd (ev (w := 595) (by decide) (by decide +kernel)) m595

theorem m592 : M 592 := bwd (ev (w := 602) (by decide) (by decide +kernel)) m602

theorem m591 : M 591 := bwd (ev (w := 595) (by decide) (by decide +kernel)) m595

theorem m589 : M 589 := bwd (ev (w := 593) (by decide) (by decide +kernel)) m593

theorem m588 : M 588 := bwd (ev (w := 606) (by decide) (by decide +kernel)) m606

theorem m587 : M 587 := bwd (ev (w := 589) (by decide) (by decide +kernel)) m589

theorem m585 : M 585 := bwd (ev (w := 597) (by decide) (by decide +kernel)) m597

theorem m584 : M 584 := bwd (ev (w := 592) (by decide) (by decide +kernel)) m592

theorem m583 : M 583 := bwd (ev (w := 587) (by decide) (by decide +kernel)) m587

theorem m582 : M 582 := bwd (ev (w := 590) (by decide) (by decide +kernel)) m590

theorem m581 : M 581 := bwd (ev (w := 585) (by decide) (by decide +kernel)) m585

theorem m580 : M 580 := bwd (ev (w := 592) (by decide) (by decide +kernel)) m592

theorem m579 : M 579 := bwd (ev (w := 583) (by decide) (by decide +kernel)) m583

theorem m578 : M 578 := bwd (ev (w := 584) (by decide) (by decide +kernel)) m584

theorem m577 : M 577 := bwd (ev (w := 579) (by decide) (by decide +kernel)) m579

theorem m576 : M 576 := bwd (ev (w := 597) (by decide) (by decide +kernel)) m597

theorem m575 : M 575 := bwd (ev (w := 581) (by decide) (by decide +kernel)) m581

theorem m574 : M 574 := bwd (ev (w := 582) (by decide) (by decide +kernel)) m582

theorem m573 : M 573 := bwd (ev (w := 577) (by decide) (by decide +kernel)) m577

theorem m572 : M 572 := bwd (ev (w := 584) (by decide) (by decide +kernel)) m584

theorem m571 : M 571 := bwd (ev (w := 573) (by decide) (by decide +kernel)) m573

theorem m569 : M 569 := bwd (ev (w := 571) (by decide) (by decide +kernel)) m571

theorem m568 : M 568 := bwd (ev (w := 576) (by decide) (by decide +kernel)) m576

theorem m567 : M 567 := bwd (ev (w := 577) (by decide) (by decide +kernel)) m577

theorem m565 : M 565 := bwd (ev (w := 569) (by decide) (by decide +kernel)) m569

theorem m564 : M 564 := bwd (ev (w := 576) (by decide) (by decide +kernel)) m576

theorem m563 : M 563 := bwd (ev (w := 565) (by decide) (by decide +kernel)) m565

theorem m561 : M 561 := bwd (ev (w := 569) (by decide) (by decide +kernel)) m569

theorem m560 : M 560 := bwd (ev (w := 580) (by decide) (by decide +kernel)) m580

theorem m559 : M 559 := bwd (ev (w := 563) (by decide) (by decide +kernel)) m563

theorem m558 : M 558 := bwd (ev (w := 570) (by decide) (by decide +kernel)) m570

theorem m557 : M 557 := bwd (ev (w := 559) (by decide) (by decide +kernel)) m559

theorem m556 : M 556 := bwd (ev (w := 562) (by decide) (by decide +kernel)) m562

theorem m555 : M 555 := bwd (ev (w := 563) (by decide) (by decide +kernel)) m563

theorem m554 : M 554 := bwd (ev (w := 558) (by decide) (by decide +kernel)) m558

theorem m553 : M 553 := bwd (ev (w := 557) (by decide) (by decide +kernel)) m557

theorem m552 : M 552 := bwd (ev (w := 568) (by decide) (by decide +kernel)) m568

theorem m551 : M 551 := bwd (ev (w := 555) (by decide) (by decide +kernel)) m555

theorem m550 : M 550 := bwd (ev (w := 562) (by decide) (by decide +kernel)) m562

theorem m549 : M 549 := bwd (ev (w := 555) (by decide) (by decide +kernel)) m555

theorem m548 : M 548 := bwd (ev (w := 554) (by decide) (by decide +kernel)) m554

theorem m547 : M 547 := bwd (ev (w := 549) (by decide) (by decide +kernel)) m549

theorem m545 : M 545 := bwd (ev (w := 549) (by decide) (by decide +kernel)) m549

theorem m544 : M 544 := bwd (ev (w := 556) (by decide) (by decide +kernel)) m556

theorem m543 : M 543 := bwd (ev (w := 547) (by decide) (by decide +kernel)) m547

theorem m541 : M 541 := bwd (ev (w := 543) (by decide) (by decide +kernel)) m543

theorem m540 : M 540 := bwd (ev (w := 564) (by decide) (by decide +kernel)) m564

theorem m539 : M 539 := bwd (ev (w := 545) (by decide) (by decide +kernel)) m545

theorem m537 : M 537 := bwd (ev (w := 541) (by decide) (by decide +kernel)) m541

theorem m536 : M 536 := bwd (ev (w := 544) (by decide) (by decide +kernel)) m544

theorem m535 : M 535 := bwd (ev (w := 539) (by decide) (by decide +kernel)) m539

theorem m534 : M 534 := bwd (ev (w := 542) (by decide) (by decide +kernel)) m542

theorem m533 : M 533 := bwd (ev (w := 537) (by decide) (by decide +kernel)) m537

theorem m532 : M 532 := bwd (ev (w := 544) (by decide) (by decide +kernel)) m544

theorem m531 : M 531 := bwd (ev (w := 537) (by decide) (by decide +kernel)) m537

theorem m529 : M 529 := bwd (ev (w := 532) (by decide) (by decide +kernel)) m532

theorem m528 : M 528 := bwd (ev (w := 548) (by decide) (by decide +kernel)) m548

theorem m527 : M 527 := bwd (ev (w := 531) (by decide) (by decide +kernel)) m531

theorem m525 : M 525 := bwd (ev (w := 537) (by decide) (by decide +kernel)) m537

theorem m524 : M 524 := bwd (ev (w := 530) (by decide) (by decide +kernel)) m530

theorem m523 : M 523 := bwd (ev (w := 525) (by decide) (by decide +kernel)) m525

theorem m522 : M 522 := bwd (ev (w := 534) (by decide) (by decide +kernel)) m534

theorem m521 : M 521 := bwd (ev (w := 523) (by decide) (by decide +kernel)) m523

theorem m520 : M 520 := bwd (ev (w := 536) (by decide) (by decide +kernel)) m536

theorem m519 : M 519 := bwd (ev (w := 523) (by decide) (by decide +kernel)) m523

theorem m517 : M 517 := bwd (ev (w := 521) (by decide) (by decide +kernel)) m521

theorem m516 : M 516 := bwd (ev (w := 528) (by decide) (by decide +kernel)) m528

theorem m515 : M 515 := bwd (ev (w := 519) (by decide) (by decide +kernel)) m519

theorem m513 : M 513 := bwd (ev (w := 521) (by decide) (by decide +kernel)) m521

theorem m512 : M 512 := bwd (ev (w := 522) (by decide) (by decide +kernel)) m522

theorem m511 : M 511 := bwd (ev (w := 515) (by decide) (by decide +kernel)) m515

theorem m510 : M 510 := bwd (ev (w := 526) (by decide) (by decide +kernel)) m526

theorem m509 : M 509 := bwd (ev (w := 511) (by decide) (by decide +kernel)) m511

theorem m508 : M 508 := bwd (ev (w := 514) (by decide) (by decide +kernel)) m514

theorem m507 : M 507 := bwd (ev (w := 513) (by decide) (by decide +kernel)) m513

theorem m505 : M 505 := bwd (ev (w := 509) (by decide) (by decide +kernel)) m509

theorem m504 : M 504 := bwd (ev (w := 528) (by decide) (by decide +kernel)) m528

theorem m503 : M 503 := bwd (ev (w := 505) (by decide) (by decide +kernel)) m505

theorem m502 : M 502 := bwd (ev (w := 506) (by decide) (by decide +kernel)) m506

theorem m501 : M 501 := bwd (ev (w := 505) (by decide) (by decide +kernel)) m505

theorem m500 : M 500 := bwd (ev (w := 512) (by decide) (by decide +kernel)) m512

theorem m499 : M 499 := bwd (ev (w := 501) (by decide) (by decide +kernel)) m501

theorem m497 : M 497 := bwd (ev (w := 501) (by decide) (by decide +kernel)) m501

theorem m496 : M 496 := bwd (ev (w := 506) (by decide) (by decide +kernel)) m506

theorem m495 : M 495 := bwd (ev (w := 507) (by decide) (by decide +kernel)) m507

theorem m494 : M 494 := bwd (ev (w := 502) (by decide) (by decide +kernel)) m502

theorem m493 : M 493 := bwd (ev (w := 497) (by decide) (by decide +kernel)) m497

theorem m492 : M 492 := bwd (ev (w := 504) (by decide) (by decide +kernel)) m504

theorem m491 : M 491 := bwd (ev (w := 493) (by decide) (by decide +kernel)) m493

theorem m490 : M 490 := bwd (ev (w := 502) (by decide) (by decide +kernel)) m502

theorem m489 : M 489 := bwd (ev (w := 493) (by decide) (by decide +kernel)) m493

theorem m488 : M 488 := bwd (ev (w := 496) (by decide) (by decide +kernel)) m496

theorem m487 : M 487 := bwd (ev (w := 489) (by decide) (by decide +kernel)) m489

theorem m485 : M 485 := bwd (ev (w := 489) (by decide) (by decide +kernel)) m489

theorem m484 : M 484 := bwd (ev (w := 493) (by decide) (by decide +kernel)) m493

theorem m483 : M 483 := bwd (ev (w := 491) (by decide) (by decide +kernel)) m491

theorem m482 : M 482 := bwd (ev (w := 486) (by decide) (by decide +kernel)) m486

theorem m481 : M 481 := bwd (ev (w := 485) (by decide) (by decide +kernel)) m485

theorem m480 : M 480 := bwd (ev (w := 504) (by decide) (by decide +kernel)) m504

theorem m479 : M 479 := bwd (ev (w := 481) (by decide) (by decide +kernel)) m481

theorem m478 : M 478 := bwd (ev (w := 482) (by decide) (by decide +kernel)) m482

theorem m477 : M 477 := bwd (ev (w := 483) (by decide) (by decide +kernel)) m483

theorem m476 : M 476 := bwd (ev (w := 488) (by decide) (by decide +kernel)) m488

theorem m475 : M 475 := bwd (ev (w := 481) (by decide) (by decide +kernel)) m481

theorem m474 : M 474 := bwd (ev (w := 482) (by decide) (by decide +kernel)) m482

theorem m473 : M 473 := bwd (ev (w := 477) (by decide) (by decide +kernel)) m477

theorem m472 : M 472 := bwd (ev (w := 480) (by decide) (by decide +kernel)) m480

theorem m471 : M 471 := bwd (ev (w := 475) (by decide) (by decide +kernel)) m475

theorem m470 : M 470 := bwd (ev (w := 478) (by decide) (by decide +kernel)) m478

theorem m469 : M 469 := bwd (ev (w := 473) (by decide) (by decide +kernel)) m473

theorem m467 : M 467 := bwd (ev (w := 469) (by decide) (by decide +kernel)) m469

theorem m466 : M 466 := bwd (ev (w := 470) (by decide) (by decide +kernel)) m470

theorem m465 : M 465 := bwd (ev (w := 473) (by decide) (by decide +kernel)) m473

theorem m464 : M 464 := bwd (ev (w := 474) (by decide) (by decide +kernel)) m474

theorem m463 : M 463 := bwd (ev (w := 465) (by decide) (by decide +kernel)) m465

theorem m462 : M 462 := bwd (ev (w := 478) (by decide) (by decide +kernel)) m478

theorem m461 : M 461 := bwd (ev (w := 463) (by decide) (by decide +kernel)) m463

theorem m460 : M 460 := bwd (ev (w := 472) (by decide) (by decide +kernel)) m472

theorem m459 : M 459 := bwd (ev (w := 467) (by decide) (by decide +kernel)) m467

theorem m458 : M 458 := bwd (ev (w := 462) (by decide) (by decide +kernel)) m462

theorem m457 : M 457 := bwd (ev (w := 459) (by decide) (by decide +kernel)) m459

theorem m456 : M 456 := bwd (ev (w := 472) (by decide) (by decide +kernel)) m472

theorem m455 : M 455 := bwd (ev (w := 463) (by decide) (by decide +kernel)) m463

theorem m454 : M 454 := bwd (ev (w := 458) (by decide) (by decide +kernel)) m458

theorem m453 : M 453 := bwd (ev (w := 457) (by decide) (by decide +kernel)) m457

theorem m452 : M 452 := bwd (ev (w := 458) (by decide) (by decide +kernel)) m458

theorem m451 : M 451 := bwd (ev (w := 455) (by decide) (by decide +kernel)) m455

theorem m449 : M 449 := bwd (ev (w := 451) (by decide) (by decide +kernel)) m451

theorem m448 : M 448 := bwd (ev (w := 462) (by decide) (by decide +kernel)) m462

theorem m447 : M 447 := bwd (ev (w := 451) (by decide) (by decide +kernel)) m451

theorem m446 : M 446 := bwd (ev (w := 450) (by decide) (by decide +kernel)) m450

theorem m445 : M 445 := bwd (ev (w := 449) (by decide) (by decide +kernel)) m449

theorem m444 : M 444 := bwd (ev (w := 456) (by decide) (by decide +kernel)) m456

theorem m443 : M 443 := bwd (ev (w := 445) (by decide) (by decide +kernel)) m445

theorem m441 : M 441 := bwd (ev (w := 450) (by decide) (by decide +kernel)) m450

theorem m440 : M 440 := bwd (ev (w := 456) (by decide) (by decide +kernel)) m456

theorem m439 : M 439 := bwd (ev (w := 441) (by decide) (by decide +kernel)) m441

theorem m438 : M 438 := bwd (ev (w := 446) (by decide) (by decide +kernel)) m446

theorem m437 : M 437 := bwd (ev (w := 441) (by decide) (by decide +kernel)) m441

theorem m436 : M 436 := bwd (ev (w := 442) (by decide) (by decide +kernel)) m442

theorem m435 : M 435 := bwd (ev (w := 443) (by decide) (by decide +kernel)) m443

theorem m433 : M 433 := bwd (ev (w := 435) (by decide) (by decide +kernel)) m435

theorem m432 : M 432 := bwd (ev (w := 452) (by decide) (by decide +kernel)) m452

theorem m431 : M 431 := bwd (ev (w := 433) (by decide) (by decide +kernel)) m433

theorem m430 : M 430 := bwd (ev (w := 438) (by decide) (by decide +kernel)) m438

theorem m429 : M 429 := bwd (ev (w := 437) (by decide) (by decide +kernel)) m437

theorem m428 : M 428 := bwd (ev (w := 434) (by decide) (by decide +kernel)) m434

theorem m427 : M 427 := bwd (ev (w := 431) (by decide) (by decide +kernel)) m431

theorem m425 : M 425 := bwd (ev (w := 431) (by decide) (by decide +kernel)) m431

theorem m424 : M 424 := bwd (ev (w := 432) (by decide) (by decide +kernel)) m432

theorem m423 : M 423 := bwd (ev (w := 429) (by decide) (by decide +kernel)) m429

theorem m422 : M 422 := bwd (ev (w := 426) (by decide) (by decide +kernel)) m426

theorem m421 : M 421 := bwd (ev (w := 423) (by decide) (by decide +kernel)) m423

theorem m420 : M 420 := bwd (ev (w := 444) (by decide) (by decide +kernel)) m444

theorem m419 : M 419 := bwd (ev (w := 421) (by decide) (by decide +kernel)) m421

theorem m418 : M 418 := bwd (ev (w := 426) (by decide) (by decide +kernel)) m426

theorem m417 : M 417 := bwd (ev (w := 421) (by decide) (by decide +kernel)) m421

theorem m416 : M 416 := bwd (ev (w := 428) (by decide) (by decide +kernel)) m428

theorem m415 : M 415 := bwd (ev (w := 419) (by decide) (by decide +kernel)) m419

theorem m413 : M 413 := bwd (ev (w := 417) (by decide) (by decide +kernel)) m417

theorem m412 : M 412 := bwd (ev (w := 418) (by decide) (by decide +kernel)) m418

theorem m411 : M 411 := bwd (ev (w := 415) (by decide) (by decide +kernel)) m415

theorem m410 : M 410 := bwd (ev (w := 418) (by decide) (by decide +kernel)) m418

theorem m409 : M 409 := bwd (ev (w := 411) (by decide) (by decide +kernel)) m411

theorem m408 : M 408 := bwd (ev (w := 424) (by decide) (by decide +kernel)) m424

theorem m407 : M 407 := bwd (ev (w := 411) (by decide) (by decide +kernel)) m411

theorem m405 : M 405 := bwd (ev (w := 415) (by decide) (by decide +kernel)) m415

theorem m404 : M 404 := bwd (ev (w := 410) (by decide) (by decide +kernel)) m410

theorem m403 : M 403 := bwd (ev (w := 407) (by decide) (by decide +kernel)) m407

theorem m402 : M 402 := bwd (ev (w := 410) (by decide) (by decide +kernel)) m410

theorem m401 : M 401 := bwd (ev (w := 403) (by decide) (by decide +kernel)) m403

theorem m400 : M 400 := bwd (ev (w := 415) (by decide) (by decide +kernel)) m415

theorem m399 : M 399 := bwd (ev (w := 407) (by decide) (by decide +kernel)) m407

theorem m398 : M 398 := bwd (ev (w := 402) (by decide) (by decide +kernel)) m402

theorem m397 : M 397 := bwd (ev (w := 399) (by decide) (by decide +kernel)) m399

theorem m396 : M 396 := bwd (ev (w := 414) (by decide) (by decide +kernel)) m414

theorem m395 : M 395 := bwd (ev (w := 399) (by decide) (by decide +kernel)) m399

theorem m394 : M 394 := bwd (ev (w := 398) (by decide) (by decide +kernel)) m398

theorem m393 : M 393 := bwd (ev (w := 397) (by decide) (by decide +kernel)) m397

theorem m392 : M 392 := bwd (ev (w := 404) (by decide) (by decide +kernel)) m404

theorem m391 : M 391 := bwd (ev (w := 395) (by decide) (by decide +kernel)) m395

theorem m389 : M 389 := bwd (ev (w := 391) (by decide) (by decide +kernel)) m391

theorem m388 : M 388 := bwd (ev (w := 394) (by decide) (by decide +kernel)) m394

theorem m387 : M 387 := bwd (ev (w := 393) (by decide) (by decide +kernel)) m393

theorem m385 : M 385 := bwd (ev (w := 393) (by decide) (by decide +kernel)) m393

theorem m384 : M 384 := bwd (ev (w := 400) (by decide) (by decide +kernel)) m400

theorem m383 : M 383 := bwd (ev (w := 385) (by decide) (by decide +kernel)) m385

theorem m381 : M 381 := bwd (ev (w := 385) (by decide) (by decide +kernel)) m385

theorem m380 : M 380 := bwd (ev (w := 392) (by decide) (by decide +kernel)) m392

theorem m379 : M 379 := bwd (ev (w := 381) (by decide) (by decide +kernel)) m381

theorem m378 : M 378 := bwd (ev (w := 394) (by decide) (by decide +kernel)) m394

theorem m377 : M 377 := bwd (ev (w := 381) (by decide) (by decide +kernel)) m381

theorem m376 : M 376 := bwd (ev (w := 384) (by decide) (by decide +kernel)) m384

theorem m375 : M 375 := bwd (ev (w := 383) (by decide) (by decide +kernel)) m383

theorem m373 : M 373 := bwd (ev (w := 375) (by decide) (by decide +kernel)) m375

theorem m372 : M 372 := bwd (ev (w := 384) (by decide) (by decide +kernel)) m384

theorem m371 : M 371 := bwd (ev (w := 375) (by decide) (by decide +kernel)) m375

theorem m370 : M 370 := bwd (ev (w := 378) (by decide) (by decide +kernel)) m378

theorem m369 : M 369 := bwd (ev (w := 375) (by decide) (by decide +kernel)) m375

theorem m368 : M 368 := bwd (ev (w := 378) (by decide) (by decide +kernel)) m378

theorem m367 : M 367 := bwd (ev (w := 369) (by decide) (by decide +kernel)) m369

theorem m365 : M 365 := bwd (ev (w := 369) (by decide) (by decide +kernel)) m369

theorem m364 : M 364 := bwd (ev (w := 376) (by decide) (by decide +kernel)) m376

theorem m363 : M 363 := bwd (ev (w := 369) (by decide) (by decide +kernel)) m369

theorem m361 : M 361 := bwd (ev (w := 364) (by decide) (by decide +kernel)) m364

theorem m360 : M 360 := bwd (ev (w := 384) (by decide) (by decide +kernel)) m384

theorem m359 : M 359 := bwd (ev (w := 361) (by decide) (by decide +kernel)) m361

theorem m358 : M 358 := bwd (ev (w := 362) (by decide) (by decide +kernel)) m362

theorem m357 : M 357 := bwd (ev (w := 365) (by decide) (by decide +kernel)) m365

theorem m356 : M 356 := bwd (ev (w := 362) (by decide) (by decide +kernel)) m362

theorem m355 : M 355 := bwd (ev (w := 359) (by decide) (by decide +kernel)) m359

theorem m354 : M 354 := bwd (ev (w := 362) (by decide) (by decide +kernel)) m362

theorem m353 : M 353 := bwd (ev (w := 355) (by decide) (by decide +kernel)) m355

theorem m352 : M 352 := bwd (ev (w := 364) (by decide) (by decide +kernel)) m364

theorem m351 : M 351 := bwd (ev (w := 359) (by decide) (by decide +kernel)) m359

theorem m349 : M 349 := bwd (ev (w := 351) (by decide) (by decide +kernel)) m351

theorem m348 : M 348 := bwd (ev (w := 360) (by decide) (by decide +kernel)) m360

theorem m347 : M 347 := bwd (ev (w := 349) (by decide) (by decide +kernel)) m349

theorem m345 : M 345 := bwd (ev (w := 353) (by decide) (by decide +kernel)) m353

theorem m344 : M 344 := bwd (ev (w := 352) (by decide) (by decide +kernel)) m352

theorem m343 : M 343 := bwd (ev (w := 347) (by decide) (by decide +kernel)) m347

theorem m342 : M 342 := bwd (ev (w := 354) (by decide) (by decide +kernel)) m354

theorem m341 : M 341 := bwd (ev (w := 345) (by decide) (by decide +kernel)) m345

theorem m340 : M 340 := bwd (ev (w := 352) (by decide) (by decide +kernel)) m352

theorem m339 : M 339 := bwd (ev (w := 343) (by decide) (by decide +kernel)) m343

theorem m338 : M 338 := bwd (ev (w := 344) (by decide) (by decide +kernel)) m344

theorem m337 : M 337 := bwd (ev (w := 339) (by decide) (by decide +kernel)) m339

theorem m336 : M 336 := bwd (ev (w := 356) (by decide) (by decide +kernel)) m356

theorem m335 : M 335 := bwd (ev (w := 339) (by decide) (by decide +kernel)) m339

theorem m334 : M 334 := bwd (ev (w := 338) (by decide) (by decide +kernel)) m338

theorem m333 : M 333 := bwd (ev (w := 339) (by decide) (by decide +kernel)) m339

theorem m332 : M 332 := bwd (ev (w := 338) (by decide) (by decide +kernel)) m338

theorem m331 : M 331 := bwd (ev (w := 333) (by decide) (by decide +kernel)) m333

theorem m329 : M 329 := bwd (ev (w := 333) (by decide) (by decide +kernel)) m333

theorem m328 : M 328 := bwd (ev (w := 336) (by decide) (by decide +kernel)) m336

theorem m327 : M 327 := bwd (ev (w := 331) (by decide) (by decide +kernel)) m331

theorem m325 : M 325 := bwd (ev (w := 331) (by decide) (by decide +kernel)) m331

theorem m324 : M 324 := bwd (ev (w := 339) (by decide) (by decide +kernel)) m339

theorem m323 : M 323 := bwd (ev (w := 327) (by decide) (by decide +kernel)) m327

theorem m322 : M 322 := bwd (ev (w := 330) (by decide) (by decide +kernel)) m330

theorem m321 : M 321 := bwd (ev (w := 325) (by decide) (by decide +kernel)) m325

theorem m320 : M 320 := bwd (ev (w := 334) (by decide) (by decide +kernel)) m334

theorem m319 : M 319 := bwd (ev (w := 323) (by decide) (by decide +kernel)) m323

theorem m317 : M 317 := bwd (ev (w := 319) (by decide) (by decide +kernel)) m319

theorem m316 : M 316 := bwd (ev (w := 322) (by decide) (by decide +kernel)) m322

theorem m315 : M 315 := bwd (ev (w := 327) (by decide) (by decide +kernel)) m327

theorem m314 : M 314 := bwd (ev (w := 318) (by decide) (by decide +kernel)) m318

theorem m313 : M 313 := bwd (ev (w := 315) (by decide) (by decide +kernel)) m315

theorem m312 : M 312 := bwd (ev (w := 328) (by decide) (by decide +kernel)) m328

theorem m311 : M 311 := bwd (ev (w := 313) (by decide) (by decide +kernel)) m313

theorem m310 : M 310 := bwd (ev (w := 318) (by decide) (by decide +kernel)) m318

theorem m309 : M 309 := bwd (ev (w := 313) (by decide) (by decide +kernel)) m313

theorem m308 : M 308 := bwd (ev (w := 320) (by decide) (by decide +kernel)) m320

theorem m307 : M 307 := bwd (ev (w := 309) (by decide) (by decide +kernel)) m309

theorem m305 : M 305 := bwd (ev (w := 309) (by decide) (by decide +kernel)) m309

theorem m304 : M 304 := bwd (ev (w := 314) (by decide) (by decide +kernel)) m314

theorem m303 : M 303 := bwd (ev (w := 307) (by decide) (by decide +kernel)) m307

theorem m301 : M 301 := bwd (ev (w := 305) (by decide) (by decide +kernel)) m305

theorem m300 : M 300 := bwd (ev (w := 318) (by decide) (by decide +kernel)) m318

theorem m299 : M 299 := bwd (ev (w := 303) (by decide) (by decide +kernel)) m303

theorem m297 : M 297 := bwd (ev (w := 305) (by decide) (by decide +kernel)) m305

theorem m296 : M 296 := bwd (ev (w := 304) (by decide) (by decide +kernel)) m304

theorem m295 : M 295 := bwd (ev (w := 299) (by decide) (by decide +kernel)) m299

theorem m294 : M 294 := bwd (ev (w := 306) (by decide) (by decide +kernel)) m306

theorem m293 : M 293 := bwd (ev (w := 295) (by decide) (by decide +kernel)) m295

theorem m292 : M 292 := bwd (ev (w := 298) (by decide) (by decide +kernel)) m298

theorem m291 : M 291 := bwd (ev (w := 295) (by decide) (by decide +kernel)) m295

theorem m289 : M 289 := bwd (ev (w := 292) (by decide) (by decide +kernel)) m292

theorem m288 : M 288 := bwd (ev (w := 306) (by decide) (by decide +kernel)) m306

theorem m287 : M 287 := bwd (ev (w := 291) (by decide) (by decide +kernel)) m291

theorem m286 : M 286 := bwd (ev (w := 294) (by decide) (by decide +kernel)) m294

theorem m285 : M 285 := bwd (ev (w := 293) (by decide) (by decide +kernel)) m293

theorem m284 : M 284 := bwd (ev (w := 290) (by decide) (by decide +kernel)) m290

theorem m283 : M 283 := bwd (ev (w := 285) (by decide) (by decide +kernel)) m285

theorem m281 : M 281 := bwd (ev (w := 283) (by decide) (by decide +kernel)) m283

theorem m280 : M 280 := bwd (ev (w := 296) (by decide) (by decide +kernel)) m296

theorem m279 : M 279 := bwd (ev (w := 285) (by decide) (by decide +kernel)) m285

theorem m277 : M 277 := bwd (ev (w := 279) (by decide) (by decide +kernel)) m279

theorem m276 : M 276 := bwd (ev (w := 288) (by decide) (by decide +kernel)) m288

theorem m275 : M 275 := bwd (ev (w := 281) (by decide) (by decide +kernel)) m281

theorem m273 : M 273 := bwd (ev (w := 281) (by decide) (by decide +kernel)) m281

theorem m272 : M 272 := bwd (ev (w := 282) (by decide) (by decide +kernel)) m282

theorem m271 : M 271 := bwd (ev (w := 273) (by decide) (by decide +kernel)) m273

theorem m270 : M 270 := bwd (ev (w := 286) (by decide) (by decide +kernel)) m286

theorem m269 : M 269 := bwd (ev (w := 271) (by decide) (by decide +kernel)) m271

theorem m268 : M 268 := bwd (ev (w := 274) (by decide) (by decide +kernel)) m274

theorem m267 : M 267 := bwd (ev (w := 271) (by decide) (by decide +kernel)) m271

theorem m265 : M 265 := bwd (ev (w := 269) (by decide) (by decide +kernel)) m269

theorem m264 : M 264 := bwd (ev (w := 280) (by decide) (by decide +kernel)) m280

theorem m263 : M 263 := bwd (ev (w := 265) (by decide) (by decide +kernel)) m265

theorem m262 : M 262 := bwd (ev (w := 266) (by decide) (by decide +kernel)) m266

theorem m261 : M 261 := bwd (ev (w := 267) (by decide) (by decide +kernel)) m267

theorem m260 : M 260 := bwd (ev (w := 272) (by decide) (by decide +kernel)) m272

theorem m259 : M 259 := bwd (ev (w := 263) (by decide) (by decide +kernel)) m263

theorem m257 : M 257 := bwd (ev (w := 259) (by decide) (by decide +kernel)) m259

theorem m256 : M 256 := bwd (ev (w := 265) (by decide) (by decide +kernel)) m265

theorem m255 : M 255 := bwd (ev (w := 263) (by decide) (by decide +kernel)) m263

theorem m253 : M 253 := bwd (ev (w := 257) (by decide) (by decide +kernel)) m257

theorem m252 : M 252 := bwd (ev (w := 270) (by decide) (by decide +kernel)) m270

theorem m251 : M 251 := bwd (ev (w := 253) (by decide) (by decide +kernel)) m253

theorem m250 : M 250 := bwd (ev (w := 258) (by decide) (by decide +kernel)) m258

theorem m249 : M 249 := bwd (ev (w := 253) (by decide) (by decide +kernel)) m253

theorem m248 : M 248 := bwd (ev (w := 256) (by decide) (by decide +kernel)) m256

theorem m247 : M 247 := bwd (ev (w := 251) (by decide) (by decide +kernel)) m251

theorem m245 : M 245 := bwd (ev (w := 251) (by decide) (by decide +kernel)) m251

theorem m244 : M 244 := bwd (ev (w := 250) (by decide) (by decide +kernel)) m250

theorem m243 : M 243 := bwd (ev (w := 249) (by decide) (by decide +kernel)) m249

theorem m242 : M 242 := bwd (ev (w := 248) (by decide) (by decide +kernel)) m248

theorem m241 : M 241 := bwd (ev (w := 243) (by decide) (by decide +kernel)) m243

theorem m240 : M 240 := bwd (ev (w := 260) (by decide) (by decide +kernel)) m260

theorem m239 : M 239 := bwd (ev (w := 241) (by decide) (by decide +kernel)) m241

theorem m237 : M 237 := bwd (ev (w := 241) (by decide) (by decide +kernel)) m241

theorem m236 : M 236 := bwd (ev (w := 242) (by decide) (by decide +kernel)) m242

theorem m235 : M 235 := bwd (ev (w := 239) (by decide) (by decide +kernel)) m239

theorem m234 : M 234 := bwd (ev (w := 246) (by decide) (by decide +kernel)) m246

theorem m233 : M 233 := bwd (ev (w := 235) (by decide) (by decide +kernel)) m235

theorem m232 : M 232 := bwd (ev (w := 240) (by decide) (by decide +kernel)) m240

theorem m231 : M 231 := bwd (ev (w := 239) (by decide) (by decide +kernel)) m239

theorem m229 : M 229 := bwd (ev (w := 231) (by decide) (by decide +kernel)) m231

theorem m228 : M 228 := bwd (ev (w := 240) (by decide) (by decide +kernel)) m240

theorem m227 : M 227 := bwd (ev (w := 229) (by decide) (by decide +kernel)) m229

theorem m225 : M 225 := bwd (ev (w := 234) (by decide) (by decide +kernel)) m234

theorem m224 : M 224 := bwd (ev (w := 236) (by decide) (by decide +kernel)) m236

theorem m223 : M 223 := bwd (ev (w := 225) (by decide) (by decide +kernel)) m225

theorem m222 : M 222 := bwd (ev (w := 230) (by decide) (by decide +kernel)) m230

theorem m221 : M 221 := bwd (ev (w := 225) (by decide) (by decide +kernel)) m225

theorem m220 : M 220 := bwd (ev (w := 232) (by decide) (by decide +kernel)) m232

theorem m219 : M 219 := bwd (ev (w := 223) (by decide) (by decide +kernel)) m223

theorem m218 : M 218 := bwd (ev (w := 222) (by decide) (by decide +kernel)) m222

theorem m217 : M 217 := bwd (ev (w := 221) (by decide) (by decide +kernel)) m221

theorem m216 : M 216 := bwd (ev (w := 232) (by decide) (by decide +kernel)) m232

theorem m215 : M 215 := bwd (ev (w := 219) (by decide) (by decide +kernel)) m219

theorem m214 : M 214 := bwd (ev (w := 218) (by decide) (by decide +kernel)) m218

theorem m213 : M 213 := bwd (ev (w := 217) (by decide) (by decide +kernel)) m217

theorem m212 : M 212 := bwd (ev (w := 218) (by decide) (by decide +kernel)) m218

theorem m211 : M 211 := bwd (ev (w := 213) (by decide) (by decide +kernel)) m213

theorem m209 : M 209 := bwd (ev (w := 213) (by decide) (by decide +kernel)) m213

theorem m208 : M 208 := bwd (ev (w := 218) (by decide) (by decide +kernel)) m218

theorem m207 : M 207 := bwd (ev (w := 213) (by decide) (by decide +kernel)) m213

theorem m206 : M 206 := bwd (ev (w := 210) (by decide) (by decide +kernel)) m210

theorem m205 : M 205 := bwd (ev (w := 209) (by decide) (by decide +kernel)) m209

theorem m204 : M 204 := bwd (ev (w := 216) (by decide) (by decide +kernel)) m216

theorem m203 : M 203 := bwd (ev (w := 207) (by decide) (by decide +kernel)) m207

theorem m202 : M 202 := bwd (ev (w := 206) (by decide) (by decide +kernel)) m206

theorem m201 : M 201 := bwd (ev (w := 205) (by decide) (by decide +kernel)) m205
set_option maxHeartbeats 2000000 in
theorem u1000 : ∀ n, 200 < n → n ≤ 1000 → M n := by
  intro n h1 h2
  interval_cases n <;> first | exact m201|exact m202|exact m203|exact m204|exact m205|exact m206|exact m207|exact m208|exact m209|exact m210|exact m211|exact m212|exact m213|exact m214|exact m215|exact m216|exact m217|exact m218|exact m219|exact m220|exact m221|exact m222|exact m223|exact m224|exact m225|exact m226|exact m227|exact m228|exact m229|exact m230|exact m231|exact m232|exact m233|exact m234|exact m235|exact m236|exact m237|exact m238|exact m239|exact m240|exact m241|exact m242|exact m243|exact m244|exact m245|exact m246|exact m247|exact m248|exact m249|exact m250|exact m251|exact m252|exact m253|exact m254|exact m255|exact m256|exact m257|exact m258|exact m259|exact m260|exact m261|exact m262|exact m263|exact m264|exact m265|exact m266|exact m267|exact m268|exact m269|exact m270|exact m271|exact m272|exact m273|exact m274|exact m275|exact m276|exact m277|exact m278|exact m279|exact m280|exact m281|exact m282|exact m283|exact m284|exact m285|exact m286|exact m287|exact m288|exact m289|exact m290|exact m291|exact m292|exact m293|exact m294|exact m295|exact m296|exact m297|exact m298|exact m299|exact m300|exact m301|exact m302|exact m303|exact m304|exact m305|exact m306|exact m307|exact m308|exact m309|exact m310|exact m311|exact m312|exact m313|exact m314|exact m315|exact m316|exact m317|exact m318|exact m319|exact m320|exact m321|exact m322|exact m323|exact m324|exact m325|exact m326|exact m327|exact m328|exact m329|exact m330|exact m331|exact m332|exact m333|exact m334|exact m335|exact m336|exact m337|exact m338|exact m339|exact m340|exact m341|exact m342|exact m343|exact m344|exact m345|exact m346|exact m347|exact m348|exact m349|exact m350|exact m351|exact m352|exact m353|exact m354|exact m355|exact m356|exact m357|exact m358|exact m359|exact m360|exact m361|exact m362|exact m363|exact m364|exact m365|exact m366|exact m367|exact m368|exact m369|exact m370|exact m371|exact m372|exact m373|exact m374|exact m375|exact m376|exact m377|exact m378|exact m379|exact m380|exact m381|exact m382|exact m383|exact m384|exact m385|exact m386|exact m387|exact m388|exact m389|exact m390|exact m391|exact m392|exact m393|exact m394|exact m395|exact m396|exact m397|exact m398|exact m399|exact m400|exact m401|exact m402|exact m403|exact m404|exact m405|exact m406|exact m407|exact m408|exact m409|exact m410|exact m411|exact m412|exact m413|exact m414|exact m415|exact m416|exact m417|exact m418|exact m419|exact m420|exact m421|exact m422|exact m423|exact m424|exact m425|exact m426|exact m427|exact m428|exact m429|exact m430|exact m431|exact m432|exact m433|exact m434|exact m435|exact m436|exact m437|exact m438|exact m439|exact m440|exact m441|exact m442|exact m443|exact m444|exact m445|exact m446|exact m447|exact m448|exact m449|exact m450|exact m451|exact m452|exact m453|exact m454|exact m455|exact m456|exact m457|exact m458|exact m459|exact m460|exact m461|exact m462|exact m463|exact m464|exact m465|exact m466|exact m467|exact m468|exact m469|exact m470|exact m471|exact m472|exact m473|exact m474|exact m475|exact m476|exact m477|exact m478|exact m479|exact m480|exact m481|exact m482|exact m483|exact m484|exact m485|exact m486|exact m487|exact m488|exact m489|exact m490|exact m491|exact m492|exact m493|exact m494|exact m495|exact m496|exact m497|exact m498|exact m499|exact m500|exact m501|exact m502|exact m503|exact m504|exact m505|exact m506|exact m507|exact m508|exact m509|exact m510|exact m511|exact m512|exact m513|exact m514|exact m515|exact m516|exact m517|exact m518|exact m519|exact m520|exact m521|exact m522|exact m523|exact m524|exact m525|exact m526|exact m527|exact m528|exact m529|exact m530|exact m531|exact m532|exact m533|exact m534|exact m535|exact m536|exact m537|exact m538|exact m539|exact m540|exact m541|exact m542|exact m543|exact m544|exact m545|exact m546|exact m547|exact m548|exact m549|exact m550|exact m551|exact m552|exact m553|exact m554|exact m555|exact m556|exact m557|exact m558|exact m559|exact m560|exact m561|exact m562|exact m563|exact m564|exact m565|exact m566|exact m567|exact m568|exact m569|exact m570|exact m571|exact m572|exact m573|exact m574|exact m575|exact m576|exact m577|exact m578|exact m579|exact m580|exact m581|exact m582|exact m583|exact m584|exact m585|exact m586|exact m587|exact m588|exact m589|exact m590|exact m591|exact m592|exact m593|exact m594|exact m595|exact m596|exact m597|exact m598|exact m599|exact m600|exact m601|exact m602|exact m603|exact m604|exact m605|exact m606|exact m607|exact m608|exact m609|exact m610|exact m611|exact m612|exact m613|exact m614|exact m615|exact m616|exact m617|exact m618|exact m619|exact m620|exact m621|exact m622|exact m623|exact m624|exact m625|exact m626|exact m627|exact m628|exact m629|exact m630|exact m631|exact m632|exact m633|exact m634|exact m635|exact m636|exact m637|exact m638|exact m639|exact m640|exact m641|exact m642|exact m643|exact m644|exact m645|exact m646|exact m647|exact m648|exact m649|exact m650|exact m651|exact m652|exact m653|exact m654|exact m655|exact m656|exact m657|exact m658|exact m659|exact m660|exact m661|exact m662|exact m663|exact m664|exact m665|exact m666|exact m667|exact m668|exact m669|exact m670|exact m671|exact m672|exact m673|exact m674|exact m675|exact m676|exact m677|exact m678|exact m679|exact m680|exact m681|exact m682|exact m683|exact m684|exact m685|exact m686|exact m687|exact m688|exact m689|exact m690|exact m691|exact m692|exact m693|exact m694|exact m695|exact m696|exact m697|exact m698|exact m699|exact m700|exact m701|exact m702|exact m703|exact m704|exact m705|exact m706|exact m707|exact m708|exact m709|exact m710|exact m711|exact m712|exact m713|exact m714|exact m715|exact m716|exact m717|exact m718|exact m719|exact m720|exact m721|exact m722|exact m723|exact m724|exact m725|exact m726|exact m727|exact m728|exact m729|exact m730|exact m731|exact m732|exact m733|exact m734|exact m735|exact m736|exact m737|exact m738|exact m739|exact m740|exact m741|exact m742|exact m743|exact m744|exact m745|exact m746|exact m747|exact m748|exact m749|exact m750|exact m751|exact m752|exact m753|exact m754|exact m755|exact m756|exact m757|exact m758|exact m759|exact m760|exact m761|exact m762|exact m763|exact m764|exact m765|exact m766|exact m767|exact m768|exact m769|exact m770|exact m771|exact m772|exact m773|exact m774|exact m775|exact m776|exact m777|exact m778|exact m779|exact m780|exact m781|exact m782|exact m783|exact m784|exact m785|exact m786|exact m787|exact m788|exact m789|exact m790|exact m791|exact m792|exact m793|exact m794|exact m795|exact m796|exact m797|exact m798|exact m799|exact m800|exact m801|exact m802|exact m803|exact m804|exact m805|exact m806|exact m807|exact m808|exact m809|exact m810|exact m811|exact m812|exact m813|exact m814|exact m815|exact m816|exact m817|exact m818|exact m819|exact m820|exact m821|exact m822|exact m823|exact m824|exact m825|exact m826|exact m827|exact m828|exact m829|exact m830|exact m831|exact m832|exact m833|exact m834|exact m835|exact m836|exact m837|exact m838|exact m839|exact m840|exact m841|exact m842|exact m843|exact m844|exact m845|exact m846|exact m847|exact m848|exact m849|exact m850|exact m851|exact m852|exact m853|exact m854|exact m855|exact m856|exact m857|exact m858|exact m859|exact m860|exact m861|exact m862|exact m863|exact m864|exact m865|exact m866|exact m867|exact m868|exact m869|exact m870|exact m871|exact m872|exact m873|exact m874|exact m875|exact m876|exact m877|exact m878|exact m879|exact m880|exact m881|exact m882|exact m883|exact m884|exact m885|exact m886|exact m887|exact m888|exact m889|exact m890|exact m891|exact m892|exact m893|exact m894|exact m895|exact m896|exact m897|exact m898|exact m899|exact m900|exact m901|exact m902|exact m903|exact m904|exact m905|exact m906|exact m907|exact m908|exact m909|exact m910|exact m911|exact m912|exact m913|exact m914|exact m915|exact m916|exact m917|exact m918|exact m919|exact m920|exact m921|exact m922|exact m923|exact m924|exact m925|exact m926|exact m927|exact m928|exact m929|exact m930|exact m931|exact m932|exact m933|exact m934|exact m935|exact m936|exact m937|exact m938|exact m939|exact m940|exact m941|exact m942|exact m943|exact m944|exact m945|exact m946|exact m947|exact m948|exact m949|exact m950|exact m951|exact m952|exact m953|exact m954|exact m955|exact m956|exact m957|exact m958|exact m959|exact m960|exact m961|exact m962|exact m963|exact m964|exact m965|exact m966|exact m967|exact m968|exact m969|exact m970|exact m971|exact m972|exact m973|exact m974|exact m975|exact m976|exact m977|exact m978|exact m979|exact m980|exact m981|exact m982|exact m983|exact m984|exact m985|exact m986|exact m987|exact m988|exact m989|exact m990|exact m991|exact m992|exact m993|exact m994|exact m995|exact m996|exact m997|exact m998|exact m999|exact m1000

end OMA.R414b

theorem OMA.solution : OMA.R_Erdos414_erdos_414_R1_H2_R1.H1 := OMA.R414b.u1000
