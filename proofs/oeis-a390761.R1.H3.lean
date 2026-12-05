import OMAReductions.R_oeis_a390761_R1

/-!
The entries of the witness table are from Michael S. Branicky's exhaustive
calculation for OEIS A390761 (19 November 2025),
https://oeis.org/A390761/a390761.txt. Each entry used below is checked in Lean.
The table supplies upper bounds; its entries need not be proved minimal.
-/

namespace OMA.DigitRepresentatives

private def Admissible (s : Finset ℕ) : Prop :=
  (∃ d ∈ s, d ≠ 0) ∧
  (5 ∈ s → ∀ d ∈ s, d ≠ 0 → 2 ∣ d → 0 ∈ s)

private def Certified (mask w : ℕ) : Prop :=
  let s := mask.bitIndices.toFinset
  Admissible s →
    0 < w ∧ w ≤ 707777779779 ∧ (Nat.digits 10 w).toFinset = s ∧
      ∀ d ∈ s, d ≠ 0 → d ∣ w

private instance (m w : ℕ) : Decidable (Certified m w) := by
  unfold Certified Admissible
  infer_instance

private theorem admissible_of_valid {n k : ℕ} (hk : OMA.S_oeis_a390761.Valid n k) :
    Admissible (Nat.digits 10 n).toFinset := by
  obtain ⟨hkpos, heq, hdiv⟩ := hk
  have hkne := hkpos.ne'
  let last := (Nat.digits 10 k).getLast (Nat.digits_ne_nil_iff_ne_zero.mpr hkne)
  have hlast : last ∈ (Nat.digits 10 k).toFinset := by
    exact List.mem_toFinset.mpr (List.getLast_mem _)
  refine ⟨⟨last, heq ▸ hlast, Nat.getLast_digit_ne_zero 10 hkne⟩, ?_⟩
  intro h5 d hd hdne heven
  have five : 5 ∣ k := hdiv 5 (List.mem_toFinset.mp h5) (by decide)
  have two : 2 ∣ k := heven.trans (hdiv d (List.mem_toFinset.mp hd) hdne)
  have ten : 10 ∣ k := (show Nat.Coprime 2 5 by decide).mul_dvd_of_dvd_of_dvd two five
  rw [← heq, List.mem_toFinset]
  rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hkne, Nat.mod_eq_zero_of_dvd ten]
  exact List.mem_cons_self

private theorem exists_mask {n : ℕ} :
    ∃ m : Fin 1024, m.val.bitIndices.toFinset = (Nat.digits 10 n).toFinset := by
  let s := (Nat.digits 10 n).toFinset
  have hsub : s ⊆ Finset.range 10 := by
    intro d hd
    exact Finset.mem_range.mpr (Nat.digits_lt_base (by decide : 1 < 10) (List.mem_toFinset.mp hd))
  have hle := Finset.sum_le_sum_of_subset (f := fun d : ℕ => (2 : ℕ) ^ d) hsub
  have hb : (∑ d ∈ Finset.range 10, 2 ^ d) = 1023 := by decide
  refine ⟨⟨∑ d ∈ s, 2 ^ d, by omega⟩, ?_⟩
  exact Finset.toFinset_bitIndices_sum_two_pow s

-- Each block covers 32 consecutive binary digit masks.

private def row00 : Array ℕ := #[
  0, 0, 1, 10, 2, 20, 12, 102,
  3, 30, 1113, 10113, 2232, 20232, 132, 1032,
  4, 40, 144, 104, 24, 204, 124, 1024,
  3444, 30444, 1344, 11304, 324, 2304, 12324, 102324]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
private theorem check00 : ∀ j : Fin 32, Certified (0 + j.val) (row00[j.val]!) := by
  decide +kernel

private def row01 : Array ℕ := #[
  5, 50, 15, 105, 0, 250, 0, 1250,
  3555, 30555, 135, 1035, 0, 22350, 0, 112350,
  0, 540, 0, 1540, 0, 2540, 0, 12540,
  0, 3540, 0, 135540, 0, 234540, 0, 123540]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
private theorem check01 : ∀ j : Fin 32, Certified (32 + j.val) (row01[j.val]!) := by
  decide +kernel

private def row02 : Array ℕ := #[
  6, 60, 1116, 10116, 2226, 20226, 126, 1026,
  36, 306, 11136, 101136, 22236, 202236, 1236, 10236,
  4464, 40464, 1164, 10164, 264, 2064, 12264, 102264,
  34464, 304464, 11364, 101364, 2364, 20364, 122364, 1022364]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
private theorem check02 : ∀ j : Fin 32, Certified (64 + j.val) (row02[j.val]!) := by
  decide +kernel

private def row03 : Array ℕ := #[
  0, 55560, 0, 1560, 0, 22560, 0, 112560,
  0, 355560, 0, 13560, 0, 223560, 0, 1123560,
  0, 4560, 0, 145560, 0, 244560, 0, 124560,
  0, 34560, 0, 1345560, 0, 2344560, 0, 1234560]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
private theorem check03 : ∀ j : Fin 32, Certified (96 + j.val) (row03[j.val]!) := by
  decide +kernel

private def row04 : Array ℕ := #[
  7, 70, 1771, 1071, 2772, 2072, 7112, 2170,
  37737, 307377, 3171, 10731, 23772, 2730, 13272, 102732,
  44744, 4704, 17444, 7140, 7224, 7420, 4172, 10472,
  337344, 30744, 1173144, 17304, 34272, 204372, 117432, 1017324]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
private theorem check04 : ∀ j : Fin 32, Certified (128 + j.val) (row04[j.val]!) := by
  decide +kernel

private def row05 : Array ℕ := #[
  5775, 5075, 175, 1750, 0, 22750, 0, 27510,
  735, 3570, 13755, 105735, 0, 275730, 0, 125370,
  0, 5740, 0, 71540, 0, 245700, 0, 127540,
  0, 355740, 0, 1153740, 0, 357420, 0, 12237540]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
private theorem check05 : ∀ j : Fin 32, Certified (160 + j.val) (row05[j.val]!) := by
  decide +kernel

private def row06 : Array ℕ := #[
  76776, 677670, 1176, 11760, 672, 6720, 12726, 106722,
  777336, 307776, 17136, 110376, 3276, 32760, 132762, 1026732,
  7644, 46704, 1764, 17640, 22764, 206472, 112476, 1024716,
  37464, 374640, 43176, 107436, 232764, 2023476, 1127364, 10123764]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
private theorem check06 : ∀ j : Fin 32, Certified (192 + j.val) (row06[j.val]!) := by
  decide +kernel

private def row07 : Array ℕ := #[
  0, 5670, 0, 175560, 0, 257670, 0, 152670,
  0, 36750, 0, 1355760, 0, 2357670, 0, 1263570,
  0, 565740, 0, 1145760, 0, 257460, 0, 12254760,
  0, 3455760, 0, 11347560, 0, 2357460, 0, 122365740]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
private theorem check07 : ∀ j : Fin 32, Certified (224 + j.val) (row07[j.val]!) := by
  decide +kernel

private def row08 : Array ℕ := #[
  8, 80, 1888, 1008, 288, 208, 128, 1208,
  3888, 30888, 138888, 13008, 2328, 20328, 11328, 101328,
  48, 408, 184, 1048, 248, 2048, 1248, 10248,
  384, 3048, 13488, 103488, 23448, 203448, 12384, 102384]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
private theorem check08 : ∀ j : Fin 32, Certified (256 + j.val) (row08[j.val]!) := by
  decide +kernel

private def row09 : Array ℕ := #[
  0, 5080, 0, 15080, 0, 5280, 0, 15280,
  0, 35880, 0, 1135080, 0, 35280, 0, 1235280,
  0, 5480, 0, 15480, 0, 25480, 0, 125480,
  0, 345480, 0, 135480, 0, 2235480, 0, 11235480]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
private theorem check09 : ∀ j : Fin 32, Certified (288 + j.val) (row09[j.val]!) := by
  decide +kernel

private def row10 : Array ℕ := #[
  6888, 60888, 168, 1608, 2688, 22608, 12168, 102168,
  36888, 306888, 1368, 10368, 22368, 202368, 112368, 1012368,
  648, 4608, 14688, 104688, 24648, 204648, 12648, 102648,
  3648, 30648, 134688, 1034688, 234648, 2034648, 123648, 1023648]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
private theorem check10 : ∀ j : Fin 32, Certified (320 + j.val) (row10[j.val]!) := by
  decide +kernel

private def row11 : Array ℕ := #[
  0, 55680, 0, 115680, 0, 25680, 0, 1225680,
  0, 355680, 0, 1135680, 0, 235680, 0, 12235680,
  0, 445680, 0, 145680, 0, 2245680, 0, 11245680,
  0, 3445680, 0, 1345680, 0, 22345680, 0, 112345680]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
private theorem check11 : ∀ j : Fin 32, Certified (352 + j.val) (row11[j.val]!) := by
  decide +kernel

private def row12 : Array ℕ := #[
  8777888, 78008, 7111888, 17080, 728, 7280, 11872, 78120,
  783888, 37800, 1371888, 137088, 272328, 387072, 37128, 130872,
  784, 7840, 14784, 18704, 4872, 27048, 14728, 108472,
  337848, 308784, 317184, 1073184, 27384, 203784, 1232784, 10234728]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
private theorem check12 : ∀ j : Fin 32, Certified (384 + j.val) (row12[j.val]!) := by
  decide +kernel

private def row13 : Array ℕ := #[
  0, 75880, 0, 157080, 0, 275800, 0, 175280,
  0, 3775800, 0, 1375080, 0, 2358720, 0, 11375280,
  0, 457800, 0, 175840, 0, 478520, 0, 1257480,
  0, 357840, 0, 13755840, 0, 23457840, 0, 12537840]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
private theorem check13 : ∀ j : Fin 32, Certified (416 + j.val) (row13[j.val]!) := by
  decide +kernel

private def row14 : Array ℕ := #[
  768768, 76608, 711816, 107688, 67872, 677208, 12768, 127680,
  8736, 87360, 138768, 1073688, 277368, 2087736, 167328, 1036728,
  87864, 467880, 147168, 1041768, 46872, 207648, 1246728, 10248672,
  348768, 3047688, 1137864, 10134768, 243768, 2084376, 12234768, 102263784]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
private theorem check14 : ∀ j : Fin 32, Certified (448 + j.val) (row14[j.val]!) := by
  decide +kernel

private def row15 : Array ℕ := #[
  0, 578760, 0, 158760, 0, 2258760, 0, 11257680,
  0, 3787560, 0, 1578360, 0, 22578360, 0, 112378560,
  0, 547680, 0, 14575680, 0, 24567480, 0, 12475680,
  0, 3567480, 0, 134558760, 0, 234567480, 0, 123487560]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
private theorem check15 : ∀ j : Fin 32, Certified (480 + j.val) (row15[j.val]!) := by
  decide +kernel

private def row16 : Array ℕ := #[
  9, 90, 1111111119, 10111111119, 2222222292, 20222222292, 122292, 1022292,
  3339, 30339, 111339, 1011339, 22392, 202392, 13392, 103392,
  4444444944, 40444444944, 1944, 10944, 244944, 2044944, 12492, 102492,
  334944, 3034944, 1333944, 113904, 3492, 23904, 1234944, 10234944]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
private theorem check16 : ∀ j : Fin 32, Certified (512 + j.val) (row16[j.val]!) := by
  decide +kernel

private def row17 : Array ℕ := #[
  5555555595, 50555555595, 111195, 1011195, 0, 22590, 0, 112590,
  35595, 305595, 1395, 10395, 0, 2335590, 0, 12235590,
  0, 5940, 0, 1445940, 0, 2255940, 0, 11255940,
  0, 3335940, 0, 1355940, 0, 2345940, 0, 12335940]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
private theorem check17 : ∀ j : Fin 32, Certified (544 + j.val) (row17[j.val]!) := by
  decide +kernel

private def row18 : Array ℕ := #[
  6696, 60696, 11196, 101196, 222696, 2022696, 1296, 10296,
  396, 3096, 1113696, 10113696, 2223396, 20223396, 123696, 1023696,
  44496, 404496, 114696, 1014696, 24696, 204696, 1124496, 10124496,
  3444696, 30444696, 134496, 1034496, 233496, 2033496, 1223496, 10223496]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
private theorem check18 : ∀ j : Fin 32, Certified (576 + j.val) (row18[j.val]!) := by
  decide +kernel

private def row19 : Array ℕ := #[
  0, 5556690, 0, 156690, 0, 255690, 0, 12225690,
  0, 33555690, 0, 1335690, 0, 2235690, 0, 11235690,
  0, 4566960, 0, 11145960, 0, 24456960, 0, 1245960,
  0, 345960, 0, 133455960, 0, 223455960, 0, 123456960]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
private theorem check19 : ∀ j : Fin 32, Certified (608 + j.val) (row19[j.val]!) := by
  decide +kernel

private def row20 : Array ℕ := #[
  77777779779, 707777779779, 1197, 11907, 27972, 9072, 177912, 1097712,
  373779, 3037797, 13797, 107793, 337932, 2337930, 1233792, 10233972,
  4497444, 497700, 1719144, 10791144, 477792, 2797704, 147924, 1044792,
  93744, 307944, 11773944, 1373904, 249732, 2037924, 1149372, 10139472]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
private theorem check20 : ∀ j : Fin 32, Certified (640 + j.val) (row20[j.val]!) := by
  decide +kernel

private def row21 : Array ℕ := #[
  555975, 5057955, 17955, 159075, 0, 2225790, 0, 11225970,
  39375, 303975, 1117935, 10119375, 0, 23359770, 0, 1237950,
  0, 4597740, 0, 1157940, 0, 275940, 0, 112579740,
  0, 33955740, 0, 13757940, 0, 223459740, 0, 123579540]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
private theorem check21 : ∀ j : Fin 32, Certified (672 + j.val) (row21[j.val]!) := by
  decide +kernel

private def row22 : Array ℕ := #[
  97776, 679770, 179676, 1067976, 269766, 2069676, 122976, 1029672,
  3776976, 30677976, 117936, 1013796, 29736, 207396, 11273976, 101237976,
  446796, 4096764, 91476, 176904, 2264976, 20247696, 1294776, 10274796,
  349776, 3407796, 1347696, 10396764, 22349376, 202347936, 12344976, 102367944]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
private theorem check22 : ∀ j : Fin 32, Certified (704 + j.val) (row22[j.val]!) := by
  decide +kernel

private def row23 : Array ℕ := #[
  0, 57960, 0, 11597670, 0, 2569770, 0, 12569760,
  0, 3567690, 0, 13556970, 0, 222359760, 0, 123359670,
  0, 4795560, 0, 14459760, 0, 245757960, 0, 122479560,
  0, 344579760, 0, 113457960, 0, 23579640, 0, 11234759760]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
private theorem check23 : ∀ j : Fin 32, Certified (736 + j.val) (row23[j.val]!) := by
  decide +kernel

private def row24 : Array ℕ := #[
  8888889888, 80888889888, 1119888, 19008, 8928, 29088, 129888, 1029888,
  39888, 309888, 1389888, 13339008, 233928, 2033928, 1133928, 10133928,
  489888, 4089888, 114984, 1014984, 24984, 204984, 1122984, 10122984,
  33984, 303984, 1113984, 10113984, 2238984, 20238984, 123984, 1023984]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
private theorem check24 : ∀ j : Fin 32, Certified (768 + j.val) (row24[j.val]!) := by
  decide +kernel

private def row25 : Array ℕ := #[
  0, 559080, 0, 1559880, 0, 22259880, 0, 1258920,
  0, 3359880, 0, 11359080, 0, 358920, 0, 12359880,
  0, 5559480, 0, 159480, 0, 2459880, 0, 122559480,
  0, 33459480, 0, 113559480, 0, 23559480, 0, 123459480]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
private theorem check25 : ∀ j : Fin 32, Certified (800 + j.val) (row25[j.val]!) := by
  decide +kernel

private def row26 : Array ℕ := #[
  669888, 6069888, 166896, 1066896, 22896, 202896, 112896, 1012896,
  3369888, 30369888, 13896, 103896, 238896, 2038896, 11236896, 101236896,
  4896, 40896, 148896, 1048896, 2469888, 20469888, 1246896, 10246896,
  346896, 3046896, 11344896, 101344896, 2344896, 20344896, 12334896, 102334896]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
private theorem check26 : ∀ j : Fin 32, Certified (832 + j.val) (row26[j.val]!) := by
  decide +kernel

private def row27 : Array ℕ := #[
  0, 569880, 0, 11568960, 0, 2568960, 0, 12558960,
  0, 3558960, 0, 113358960, 0, 23358960, 0, 122358960,
  0, 4458960, 0, 144569880, 0, 22458960, 0, 112458960,
  0, 344568960, 0, 13458960, 0, 234569880, 0, 11234568960]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
private theorem check27 : ∀ j : Fin 32, Certified (864 + j.val) (row27[j.val]!) := by
  decide +kernel

private def row28 : Array ℕ := #[
  7797888, 77779800, 177897888, 11719008, 288792, 2279088, 79128, 109872,
  33879888, 379008, 13719888, 1397088, 739872, 3077928, 13339872, 103373928,
  98784, 479808, 779184, 1789704, 2298744, 20278944, 11249784, 101297448,
  3777984, 30779784, 1378944, 10387944, 2379384, 20397384, 12379248, 102297384]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
private theorem check28 : ∀ j : Fin 32, Certified (896 + j.val) (row28[j.val]!) := by
  decide +kernel

private def row29 : Array ℕ := #[
  0, 7597800, 0, 15797880, 0, 5579280, 0, 122587920,
  0, 35579880, 0, 133597800, 0, 23589720, 0, 113578920,
  0, 45798480, 0, 111759480, 0, 224579880, 0, 12579840,
  0, 3759840, 0, 135497880, 0, 235977840, 0, 11235795480]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
private theorem check29 : ∀ j : Fin 32, Certified (928 + j.val) (row29[j.val]!) := by
  decide +kernel

private def row30 : Array ℕ := #[
  87696, 687960, 1687896, 10768968, 2289672, 20269872, 11267928, 101227896,
  373968, 3073896, 11137896, 101173968, 22398768, 202379688, 1289736, 10239768,
  4697784, 40479768, 1169784, 10479168, 247968, 2049768, 12497688, 102487896,
  3498768, 30478896, 13477968, 103479768, 23469768, 203476896, 1123449768, 10123467984]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
private theorem check30 : ∀ j : Fin 32, Certified (960 + j.val) (row30[j.val]!) := by
  decide +kernel

private def row31 : Array ℕ := #[
  0, 55598760, 0, 1597680, 0, 25789680, 0, 127597680,
  0, 35778960, 0, 135976680, 0, 235579680, 0, 11233587960,
  0, 45697680, 0, 145587960, 0, 244598760, 0, 11224578960,
  0, 334587960, 0, 11134579680, 0, 22345769880, 0, 1234759680]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
private theorem check31 : ∀ j : Fin 32, Certified (992 + j.val) (row31[j.val]!) := by
  decide +kernel

private theorem checked (m : Fin 1024) : ∃ w, Certified m.val w := by
  suffices blocks : ∀ q j : Fin 32, ∃ w, Certified (32 * q.val + j.val) w by
    let q : Fin 32 := ⟨m.val / 32, by have := m.isLt; omega⟩
    let j : Fin 32 := ⟨m.val % 32, Nat.mod_lt _ (by decide)⟩
    have h : m.val = 32 * q.val + j.val := by dsimp [q, j]; omega
    rw [h]
    exact blocks q j
  intro q j
  fin_cases q
  · exact ⟨_, check00 j⟩
  · exact ⟨_, check01 j⟩
  · exact ⟨_, check02 j⟩
  · exact ⟨_, check03 j⟩
  · exact ⟨_, check04 j⟩
  · exact ⟨_, check05 j⟩
  · exact ⟨_, check06 j⟩
  · exact ⟨_, check07 j⟩
  · exact ⟨_, check08 j⟩
  · exact ⟨_, check09 j⟩
  · exact ⟨_, check10 j⟩
  · exact ⟨_, check11 j⟩
  · exact ⟨_, check12 j⟩
  · exact ⟨_, check13 j⟩
  · exact ⟨_, check14 j⟩
  · exact ⟨_, check15 j⟩
  · exact ⟨_, check16 j⟩
  · exact ⟨_, check17 j⟩
  · exact ⟨_, check18 j⟩
  · exact ⟨_, check19 j⟩
  · exact ⟨_, check20 j⟩
  · exact ⟨_, check21 j⟩
  · exact ⟨_, check22 j⟩
  · exact ⟨_, check23 j⟩
  · exact ⟨_, check24 j⟩
  · exact ⟨_, check25 j⟩
  · exact ⟨_, check26 j⟩
  · exact ⟨_, check27 j⟩
  · exact ⟨_, check28 j⟩
  · exact ⟨_, check29 j⟩
  · exact ⟨_, check30 j⟩
  · exact ⟨_, check31 j⟩

end OMA.DigitRepresentatives

open OMA.DigitRepresentatives in
theorem OMA.solution : OMA.R_oeis_a390761_R1.H3 := by
  intro n k _ hleast
  obtain ⟨m, hm⟩ := exists_mask (n := n)
  obtain ⟨w, hw⟩ := checked m
  have ha := admissible_of_valid hleast.1
  have hcert := hw (hm.symm ▸ ha)
  obtain ⟨hpos, hbound, hdigits, hdiv⟩ := hcert
  apply le_trans (hleast.2 (show w ∈ {j : ℕ | OMA.S_oeis_a390761.Valid n j} from ?_)) hbound
  refine ⟨hpos, hdigits.trans hm, ?_⟩
  intro d hd hne
  exact hdiv d (hm.symm ▸ List.mem_toFinset.mpr hd) hne
