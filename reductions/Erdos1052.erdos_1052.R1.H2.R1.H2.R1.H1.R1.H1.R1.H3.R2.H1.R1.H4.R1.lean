import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1
import Mathlib.Data.List.Prime

/-!
For the high direct-supplier case, certify all possible primes and their exact
two-orders by natural modular arithmetic. The repeated odd support must have
at least two elements. Separate the pure power-of-two order from the orders
that do and do not have a factor of three.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H4_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1.Erdos1052H3R2H1 (zmod_pow_chunk zmod_ne_one)

private theorem power_eq_of_bits {r d c : ℕ} (bits : List Bool)
    (he : bits.foldl (fun x bit => if bit then 2 * x + 1 else 2 * x) 0 = d)
    (hc : bits.foldl
      (fun x bit => if bit then (x * x % r) * (2 % r) % r else x * x % r) 1 = c) :
    (2 : ZMod r) ^ d = (c : ZMod r) :=
  zmod_pow_chunk (a := 2) bits (by simp) he hc

private theorem two_power_neg_one {r a : ℕ} (hd : r ∣ 2 ^ a + 1) :
    (2 : ZMod r) ^ a = -1 := by
  have hz : ((2 ^ a + 1 : ℕ) : ZMod r) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hz
  exact eq_neg_of_add_eq_zero_left hz

private theorem neg_one_ne_one {r : ℕ} (hr : 2 < r) : (-1 : ZMod r) ≠ 1 := by
  intro h
  have hz : (2 : ZMod r) = 0 := by linear_combination -h
  have h2 : ((2 : ℕ) : ZMod r) = 0 := by exact_mod_cast hz
  exact (not_le_of_gt hr) (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 r).mp h2))

private theorem excludes_odd_period {r a t : ℕ} (hr : 2 < r) (ha : 256 ∣ a)
    (ht : t % 2 = 1) (hpow : (2 : ZMod r) ^ (256 * t) = 1)
    (hd : r ∣ 2 ^ a + 1) : False := by
  obtain ⟨s, rfl⟩ := ha
  have haNeg := two_power_neg_one hd
  have hh : ((2 : ZMod r) ^ (256 * s)) ^ t = -1 := by
    rw [haNeg, (Nat.odd_iff.mpr ht).neg_one_pow]
  have h1 : ((2 : ZMod r) ^ (256 * s)) ^ t = 1 := by
    rw [← pow_mul, mul_assoc, mul_comm s t, ← mul_assoc, pow_mul, hpow, one_pow]
  exact neg_one_ne_one hr (hh.symm.trans h1)

private theorem order_from_prime_factors {M : Type} [Monoid M] {x : M} {n : ℕ}
    (hpow : x ^ n = 1) (htest : ∀ p : ℕ, p.Prime → p ∣ n → x ^ (n / p) ≠ 1) :
    orderOf x = n := by
  obtain ⟨d, hd⟩ := orderOf_dvd_of_pow_eq_one hpow
  by_cases hd1 : d = 1
  · simpa [hd1] using hd.symm
  let p := d.minFac
  have hp : p.Prime := Nat.minFac_prime hd1
  obtain ⟨f, hf⟩ := Nat.minFac_dvd d
  have hmul : orderOf x * p ∣ n := ⟨f, by
    calc
      n = orderOf x * d := hd
      _ = orderOf x * (p * f) := by rw [← hf]
      _ = (orderOf x * p) * f := (Nat.mul_assoc _ _ _).symm⟩
  have hpN : p ∣ n := (dvd_mul_left p (orderOf x)).trans hmul
  have hdvd : orderOf x ∣ n / p := (Nat.dvd_div_iff_mul_dvd hpN).mpr (by
    simpa only [mul_comm p (orderOf x)] using hmul)
  exact False.elim (htest p hp hpN (orderOf_dvd_iff_pow_eq_one.mp hdvd))

private theorem certified_residue {r d a : ℕ} {ps : List ℕ} (hprime : r.Prime)
    (hr : 2 < r) (hd : 2304 ≤ d) (hprod : ps.prod = 2 * d)
    (hhalf : (2 : ZMod r) ^ d = ((r - 1 : ℕ) : ZMod r))
    (htests : ∀ p ∈ ps, p.Prime ∧ (2 : ZMod r) ^ ((2 * d) / p) ≠ 1)
    (hseed : r ∣ 2 ^ a + 1) : a % (2 * d) = d := by
  let _ : Fact r.Prime := ⟨hprime⟩
  have hrPred : ((r - 1 : ℕ) : ZMod r) = -1 := by
    apply eq_neg_of_add_eq_zero_left
    have hsum : (r - 1) + 1 = r := by omega
    rw [← Nat.cast_one (R := ZMod r), ← Nat.cast_add, hsum, ZMod.natCast_self]
  have hh : (2 : ZMod r) ^ d = -1 := hhalf.trans hrPred
  have hfull : (2 : ZMod r) ^ (2 * d) = 1 := by
    rw [mul_comm, pow_mul, hh]
    norm_num
  have ho : orderOf (2 : ZMod r) = 2 * d := by
    refine order_from_prime_factors hfull ?_
    intro p hp hpd
    obtain ⟨q, hq, hpq⟩ := (Prime.dvd_prod_iff hp.prime).mp (hprod.symm ▸ hpd)
    have he := (Nat.prime_dvd_prime_iff_eq hp (htests q hq).1).mp hpq
    exact he ▸ (htests q hq).2
  have h2 : (2 : ZMod r) ≠ 0 := by
    intro he
    have hz : ((2 : ℕ) : ZMod r) = 0 := by exact_mod_cast he
    exact (not_le_of_gt hr) (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 r).mp hz))
  let x : (ZMod r)ˣ := Units.mk0 (2 : ZMod r) h2
  have he : x ^ a = x ^ d := by
    apply Units.ext
    exact (two_power_neg_one hseed).trans hh.symm
  have hc := (pow_eq_pow_iff_modEq (x := x)).mp he
  rw [← orderOf_units] at hc
  change a ≡ d [MOD orderOf (2 : ZMod r)] at hc
  rw [ho] at hc
  change a % (2 * d) = d % (2 * d) at hc
  exact hc.trans (Nat.mod_eq_of_lt (by omega : d < 2 * d))

private theorem repeated_card_lower {S : Finset ℕ} {r : ℕ} (hr : r ∈ S)
    (hlarge : r % 3 = 2 → 12500 ≤ r) (hw : ∃ s ∈ S, s % 3 = 2)
    (hthick : (2501 : ℚ) / 2500 < ∏ s ∈ S, (1 + 5 / (s : ℚ))) : 2 ≤ S.card := by
  by_contra! h
  have hpos := Finset.card_pos.mpr (show S.Nonempty from ⟨r, hr⟩)
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (show S.card = 1 by omega)
  have heq : r = p := by simpa [hp] using hr
  have hS : S = {r} := by simpa [heq] using hp
  obtain ⟨s, hs, h3⟩ := hw
  have hsr : s = r := by simpa [hS] using hs
  have hmin : (12500 : ℚ) ≤ r := by exact_mod_cast hlarge (hsr ▸ h3)
  have hbound : (5 : ℚ) / r ≤ 5 / 12500 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hmin
  rw [hS, Finset.prod_singleton] at hthick
  linarith only [hbound, hthick]

private theorem supplier_index {r : ℕ} (hrmax : r < 250100) (hrmin : 1899 ≤ r)
    (hrmod : r % 512 = 1) :
    ∃ j < 8, ∃ i ∈ List.range' (j * 61) 61, r = 513 + 512 * i := by
  let i := r / 512 - 1
  have hi : i < 488 := by dsimp [i]; omega
  have hir : r = 513 + 512 * i := by dsimp [i]; omega
  let j := i / 61
  have hj : j < 8 := by dsimp [j]; omega
  refine ⟨j, hj, i, List.mem_range'.mpr ⟨i % 61, by omega, ?_⟩, hir⟩
  dsimp [j]
  omega

private theorem checked_chunk {i a base : ℕ} {allowed : List ℕ}
    {rows : List (ℕ × ℕ × ℕ × List Bool)}
    (hindex : rows.map Prod.fst = List.range' base 61)
    (hcheck : ∀ row ∈ rows,
      let s := 513 + 512 * row.1
      let f := row.2.1
      let t := row.2.2.1
      let bits := row.2.2.2
      s ∈ allowed ∨ (1 < f ∧ f < s ∧ f ∣ s) ∨
        (t % 2 = 1 ∧ bits.foldl (fun x bit => if bit then 2 * x + 1 else 2 * x) 0 = 256 * t ∧
          bits.foldl (fun x bit => if bit then (x * x % s) * (2 % s) % s else x * x % s) 1 = 1))
    (hi : i ∈ List.range' base 61) (hprime : (513 + 512 * i).Prime) (hr : 2 < 513 + 512 * i)
    (h256 : 256 ∣ a) (hseed : 513 + 512 * i ∣ 2 ^ a + 1) : 513 + 512 * i ∈ allowed := by
  rw [← hindex] at hi
  obtain ⟨⟨j, f, t, bits⟩, hj, hji⟩ := List.mem_map.mp hi
  change j = i at hji
  subst j
  rcases hcheck (i, f, t, bits) hj with good | ⟨hf1, hfr, hfd⟩ | ⟨hodd, hexp, hmod⟩
  · exact good
  · exact ((ne_of_gt hfr) ((hprime.dvd_iff_eq (ne_of_gt hf1)).mp hfd)).elim
  · have hone : (2 : ZMod (513 + 512 * i)) ^ (256 * t) = 1 := by
      simpa only [Nat.cast_one] using power_eq_of_bits bits hexp hmod
    exact (excludes_odd_period hr h256 hodd hone hseed).elim

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem supplier_list {r a : ℕ} (hrmax : r < 250100) (hrmin : 1899 ≤ r)
    (hrmod : r % 512 = 1) (hprime : r.Prime) (hseed : r ∣ 2 ^ a + 1) (h256 : 256 ∣ a) :
    r ∈ [12289, 13313, 37889, 39937, 40961, 61441, 64513, 76801, 79873, 80897,
          83969, 86017, 87041, 95233, 101377, 114689, 119809, 120833, 133121, 147457,
          151553, 163841, 184321, 187393, 188417, 228353, 242689, 249857] := by
  have hr : 2 < r := by omega
  obtain ⟨j, hj, i, hi, rfl⟩ := supplier_index hrmax hrmin hrmod
  interval_cases j
  · exact checked_chunk (allowed := [12289, 13313, 37889, 39937, 40961, 61441, 64513, 76801, 79873, 80897,
          83969, 86017, 87041, 95233, 101377, 114689, 119809, 120833, 133121, 147457,
          151553, 163841, 184321, 187393, 188417, 228353, 242689, 249857])
      (rows := [(0, 3, 0, []), (1, 5, 0, []), (2, 29, 0, []),
          (3, 3, 0, []), (4, 13, 0, []), (5, 7, 0, []),
          (6, 3, 0, []), (7, 17, 0, []), (8, 11, 0, []),
          (9, 3, 0, []), (10, 43, 0, []), (11, 5, 0, []),
          (12, 3, 0, []), (13, 67, 0, []), (14, 0, 15, [true, true, true, true, false, false, false, false, false, false, false, false]),
          (15, 3, 0, []), (16, 5, 0, []), (17, 13, 0, []),
          (18, 3, 0, []), (19, 7, 0, []), (20, 0, 21, [true, false, true, false, true, false, false, false, false, false, false, false, false]),
          (21, 3, 0, []), (22, 0, 23, [true, false, true, true, true, false, false, false, false, false, false, false, false]), (23, 0, 0, []),
          (24, 3, 0, []), (25, 0, 0, []), (26, 5, 0, []),
          (27, 3, 0, []), (28, 31, 0, []), (29, 0, 15, [true, true, true, true, false, false, false, false, false, false, false, false]),
          (30, 3, 0, []), (31, 5, 0, []), (32, 61, 0, []),
          (33, 3, 0, []), (34, 0, 35, [true, false, false, false, true, true, false, false, false, false, false, false, false, false]), (35, 0, 9, [true, false, false, true, false, false, false, false, false, false, false, false]),
          (36, 3, 0, []), (37, 0, 19, [true, false, false, true, true, false, false, false, false, false, false, false, false]), (38, 19, 0, []),
          (39, 3, 0, []), (40, 7, 0, []), (41, 5, 0, []),
          (42, 3, 0, []), (43, 13, 0, []), (44, 0, 45, [true, false, true, true, false, true, false, false, false, false, false, false, false, false]),
          (45, 3, 0, []), (46, 5, 0, []), (47, 7, 0, []),
          (48, 3, 0, []), (49, 0, 25, [true, true, false, false, true, false, false, false, false, false, false, false, false]), (50, 0, 51, [true, true, false, false, true, true, false, false, false, false, false, false, false, false]),
          (51, 3, 0, []), (52, 11, 0, []), (53, 43, 0, []),
          (54, 3, 0, []), (55, 53, 0, []), (56, 5, 0, []),
          (57, 3, 0, []), (58, 17, 0, []), (59, 31, 0, []),
          (60, 3, 0, [])]) (base := 0) (by decide +kernel) (by decide +kernel)
      hi hprime hr h256 hseed
  · exact checked_chunk (allowed := [12289, 13313, 37889, 39937, 40961, 61441, 64513, 76801, 79873, 80897,
          83969, 86017, 87041, 95233, 101377, 114689, 119809, 120833, 133121, 147457,
          151553, 163841, 184321, 187393, 188417, 228353, 242689, 249857])
      (rows := [(61, 5, 0, []), (62, 0, 63, [true, true, true, true, true, true, false, false, false, false, false, false, false, false]), (63, 3, 0, []),
          (64, 23, 0, []), (65, 47, 0, []), (66, 3, 0, []),
          (67, 37, 0, []), (68, 7, 0, []), (69, 3, 0, []),
          (70, 0, 71, [true, false, false, false, true, true, true, false, false, false, false, false, false, false, false]), (71, 5, 0, []), (72, 3, 0, []),
          (73, 0, 0, []), (74, 11, 0, []), (75, 3, 0, []),
          (76, 5, 0, []), (77, 0, 0, []), (78, 3, 0, []),
          (79, 0, 0, []), (80, 67, 0, []), (81, 3, 0, []),
          (82, 7, 0, []), (83, 41, 0, []), (84, 3, 0, []),
          (85, 11, 0, []), (86, 5, 0, []), (87, 3, 0, []),
          (88, 0, 89, [true, false, true, true, false, false, true, false, false, false, false, false, false, false, false]), (89, 7, 0, []), (90, 3, 0, []),
          (91, 5, 0, []), (92, 17, 0, []), (93, 3, 0, []),
          (94, 127, 0, []), (95, 13, 0, []), (96, 3, 0, []),
          (97, 0, 49, [true, true, false, false, false, true, false, false, false, false, false, false, false, false]), (98, 173, 0, []), (99, 3, 0, []),
          (100, 0, 101, [true, true, false, false, true, false, true, false, false, false, false, false, false, false, false]), (101, 5, 0, []), (102, 3, 0, []),
          (103, 7, 0, []), (104, 37, 0, []), (105, 3, 0, []),
          (106, 5, 0, []), (107, 11, 0, []), (108, 3, 0, []),
          (109, 17, 0, []), (110, 7, 0, []), (111, 3, 0, []),
          (112, 47, 0, []), (113, 0, 57, [true, true, true, false, false, true, false, false, false, false, false, false, false, false]), (114, 3, 0, []),
          (115, 0, 29, [true, true, true, false, true, false, false, false, false, false, false, false, false]), (116, 5, 0, []), (117, 3, 0, []),
          (118, 11, 0, []), (119, 0, 0, []), (120, 3, 0, []),
          (121, 5, 0, [])]) (base := 61) (by decide +kernel) (by decide +kernel)
      hi hprime hr h256 hseed
  · exact checked_chunk (allowed := [12289, 13313, 37889, 39937, 40961, 61441, 64513, 76801, 79873, 80897,
          83969, 86017, 87041, 95233, 101377, 114689, 119809, 120833, 133121, 147457,
          151553, 163841, 184321, 187393, 188417, 228353, 242689, 249857])
      (rows := [(122, 71, 0, []), (123, 3, 0, []), (124, 7, 0, []),
          (125, 0, 0, []), (126, 3, 0, []), (127, 0, 1, [true, false, false, false, false, false, false, false, false]),
          (128, 257, 0, []), (129, 3, 0, []), (130, 0, 131, [true, false, false, false, false, false, true, true, false, false, false, false, false, false, false, false]),
          (131, 5, 0, []), (132, 3, 0, []), (133, 19, 0, []),
          (134, 13, 0, []), (135, 3, 0, []), (136, 5, 0, []),
          (137, 0, 69, [true, false, false, false, true, false, true, false, false, false, false, false, false, false, false]), (138, 3, 0, []), (139, 43, 0, []),
          (140, 11, 0, []), (141, 3, 0, []), (142, 211, 0, []),
          (143, 17, 0, []), (144, 3, 0, []), (145, 7, 0, []),
          (146, 5, 0, []), (147, 3, 0, []), (148, 0, 149, [true, false, false, true, false, true, false, true, false, false, false, false, false, false, false, false]),
          (149, 0, 0, []), (150, 3, 0, []), (151, 5, 0, []),
          (152, 7, 0, []), (153, 3, 0, []), (154, 61, 0, []),
          (155, 0, 0, []), (156, 3, 0, []), (157, 0, 0, []),
          (158, 0, 159, [true, false, false, true, true, true, true, true, false, false, false, false, false, false, false, false]), (159, 3, 0, []), (160, 13, 0, []),
          (161, 5, 0, []), (162, 3, 0, []), (163, 0, 0, []),
          (164, 0, 165, [true, false, true, false, false, true, false, true, false, false, false, false, false, false, false, false]), (165, 3, 0, []), (166, 5, 0, []),
          (167, 0, 0, []), (168, 3, 0, []), (169, 0, 0, []),
          (170, 0, 171, [true, false, true, false, true, false, true, true, false, false, false, false, false, false, false, false]), (171, 3, 0, []), (172, 101, 0, []),
          (173, 7, 0, []), (174, 3, 0, []), (175, 97, 0, []),
          (176, 5, 0, []), (177, 3, 0, []), (178, 37, 0, []),
          (179, 23, 0, []), (180, 3, 0, []), (181, 5, 0, []),
          (182, 43, 0, [])]) (base := 122) (by decide +kernel) (by decide +kernel)
      hi hprime hr h256 hseed
  · exact checked_chunk (allowed := [12289, 13313, 37889, 39937, 40961, 61441, 64513, 76801, 79873, 80897,
          83969, 86017, 87041, 95233, 101377, 114689, 119809, 120833, 133121, 147457,
          151553, 163841, 184321, 187393, 188417, 228353, 242689, 249857])
      (rows := [(183, 3, 0, []), (184, 11, 0, []), (185, 0, 0, []),
          (186, 3, 0, []), (187, 7, 0, []), (188, 0, 189, [true, false, true, true, true, true, false, true, false, false, false, false, false, false, false, false]),
          (189, 3, 0, []), (190, 19, 0, []), (191, 5, 0, []),
          (192, 3, 0, []), (193, 71, 0, []), (194, 7, 0, []),
          (195, 3, 0, []), (196, 5, 0, []), (197, 0, 0, []),
          (198, 3, 0, []), (199, 13, 0, []), (200, 0, 201, [true, true, false, false, true, false, false, true, false, false, false, false, false, false, false, false]),
          (201, 3, 0, []), (202, 23, 0, []), (203, 149, 0, []),
          (204, 3, 0, []), (205, 29, 0, []), (206, 5, 0, []),
          (207, 3, 0, []), (208, 7, 0, []), (209, 19, 0, []),
          (210, 3, 0, []), (211, 5, 0, []), (212, 13, 0, []),
          (213, 3, 0, []), (214, 31, 0, []), (215, 7, 0, []),
          (216, 3, 0, []), (217, 11, 0, []), (218, 0, 219, [true, true, false, true, true, false, true, true, false, false, false, false, false, false, false, false]),
          (219, 3, 0, []), (220, 0, 221, [true, true, false, true, true, true, false, true, false, false, false, false, false, false, false, false]), (221, 5, 0, []),
          (222, 3, 0, []), (223, 0, 0, []), (224, 0, 225, [true, true, true, false, false, false, false, true, false, false, false, false, false, false, false, false]),
          (225, 3, 0, []), (226, 5, 0, []), (227, 107, 0, []),
          (228, 3, 0, []), (229, 7, 0, []), (230, 0, 231, [true, true, true, false, false, true, true, true, false, false, false, false, false, false, false, false]),
          (231, 3, 0, []), (232, 0, 233, [true, true, true, false, true, false, false, true, false, false, false, false, false, false, false, false]), (233, 0, 0, []),
          (234, 3, 0, []), (235, 0, 0, []), (236, 5, 0, []),
          (237, 3, 0, []), (238, 13, 0, []), (239, 11, 0, []),
          (240, 3, 0, []), (241, 5, 0, []), (242, 83, 0, []),
          (243, 3, 0, [])]) (base := 183) (by decide +kernel) (by decide +kernel)
      hi hprime hr h256 hseed
  · exact checked_chunk (allowed := [12289, 13313, 37889, 39937, 40961, 61441, 64513, 76801, 79873, 80897,
          83969, 86017, 87041, 95233, 101377, 114689, 119809, 120833, 133121, 147457,
          151553, 163841, 184321, 187393, 188417, 228353, 242689, 249857])
      (rows := [(244, 0, 245, [true, true, true, true, false, true, false, true, false, false, false, false, false, false, false, false]), (245, 17, 0, []), (246, 3, 0, []),
          (247, 19, 0, []), (248, 23, 0, []), (249, 3, 0, []),
          (250, 7, 0, []), (251, 5, 0, []), (252, 3, 0, []),
          (253, 47, 0, []), (254, 137, 0, []), (255, 3, 0, []),
          (256, 5, 0, []), (257, 7, 0, []), (258, 3, 0, []),
          (259, 0, 0, []), (260, 0, 261, [true, false, false, false, false, false, true, false, true, false, false, false, false, false, false, false, false]), (261, 3, 0, []),
          (262, 17, 0, []), (263, 29, 0, []), (264, 3, 0, []),
          (265, 0, 133, [true, false, false, false, false, true, false, true, false, false, false, false, false, false, false, false]), (266, 5, 0, []), (267, 3, 0, []),
          (268, 43, 0, []), (269, 0, 135, [true, false, false, false, false, true, true, true, false, false, false, false, false, false, false, false]), (270, 3, 0, []),
          (271, 5, 0, []), (272, 11, 0, []), (273, 3, 0, []),
          (274, 103, 0, []), (275, 251, 0, []), (276, 3, 0, []),
          (277, 13, 0, []), (278, 7, 0, []), (279, 3, 0, []),
          (280, 0, 281, [true, false, false, false, true, true, false, false, true, false, false, false, false, false, false, false, false]), (281, 5, 0, []), (282, 3, 0, []),
          (283, 11, 0, []), (284, 337, 0, []), (285, 3, 0, []),
          (286, 5, 0, []), (287, 0, 0, []), (288, 3, 0, []),
          (289, 37, 0, []), (290, 13, 0, []), (291, 3, 0, []),
          (292, 7, 0, []), (293, 109, 0, []), (294, 3, 0, []),
          (295, 0, 0, []), (296, 5, 0, []), (297, 3, 0, []),
          (298, 0, 299, [true, false, false, true, false, true, false, true, true, false, false, false, false, false, false, false, false]), (299, 7, 0, []), (300, 3, 0, []),
          (301, 5, 0, []), (302, 0, 303, [true, false, false, true, false, true, true, true, true, false, false, false, false, false, false, false, false]), (303, 3, 0, []),
          (304, 19, 0, [])]) (base := 244) (by decide +kernel) (by decide +kernel)
      hi hprime hr h256 hseed
  · exact checked_chunk (allowed := [12289, 13313, 37889, 39937, 40961, 61441, 64513, 76801, 79873, 80897,
          83969, 86017, 87041, 95233, 101377, 114689, 119809, 120833, 133121, 147457,
          151553, 163841, 184321, 187393, 188417, 228353, 242689, 249857])
      (rows := [(305, 11, 0, []), (306, 3, 0, []), (307, 31, 0, []),
          (308, 0, 309, [true, false, false, true, true, false, true, false, true, false, false, false, false, false, false, false, false]), (309, 3, 0, []), (310, 0, 311, [true, false, false, true, true, false, true, true, true, false, false, false, false, false, false, false, false]),
          (311, 5, 0, []), (312, 3, 0, []), (313, 7, 0, []),
          (314, 0, 315, [true, false, false, true, true, true, false, true, true, false, false, false, false, false, false, false, false]), (315, 3, 0, []), (316, 5, 0, []),
          (317, 23, 0, []), (318, 3, 0, []), (319, 0, 0, []),
          (320, 7, 0, []), (321, 3, 0, []), (322, 59, 0, []),
          (323, 19, 0, []), (324, 3, 0, []), (325, 83, 0, []),
          (326, 5, 0, []), (327, 3, 0, []), (328, 0, 329, [true, false, true, false, false, true, false, false, true, false, false, false, false, false, false, false, false]),
          (329, 13, 0, []), (330, 3, 0, []), (331, 5, 0, []),
          (332, 0, 333, [true, false, true, false, false, true, true, false, true, false, false, false, false, false, false, false, false]), (333, 3, 0, []), (334, 7, 0, []),
          (335, 71, 0, []), (336, 3, 0, []), (337, 61, 0, []),
          (338, 11, 0, []), (339, 3, 0, []), (340, 23, 0, []),
          (341, 5, 0, []), (342, 3, 0, []), (343, 0, 43, [true, false, true, false, true, true, false, false, false, false, false, false, false, false]),
          (344, 0, 345, [true, false, true, false, true, true, false, false, true, false, false, false, false, false, false, false, false]), (345, 3, 0, []), (346, 5, 0, []),
          (347, 17, 0, []), (348, 3, 0, []), (349, 11, 0, []),
          (350, 29, 0, []), (351, 3, 0, []), (352, 149, 0, []),
          (353, 211, 0, []), (354, 3, 0, []), (355, 7, 0, []),
          (356, 5, 0, []), (357, 3, 0, []), (358, 0, 359, [true, false, true, true, false, false, true, true, true, false, false, false, false, false, false, false, false]),
          (359, 0, 0, []), (360, 3, 0, []), (361, 5, 0, []),
          (362, 7, 0, []), (363, 3, 0, []), (364, 17, 0, []),
          (365, 0, 0, [])]) (base := 305) (by decide +kernel) (by decide +kernel)
      hi hprime hr h256 hseed
  · exact checked_chunk (allowed := [12289, 13313, 37889, 39937, 40961, 61441, 64513, 76801, 79873, 80897,
          83969, 86017, 87041, 95233, 101377, 114689, 119809, 120833, 133121, 147457,
          151553, 163841, 184321, 187393, 188417, 228353, 242689, 249857])
      (rows := [(366, 3, 0, []), (367, 0, 0, []), (368, 13, 0, []),
          (369, 3, 0, []), (370, 41, 0, []), (371, 5, 0, []),
          (372, 3, 0, []), (373, 53, 0, []), (374, 101, 0, []),
          (375, 3, 0, []), (376, 5, 0, []), (377, 103, 0, []),
          (378, 3, 0, []), (379, 29, 0, []), (380, 19, 0, []),
          (381, 3, 0, []), (382, 11, 0, []), (383, 7, 0, []),
          (384, 3, 0, []), (385, 257, 0, []), (386, 5, 0, []),
          (387, 3, 0, []), (388, 151, 0, []), (389, 233, 0, []),
          (390, 3, 0, []), (391, 5, 0, []), (392, 311, 0, []),
          (393, 3, 0, []), (394, 13, 0, []), (395, 0, 99, [true, true, false, false, false, true, true, false, false, false, false, false, false, false, false]),
          (396, 3, 0, []), (397, 7, 0, []), (398, 17, 0, []),
          (399, 3, 0, []), (400, 31, 0, []), (401, 5, 0, []),
          (402, 3, 0, []), (403, 131, 0, []), (404, 7, 0, []),
          (405, 3, 0, []), (406, 5, 0, []), (407, 13, 0, []),
          (408, 3, 0, []), (409, 23, 0, []), (410, 163, 0, []),
          (411, 3, 0, []), (412, 0, 413, [true, true, false, false, true, true, true, false, true, false, false, false, false, false, false, false, false]), (413, 0, 207, [true, true, false, false, true, true, true, true, false, false, false, false, false, false, false, false]),
          (414, 3, 0, []), (415, 11, 0, []), (416, 5, 0, []),
          (417, 3, 0, []), (418, 7, 0, []), (419, 359, 0, []),
          (420, 3, 0, []), (421, 5, 0, []), (422, 0, 423, [true, true, false, true, false, false, true, true, true, false, false, false, false, false, false, false, false]),
          (423, 3, 0, []), (424, 167, 0, []), (425, 7, 0, []),
          (426, 3, 0, [])]) (base := 366) (by decide +kernel) (by decide +kernel)
      hi hprime hr h256 hseed
  · exact checked_chunk (allowed := [12289, 13313, 37889, 39937, 40961, 61441, 64513, 76801, 79873, 80897,
          83969, 86017, 87041, 95233, 101377, 114689, 119809, 120833, 133121, 147457,
          151553, 163841, 184321, 187393, 188417, 228353, 242689, 249857])
      (rows := [(427, 419, 0, []), (428, 0, 429, [true, true, false, true, false, true, true, false, true, false, false, false, false, false, false, false, false]), (429, 3, 0, []),
          (430, 0, 431, [true, true, false, true, false, true, true, true, true, false, false, false, false, false, false, false, false]), (431, 5, 0, []), (432, 3, 0, []),
          (433, 13, 0, []), (434, 283, 0, []), (435, 3, 0, []),
          (436, 5, 0, []), (437, 11, 0, []), (438, 3, 0, []),
          (439, 7, 0, []), (440, 43, 0, []), (441, 3, 0, []),
          (442, 0, 443, [true, true, false, true, true, true, false, true, true, false, false, false, false, false, false, false, false]), (443, 281, 0, []), (444, 3, 0, []),
          (445, 0, 0, []), (446, 5, 0, []), (447, 3, 0, []),
          (448, 11, 0, []), (449, 17, 0, []), (450, 3, 0, []),
          (451, 5, 0, []), (452, 41, 0, []), (453, 3, 0, []),
          (454, 0, 455, [true, true, true, false, false, false, true, true, true, false, false, false, false, false, false, false, false]), (455, 23, 0, []), (456, 3, 0, []),
          (457, 421, 0, []), (458, 0, 459, [true, true, true, false, false, true, false, true, true, false, false, false, false, false, false, false, false]), (459, 3, 0, []),
          (460, 7, 0, []), (461, 5, 0, []), (462, 3, 0, []),
          (463, 353, 0, []), (464, 0, 465, [true, true, true, false, true, false, false, false, true, false, false, false, false, false, false, false, false]), (465, 3, 0, []),
          (466, 5, 0, []), (467, 7, 0, []), (468, 3, 0, []),
          (469, 0, 235, [true, true, true, false, true, false, true, true, false, false, false, false, false, false, false, false]), (470, 11, 0, []), (471, 3, 0, []),
          (472, 13, 0, []), (473, 0, 0, []), (474, 3, 0, []),
          (475, 19, 0, []), (476, 5, 0, []), (477, 3, 0, []),
          (478, 23, 0, []), (479, 53, 0, []), (480, 3, 0, []),
          (481, 5, 0, []), (482, 67, 0, []), (483, 3, 0, []),
          (484, 239, 0, []), (485, 13, 0, []), (486, 3, 0, []),
          (487, 0, 0, [])]) (base := 427) (by decide +kernel) (by decide +kernel)
      hi hprime hr h256 hseed

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem supplier_certificate {r a : ℕ} (hrmax : r < 250100) (hrmin : 1899 ≤ r)
    (hrmod : r % 512 = 1) (hprime : r.Prime) (hseed : r ∣ 2 ^ a + 1) (h256 : 256 ∣ a) :
    2304 ≤ a ∧ (r % 3 = 2 → 12500 ≤ r) ∧
      ((r = 114689 ∧ a % 8192 = 4096) ∨
        (∃ d : ℕ, (r, d) ∈ [(12289, 3072), (64513, 16128), (76801, 19200), (79873, 19968), (86017, 21504),
          (95233, 23808), (101377, 2304), (119809, 29952), (147457, 9216), (184321, 46080),
          (187393, 46848)] ∧ a % (2 * d) = d) ∨
        (∃ d : ℕ, (r, d) ∈ [(13313, 3328), (37889, 9472), (39937, 3328), (40961, 5120), (61441, 2560),
          (80897, 20224), (83969, 10496), (87041, 21760), (120833, 30208), (133121, 33280),
          (151553, 9472), (163841, 40960), (188417, 47104), (228353, 57088), (242689, 20224),
          (249857, 31232)] ∧ a % (2 * d) = d)) := by
  let rows : List (ℕ × ℕ × List Bool × List (ℕ × List Bool)) := [(12289, 3072, [true, true, false, false, false, false, false, false, false, false, false, false], [(2, [true, true, false, false, false, false, false, false, false, false, false, false]), (2, [true, true, false, false, false, false, false, false, false, false, false, false]),
          (2, [true, true, false, false, false, false, false, false, false, false, false, false]), (2, [true, true, false, false, false, false, false, false, false, false, false, false]),
          (2, [true, true, false, false, false, false, false, false, false, false, false, false]), (2, [true, true, false, false, false, false, false, false, false, false, false, false]),
          (2, [true, true, false, false, false, false, false, false, false, false, false, false]), (2, [true, true, false, false, false, false, false, false, false, false, false, false]),
          (2, [true, true, false, false, false, false, false, false, false, false, false, false]), (2, [true, true, false, false, false, false, false, false, false, false, false, false]),
          (2, [true, true, false, false, false, false, false, false, false, false, false, false]), (3, [true, false, false, false, false, false, false, false, false, false, false, false])]),
          (13313, 3328, [true, true, false, true, false, false, false, false, false, false, false, false], [(2, [true, true, false, true, false, false, false, false, false, false, false, false]), (2, [true, true, false, true, false, false, false, false, false, false, false, false]),
          (2, [true, true, false, true, false, false, false, false, false, false, false, false]), (2, [true, true, false, true, false, false, false, false, false, false, false, false]),
          (2, [true, true, false, true, false, false, false, false, false, false, false, false]), (2, [true, true, false, true, false, false, false, false, false, false, false, false]),
          (2, [true, true, false, true, false, false, false, false, false, false, false, false]), (2, [true, true, false, true, false, false, false, false, false, false, false, false]),
          (2, [true, true, false, true, false, false, false, false, false, false, false, false]), (13, [true, false, false, false, false, false, false, false, false, false])]),
          (37889, 9472, [true, false, false, true, false, true, false, false, false, false, false, false, false, false], [(2, [true, false, false, true, false, true, false, false, false, false, false, false, false, false]), (2, [true, false, false, true, false, true, false, false, false, false, false, false, false, false]),
          (2, [true, false, false, true, false, true, false, false, false, false, false, false, false, false]), (2, [true, false, false, true, false, true, false, false, false, false, false, false, false, false]),
          (2, [true, false, false, true, false, true, false, false, false, false, false, false, false, false]), (2, [true, false, false, true, false, true, false, false, false, false, false, false, false, false]),
          (2, [true, false, false, true, false, true, false, false, false, false, false, false, false, false]), (2, [true, false, false, true, false, true, false, false, false, false, false, false, false, false]),
          (2, [true, false, false, true, false, true, false, false, false, false, false, false, false, false]), (37, [true, false, false, false, false, false, false, false, false, false])]),
          (39937, 3328, [true, true, false, true, false, false, false, false, false, false, false, false], [(2, [true, true, false, true, false, false, false, false, false, false, false, false]), (2, [true, true, false, true, false, false, false, false, false, false, false, false]),
          (2, [true, true, false, true, false, false, false, false, false, false, false, false]), (2, [true, true, false, true, false, false, false, false, false, false, false, false]),
          (2, [true, true, false, true, false, false, false, false, false, false, false, false]), (2, [true, true, false, true, false, false, false, false, false, false, false, false]),
          (2, [true, true, false, true, false, false, false, false, false, false, false, false]), (2, [true, true, false, true, false, false, false, false, false, false, false, false]),
          (2, [true, true, false, true, false, false, false, false, false, false, false, false]), (13, [true, false, false, false, false, false, false, false, false, false])]),
          (40961, 5120, [true, false, true, false, false, false, false, false, false, false, false, false, false], [(2, [true, false, true, false, false, false, false, false, false, false, false, false, false]), (2, [true, false, true, false, false, false, false, false, false, false, false, false, false]),
          (2, [true, false, true, false, false, false, false, false, false, false, false, false, false]), (2, [true, false, true, false, false, false, false, false, false, false, false, false, false]),
          (2, [true, false, true, false, false, false, false, false, false, false, false, false, false]), (2, [true, false, true, false, false, false, false, false, false, false, false, false, false]),
          (2, [true, false, true, false, false, false, false, false, false, false, false, false, false]), (2, [true, false, true, false, false, false, false, false, false, false, false, false, false]),
          (2, [true, false, true, false, false, false, false, false, false, false, false, false, false]), (2, [true, false, true, false, false, false, false, false, false, false, false, false, false]),
          (2, [true, false, true, false, false, false, false, false, false, false, false, false, false]), (5, [true, false, false, false, false, false, false, false, false, false, false, false])]),
          (61441, 2560, [true, false, true, false, false, false, false, false, false, false, false, false], [(2, [true, false, true, false, false, false, false, false, false, false, false, false]), (2, [true, false, true, false, false, false, false, false, false, false, false, false]),
          (2, [true, false, true, false, false, false, false, false, false, false, false, false]), (2, [true, false, true, false, false, false, false, false, false, false, false, false]),
          (2, [true, false, true, false, false, false, false, false, false, false, false, false]), (2, [true, false, true, false, false, false, false, false, false, false, false, false]),
          (2, [true, false, true, false, false, false, false, false, false, false, false, false]), (2, [true, false, true, false, false, false, false, false, false, false, false, false]),
          (2, [true, false, true, false, false, false, false, false, false, false, false, false]), (2, [true, false, true, false, false, false, false, false, false, false, false, false]),
          (5, [true, false, false, false, false, false, false, false, false, false, false])]),
          (64513, 16128, [true, true, true, true, true, true, false, false, false, false, false, false, false, false], [(2, [true, true, true, true, true, true, false, false, false, false, false, false, false, false]), (2, [true, true, true, true, true, true, false, false, false, false, false, false, false, false]),
          (2, [true, true, true, true, true, true, false, false, false, false, false, false, false, false]), (2, [true, true, true, true, true, true, false, false, false, false, false, false, false, false]),
          (2, [true, true, true, true, true, true, false, false, false, false, false, false, false, false]), (2, [true, true, true, true, true, true, false, false, false, false, false, false, false, false]),
          (2, [true, true, true, true, true, true, false, false, false, false, false, false, false, false]), (2, [true, true, true, true, true, true, false, false, false, false, false, false, false, false]),
          (2, [true, true, true, true, true, true, false, false, false, false, false, false, false, false]), (3, [true, false, true, false, true, false, false, false, false, false, false, false, false, false]),
          (3, [true, false, true, false, true, false, false, false, false, false, false, false, false, false]), (7, [true, false, false, true, false, false, false, false, false, false, false, false, false])]),
          (76801, 19200, [true, false, false, true, false, true, true, false, false, false, false, false, false, false, false], [(2, [true, false, false, true, false, true, true, false, false, false, false, false, false, false, false]), (2, [true, false, false, true, false, true, true, false, false, false, false, false, false, false, false]),
          (2, [true, false, false, true, false, true, true, false, false, false, false, false, false, false, false]), (2, [true, false, false, true, false, true, true, false, false, false, false, false, false, false, false]),
          (2, [true, false, false, true, false, true, true, false, false, false, false, false, false, false, false]), (2, [true, false, false, true, false, true, true, false, false, false, false, false, false, false, false]),
          (2, [true, false, false, true, false, true, true, false, false, false, false, false, false, false, false]), (2, [true, false, false, true, false, true, true, false, false, false, false, false, false, false, false]),
          (2, [true, false, false, true, false, true, true, false, false, false, false, false, false, false, false]), (3, [true, true, false, false, true, false, false, false, false, false, false, false, false, false]),
          (5, [true, true, true, true, false, false, false, false, false, false, false, false, false]), (5, [true, true, true, true, false, false, false, false, false, false, false, false, false])]),
          (79873, 19968, [true, false, false, true, true, true, false, false, false, false, false, false, false, false, false], [(2, [true, false, false, true, true, true, false, false, false, false, false, false, false, false, false]), (2, [true, false, false, true, true, true, false, false, false, false, false, false, false, false, false]),
          (2, [true, false, false, true, true, true, false, false, false, false, false, false, false, false, false]), (2, [true, false, false, true, true, true, false, false, false, false, false, false, false, false, false]),
          (2, [true, false, false, true, true, true, false, false, false, false, false, false, false, false, false]), (2, [true, false, false, true, true, true, false, false, false, false, false, false, false, false, false]),
          (2, [true, false, false, true, true, true, false, false, false, false, false, false, false, false, false]), (2, [true, false, false, true, true, true, false, false, false, false, false, false, false, false, false]),
          (2, [true, false, false, true, true, true, false, false, false, false, false, false, false, false, false]), (2, [true, false, false, true, true, true, false, false, false, false, false, false, false, false, false]),
          (3, [true, true, false, true, false, false, false, false, false, false, false, false, false, false]), (13, [true, true, false, false, false, false, false, false, false, false, false, false])]),
          (80897, 20224, [true, false, false, true, true, true, true, false, false, false, false, false, false, false, false], [(2, [true, false, false, true, true, true, true, false, false, false, false, false, false, false, false]), (2, [true, false, false, true, true, true, true, false, false, false, false, false, false, false, false]),
          (2, [true, false, false, true, true, true, true, false, false, false, false, false, false, false, false]), (2, [true, false, false, true, true, true, true, false, false, false, false, false, false, false, false]),
          (2, [true, false, false, true, true, true, true, false, false, false, false, false, false, false, false]), (2, [true, false, false, true, true, true, true, false, false, false, false, false, false, false, false]),
          (2, [true, false, false, true, true, true, true, false, false, false, false, false, false, false, false]), (2, [true, false, false, true, true, true, true, false, false, false, false, false, false, false, false]),
          (2, [true, false, false, true, true, true, true, false, false, false, false, false, false, false, false]), (79, [true, false, false, false, false, false, false, false, false, false])]),
          (83969, 10496, [true, false, true, false, false, true, false, false, false, false, false, false, false, false], [(2, [true, false, true, false, false, true, false, false, false, false, false, false, false, false]), (2, [true, false, true, false, false, true, false, false, false, false, false, false, false, false]),
          (2, [true, false, true, false, false, true, false, false, false, false, false, false, false, false]), (2, [true, false, true, false, false, true, false, false, false, false, false, false, false, false]),
          (2, [true, false, true, false, false, true, false, false, false, false, false, false, false, false]), (2, [true, false, true, false, false, true, false, false, false, false, false, false, false, false]),
          (2, [true, false, true, false, false, true, false, false, false, false, false, false, false, false]), (2, [true, false, true, false, false, true, false, false, false, false, false, false, false, false]),
          (2, [true, false, true, false, false, true, false, false, false, false, false, false, false, false]), (41, [true, false, false, false, false, false, false, false, false, false])]),
          (86017, 21504, [true, false, true, false, true, false, false, false, false, false, false, false, false, false, false], [(2, [true, false, true, false, true, false, false, false, false, false, false, false, false, false, false]), (2, [true, false, true, false, true, false, false, false, false, false, false, false, false, false, false]),
          (2, [true, false, true, false, true, false, false, false, false, false, false, false, false, false, false]), (2, [true, false, true, false, true, false, false, false, false, false, false, false, false, false, false]),
          (2, [true, false, true, false, true, false, false, false, false, false, false, false, false, false, false]), (2, [true, false, true, false, true, false, false, false, false, false, false, false, false, false, false]),
          (2, [true, false, true, false, true, false, false, false, false, false, false, false, false, false, false]), (2, [true, false, true, false, true, false, false, false, false, false, false, false, false, false, false]),
          (2, [true, false, true, false, true, false, false, false, false, false, false, false, false, false, false]), (2, [true, false, true, false, true, false, false, false, false, false, false, false, false, false, false]),
          (2, [true, false, true, false, true, false, false, false, false, false, false, false, false, false, false]), (3, [true, true, true, false, false, false, false, false, false, false, false, false, false, false]),
          (7, [true, true, false, false, false, false, false, false, false, false, false, false, false])]),
          (87041, 21760, [true, false, true, false, true, false, true, false, false, false, false, false, false, false, false], [(2, [true, false, true, false, true, false, true, false, false, false, false, false, false, false, false]), (2, [true, false, true, false, true, false, true, false, false, false, false, false, false, false, false]),
          (2, [true, false, true, false, true, false, true, false, false, false, false, false, false, false, false]), (2, [true, false, true, false, true, false, true, false, false, false, false, false, false, false, false]),
          (2, [true, false, true, false, true, false, true, false, false, false, false, false, false, false, false]), (2, [true, false, true, false, true, false, true, false, false, false, false, false, false, false, false]),
          (2, [true, false, true, false, true, false, true, false, false, false, false, false, false, false, false]), (2, [true, false, true, false, true, false, true, false, false, false, false, false, false, false, false]),
          (2, [true, false, true, false, true, false, true, false, false, false, false, false, false, false, false]), (5, [true, false, false, false, true, false, false, false, false, false, false, false, false, false]),
          (17, [true, false, true, false, false, false, false, false, false, false, false, false])]),
          (95233, 23808, [true, false, true, true, true, false, true, false, false, false, false, false, false, false, false], [(2, [true, false, true, true, true, false, true, false, false, false, false, false, false, false, false]), (2, [true, false, true, true, true, false, true, false, false, false, false, false, false, false, false]),
          (2, [true, false, true, true, true, false, true, false, false, false, false, false, false, false, false]), (2, [true, false, true, true, true, false, true, false, false, false, false, false, false, false, false]),
          (2, [true, false, true, true, true, false, true, false, false, false, false, false, false, false, false]), (2, [true, false, true, true, true, false, true, false, false, false, false, false, false, false, false]),
          (2, [true, false, true, true, true, false, true, false, false, false, false, false, false, false, false]), (2, [true, false, true, true, true, false, true, false, false, false, false, false, false, false, false]),
          (2, [true, false, true, true, true, false, true, false, false, false, false, false, false, false, false]), (3, [true, true, true, true, true, false, false, false, false, false, false, false, false, false]),
          (31, [true, true, false, false, false, false, false, false, false, false, false])]),
          (101377, 2304, [true, false, false, true, false, false, false, false, false, false, false, false], [(2, [true, false, false, true, false, false, false, false, false, false, false, false]), (2, [true, false, false, true, false, false, false, false, false, false, false, false]),
          (2, [true, false, false, true, false, false, false, false, false, false, false, false]), (2, [true, false, false, true, false, false, false, false, false, false, false, false]),
          (2, [true, false, false, true, false, false, false, false, false, false, false, false]), (2, [true, false, false, true, false, false, false, false, false, false, false, false]),
          (2, [true, false, false, true, false, false, false, false, false, false, false, false]), (2, [true, false, false, true, false, false, false, false, false, false, false, false]),
          (2, [true, false, false, true, false, false, false, false, false, false, false, false]), (3, [true, true, false, false, false, false, false, false, false, false, false]),
          (3, [true, true, false, false, false, false, false, false, false, false, false])]),
          (114689, 4096, [true, false, false, false, false, false, false, false, false, false, false, false, false], [(2, [true, false, false, false, false, false, false, false, false, false, false, false, false]), (2, [true, false, false, false, false, false, false, false, false, false, false, false, false]),
          (2, [true, false, false, false, false, false, false, false, false, false, false, false, false]), (2, [true, false, false, false, false, false, false, false, false, false, false, false, false]),
          (2, [true, false, false, false, false, false, false, false, false, false, false, false, false]), (2, [true, false, false, false, false, false, false, false, false, false, false, false, false]),
          (2, [true, false, false, false, false, false, false, false, false, false, false, false, false]), (2, [true, false, false, false, false, false, false, false, false, false, false, false, false]),
          (2, [true, false, false, false, false, false, false, false, false, false, false, false, false]), (2, [true, false, false, false, false, false, false, false, false, false, false, false, false]),
          (2, [true, false, false, false, false, false, false, false, false, false, false, false, false]), (2, [true, false, false, false, false, false, false, false, false, false, false, false, false]),
          (2, [true, false, false, false, false, false, false, false, false, false, false, false, false])]),
          (119809, 29952, [true, true, true, false, true, false, true, false, false, false, false, false, false, false, false], [(2, [true, true, true, false, true, false, true, false, false, false, false, false, false, false, false]), (2, [true, true, true, false, true, false, true, false, false, false, false, false, false, false, false]),
          (2, [true, true, true, false, true, false, true, false, false, false, false, false, false, false, false]), (2, [true, true, true, false, true, false, true, false, false, false, false, false, false, false, false]),
          (2, [true, true, true, false, true, false, true, false, false, false, false, false, false, false, false]), (2, [true, true, true, false, true, false, true, false, false, false, false, false, false, false, false]),
          (2, [true, true, true, false, true, false, true, false, false, false, false, false, false, false, false]), (2, [true, true, true, false, true, false, true, false, false, false, false, false, false, false, false]),
          (2, [true, true, true, false, true, false, true, false, false, false, false, false, false, false, false]), (3, [true, false, false, true, true, true, false, false, false, false, false, false, false, false, false]),
          (3, [true, false, false, true, true, true, false, false, false, false, false, false, false, false, false]), (13, [true, false, false, true, false, false, false, false, false, false, false, false, false])]),
          (120833, 30208, [true, true, true, false, true, true, false, false, false, false, false, false, false, false, false], [(2, [true, true, true, false, true, true, false, false, false, false, false, false, false, false, false]), (2, [true, true, true, false, true, true, false, false, false, false, false, false, false, false, false]),
          (2, [true, true, true, false, true, true, false, false, false, false, false, false, false, false, false]), (2, [true, true, true, false, true, true, false, false, false, false, false, false, false, false, false]),
          (2, [true, true, true, false, true, true, false, false, false, false, false, false, false, false, false]), (2, [true, true, true, false, true, true, false, false, false, false, false, false, false, false, false]),
          (2, [true, true, true, false, true, true, false, false, false, false, false, false, false, false, false]), (2, [true, true, true, false, true, true, false, false, false, false, false, false, false, false, false]),
          (2, [true, true, true, false, true, true, false, false, false, false, false, false, false, false, false]), (2, [true, true, true, false, true, true, false, false, false, false, false, false, false, false, false]),
          (59, [true, false, false, false, false, false, false, false, false, false, false])]),
          (133121, 33280, [true, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false], [(2, [true, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false]), (2, [true, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false]),
          (2, [true, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false]), (2, [true, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false]),
          (2, [true, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false]), (2, [true, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false]),
          (2, [true, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false]), (2, [true, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false]),
          (2, [true, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false]), (2, [true, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false]),
          (5, [true, true, false, true, false, false, false, false, false, false, false, false, false, false]), (13, [true, false, true, false, false, false, false, false, false, false, false, false, false])]),
          (147457, 9216, [true, false, false, true, false, false, false, false, false, false, false, false, false, false], [(2, [true, false, false, true, false, false, false, false, false, false, false, false, false, false]), (2, [true, false, false, true, false, false, false, false, false, false, false, false, false, false]),
          (2, [true, false, false, true, false, false, false, false, false, false, false, false, false, false]), (2, [true, false, false, true, false, false, false, false, false, false, false, false, false, false]),
          (2, [true, false, false, true, false, false, false, false, false, false, false, false, false, false]), (2, [true, false, false, true, false, false, false, false, false, false, false, false, false, false]),
          (2, [true, false, false, true, false, false, false, false, false, false, false, false, false, false]), (2, [true, false, false, true, false, false, false, false, false, false, false, false, false, false]),
          (2, [true, false, false, true, false, false, false, false, false, false, false, false, false, false]), (2, [true, false, false, true, false, false, false, false, false, false, false, false, false, false]),
          (2, [true, false, false, true, false, false, false, false, false, false, false, false, false, false]), (3, [true, true, false, false, false, false, false, false, false, false, false, false, false]),
          (3, [true, true, false, false, false, false, false, false, false, false, false, false, false])]),
          (151553, 9472, [true, false, false, true, false, true, false, false, false, false, false, false, false, false], [(2, [true, false, false, true, false, true, false, false, false, false, false, false, false, false]), (2, [true, false, false, true, false, true, false, false, false, false, false, false, false, false]),
          (2, [true, false, false, true, false, true, false, false, false, false, false, false, false, false]), (2, [true, false, false, true, false, true, false, false, false, false, false, false, false, false]),
          (2, [true, false, false, true, false, true, false, false, false, false, false, false, false, false]), (2, [true, false, false, true, false, true, false, false, false, false, false, false, false, false]),
          (2, [true, false, false, true, false, true, false, false, false, false, false, false, false, false]), (2, [true, false, false, true, false, true, false, false, false, false, false, false, false, false]),
          (2, [true, false, false, true, false, true, false, false, false, false, false, false, false, false]), (37, [true, false, false, false, false, false, false, false, false, false])]),
          (163841, 40960, [true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false], [(2, [true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false]), (2, [true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false]),
          (2, [true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false]), (2, [true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false]),
          (2, [true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false]), (2, [true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false]),
          (2, [true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false]), (2, [true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false]),
          (2, [true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false]), (2, [true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false]),
          (2, [true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false]), (2, [true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false]),
          (2, [true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false]), (2, [true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false]),
          (5, [true, false, false, false, false, false, false, false, false, false, false, false, false, false, false])]),
          (184321, 46080, [true, false, true, true, false, true, false, false, false, false, false, false, false, false, false, false], [(2, [true, false, true, true, false, true, false, false, false, false, false, false, false, false, false, false]), (2, [true, false, true, true, false, true, false, false, false, false, false, false, false, false, false, false]),
          (2, [true, false, true, true, false, true, false, false, false, false, false, false, false, false, false, false]), (2, [true, false, true, true, false, true, false, false, false, false, false, false, false, false, false, false]),
          (2, [true, false, true, true, false, true, false, false, false, false, false, false, false, false, false, false]), (2, [true, false, true, true, false, true, false, false, false, false, false, false, false, false, false, false]),
          (2, [true, false, true, true, false, true, false, false, false, false, false, false, false, false, false, false]), (2, [true, false, true, true, false, true, false, false, false, false, false, false, false, false, false, false]),
          (2, [true, false, true, true, false, true, false, false, false, false, false, false, false, false, false, false]), (2, [true, false, true, true, false, true, false, false, false, false, false, false, false, false, false, false]),
          (2, [true, false, true, true, false, true, false, false, false, false, false, false, false, false, false, false]), (3, [true, true, true, true, false, false, false, false, false, false, false, false, false, false, false]),
          (3, [true, true, true, true, false, false, false, false, false, false, false, false, false, false, false]), (5, [true, false, false, true, false, false, false, false, false, false, false, false, false, false, false])]),
          (187393, 46848, [true, false, true, true, false, true, true, true, false, false, false, false, false, false, false, false], [(2, [true, false, true, true, false, true, true, true, false, false, false, false, false, false, false, false]), (2, [true, false, true, true, false, true, true, true, false, false, false, false, false, false, false, false]),
          (2, [true, false, true, true, false, true, true, true, false, false, false, false, false, false, false, false]), (2, [true, false, true, true, false, true, true, true, false, false, false, false, false, false, false, false]),
          (2, [true, false, true, true, false, true, true, true, false, false, false, false, false, false, false, false]), (2, [true, false, true, true, false, true, true, true, false, false, false, false, false, false, false, false]),
          (2, [true, false, true, true, false, true, true, true, false, false, false, false, false, false, false, false]), (2, [true, false, true, true, false, true, true, true, false, false, false, false, false, false, false, false]),
          (2, [true, false, true, true, false, true, true, true, false, false, false, false, false, false, false, false]), (3, [true, true, true, true, false, true, false, false, false, false, false, false, false, false, false]),
          (61, [true, true, false, false, false, false, false, false, false, false, false])]),
          (188417, 47104, [true, false, true, true, true, false, false, false, false, false, false, false, false, false, false, false], [(2, [true, false, true, true, true, false, false, false, false, false, false, false, false, false, false, false]), (2, [true, false, true, true, true, false, false, false, false, false, false, false, false, false, false, false]),
          (2, [true, false, true, true, true, false, false, false, false, false, false, false, false, false, false, false]), (2, [true, false, true, true, true, false, false, false, false, false, false, false, false, false, false, false]),
          (2, [true, false, true, true, true, false, false, false, false, false, false, false, false, false, false, false]), (2, [true, false, true, true, true, false, false, false, false, false, false, false, false, false, false, false]),
          (2, [true, false, true, true, true, false, false, false, false, false, false, false, false, false, false, false]), (2, [true, false, true, true, true, false, false, false, false, false, false, false, false, false, false, false]),
          (2, [true, false, true, true, true, false, false, false, false, false, false, false, false, false, false, false]), (2, [true, false, true, true, true, false, false, false, false, false, false, false, false, false, false, false]),
          (2, [true, false, true, true, true, false, false, false, false, false, false, false, false, false, false, false]), (2, [true, false, true, true, true, false, false, false, false, false, false, false, false, false, false, false]),
          (23, [true, false, false, false, false, false, false, false, false, false, false, false, false])]),
          (228353, 57088, [true, true, false, true, true, true, true, true, false, false, false, false, false, false, false, false], [(2, [true, true, false, true, true, true, true, true, false, false, false, false, false, false, false, false]), (2, [true, true, false, true, true, true, true, true, false, false, false, false, false, false, false, false]),
          (2, [true, true, false, true, true, true, true, true, false, false, false, false, false, false, false, false]), (2, [true, true, false, true, true, true, true, true, false, false, false, false, false, false, false, false]),
          (2, [true, true, false, true, true, true, true, true, false, false, false, false, false, false, false, false]), (2, [true, true, false, true, true, true, true, true, false, false, false, false, false, false, false, false]),
          (2, [true, true, false, true, true, true, true, true, false, false, false, false, false, false, false, false]), (2, [true, true, false, true, true, true, true, true, false, false, false, false, false, false, false, false]),
          (2, [true, true, false, true, true, true, true, true, false, false, false, false, false, false, false, false]), (223, [true, false, false, false, false, false, false, false, false, false])]),
          (242689, 20224, [true, false, false, true, true, true, true, false, false, false, false, false, false, false, false], [(2, [true, false, false, true, true, true, true, false, false, false, false, false, false, false, false]), (2, [true, false, false, true, true, true, true, false, false, false, false, false, false, false, false]),
          (2, [true, false, false, true, true, true, true, false, false, false, false, false, false, false, false]), (2, [true, false, false, true, true, true, true, false, false, false, false, false, false, false, false]),
          (2, [true, false, false, true, true, true, true, false, false, false, false, false, false, false, false]), (2, [true, false, false, true, true, true, true, false, false, false, false, false, false, false, false]),
          (2, [true, false, false, true, true, true, true, false, false, false, false, false, false, false, false]), (2, [true, false, false, true, true, true, true, false, false, false, false, false, false, false, false]),
          (2, [true, false, false, true, true, true, true, false, false, false, false, false, false, false, false]), (79, [true, false, false, false, false, false, false, false, false, false])]),
          (249857, 31232, [true, true, true, true, false, true, false, false, false, false, false, false, false, false, false], [(2, [true, true, true, true, false, true, false, false, false, false, false, false, false, false, false]), (2, [true, true, true, true, false, true, false, false, false, false, false, false, false, false, false]),
          (2, [true, true, true, true, false, true, false, false, false, false, false, false, false, false, false]), (2, [true, true, true, true, false, true, false, false, false, false, false, false, false, false, false]),
          (2, [true, true, true, true, false, true, false, false, false, false, false, false, false, false, false]), (2, [true, true, true, true, false, true, false, false, false, false, false, false, false, false, false]),
          (2, [true, true, true, true, false, true, false, false, false, false, false, false, false, false, false]), (2, [true, true, true, true, false, true, false, false, false, false, false, false, false, false, false]),
          (2, [true, true, true, true, false, true, false, false, false, false, false, false, false, false, false]), (2, [true, true, true, true, false, true, false, false, false, false, false, false, false, false, false]),
          (61, [true, false, false, false, false, false, false, false, false, false, false])])]
  let group2 : List (ℕ × ℕ) := [(12289, 3072), (64513, 16128), (76801, 19200), (79873, 19968), (86017, 21504),
          (95233, 23808), (101377, 2304), (119809, 29952), (147457, 9216), (184321, 46080),
          (187393, 46848)]
  let group3 : List (ℕ × ℕ) := [(13313, 3328), (37889, 9472), (39937, 3328), (40961, 5120), (61441, 2560),
          (80897, 20224), (83969, 10496), (87041, 21760), (120833, 30208), (133121, 33280),
          (151553, 9472), (163841, 40960), (188417, 47104), (228353, 57088), (242689, 20224),
          (249857, 31232)]
  let binaryValue (bits : List Bool) :=
    bits.foldl (fun x bit => if bit then 2 * x + 1 else 2 * x) 0
  let modularValue (s : ℕ) (bits : List Bool) := bits.foldl
    (fun x bit => if bit then (x * x % s) * (2 % s) % s else x * x % s) 1
  have checkOrders : ∀ row ∈ rows,
      let s := row.1
      let d := row.2.1
      let bits := row.2.2.1
      let tests := row.2.2.2
      2304 ≤ d ∧ (s % 3 = 2 → 12500 ≤ s) ∧
      (tests.map Prod.fst).prod = 2 * d ∧ binaryValue bits = d ∧
      modularValue s bits = s - 1 ∧
      (∀ test ∈ tests, test.1.Prime ∧ binaryValue test.2 = (2 * d) / test.1 ∧
        modularValue s test.2 % s ≠ 1 % s) ∧
      ((s, d) = (114689, 4096) ∨ (s, d) ∈ group2 ∨ (s, d) ∈ group3) := by decide +kernel
  have checkPrimes : rows.map Prod.fst = [12289, 13313, 37889, 39937, 40961, 61441, 64513, 76801, 79873, 80897,
          83969, 86017, 87041, 95233, 101377, 114689, 119809, 120833, 133121, 147457,
          151553, 163841, 184321, 187393, 188417, 228353, 242689, 249857] := by decide +kernel
  have hsmallr : 2 < r := by omega
  have hex : r ∈ rows.map Prod.fst := checkPrimes.symm ▸ supplier_list hrmax hrmin hrmod hprime hseed h256
  obtain ⟨⟨s, d, bits, tests⟩, hrow, hs⟩ := List.mem_map.mp hex
  change s = r at hs
  subst s
  obtain ⟨hd, hlarge, hprod, hbits, hhalf, htest, hcases⟩ := checkOrders (r, d, bits, tests) hrow
  have hpowers : ∀ p ∈ tests.map Prod.fst, p.Prime ∧ (2 : ZMod r) ^ ((2 * d) / p) ≠ 1 := by
    intro p hp
    obtain ⟨⟨q, witness⟩, hq, rfl⟩ := List.mem_map.mp hp
    obtain ⟨hpPrime, he, hn⟩ := htest (q, witness) hq
    refine ⟨hpPrime, ?_⟩
    rw [power_eq_of_bits witness he (rfl : modularValue r witness = _)]
    exact zmod_ne_one hn
  have ha := certified_residue hprime hsmallr hd hprod (power_eq_of_bits bits hbits hhalf) hpowers hseed
  have hmin : 2304 ≤ a := hd.trans (ha ▸ Nat.mod_le a (2 * d))
  refine ⟨hmin, hlarge, ?_⟩
  rcases hcases with hpure | hgroup2 | hgroup3
  · obtain ⟨hr, he⟩ := Prod.mk.inj hpure
    change d = 4096 at he
    change a % (2 * d) = d at ha
    rw [he] at ha
    exact Or.inl ⟨hr, ha⟩
  · exact Or.inr (Or.inl ⟨d, hgroup2, ha⟩)
  · exact Or.inr (Or.inr ⟨d, hgroup3, ha⟩)

/-- The supplier with pure power-of-two half-order. -/
def H1 : Prop :=
  let r := 114689
    ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
      ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
      (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
      4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
      (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
        ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
        (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
        ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
      16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 → 31 ∣ n →
      (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
        q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
      223 ∣ n → 991 ∣ n → 1783 ∣ n → 2304 ≤ padicValNat 2 n →
      2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) → 2 ≤ S.card → S.card ≤ 20 → r ∈ S →
      r ∣ 2 ^ padicValNat 2 n + 1 → 256 ∣ padicValNat 2 n → ¬ 16384 ∣ padicValNat 2 n →
      padicValNat 2 n % 8192 = 4096 → padicValNat 2 n ≤ A

/-- The eleven supplier classes whose half-order is divisible by three. -/
def H2 : Prop :=
  ∀ r : ℕ,
    ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
      ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
      (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
      4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
      (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
        ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
        (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
        ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
      16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 → 31 ∣ n →
      (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
        q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
      223 ∣ n → 991 ∣ n → 1783 ∣ n → 2304 ≤ padicValNat 2 n →
      2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) → 2 ≤ S.card → S.card ≤ 20 → r ∈ S →
      r ∣ 2 ^ padicValNat 2 n + 1 → 256 ∣ padicValNat 2 n → ¬ 16384 ∣ padicValNat 2 n →
      (∃ d : ℕ, (r, d) ∈ [(12289, 3072), (64513, 16128), (76801, 19200), (79873, 19968), (86017, 21504),
          (95233, 23808), (101377, 2304), (119809, 29952), (147457, 9216), (184321, 46080),
          (187393, 46848)] ∧ padicValNat 2 n % (2 * d) = d) → padicValNat 2 n ≤ A

/-- The sixteen other supplier classes with a nontrivial odd part. -/
def H3 : Prop :=
  ∀ r : ℕ,
    ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
      ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
      (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
      4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
      (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
        ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
        (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
        ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
      16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 → 31 ∣ n →
      (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
        q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
      223 ∣ n → 991 ∣ n → 1783 ∣ n → 2304 ≤ padicValNat 2 n →
      2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) → 2 ≤ S.card → S.card ≤ 20 → r ∈ S →
      r ∣ 2 ^ padicValNat 2 n + 1 → 256 ∣ padicValNat 2 n → ¬ 16384 ∣ padicValNat 2 n →
      (∃ d : ℕ, (r, d) ∈ [(13313, 3328), (37889, 9472), (39937, 3328), (40961, 5120), (61441, 2560),
          (80897, 20224), (83969, 10496), (87041, 21760), (120833, 30208), (133121, 33280),
          (151553, 9472), (163841, 40960), (188417, 47104), (228353, 57088), (242689, 20224),
          (249857, 31232)] ∧ padicValNat 2 n % (2 * d) = d) → padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1.H4 := by
  intro hOne hTwo hThree r hrmax hrmin hrmod _ _
  obtain ⟨A1, b1⟩ := hOne
  obtain ⟨A2, b2⟩ := hTwo r
  obtain ⟨A3, b3⟩ := hThree r
  refine ⟨max A1 (max A2 A3), ?_⟩
  intro n hn hnsq S hS hSmin hcap h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall
    h223 h991 h1783 h256min hthick hcard hrS hseed h256 h16384
  have hprime : r.Prime := ((hS r).mp hrS).1
  obtain ⟨hmin, hlarge, hcases⟩ := supplier_certificate hrmax hrmin hrmod hprime hseed h256
  have hw : ∃ s ∈ S, s % 3 = 2 := by
    obtain ⟨s, hs, _, hs3⟩ := (hN S (Finset.Subset.rfl) (fun p hp =>
      ⟨((hS p).mp hp).1, hSmin p hp⟩) hcap).1
    exact ⟨s, hs, hs3⟩
  have hcard' := repeated_card_lower hrS hlarge hw hthick
  rcases hcases with hpure | hgroup2 | hgroup3
  · obtain ⟨rfl, ha⟩ := hpure
    exact (b1 n hn hnsq S hS hSmin hcap h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall
      h223 h991 h1783 hmin hthick hcard' hcard hrS hseed h256 h16384 ha).trans (le_max_left ..)
  · exact (b2 n hn hnsq S hS hSmin hcap h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall
      h223 h991 h1783 hmin hthick hcard' hcard hrS hseed h256 h16384 hgroup2).trans
        ((le_max_left A2 A3).trans (le_max_right ..))
  · exact (b3 n hn hnsq S hS hSmin hcap h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall
      h223 h991 h1783 hmin hthick hcard' hcard hrS hseed h256 h16384 hgroup3).trans
        ((le_max_right A2 A3).trans (le_max_right ..))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H4_R1
