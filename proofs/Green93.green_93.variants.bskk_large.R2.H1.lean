import OMAReductions.R_Green93_green_93_variants_bskk_large_R2

/-!
Proof of Green93.green_93.variants.bskk_large.R2.H1.

Combines the exact complex-exponential geometric-sum identity with Mathlib's
trigonometric bounds and finite rational-certified interval sums modulo 210.
-/

namespace Green93H1Proof

open scoped BigOperators

private def sym (m : ℕ) : ℕ :=
  let r := m % 210
  if r ≤ 105 then r else 210 - r

private def loSin (r : ℕ) : ℕ :=
  if r ≤ 52 then
    if r ≤ 26 then
      if r ≤ 13 then
        if r ≤ 6 then
          if r ≤ 3 then
            (if r ≤ 1 then (if r ≤ 0 then 0 else 149) else (if r ≤ 2 then 299 else 448))
          else
            (if r ≤ 5 then (if r ≤ 4 then 598 else 747) else 896)
        else
          if r ≤ 10 then
            (if r ≤ 8 then (if r ≤ 7 then 1045 else 1193) else (if r ≤ 9 then 1342 else 1490))
          else
            (if r ≤ 12 then (if r ≤ 11 then 1638 else 1785) else 1932)
      else
        if r ≤ 20 then
          if r ≤ 17 then
            (if r ≤ 15 then (if r ≤ 14 then 2079 else 2225) else (if r ≤ 16 then 2370 else 2515))
          else
            (if r ≤ 19 then (if r ≤ 18 then 2660 else 2804) else 2947)
        else
          if r ≤ 23 then
            (if r ≤ 22 then (if r ≤ 21 then 3089 else 3231) else 3372)
          else
            (if r ≤ 25 then (if r ≤ 24 then 3513 else 3652) else 3791)
    else
      if r ≤ 39 then
        if r ≤ 33 then
          if r ≤ 30 then
            (if r ≤ 28 then (if r ≤ 27 then 3929 else 4066) else (if r ≤ 29 then 4202 else 4337))
          else
            (if r ≤ 32 then (if r ≤ 31 then 4471 else 4604) else 4736)
        else
          if r ≤ 36 then
            (if r ≤ 35 then (if r ≤ 34 then 4866 else 4996) else 5125)
          else
            (if r ≤ 38 then (if r ≤ 37 then 5252 else 5378) else 5503)
      else
        if r ≤ 46 then
          if r ≤ 43 then
            (if r ≤ 41 then (if r ≤ 40 then 5626 else 5748) else (if r ≤ 42 then 5869 else 5988))
          else
            (if r ≤ 45 then (if r ≤ 44 then 6106 else 6223) else 6338)
        else
          if r ≤ 49 then
            (if r ≤ 48 then (if r ≤ 47 then 6451 else 6563) else 6673)
          else
            (if r ≤ 51 then (if r ≤ 50 then 6782 else 6889) else 6994)
  else
    if r ≤ 79 then
      if r ≤ 66 then
        if r ≤ 59 then
          if r ≤ 56 then
            (if r ≤ 54 then (if r ≤ 53 then 6974 else 7089) else (if r ≤ 55 then 7202 else 7313))
          else
            (if r ≤ 58 then (if r ≤ 57 then 7421 else 7527) else 7631)
        else
          if r ≤ 63 then
            (if r ≤ 61 then (if r ≤ 60 then 7733 else 7833) else (if r ≤ 62 then 7930 else 8025))
          else
            (if r ≤ 65 then (if r ≤ 64 then 8118 else 8209) else 8297)
      else
        if r ≤ 73 then
          if r ≤ 70 then
            (if r ≤ 68 then (if r ≤ 67 then 8383 else 8467) else (if r ≤ 69 then 8549 else 8629))
          else
            (if r ≤ 72 then (if r ≤ 71 then 8706 else 8781) else 8853)
        else
          if r ≤ 76 then
            (if r ≤ 75 then (if r ≤ 74 then 8924 else 8992) else 9058)
          else
            (if r ≤ 78 then (if r ≤ 77 then 9122 else 9184) else 9243)
    else
      if r ≤ 92 then
        if r ≤ 86 then
          if r ≤ 83 then
            (if r ≤ 81 then (if r ≤ 80 then 9300 else 9355) else (if r ≤ 82 then 9407 else 9458))
          else
            (if r ≤ 85 then (if r ≤ 84 then 9506 else 9552) else 9595)
        else
          if r ≤ 89 then
            (if r ≤ 88 then (if r ≤ 87 then 9637 else 9676) else 9713)
          else
            (if r ≤ 91 then (if r ≤ 90 then 9748 else 9780) else 9810)
      else
        if r ≤ 99 then
          if r ≤ 96 then
            (if r ≤ 94 then (if r ≤ 93 then 9838 else 9864) else (if r ≤ 95 then 9888 else 9909))
          else
            (if r ≤ 98 then (if r ≤ 97 then 9928 else 9945) else 9959)
        else
          if r ≤ 102 then
            (if r ≤ 101 then (if r ≤ 100 then 9971 else 9982) else 9989)
          else
            (if r ≤ 104 then (if r ≤ 103 then 9995 else 9998) else 10000)

private def hiSin (r : ℕ) : ℕ :=
  if r ≤ 52 then
    if r ≤ 26 then
      if r ≤ 13 then
        if r ≤ 6 then
          if r ≤ 3 then
            (if r ≤ 1 then (if r ≤ 0 then 0 else 150) else (if r ≤ 2 then 300 else 449))
          else
            (if r ≤ 5 then (if r ≤ 4 then 599 else 748) else 897)
        else
          if r ≤ 10 then
            (if r ≤ 8 then (if r ≤ 7 then 1046 else 1194) else (if r ≤ 9 then 1343 else 1491))
          else
            (if r ≤ 12 then (if r ≤ 11 then 1639 else 1786) else 1933)
      else
        if r ≤ 20 then
          if r ≤ 17 then
            (if r ≤ 15 then (if r ≤ 14 then 2080 else 2226) else (if r ≤ 16 then 2371 else 2516))
          else
            (if r ≤ 19 then (if r ≤ 18 then 2661 else 2805) else 2948)
        else
          if r ≤ 23 then
            (if r ≤ 22 then (if r ≤ 21 then 3091 else 3233) else 3374)
          else
            (if r ≤ 25 then (if r ≤ 24 then 3514 else 3654) else 3793)
    else
      if r ≤ 39 then
        if r ≤ 33 then
          if r ≤ 30 then
            (if r ≤ 28 then (if r ≤ 27 then 3931 else 4068) else (if r ≤ 29 then 4204 else 4339))
          else
            (if r ≤ 32 then (if r ≤ 31 then 4474 else 4607) else 4739)
        else
          if r ≤ 36 then
            (if r ≤ 35 then (if r ≤ 34 then 4870 else 5001) else 5130)
          else
            (if r ≤ 38 then (if r ≤ 37 then 5257 else 5384) else 5510)
      else
        if r ≤ 46 then
          if r ≤ 43 then
            (if r ≤ 41 then (if r ≤ 40 then 5634 else 5757) else (if r ≤ 42 then 5878 else 5999))
          else
            (if r ≤ 45 then (if r ≤ 44 then 6118 else 6236) else 6352)
        else
          if r ≤ 49 then
            (if r ≤ 48 then (if r ≤ 47 then 6467 else 6580) else 6692)
          else
            (if r ≤ 51 then (if r ≤ 50 then 6802 else 6911) else 7019)
  else
    if r ≤ 79 then
      if r ≤ 66 then
        if r ≤ 59 then
          if r ≤ 56 then
            (if r ≤ 54 then (if r ≤ 53 then 7125 else 7229) else (if r ≤ 55 then 7332 else 7433))
          else
            (if r ≤ 58 then (if r ≤ 57 then 7532 else 7630) else 7726)
        else
          if r ≤ 63 then
            (if r ≤ 61 then (if r ≤ 60 then 7820 else 7912) else (if r ≤ 62 then 8003 else 8092))
          else
            (if r ≤ 65 then (if r ≤ 64 then 8179 else 8265) else 8348)
      else
        if r ≤ 73 then
          if r ≤ 70 then
            (if r ≤ 68 then (if r ≤ 67 then 8430 else 8510) else (if r ≤ 69 then 8587 else 8663))
          else
            (if r ≤ 72 then (if r ≤ 71 then 8738 else 8810) else 8880)
        else
          if r ≤ 76 then
            (if r ≤ 75 then (if r ≤ 74 then 8948 else 9015) else 9079)
          else
            (if r ≤ 78 then (if r ≤ 77 then 9141 else 9202) else 9260)
    else
      if r ≤ 92 then
        if r ≤ 86 then
          if r ≤ 83 then
            (if r ≤ 81 then (if r ≤ 80 then 9316 else 9370) else (if r ≤ 82 then 9422 else 9473))
          else
            (if r ≤ 85 then (if r ≤ 84 then 9521 else 9567) else 9611)
        else
          if r ≤ 89 then
            (if r ≤ 88 then (if r ≤ 87 then 9652 else 9692) else 9730)
          else
            (if r ≤ 91 then (if r ≤ 90 then 9765 else 9799) else 9830)
      else
        if r ≤ 99 then
          if r ≤ 96 then
            (if r ≤ 94 then (if r ≤ 93 then 9859 else 9886) else (if r ≤ 95 then 9911 else 9934))
          else
            (if r ≤ 98 then (if r ≤ 97 then 9955 else 9974) else 9990)
        else
          if r ≤ 102 then
            (if r ≤ 101 then (if r ≤ 100 then 10000 else 10000) else 10000)
          else
            (if r ≤ 104 then (if r ≤ 103 then 10000 else 10000) else 10000)

private def sqLo : ℕ → ℕ
  | 2 => 14142
  | 3 => 17320
  | 5 => 22360
  | 6 => 24494
  | 7 => 26457
  | 10 => 31622
  | 14 => 37416
  | 15 => 38729
  | 21 => 45825
  | 30 => 54772
  | 35 => 59160
  | 42 => 64807
  | 70 => 83666
  | 105 => 102469
  | 210 => 144913
  | _ => 0

private def termCrude (N0 r : ℕ) : ℕ :=
  if r = 0 then 1000000
  else min 1000000 ((1000000 * 10000 + N0 * loSin r - 1) / (N0 * loSin r))

private def termExact (N k : ℕ) : ℕ :=
  let rk := sym k
  let rn := sym (k * N)
  if rk = 0 then 1000000
  else if rn = 0 then 0
  else min 1000000 ((1000000 * hiSin rn + N * loSin rk - 1) / (N * loSin rk))

private def divisors210 : List ℕ :=
  [2, 3, 5, 6, 7, 10, 14, 15, 21, 30, 35, 42, 70, 105, 210]

private def checkLo1 (r : ℕ) : Bool :=
  decide (0 < loSin r) &&
    decide (loSin r * (6 * 420000 ^ 3) ≤ 10000 * (6 * 420000 ^ 2 * (6283 * r) - (6283 * r) ^ 3))

private def checkLo2 (r : ℕ) : Bool :=
  decide (0 < loSin r) &&
    decide (6283 * r ≤ 659736) &&
    decide (loSin r * (2 * 420000 ^ 2) ≤ 10000 * (2 * 420000 ^ 2 - (659736 - 6283 * r) ^ 2))

private def checkHi (r : ℕ) : Bool :=
  let a := 1309 * r
  decide (hiSin r = 10000) ||
    decide (10000 * (120 * 87500 ^ 4 * a + a ^ 5) ≤
      hiSin r * (120 * 87500 ^ 5) + 10000 * (20 * 87500 ^ 2 * a ^ 3))

private def checkCrudePair (Q l : ℕ) : Bool :=
  let N0 := if Q = 210 then 53 else 35
  let tot := ((List.range Q).map fun k => termCrude N0 (sym (k * (210 / Q) + l * Q))).sum
  decide (200 * 10000 * tot ≤ 199 * 1000000 * sqLo Q)

private def checkExactN (N : ℕ) : Bool :=
  let tot := ((List.range 210).map fun k => termExact N k).sum
  decide (200 * 10000 * tot ≤ 199 * 1000000 * sqLo 210)

private def allLo1Ok : Bool := (List.range' 1 52).all checkLo1
private def allLo2Ok : Bool := (List.range' 53 52).all checkLo2
private def allHiOk : Bool := (List.range' 1 104).all checkHi
private def allSqOk : Bool := divisors210.all fun Q => decide (0 < sqLo Q) && decide (sqLo Q ^ 2 ≤ 100000000 * Q)
private def allCrudeOk : Bool := divisors210.all fun Q => (List.range (210 / Q)).all (checkCrudePair Q)
private def allExactOk : Bool := (List.range' 35 18).all checkExactN

private theorem h_lo1_ok : allLo1Ok = true := by decide +kernel
private theorem h_lo2_ok : allLo2Ok = true := by decide +kernel
private theorem h_hi_ok : allHiOk = true := by decide +kernel
private theorem h_sq_ok : allSqOk = true := by decide +kernel
private theorem h_crude_ok : allCrudeOk = true := by decide +kernel
private theorem h_exact_ok : allExactOk = true := by decide +kernel

private lemma sym_le (m : ℕ) : sym m ≤ 105 := by
  dsimp [sym]
  have hm := Nat.mod_lt m (by decide : 0 < 210)
  split_ifs <;> omega

private lemma cos_le_one_sub_sq_add_quartic {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  let f : ℝ → ℝ := fun t => 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t
  have hderiv : ∀ t : ℝ, HasDerivAt f (Real.sin t - (t - t ^ 3 / 6)) t := by
    intro t
    have hp2 := (hasDerivAt_pow 2 t).div_const (2 : ℝ)
    have hp4 := (hasDerivAt_pow 4 t).div_const (24 : ℝ)
    exact ((((hasDerivAt_const t (1 : ℝ)).sub hp2).add hp4).sub (Real.hasDerivAt_cos t)).congr_deriv
      (by simp; ring)
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact Continuous.continuousOn (by fun_prop)
    · exact Differentiable.differentiableOn (fun t => (hderiv t).differentiableAt)
    · intro t ht
      rw [(hderiv t).deriv]
      have ht0 : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
      linarith [Real.sin_ge_sub_cube ht0]
  have h0x := hmono (Set.mem_Ici.mpr le_rfl) hx hx
  dsimp only [f] at h0x
  norm_num at h0x
  linarith

private lemma sin_le_sub_cube_add_quintic {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  let f : ℝ → ℝ := fun t => t - t ^ 3 / 6 + t ^ 5 / 120 - Real.sin t
  have hderiv : ∀ t : ℝ, HasDerivAt f (1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t) t := by
    intro t
    have hp3 := (hasDerivAt_pow 3 t).div_const (6 : ℝ)
    have hp5 := (hasDerivAt_pow 5 t).div_const (120 : ℝ)
    have h1 : HasDerivAt (fun t : ℝ => t - t ^ 3 / 6 + t ^ 5 / 120) (1 - t ^ 2 / 2 + t ^ 4 / 24) t :=
      (((hasDerivAt_id t).sub hp3).add hp5).congr_deriv (by simp; ring)
    exact h1.sub (Real.hasDerivAt_sin t)
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact Continuous.continuousOn (by fun_prop)
    · exact Differentiable.differentiableOn (fun t => (hderiv t).differentiableAt)
    · intro t ht
      rw [(hderiv t).deriv]
      have ht0 : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
      linarith [cos_le_one_sub_sq_add_quartic ht0]
  have h0x := hmono (Set.mem_Ici.mpr le_rfl) hx hx
  dsimp only [f] at h0x
  norm_num at h0x
  linarith

private lemma abs_sin_sym (m : ℕ) :
    |Real.sin ((m : ℝ) * Real.pi / 210)| = Real.sin ((sym m : ℝ) * Real.pi / 210) := by
  have hdiv := Nat.mod_add_div m 210
  have heq : (m : ℝ) * Real.pi / 210 =
      ((m % 210 : ℕ) : ℝ) * Real.pi / 210 + ((m / 210 : ℕ) : ℤ) * Real.pi := by
    have hm : (m : ℝ) = ((m % 210 : ℕ) : ℝ) + 210 * ((m / 210 : ℕ) : ℝ) := by
      exact_mod_cast hdiv.symm
    rw [hm, Int.cast_natCast]
    ring
  rw [heq, Real.sin_add_int_mul_pi, abs_mul]
  have hpow : |(-1 : ℝ) ^ ((m / 210 : ℕ) : ℤ)| = 1 := by
    rw [abs_zpow, abs_neg, abs_one, one_zpow]
  rw [hpow, one_mul]
  have hm_lt : m % 210 < 210 := Nat.mod_lt m (by decide)
  have hnn : 0 ≤ Real.sin (((m % 210 : ℕ) : ℝ) * Real.pi / 210) := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) Real.pi_pos.le) (by norm_num)
    · have hle : ((m % 210 : ℕ) : ℝ) ≤ 210 := Nat.cast_le.mpr hm_lt.le
      nlinarith [Real.pi_pos]
  rw [abs_of_nonneg hnn]
  dsimp [sym]
  split_ifs with h
  · rfl
  · have hpi : ((m % 210 : ℕ) : ℝ) * Real.pi / 210 =
        Real.pi - ((210 - m % 210 : ℕ) : ℝ) * Real.pi / 210 := by
      have hle : m % 210 ≤ 210 := hm_lt.le
      rw [Nat.cast_sub hle]
      push_cast
      ring
    rw [hpi, Real.sin_pi_sub]

private lemma sin_sym_pos {r : ℕ} (hr0 : 0 < r) (hr1 : r ≤ 105) :
    0 < Real.sin ((r : ℝ) * Real.pi / 210) := by
  apply Real.sin_pos_of_pos_of_lt_pi
  · exact div_pos (mul_pos (Nat.cast_pos.mpr hr0) Real.pi_pos) (by norm_num)
  · have : (r : ℝ) ≤ 105 := Nat.cast_le.mpr hr1
    nlinarith [Real.pi_pos]

private lemma loSin_pos {r : ℕ} (hr0 : 0 < r) (hr1 : r ≤ 105) : 0 < loSin r := by
  by_cases h105 : r = 105
  · subst h105; decide
  · by_cases h52 : r ≤ 52
    · have hmem : r ∈ List.range' 1 52 := List.mem_range'.mpr ⟨r - 1, by omega, by omega⟩
      have hchk := List.all_eq_true.mp h_lo1_ok r hmem
      simp only [checkLo1, Bool.and_eq_true, decide_eq_true_eq] at hchk
      exact hchk.1
    · have hmem : r ∈ List.range' 53 52 := List.mem_range'.mpr ⟨r - 53, by omega, by omega⟩
      have hchk := List.all_eq_true.mp h_lo2_ok r hmem
      simp only [checkLo2, Bool.and_eq_true, decide_eq_true_eq] at hchk
      exact hchk.1.1

private lemma loSin_le_sin {r : ℕ} (hr0 : 0 < r) (hr1 : r ≤ 105) :
    (loSin r : ℝ) / 10000 ≤ Real.sin ((r : ℝ) * Real.pi / 210) := by
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hr_le : (r : ℝ) ≤ 105 := Nat.cast_le.mpr hr1
  have hr_nn : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  by_cases h105 : r = 105
  · subst h105
    have hlo : loSin 105 = 10000 := by decide
    rw [hlo]
    norm_num
    rw [show (105 : ℝ) * Real.pi / 210 = Real.pi / 2 by ring, Real.sin_pi_div_two]
  · by_cases h52 : r ≤ 52
    · have hmem : r ∈ List.range' 1 52 := List.mem_range'.mpr ⟨r - 1, by omega, by omega⟩
      have hchk := List.all_eq_true.mp h_lo1_ok r hmem
      simp only [checkLo1, Bool.and_eq_true, decide_eq_true_eq] at hchk
      have hnat : loSin r * (6 * 420000 ^ 3) ≤ 10000 * (6 * 420000 ^ 2 * (6283 * r) - (6283 * r) ^ 3) :=
        hchk.2
      have hsub_le : (6283 * r) ^ 3 ≤ 6 * 420000 ^ 2 * (6283 * r) := by
        have : 6283 * r ≤ 420000 := by omega
        nlinarith [sq_nonneg (6283 * r)]
      have hsub_r : ((6 * 420000 ^ 2 * (6283 * r) - (6283 * r) ^ 3 : ℕ) : ℝ) =
          6 * 420000 ^ 2 * (6283 * (r : ℝ)) - (6283 * (r : ℝ)) ^ 3 := by
        rw [Nat.cast_sub hsub_le]; norm_cast
      have hreal : (loSin r : ℝ) * (6 * 420000 ^ 3) ≤
          10000 * (6 * 420000 ^ 2 * (6283 * (r : ℝ)) - (6283 * (r : ℝ)) ^ 3) := by
        calc (loSin r : ℝ) * (6 * 420000 ^ 3)
            = ((loSin r * (6 * 420000 ^ 3) : ℕ) : ℝ) := by norm_cast
          _ ≤ ((10000 * (6 * 420000 ^ 2 * (6283 * r) - (6283 * r) ^ 3) : ℕ) : ℝ) := Nat.cast_le.mpr hnat
          _ = 10000 * (6 * 420000 ^ 2 * (6283 * (r : ℝ)) - (6283 * (r : ℝ)) ^ 3) := by
              rw [Nat.cast_mul, hsub_r]; norm_cast
      let xl : ℝ := 6283 * (r : ℝ) / 420000
      have hxl_nn : 0 ≤ xl := by dsimp [xl]; positivity
      have hlo_xl : (loSin r : ℝ) / 10000 ≤ xl - xl ^ 3 / 6 := by
        dsimp [xl]; linarith
      have hxl_sin : xl - xl ^ 3 / 6 ≤ Real.sin xl := Real.sin_ge_sub_cube hxl_nn
      have hxl_le : xl ≤ (r : ℝ) * Real.pi / 210 := by
        dsimp [xl]; nlinarith
      have hsin_mono : Real.sin xl ≤ Real.sin ((r : ℝ) * Real.pi / 210) := by
        have hr52 : (r : ℝ) ≤ 52 := Nat.cast_le.mpr h52
        apply Real.strictMonoOn_sin.monotoneOn
        · dsimp [xl]; exact ⟨by linarith, by linarith⟩
        · exact ⟨by linarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
        · exact hxl_le
      linarith
    · have hmem : r ∈ List.range' 53 52 := List.mem_range'.mpr ⟨r - 53, by omega, by omega⟩
      have hchk := List.all_eq_true.mp h_lo2_ok r hmem
      simp only [checkLo2, Bool.and_eq_true, decide_eq_true_eq] at hchk
      have hsub1 : 6283 * r ≤ 659736 := hchk.1.2
      have hsub2 : (659736 - 6283 * r) ^ 2 ≤ 2 * 420000 ^ 2 := by
        have : 659736 - 6283 * r ≤ 420000 := by omega
        nlinarith
      have hnat := hchk.2
      have hz : ((659736 - 6283 * r : ℕ) : ℝ) = 659736 - 6283 * (r : ℝ) := by
        rw [Nat.cast_sub hsub1]; norm_cast
      have hz2 : ((2 * 420000 ^ 2 - (659736 - 6283 * r) ^ 2 : ℕ) : ℝ) =
          2 * 420000 ^ 2 - (659736 - 6283 * (r : ℝ)) ^ 2 := by
        rw [Nat.cast_sub hsub2, Nat.cast_pow, hz]; norm_cast
      have hreal : (loSin r : ℝ) * (2 * 420000 ^ 2) ≤
          10000 * (2 * 420000 ^ 2 - (659736 - 6283 * (r : ℝ)) ^ 2) := by
        calc (loSin r : ℝ) * (2 * 420000 ^ 2)
            = ((loSin r * (2 * 420000 ^ 2) : ℕ) : ℝ) := by norm_cast
          _ ≤ ((10000 * (2 * 420000 ^ 2 - (659736 - 6283 * r) ^ 2) : ℕ) : ℝ) := Nat.cast_le.mpr hnat
          _ = 10000 * (2 * 420000 ^ 2 - (659736 - 6283 * (r : ℝ)) ^ 2) := by
              rw [Nat.cast_mul, hz2]; norm_cast
      let dmax : ℝ := (659736 - 6283 * (r : ℝ)) / 420000
      have hlo_dmax : (loSin r : ℝ) / 10000 ≤ 1 - dmax ^ 2 / 2 := by
        dsimp [dmax]; linarith
      let d : ℝ := Real.pi / 2 - (r : ℝ) * Real.pi / 210
      have hd_nn : 0 ≤ d := by dsimp [d]; nlinarith
      have hd_le : d ≤ dmax := by dsimp [d, dmax]; nlinarith
      have hd_sq : d ^ 2 ≤ dmax ^ 2 := sq_le_sq' (by linarith) hd_le
      have hcos : 1 - d ^ 2 / 2 ≤ Real.cos d := Real.one_sub_sq_div_two_le_cos
      have hsin_cos : Real.sin ((r : ℝ) * Real.pi / 210) = Real.cos d := by
        dsimp [d]; rw [Real.cos_pi_div_two_sub]
      linarith

private lemma sin_le_hiSin {r : ℕ} (hr1 : r ≤ 105) :
    Real.sin ((r : ℝ) * Real.pi / 210) ≤ (hiSin r : ℝ) / 10000 := by
  by_cases hr0 : r = 0
  · subst hr0; simp [hiSin]
  · by_cases h105 : r = 105
    · subst h105
      have hhi : hiSin 105 = 10000 := by decide
      rw [hhi]
      norm_num
      rw [show (105 : ℝ) * Real.pi / 210 = Real.pi / 2 by ring, Real.sin_pi_div_two]
    · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
      have hr104 : r ≤ 104 := Nat.le_pred_of_lt (lt_of_le_of_ne hr1 h105)
      have hr_le : (r : ℝ) ≤ 104 := Nat.cast_le.mpr hr104
      have hr_nn : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
      have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
      have hmem : r ∈ List.range' 1 104 := List.mem_range'.mpr ⟨r - 1, by omega, by omega⟩
      have hchk := List.all_eq_true.mp h_hi_ok r hmem
      simp only [checkHi, Bool.or_eq_true, decide_eq_true_eq] at hchk
      rcases hchk with h10k | hpoly
      · rw [h10k]; norm_num; exact Real.sin_le_one _
      · have hreal : (10000 : ℝ) * (120 * 87500 ^ 4 * (1309 * (r : ℝ)) + (1309 * (r : ℝ)) ^ 5) ≤
            (hiSin r : ℝ) * (120 * 87500 ^ 5) + 10000 * (20 * 87500 ^ 2 * (1309 * (r : ℝ)) ^ 3) := by
          calc (10000 : ℝ) * (120 * 87500 ^ 4 * (1309 * (r : ℝ)) + (1309 * (r : ℝ)) ^ 5)
              = ((10000 * (120 * 87500 ^ 4 * (1309 * r) + (1309 * r) ^ 5) : ℕ) : ℝ) := by norm_cast
            _ ≤ ((hiSin r * (120 * 87500 ^ 5) + 10000 * (20 * 87500 ^ 2 * (1309 * r) ^ 3) : ℕ) : ℝ) :=
                Nat.cast_le.mpr hpoly
            _ = (hiSin r : ℝ) * (120 * 87500 ^ 5) + 10000 * (20 * 87500 ^ 2 * (1309 * (r : ℝ)) ^ 3) := by
                norm_cast
        let xh : ℝ := 1309 * (r : ℝ) / 87500
        have hxh_nn : 0 ≤ xh := by dsimp [xh]; positivity
        have hxh_hi : xh - xh ^ 3 / 6 + xh ^ 5 / 120 ≤ (hiSin r : ℝ) / 10000 := by
          dsimp [xh]; linarith
        have hsin_xh : Real.sin ((r : ℝ) * Real.pi / 210) ≤ Real.sin xh := by
          apply Real.strictMonoOn_sin.monotoneOn
          · exact ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
          · exact ⟨by dsimp [xh]; linarith [Real.pi_pos], by dsimp [xh]; nlinarith [hpi_lo, hr_le]⟩
          · dsimp [xh]; nlinarith
        have hxh_ub : Real.sin xh ≤ xh - xh ^ 3 / 6 + xh ^ 5 / 120 :=
          sin_le_sub_cube_add_quintic hxh_nn
        linarith

private lemma ceil_div_bound {num den q : ℕ} (hden : 0 < den)
    (hq : q = (1000000 * num + den - 1) / den) :
    (num : ℝ) / (den : ℝ) ≤ (q : ℝ) / 1000000 := by
  have h1 : 1000000 * num ≤ q * den := by
    have hlt := Nat.lt_div_mul_add (a := 1000000 * num + den - 1) hden
    rw [← hq] at hlt
    omega
  have h1r : (1000000 : ℝ) * num ≤ q * den := by exact_mod_cast h1
  have hden_r : (0 : ℝ) < den := by exact_mod_cast hden
  rw [div_le_div_iff₀ hden_r (by norm_num)]
  linarith

private lemma geom_norm_le_one (m N : ℕ) (hN : 0 < N) :
    ‖(∑ j ∈ Finset.range N, (Complex.exp (Complex.I * ((Real.pi / 105 : ℝ) : ℂ)) ^ m) ^ j) / (N : ℂ)‖ ≤ 1 := by
  let ζ := Complex.exp (Complex.I * ((Real.pi / 105 : ℝ) : ℂ))
  have hnorm : ‖ζ ^ m‖ = 1 := by
    simp only [ζ, ← Complex.exp_nat_mul]
    rw [show (m : ℂ) * (Complex.I * ((Real.pi / 105 : ℝ) : ℂ)) =
        Complex.I * (((m : ℝ) * Real.pi / 105 : ℝ) : ℂ) by push_cast; ring]
    exact Complex.norm_exp_I_mul_ofReal _
  rw [norm_div, Complex.norm_natCast]
  have hN_r : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine div_le_one_of_le₀ ?_ hN_r.le
  calc ‖∑ j ∈ Finset.range N, (ζ ^ m) ^ j‖
      ≤ ∑ j ∈ Finset.range N, ‖(ζ ^ m) ^ j‖ := norm_sum_le _ _
    _ = ∑ _j ∈ Finset.range N, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [norm_pow, hnorm, one_pow]
    _ = N := by simp

private lemma geom_norm_eq_sin (m N : ℕ) (_hN : 0 < N) (hm : sym m ≠ 0) :
    ‖(∑ j ∈ Finset.range N, (Complex.exp (Complex.I * ((Real.pi / 105 : ℝ) : ℂ)) ^ m) ^ j) / (N : ℂ)‖ =
      Real.sin ((sym (m * N) : ℝ) * Real.pi / 210) /
        ((N : ℝ) * Real.sin ((sym m : ℝ) * Real.pi / 210)) := by
  let ζ := Complex.exp (Complex.I * ((Real.pi / 105 : ℝ) : ℂ))
  have hm_pos : 0 < sym m := Nat.pos_of_ne_zero hm
  have hsin_m_pos : 0 < Real.sin ((sym m : ℝ) * Real.pi / 210) := sin_sym_pos hm_pos (sym_le m)
  have hexp (t : ℕ) : ζ ^ t = Complex.exp (Complex.I * ((2 * ((t : ℝ) * Real.pi / 210) : ℝ) : ℂ)) := by
    simp only [ζ, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hden_norm : ‖ζ ^ m - 1‖ = 2 * Real.sin ((sym m : ℝ) * Real.pi / 210) := by
    rw [hexp m]
    have h := Complex.norm_exp_I_mul_ofReal_sub_one (2 * ((m : ℝ) * Real.pi / 210))
    rw [show (2 * ((m : ℝ) * Real.pi / 210)) / 2 = (m : ℝ) * Real.pi / 210 by ring,
      Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_sin_sym] at h
    exact h
  have hnum_norm : ‖(ζ ^ m) ^ N - 1‖ = 2 * Real.sin ((sym (m * N) : ℝ) * Real.pi / 210) := by
    rw [← pow_mul, hexp (m * N)]
    have h := Complex.norm_exp_I_mul_ofReal_sub_one (2 * (((m * N : ℕ) : ℝ) * Real.pi / 210))
    rw [show (2 * (((m * N : ℕ) : ℝ) * Real.pi / 210)) / 2 = ((m * N : ℕ) : ℝ) * Real.pi / 210 by ring,
      Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_sin_sym] at h
    exact h
  have hmul : (∑ j ∈ Finset.range N, (ζ ^ m) ^ j) * (ζ ^ m - 1) = (ζ ^ m) ^ N - 1 :=
    geom_sum_mul (ζ ^ m) N
  have hnorm_mul : ‖∑ j ∈ Finset.range N, (ζ ^ m) ^ j‖ * ‖ζ ^ m - 1‖ = ‖(ζ ^ m) ^ N - 1‖ := by
    rw [← norm_mul, hmul]
  have hsum_norm : ‖∑ j ∈ Finset.range N, (ζ ^ m) ^ j‖ =
      Real.sin ((sym (m * N) : ℝ) * Real.pi / 210) / Real.sin ((sym m : ℝ) * Real.pi / 210) := by
    rw [hden_norm, hnum_norm] at hnorm_mul
    rw [eq_div_iff hsin_m_pos.ne']
    linarith
  rw [norm_div, Complex.norm_natCast, hsum_norm, div_div, mul_comm (Real.sin _) (N : ℝ)]

private lemma termCrude_bound (N N0 m : ℕ) (hN : 0 < N) (hN0 : N0 ≤ N) (hN0_pos : 0 < N0) :
    ‖(∑ j ∈ Finset.range N, (Complex.exp (Complex.I * ((Real.pi / 105 : ℝ) : ℂ)) ^ m) ^ j) / (N : ℂ)‖ ≤
      (termCrude N0 (sym m) : ℝ) / 1000000 := by
  by_cases hm : sym m = 0
  · simp only [termCrude, hm, ↓reduceIte]
    exact (geom_norm_le_one m N hN).trans_eq (by norm_num)
  · simp only [termCrude, hm, ↓reduceIte]
    have hm_pos : 0 < sym m := Nat.pos_of_ne_zero hm
    have hm_le : sym m ≤ 105 := sym_le m
    have hlo_pos : 0 < loSin (sym m) := loSin_pos hm_pos hm_le
    have hlo_le := loSin_le_sin hm_pos hm_le
    have h1 := geom_norm_le_one m N hN
    have h2 : ‖(∑ j ∈ Finset.range N, (Complex.exp (Complex.I * ((Real.pi / 105 : ℝ) : ℂ)) ^ m) ^ j) / (N : ℂ)‖ ≤
        (10000 : ℝ) / ((N0 * loSin (sym m) : ℕ) : ℝ) := by
      rw [geom_norm_eq_sin m N hN hm]
      have hnum_le : Real.sin ((sym (m * N) : ℝ) * Real.pi / 210) ≤ 1 := Real.sin_le_one _
      have hN_ge : (N0 : ℝ) ≤ N := Nat.cast_le.mpr hN0
      have hlo_r_pos : (0 : ℝ) < (loSin (sym m) : ℝ) / 10000 := by positivity
      have hden_ge : (N0 : ℝ) * ((loSin (sym m) : ℝ) / 10000) ≤
          (N : ℝ) * Real.sin ((sym m : ℝ) * Real.pi / 210) :=
        mul_le_mul hN_ge hlo_le hlo_r_pos.le (Nat.cast_nonneg N)
      calc Real.sin ((sym (m * N) : ℝ) * Real.pi / 210) /
              ((N : ℝ) * Real.sin ((sym m : ℝ) * Real.pi / 210))
          ≤ 1 / ((N0 : ℝ) * ((loSin (sym m) : ℝ) / 10000)) :=
            div_le_div₀ zero_le_one hnum_le (by positivity) hden_ge
        _ = 10000 / ((N0 * loSin (sym m) : ℕ) : ℝ) := by rw [Nat.cast_mul]; ring
    have hceil := ceil_div_bound (num := 10000) (den := N0 * loSin (sym m)) (Nat.mul_pos hN0_pos hlo_pos) rfl
    rcases le_total 1000000 ((1000000 * 10000 + N0 * loSin (sym m) - 1) / (N0 * loSin (sym m))) with hmin | hmin
    · rw [min_eq_left hmin]; exact h1.trans_eq (by norm_num)
    · rw [min_eq_right hmin]; exact h2.trans (by exact_mod_cast hceil)

private lemma termExact_bound (N k : ℕ) (hN : 0 < N) :
    ‖(∑ j ∈ Finset.range N, (Complex.exp (Complex.I * ((Real.pi / 105 : ℝ) : ℂ)) ^ k) ^ j) / (N : ℂ)‖ ≤
      (termExact N k : ℝ) / 1000000 := by
  dsimp [termExact]
  by_cases hm : sym k = 0
  · simp only [hm, ↓reduceIte]
    exact (geom_norm_le_one k N hN).trans_eq (by norm_num)
  · simp only [hm, ↓reduceIte]
    by_cases hmn : sym (k * N) = 0
    · simp only [hmn, ↓reduceIte]
      rw [geom_norm_eq_sin k N hN hm, hmn]
      simp
    · simp only [hmn, ↓reduceIte]
      have hk_pos : 0 < sym k := Nat.pos_of_ne_zero hm
      have hk_le : sym k ≤ 105 := sym_le k
      have hkn_le : sym (k * N) ≤ 105 := sym_le (k * N)
      have hlo_pos : 0 < loSin (sym k) := loSin_pos hk_pos hk_le
      have hlo_le := loSin_le_sin hk_pos hk_le
      have hhi_le := sin_le_hiSin hkn_le
      have h1 := geom_norm_le_one k N hN
      have h2 : ‖(∑ j ∈ Finset.range N, (Complex.exp (Complex.I * ((Real.pi / 105 : ℝ) : ℂ)) ^ k) ^ j) / (N : ℂ)‖ ≤
          (hiSin (sym (k * N)) : ℝ) / ((N * loSin (sym k) : ℕ) : ℝ) := by
        rw [geom_norm_eq_sin k N hN hm]
        have hlo_r_pos : (0 : ℝ) < (loSin (sym k) : ℝ) / 10000 := by positivity
        have hden_ge : (N : ℝ) * ((loSin (sym k) : ℝ) / 10000) ≤
            (N : ℝ) * Real.sin ((sym k : ℝ) * Real.pi / 210) :=
          mul_le_mul_of_nonneg_left hlo_le (Nat.cast_nonneg N)
        have hkn_nn : 0 ≤ Real.sin ((sym (k * N) : ℝ) * Real.pi / 210) := by
          apply Real.sin_nonneg_of_nonneg_of_le_pi
          · exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) Real.pi_pos.le) (by norm_num)
          · have : (sym (k * N) : ℝ) ≤ 105 := Nat.cast_le.mpr hkn_le
            nlinarith [Real.pi_pos]
        calc Real.sin ((sym (k * N) : ℝ) * Real.pi / 210) /
                ((N : ℝ) * Real.sin ((sym k : ℝ) * Real.pi / 210))
            ≤ ((hiSin (sym (k * N)) : ℝ) / 10000) / ((N : ℝ) * ((loSin (sym k) : ℝ) / 10000)) :=
              div_le_div₀ (by positivity) hhi_le (by positivity) hden_ge
          _ = (hiSin (sym (k * N)) : ℝ) / ((N * loSin (sym k) : ℕ) : ℝ) := by
              rw [Nat.cast_mul]; field_simp
      have hceil := ceil_div_bound (num := hiSin (sym (k * N))) (den := N * loSin (sym k))
        (Nat.mul_pos hN hlo_pos) rfl
      rcases le_total 1000000 ((1000000 * hiSin (sym (k * N)) + N * loSin (sym k) - 1) / (N * loSin (sym k))) with hmin | hmin
      · rw [min_eq_left hmin]; exact h1.trans_eq (by norm_num)
      · rw [min_eq_right hmin]; exact h2.trans (by exact_mod_cast hceil)

private lemma sqrt_lo_le {Q : ℕ} (hQ : Q ∈ divisors210) :
    (sqLo Q : ℝ) / 10000 ≤ Real.sqrt Q ∧ 0 < sqLo Q := by
  have hchk := List.all_eq_true.mp h_sq_ok Q hQ
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  refine ⟨?_, hchk.1⟩
  have hnat : (sqLo Q : ℝ) ^ 2 ≤ 100000000 * (Q : ℝ) := by
    calc (sqLo Q : ℝ) ^ 2 = ((sqLo Q ^ 2 : ℕ) : ℝ) := by norm_cast
      _ ≤ ((100000000 * Q : ℕ) : ℝ) := Nat.cast_le.mpr hchk.2
      _ = 100000000 * (Q : ℝ) := by norm_cast
  have hsq : ((sqLo Q : ℝ) / 10000) ^ 2 ≤ (Q : ℝ) := by linarith
  exact Real.le_sqrt_of_sq_le hsq

private lemma divisors210_mem {Q : ℕ} (hQR : ∃ R, Q * R = 210) (hQ1 : 1 < Q) :
    Q ∈ divisors210 := by
  obtain ⟨R, hR⟩ := hQR
  have hQ_le : Q ≤ 210 := by
    rcases eq_or_ne R 0 with rfl | hR0
    · simp at hR
    · have := Nat.pos_of_ne_zero hR0
      nlinarith
  have hdvd : Q ∣ 210 := ⟨R, hR.symm⟩
  have hdec : ∀ q ∈ List.range 211, 1 < q → q ∣ 210 → q ∈ divisors210 := by decide +kernel
  exact hdec Q (List.mem_range.mpr (by omega)) hQ1 hdvd

private lemma sum_map_range_cast (n : ℕ) (f : ℕ → ℕ) :
    (((List.range n).map f).sum : ℝ) = ∑ k ∈ Finset.range n, (f k : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        Nat.cast_add, ih, Finset.sum_range_succ]

private lemma nat_ineq_to_real (a b : ℕ) (h : 200 * 10000 * a ≤ 199 * 1000000 * b) :
    (200 : ℝ) * 10000 * (a : ℝ) ≤ 199 * 1000000 * (b : ℝ) := by
  exact_mod_cast h

theorem main_proof : OMA.R_Green93_green_93_variants_bskk_large_R2.H1 := by
  intro N Q R l hN hQR hQ1 hl
  have hN_pos : 0 < N := by omega
  have hQ_mem : Q ∈ divisors210 := divisors210_mem ⟨R, hQR⟩ hQ1
  have hR_eq : R = 210 / Q := by
    have hQ0 : 0 < Q := by omega
    exact (Nat.div_eq_of_eq_mul_right hQ0 hQR.symm).symm
  obtain ⟨hsq_le, hsq_pos⟩ := sqrt_lo_le hQ_mem
  have hsq_r_pos : (0 : ℝ) < (sqLo Q : ℝ) / 10000 := by positivity
  by_cases hspec : Q = 210 ∧ N < 53
  · rcases hspec with ⟨rfl, hN53⟩
    have hR1 : R = 1 := by omega
    have hl0 : l = 0 := by omega
    subst R; subst l
    have hN_mem : N ∈ List.range' 35 18 := List.mem_range'.mpr ⟨N - 35, by omega, by omega⟩
    have hchk := List.all_eq_true.mp h_exact_ok N hN_mem
    simp only [checkExactN, decide_eq_true_eq] at hchk
    have hsum_le : (∑ k ∈ Finset.range 210,
        ‖(∑ j ∈ Finset.range N, (Complex.exp (Complex.I * ((Real.pi / 105 : ℝ) : ℂ)) ^ (k * 1 + 0 * 210)) ^ j) / (N : ℂ)‖) ≤
        (((List.range 210).map fun k => termExact N k).sum : ℝ) / 1000000 := by
      rw [sum_map_range_cast, Finset.sum_div]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [show k * 1 + 0 * 210 = k by omega]
      exact termExact_bound N k hN_pos
    have hnat_r : (200 : ℝ) * 10000 * (((List.range 210).map fun k => termExact N k).sum : ℝ) ≤
        199 * 1000000 * (sqLo 210 : ℝ) := nat_ineq_to_real _ _ hchk
    rw [div_le_iff₀ (hsq_r_pos.trans_le hsq_le)]
    calc ∑ k ∈ Finset.range 210,
            ‖(∑ j ∈ Finset.range N, (Complex.exp (Complex.I * ((Real.pi / 105 : ℝ) : ℂ)) ^ (k * 1 + 0 * 210)) ^ j) / (N : ℂ)‖
        ≤ (((List.range 210).map fun k => termExact N k).sum : ℝ) / 1000000 := hsum_le
      _ ≤ (199 / 200 : ℝ) * ((sqLo 210 : ℝ) / 10000) := by linarith
      _ ≤ (199 / 200 : ℝ) * Real.sqrt 210 :=
          mul_le_mul_of_nonneg_left hsq_le (by norm_num)
  · have hl_mem : l ∈ List.range (210 / Q) := List.mem_range.mpr (by omega)
    have hchk := List.all_eq_true.mp (List.all_eq_true.mp h_crude_ok Q hQ_mem) l hl_mem
    simp only [checkCrudePair, decide_eq_true_eq] at hchk
    let N0 := if Q = 210 then 53 else 35
    have hN0_le : N0 ≤ N := by
      dsimp [N0]
      split_ifs with hq210
      · omega
      · exact hN
    have hN0_pos : 0 < N0 := by dsimp [N0]; split_ifs <;> omega
    have hsum_le : (∑ k ∈ Finset.range Q,
        ‖(∑ j ∈ Finset.range N, (Complex.exp (Complex.I * ((Real.pi / 105 : ℝ) : ℂ)) ^ (k * R + l * Q)) ^ j) / (N : ℂ)‖) ≤
        (((List.range Q).map fun k => termCrude N0 (sym (k * (210 / Q) + l * Q))).sum : ℝ) / 1000000 := by
      rw [sum_map_range_cast, Finset.sum_div]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [← hR_eq]
      exact termCrude_bound N N0 (k * R + l * Q) hN_pos hN0_le hN0_pos
    have hnat_r : (200 : ℝ) * 10000 *
        (((List.range Q).map fun k => termCrude N0 (sym (k * (210 / Q) + l * Q))).sum : ℝ) ≤
        199 * 1000000 * (sqLo Q : ℝ) := nat_ineq_to_real _ _ hchk
    rw [div_le_iff₀ (hsq_r_pos.trans_le hsq_le)]
    calc ∑ k ∈ Finset.range Q,
            ‖(∑ j ∈ Finset.range N, (Complex.exp (Complex.I * ((Real.pi / 105 : ℝ) : ℂ)) ^ (k * R + l * Q)) ^ j) / (N : ℂ)‖
        ≤ (((List.range Q).map fun k => termCrude N0 (sym (k * (210 / Q) + l * Q))).sum : ℝ) / 1000000 := hsum_le
      _ ≤ (199 / 200 : ℝ) * ((sqLo Q : ℝ) / 10000) := by linarith
      _ ≤ (199 / 200 : ℝ) * Real.sqrt Q :=
          mul_le_mul_of_nonneg_left hsq_le (by norm_num)

end Green93H1Proof

theorem OMA.solution : OMA.R_Green93_green_93_variants_bskk_large_R2.H1 :=
  Green93H1Proof.main_proof
