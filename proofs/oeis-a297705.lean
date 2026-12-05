import OMAStatements.S_oeis_a297705
import Mathlib

namespace OMA.P_oeis_a297705

open OMA.S_oeis_a297705
open PowerSeries

/-!
## Part 1: Rewrite `a n` as a Catalan-ballot binomial sum
-/

private lemma rf_neg_eq_zero {n k j : ℕ} (hk : k ≤ n) (hj : n - k < j) :
    rf ((k : ℚ) - n) j = 0 := by
  unfold rf
  refine Finset.prod_eq_zero (Finset.mem_range.mpr hj) ?_
  rw [Nat.cast_sub hk]; ring

private lemma rf_neg_eq {n k j : ℕ} (hk : k ≤ n) (hj : j ≤ n - k) :
    rf ((k : ℚ) - n) j * (((n - k - j).factorial : ℚ)) = (-1 : ℚ) ^ j * (((n - k).factorial : ℚ)) := by
  induction j with
  | zero => simp [rf]
  | succ j ih =>
    unfold rf at ih ⊢
    rw [Finset.prod_range_succ]
    have hfac : (((n - k - j).factorial : ℚ)) = ((n - k - j : ℕ) : ℚ) * (((n - k - (j + 1)).factorial : ℚ)) := by
      have hs : n - k - j = (n - k - (j + 1)) + 1 := by omega
      rw [hs, Nat.factorial_succ]; push_cast; ring
    have hcast : ((n - k - j : ℕ) : ℚ) = (n : ℚ) - (k : ℚ) - (j : ℚ) := by
      rw [Nat.cast_sub (by omega : j ≤ n - k), Nat.cast_sub hk]
    have hih := ih (by omega)
    rw [hfac, hcast] at hih
    calc (∏ i ∈ Finset.range j, ((k : ℚ) - n + i)) * ((k : ℚ) - n + j) * (((n - k - (j + 1)).factorial : ℚ))
        = -((∏ i ∈ Finset.range j, ((k : ℚ) - n + i)) * (((n : ℚ) - (k : ℚ) - (j : ℚ)) * (((n - k - (j + 1)).factorial : ℚ)))) := by ring
      _ = -((-1 : ℚ) ^ j * (((n - k).factorial : ℚ))) := by rw [hih]
      _ = (-1 : ℚ) ^ (j + 1) * (((n - k).factorial : ℚ)) := by rw [pow_succ]; ring

private lemma rf_nat_add_one (a j : ℕ) :
    rf ((a : ℚ) + 1) j * (a.factorial : ℚ) = ((a + j).factorial : ℚ) := by
  induction j with
  | zero => simp [rf]
  | succ j ih =>
    unfold rf at ih ⊢
    rw [Finset.prod_range_succ, mul_right_comm, ih]
    have hs : a + (j + 1) = (a + j) + 1 := by omega
    rw [hs, Nat.factorial_succ]; push_cast; ring

private lemma rf_nat_add_two (k j : ℕ) :
    rf ((k : ℚ) + 2) j * ((k + 1).factorial : ℚ) = ((k + 1 + j).factorial : ℚ) := by
  have h := rf_nat_add_one (k + 1) j
  have hc : ((k + 1 : ℕ) : ℚ) + 1 = (k : ℚ) + 2 := by push_cast; ring
  rwa [hc] at h

/-- Catalan ballot coefficient `m * (m + 2j - 1)! / ((m + j)! j!)` for `m ≥ 1`. -/
private def catBallot (m j : ℕ) : ℚ :=
  if m = 0 then (if j = 0 then 1 else 0)
  else (m : ℚ) * ((m + 2 * j - 1).factorial : ℚ) / (((m + j).factorial : ℚ) * (j.factorial : ℚ))

private lemma a_eq_ballot_sum (n : ℕ) :
    a n = ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n - k + 1),
      catBallot (k + 1) j * (4 : ℚ) ^ j * (((n + j).choose (k + 2 * j) : ℕ) : ℚ) := by
  unfold a hyp
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  rw [Finset.mul_sum]
  have hsub : Finset.range (n - k + 1) ⊆ Finset.range (n + 1) := Finset.range_mono (by omega)
  rw [← Finset.sum_subset hsub (fun j hj hnot => by
    rw [Finset.mem_range] at hj hnot
    rw [rf_neg_eq_zero (by omega) (by omega)]; simp)]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  have hk1 : k + 1 ≠ 0 := by omega
  unfold catBallot
  rw [if_neg hk1]
  have hsub1 : k + 1 + 2 * j - 1 = k + 2 * j := by omega
  rw [hsub1]
  have h2 : rf ((k : ℚ) - n) j = (-1 : ℚ) ^ j * ((n - k).factorial : ℚ) / ((n - k - j).factorial : ℚ) := by
    rw [eq_div_iff (by positivity)]; exact rf_neg_eq (by omega) (by omega)
  have h3 : rf ((n : ℚ) + 1) j = ((n + j).factorial : ℚ) / (n.factorial : ℚ) := by
    rw [eq_div_iff (by positivity)]; exact rf_nat_add_one n j
  have h5 : rf ((k : ℚ) + 2) j = ((k + 1 + j).factorial : ℚ) / ((k + 1).factorial : ℚ) := by
    rw [eq_div_iff (by positivity)]; exact rf_nat_add_two k j
  rw [Nat.cast_choose ℚ (show k ≤ n by omega),
    Nat.cast_choose ℚ (show k + 2 * j ≤ n + j by omega), h2, h3, h5,
    show n + j - (k + 2 * j) = n - k - j by omega, Nat.factorial_succ k]
  push_cast
  rw [show (-4 : ℚ) ^ j = (-1 : ℚ) ^ j * 4 ^ j by rw [← mul_pow]; norm_num]
  have hnf1 : (k.factorial : ℚ) ≠ 0 := by positivity
  have hnf2 : ((n - k).factorial : ℚ) ≠ 0 := by positivity
  have hnf3 : (n.factorial : ℚ) ≠ 0 := by positivity
  have hnf4 : ((n - k - j).factorial : ℚ) ≠ 0 := by positivity
  have hnf5 : ((k + 2 * j).factorial : ℚ) ≠ 0 := by positivity
  have hnf6 : ((k + 1 + j).factorial : ℚ) ≠ 0 := by positivity
  have hnf7 : (j.factorial : ℚ) ≠ 0 := by positivity
  have hnf8 : ((k : ℚ) + 1) ≠ 0 := by positivity
  field_simp
  push_cast
  ring_nf
  rw [show (-1 : ℚ) ^ (j * 2) = 1 by rw [mul_comm, pow_mul]; norm_num]

/-!
## Part 2: Catalan series `C_s` and ballot power identity `coeff j (C_s ^ m) = catBallot m j`
-/

private def cCoeff : ℕ → ℚ
  | 0 => 1
  | j + 1 => ∑ i : Fin (j + 1), cCoeff i.val * cCoeff (j - i.val)
termination_by j => j
decreasing_by all_goals omega

private noncomputable def C_s : PowerSeries ℚ := PowerSeries.mk cCoeff

private lemma C_s_eq : C_s = 1 + X * C_s ^ 2 := by
  ext j
  rw [C_s, coeff_mk, map_add]
  cases j with
  | zero =>
    rw [coeff_one, if_pos rfl, coeff_zero_X_mul, add_zero, cCoeff]
  | succ j =>
    rw [coeff_one, if_neg (Nat.succ_ne_zero j), zero_add, coeff_succ_X_mul, sq, coeff_mul]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => coeff a (mk cCoeff) * coeff b (mk cCoeff)) j]
    rw [← Fin.sum_univ_eq_sum_range]
    simp_rw [coeff_mk]
    rw [cCoeff]

private lemma C_s_const : constantCoeff C_s = 1 := by
  rw [← coeff_zero_eq_constantCoeff, C_s, coeff_mk, cCoeff]

private lemma C_s_pow_ode (m : ℕ) (hm : 1 ≤ m) :
    X * (1 - C (4 : ℚ) * X) * (d⁄dX ℚ) (C_s ^ m) +
      C (m : ℚ) * (1 - C (2 : ℚ) * X) * C_s ^ m = C (m : ℚ) * C_s ^ (m - 1) := by
  have hC := C_s_eq
  have hderiv : (d⁄dX ℚ) C_s = C_s ^ 2 + C (2 : ℚ) * X * C_s * (d⁄dX ℚ) C_s := by
    have hd := congrArg (d⁄dX ℚ) hC
    rw [map_add, Derivation.map_one_eq_zero, zero_add, Derivation.leibniz,
      derivative_X, derivative_pow, smul_eq_mul, smul_eq_mul] at hd
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, map_ofNat] at hd ⊢
    linear_combination hd
  have hsq : (1 - C (2 : ℚ) * X * C_s) ^ 2 = 1 - C (4 : ℚ) * X := by
    have h2 : C (2 : ℚ) = 2 := map_ofNat C 2
    have h4 : C (4 : ℚ) = 4 := map_ofNat C 4
    rw [h2, h4]
    linear_combination -4 * X * hC
  have hC_ode : (1 - C (4 : ℚ) * X) * (d⁄dX ℚ) C_s = C (2 : ℚ) * C_s - C_s ^ 2 := by
    have h1 : (1 - C (2 : ℚ) * X * C_s) * (d⁄dX ℚ) C_s = C_s ^ 2 := by
      linear_combination hderiv
    have h2 : C (2 : ℚ) = 2 := map_ofNat C 2
    calc (1 - C (4 : ℚ) * X) * (d⁄dX ℚ) C_s
        = (1 - C (2 : ℚ) * X * C_s) * ((1 - C (2 : ℚ) * X * C_s) * (d⁄dX ℚ) C_s) := by
          rw [← hsq]; ring
      _ = (1 - C (2 : ℚ) * X * C_s) * C_s ^ 2 := by rw [h1]
      _ = C (2 : ℚ) * C_s - C_s ^ 2 := by
          rw [h2]; linear_combination 2 * C_s * hC
  have hpow_d : (d⁄dX ℚ) (C_s ^ m) = C (m : ℚ) * C_s ^ (m - 1) * (d⁄dX ℚ) C_s := by
    rw [derivative_pow, map_natCast]
  have hCm : C_s ^ m = C_s ^ (m - 1) * C_s := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
  have hXCm : X * C_s ^ (m - 1) * C_s ^ 2 = C_s ^ m - C_s ^ (m - 1) := by
    rw [hCm]; linear_combination -C_s ^ (m - 1) * hC
  rw [hpow_d]
  have h2 : C (2 : ℚ) = 2 := map_ofNat C 2
  calc X * (1 - C (4 : ℚ) * X) * (C (m : ℚ) * C_s ^ (m - 1) * (d⁄dX ℚ) C_s) +
        C (m : ℚ) * (1 - C (2 : ℚ) * X) * C_s ^ m
      = C (m : ℚ) * X * C_s ^ (m - 1) * ((1 - C (4 : ℚ) * X) * (d⁄dX ℚ) C_s) +
        C (m : ℚ) * (1 - C (2 : ℚ) * X) * C_s ^ m := by ring
    _ = C (m : ℚ) * X * C_s ^ (m - 1) * (C (2 : ℚ) * C_s - C_s ^ 2) +
        C (m : ℚ) * (1 - C (2 : ℚ) * X) * C_s ^ m := by rw [hC_ode]
    _ = C (m : ℚ) * C (2 : ℚ) * X * (C_s ^ (m - 1) * C_s) - C (m : ℚ) * (X * C_s ^ (m - 1) * C_s ^ 2) +
        C (m : ℚ) * (1 - C (2 : ℚ) * X) * C_s ^ m := by ring
    _ = C (m : ℚ) * C (2 : ℚ) * X * C_s ^ m - C (m : ℚ) * (C_s ^ m - C_s ^ (m - 1)) +
        C (m : ℚ) * (1 - C (2 : ℚ) * X) * C_s ^ m := by rw [← hCm, hXCm]
    _ = C (m : ℚ) * C_s ^ (m - 1) := by rw [h2]; ring

private lemma catBallot_rec (m j : ℕ) (hm : 1 ≤ m) :
    ((m : ℚ) + (j : ℚ) + 1) * catBallot m (j + 1) -
      (2 * (m : ℚ) + 4 * (j : ℚ)) * catBallot m j = (m : ℚ) * catBallot (m - 1) (j + 1) := by
  by_cases hm1 : m = 1
  · subst hm1
    unfold catBallot
    simp only [one_ne_zero, ↓reduceIte, Nat.sub_self, Nat.succ_ne_zero, mul_zero, Nat.cast_one]
    have h1 : 1 + 2 * (j + 1) - 1 = 2 * j + 2 := by omega
    have h2 : 1 + 2 * j - 1 = 2 * j := by omega
    rw [h1, h2]
    have hf1 : ((2 * j + 2).factorial : ℚ) = (2 * (j : ℚ) + 2) * (2 * (j : ℚ) + 1) * ((2 * j).factorial : ℚ) := by
      rw [show 2 * j + 2 = (2 * j + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
    have hf2 : ((1 + (j + 1)).factorial : ℚ) = ((j : ℚ) + 2) * ((1 + j).factorial : ℚ) := by
      rw [show 1 + (j + 1) = (1 + j) + 1 by omega, Nat.factorial_succ]; push_cast; ring
    have hf3 : ((j + 1).factorial : ℚ) = ((j : ℚ) + 1) * (j.factorial : ℚ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hf1, hf2, hf3]
    have hd1 : ((1 + j).factorial : ℚ) ≠ 0 := by positivity
    have hd2 : (j.factorial : ℚ) ≠ 0 := by positivity
    have hd3 : ((j : ℚ) + 2) ≠ 0 := by positivity
    have hd4 : ((j : ℚ) + 1) ≠ 0 := by positivity
    field_simp; ring
  · have hm2 : 2 ≤ m := by omega
    unfold catBallot
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    have h1 : m + 2 * (j + 1) - 1 = m + 2 * j + 1 := by omega
    have h2 : m + 2 * j - 1 = m + 2 * j - 1 := rfl
    have h3 : m - 1 + 2 * (j + 1) - 1 = m + 2 * j := by omega
    have h4 : m - 1 + (j + 1) = m + j := by omega
    rw [h1, h3, h4]
    have hf1 : ((m + 2 * j + 1).factorial : ℚ) = ((m : ℚ) + 2 * (j : ℚ) + 1) * ((m + 2 * j).factorial : ℚ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hf2 : ((m + 2 * j).factorial : ℚ) = ((m : ℚ) + 2 * (j : ℚ)) * ((m + 2 * j - 1).factorial : ℚ) := by
      have hs : m + 2 * j = (m + 2 * j - 1) + 1 := by omega
      conv_lhs => rw [hs, Nat.factorial_succ]
      push_cast; rw [Nat.cast_sub (by omega : 1 ≤ m + 2 * j)]; push_cast; ring
    have hf3 : ((m + (j + 1)).factorial : ℚ) = ((m : ℚ) + (j : ℚ) + 1) * ((m + j).factorial : ℚ) := by
      rw [show m + (j + 1) = (m + j) + 1 by omega, Nat.factorial_succ]; push_cast; ring
    have hf4 : ((j + 1).factorial : ℚ) = ((j : ℚ) + 1) * (j.factorial : ℚ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hf1, hf2, hf3, hf4, Nat.cast_sub (by omega : 1 ≤ m)]
    have hd1 : ((m + j).factorial : ℚ) ≠ 0 := by positivity
    have hd2 : (j.factorial : ℚ) ≠ 0 := by positivity
    have hd3 : ((m : ℚ) + (j : ℚ) + 1) ≠ 0 := by positivity
    have hd4 : ((j : ℚ) + 1) ≠ 0 := by positivity
    have hd5 : ((m : ℚ) + (j : ℚ) + 1) * ((m + j).factorial : ℚ) * (((j : ℚ) + 1) * (j.factorial : ℚ)) ≠ 0 := by positivity
    have hd6 : ((m + j).factorial : ℚ) * (j.factorial : ℚ) ≠ 0 := by positivity
    apply mul_right_cancel₀ hd5
    have he1 : ((m : ℚ) + (j : ℚ) + 1) * ((m : ℚ) * (((m : ℚ) + 2 * (j : ℚ) + 1) * (((m : ℚ) + 2 * (j : ℚ)) * ((m + 2 * j - 1).factorial : ℚ))) /
        (((m : ℚ) + (j : ℚ) + 1) * ((m + j).factorial : ℚ) * (((j : ℚ) + 1) * (j.factorial : ℚ)))) *
        (((m : ℚ) + (j : ℚ) + 1) * ((m + j).factorial : ℚ) * (((j : ℚ) + 1) * (j.factorial : ℚ))) =
        ((m : ℚ) + (j : ℚ) + 1) * ((m : ℚ) * (((m : ℚ) + 2 * (j : ℚ) + 1) * (((m : ℚ) + 2 * (j : ℚ)) * ((m + 2 * j - 1).factorial : ℚ)))) := by
      rw [mul_assoc, div_mul_cancel₀ _ hd5]
    have he2 : (2 * (m : ℚ) + 4 * (j : ℚ)) * ((m : ℚ) * ((m + 2 * j - 1).factorial : ℚ) /
        (((m + j).factorial : ℚ) * (j.factorial : ℚ))) *
        (((m : ℚ) + (j : ℚ) + 1) * ((m + j).factorial : ℚ) * (((j : ℚ) + 1) * (j.factorial : ℚ))) =
        (2 * (m : ℚ) + 4 * (j : ℚ)) * ((m : ℚ) * ((m + 2 * j - 1).factorial : ℚ)) *
          (((m : ℚ) + (j : ℚ) + 1) * ((j : ℚ) + 1)) := by
      calc _ = (2 * (m : ℚ) + 4 * (j : ℚ)) * (((m : ℚ) * ((m + 2 * j - 1).factorial : ℚ) /
            (((m + j).factorial : ℚ) * (j.factorial : ℚ))) * (((m + j).factorial : ℚ) * (j.factorial : ℚ))) *
            (((m : ℚ) + (j : ℚ) + 1) * ((j : ℚ) + 1)) := by ring
        _ = _ := by rw [div_mul_cancel₀ _ hd6]
    have he3 : (m : ℚ) * (((m : ℚ) - 1) * (((m : ℚ) + 2 * (j : ℚ)) * ((m + 2 * j - 1).factorial : ℚ)) /
        (((m + j).factorial : ℚ) * (((j : ℚ) + 1) * (j.factorial : ℚ)))) *
        (((m : ℚ) + (j : ℚ) + 1) * ((m + j).factorial : ℚ) * (((j : ℚ) + 1) * (j.factorial : ℚ))) =
        (m : ℚ) * (((m : ℚ) - 1) * (((m : ℚ) + 2 * (j : ℚ)) * ((m + 2 * j - 1).factorial : ℚ))) *
          ((m : ℚ) + (j : ℚ) + 1) := by
      have hd7 : ((m + j).factorial : ℚ) * (((j : ℚ) + 1) * (j.factorial : ℚ)) ≠ 0 := by positivity
      calc _ = (m : ℚ) * ((((m : ℚ) - 1) * (((m : ℚ) + 2 * (j : ℚ)) * ((m + 2 * j - 1).factorial : ℚ)) /
            (((m + j).factorial : ℚ) * (((j : ℚ) + 1) * (j.factorial : ℚ)))) *
            (((m + j).factorial : ℚ) * (((j : ℚ) + 1) * (j.factorial : ℚ)))) * ((m : ℚ) + (j : ℚ) + 1) := by ring
        _ = _ := by rw [div_mul_cancel₀ _ hd7]
    rw [Nat.cast_one, sub_mul, he1, he2, he3]
    ring

private lemma coeff_C_s_pow (m : ℕ) : ∀ j : ℕ, coeff j (C_s ^ m) = catBallot m j := by
  induction m with
  | zero =>
    intro j
    simp [catBallot, coeff_one]
  | succ m ihm =>
    intro j
    induction j with
    | zero =>
      rw [coeff_zero_eq_constantCoeff, map_pow, C_s_const, one_pow]
      unfold catBallot
      rw [if_neg (Nat.succ_ne_zero m)]
      have hs : m + 1 + 2 * 0 - 1 = m := by omega
      rw [hs, add_zero, Nat.factorial_zero, Nat.cast_one, mul_one, Nat.factorial_succ]
      push_cast
      have : (m.factorial : ℚ) ≠ 0 := by positivity
      have : ((m : ℚ) + 1) ≠ 0 := by positivity
      field_simp
    | succ j ihj =>
      have hode := congrArg (coeff (j + 1)) (C_s_pow_ode (m + 1) (by omega))
      simp only [Nat.add_sub_cancel] at hode
      have hL1 : coeff (j + 1) (X * (1 - C (4 : ℚ) * X) * (d⁄dX ℚ) (C_s ^ (m + 1))) =
          ((j : ℚ) + 1) * coeff (j + 1) (C_s ^ (m + 1)) - 4 * (j : ℚ) * coeff j (C_s ^ (m + 1)) := by
        have hexp : X * (1 - C (4 : ℚ) * X) * (d⁄dX ℚ) (C_s ^ (m + 1)) =
            X * (d⁄dX ℚ) (C_s ^ (m + 1)) - C (4 : ℚ) * (X ^ 2 * (d⁄dX ℚ) (C_s ^ (m + 1))) := by ring
        rw [hexp, map_sub, coeff_succ_X_mul, coeff_derivative, coeff_C_mul]
        cases j with
        | zero =>
          rw [coeff_X_pow_mul']
          simp
        | succ j =>
          rw [coeff_X_pow_mul', if_pos (by omega)]
          have hs : j + 1 + 1 - 2 = j := by omega
          rw [hs, coeff_derivative]; push_cast; ring
      have hL2 : coeff (j + 1) (C ((m + 1 : ℕ) : ℚ) * (1 - C (2 : ℚ) * X) * C_s ^ (m + 1)) =
          ((m : ℚ) + 1) * coeff (j + 1) (C_s ^ (m + 1)) - 2 * ((m : ℚ) + 1) * coeff j (C_s ^ (m + 1)) := by
        have hexp : C ((m + 1 : ℕ) : ℚ) * (1 - C (2 : ℚ) * X) * C_s ^ (m + 1) =
            C ((m + 1 : ℕ) : ℚ) * C_s ^ (m + 1) - C ((m + 1 : ℕ) : ℚ) * (C (2 : ℚ) * (X * C_s ^ (m + 1))) := by ring
        rw [hexp, map_sub, coeff_C_mul, coeff_C_mul, coeff_C_mul, coeff_succ_X_mul]
        push_cast; ring
      rw [map_add, hL1, hL2, coeff_C_mul, ihm (j + 1), ihj] at hode
      have hrec := catBallot_rec (m + 1) j (by omega)
      simp only [Nat.add_sub_cancel] at hrec
      push_cast at hode hrec
      have hpos : ((m : ℚ) + 1 + (j : ℚ) + 1) ≠ 0 := by positivity
      apply mul_left_cancel₀ hpos
      linarith

/-!
## Part 3: Substitution `v = 4 X / (1 - X)^2`, algebraic g.f. equation, and recurrence
-/

private lemma one_sub_X_mul_inv : (1 - X : PowerSeries ℚ) * (1 - X : PowerSeries ℚ)⁻¹ = 1 := by
  apply PowerSeries.mul_inv_cancel
  simp [constantCoeff_X]

private lemma coeff_inv_one_sub_X_pow (r : ℕ) :
    ∀ n : ℕ, coeff n (((1 - X : PowerSeries ℚ)⁻¹) ^ (r + 1)) = (((n + r).choose r : ℕ) : ℚ) := by
  induction r with
  | zero =>
    intro n
    rw [pow_one]
    induction n with
    | zero =>
      have h0 := congrArg (coeff 0) one_sub_X_mul_inv
      simp [sub_mul, coeff_zero_X_mul] at h0
      simpa using h0
    | succ n ih =>
      have hn := congrArg (coeff (n + 1)) one_sub_X_mul_inv
      rw [sub_mul, one_mul, map_sub, coeff_succ_X_mul, coeff_one, if_neg (Nat.succ_ne_zero n)] at hn
      simp only [add_zero, Nat.choose_zero_right, Nat.cast_one] at ih ⊢
      linarith
  | succ r ih =>
    intro n
    induction n with
    | zero =>
      rw [coeff_zero_eq_constantCoeff, map_pow]
      have h0 : constantCoeff ((1 - X : PowerSeries ℚ)⁻¹) = 1 := by
        have h := congrArg constantCoeff one_sub_X_mul_inv
        simpa [constantCoeff_X] using h
      rw [h0, one_pow]; simp
    | succ n ihn =>
      have hmul : (1 - X : PowerSeries ℚ) * ((1 - X : PowerSeries ℚ)⁻¹) ^ (r + 2) =
          ((1 - X : PowerSeries ℚ)⁻¹) ^ (r + 1) := by
        rw [show r + 2 = (r + 1) + 1 by omega, pow_succ', ← mul_assoc, one_sub_X_mul_inv, one_mul]
      have hcf := congrArg (coeff (n + 1)) hmul
      rw [sub_mul, one_mul, map_sub, coeff_succ_X_mul, ih (n + 1), ihn] at hcf
      have hch : (n + 1 + (r + 1)).choose (r + 1) = (n + 1 + r).choose r + (n + (r + 1)).choose (r + 1) := by
        have hs1 : n + 1 + (r + 1) = (n + 1 + r) + 1 := by omega
        have hs2 : n + (r + 1) = n + 1 + r := by omega
        rw [hs1, hs2, Nat.choose_succ_succ]
      push_cast [hch]
      linarith

private lemma geom_inv_coeff (Y : PowerSeries ℚ) (u : PowerSeries ℚ) (hY : Y = X * u)
    (F : PowerSeries ℚ) (n : ℕ) :
    coeff n (F * (1 - Y)⁻¹) = ∑ k ∈ Finset.range (n + 1), coeff n (F * Y ^ k) := by
  have hinv : (1 - Y) * (1 - Y)⁻¹ = 1 := by
    apply PowerSeries.mul_inv_cancel
    rw [hY]; simp [constantCoeff_X]
  have hgeom : (1 - Y) * (∑ k ∈ Finset.range (n + 1), Y ^ k) = 1 - Y ^ (n + 1) := by
    rw [sub_mul, one_mul, Finset.mul_sum]
    have hshift : ∑ k ∈ Finset.range (n + 1), Y * Y ^ k = ∑ k ∈ Finset.range (n + 1), Y ^ (k + 1) :=
      Finset.sum_congr rfl fun k _ => by rw [pow_succ']
    rw [hshift, ← Finset.sum_sub_distrib]
    clear hshift
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]; ring
  have hdecomp : F * (1 - Y)⁻¹ = (∑ k ∈ Finset.range (n + 1), F * Y ^ k) + F * Y ^ (n + 1) * (1 - Y)⁻¹ := by
    rw [← Finset.mul_sum]
    calc F * (1 - Y)⁻¹ = F * (1 * (1 - Y)⁻¹) := by ring
      _ = F * (((1 - Y) * (∑ k ∈ Finset.range (n + 1), Y ^ k) + Y ^ (n + 1)) * (1 - Y)⁻¹) := by
            rw [hgeom]; ring
      _ = F * (∑ k ∈ Finset.range (n + 1), Y ^ k) * ((1 - Y) * (1 - Y)⁻¹) + F * Y ^ (n + 1) * (1 - Y)⁻¹ := by ring
      _ = F * (∑ k ∈ Finset.range (n + 1), Y ^ k) + F * Y ^ (n + 1) * (1 - Y)⁻¹ := by rw [hinv, mul_one]
  rw [hdecomp, map_add, map_sum]
  have htail0 : coeff n (F * Y ^ (n + 1) * (1 - Y)⁻¹) = 0 := by
    rw [hY, mul_pow]
    have hre : F * (X ^ (n + 1) * u ^ (n + 1)) * (1 - X * u)⁻¹ =
        X ^ (n + 1) * (F * u ^ (n + 1) * (1 - X * u)⁻¹) := by ring
    rw [hre, coeff_X_pow_mul', if_neg (by omega)]
  rw [htail0, add_zero]

private lemma gf_eq :
    (1 - 3 * X - (6 * X + 4 * X ^ 2) * PowerSeries.mk a) ^ 2 = (1 - 18 * X + X ^ 2 : PowerSeries ℚ) := by
  let inv1 : PowerSeries ℚ := (1 - X)⁻¹
  have hinv1 : (1 - X) * inv1 = 1 := one_sub_X_mul_inv
  let v : PowerSeries ℚ := X * (C (4 : ℚ) * inv1 ^ 2)
  have hv_sub : HasSubst v := HasSubst.of_constantCoeff_zero (by
    show constantCoeff v = 0; dsimp only [v]; rw [map_mul, constantCoeff_X, zero_mul])
  let K : PowerSeries ℚ := subst v C_s
  have hsub_C : ∀ c : ℚ, subst v (C c) = C c := fun c => PowerSeries.subst_C c
  have hK_eq : K = 1 + v * K ^ 2 := by
    have h := congrArg (subst v) C_s_eq
    have h1 : subst v (1 : PowerSeries ℚ) = 1 := by
      rw [← map_one C, hsub_C 1, map_one]
    rw [subst_add hv_sub, h1, subst_mul hv_sub, subst_X hv_sub, subst_pow hv_sub] at h
    exact h
  have hK_poly : (1 - X) ^ 2 * K = (1 - X) ^ 2 + 4 * X * K ^ 2 := by
    have hC4 : C (4 : ℚ) = 4 := map_ofNat C 4
    calc (1 - X) ^ 2 * K = (1 - X) ^ 2 * (1 + v * K ^ 2) := by rw [← hK_eq]
      _ = (1 - X) ^ 2 + 4 * X * ((1 - X) * inv1) ^ 2 * K ^ 2 := by dsimp only [v]; rw [hC4]; ring
      _ = (1 - X) ^ 2 + 4 * X * K ^ 2 := by rw [hinv1]; ring
  let Y : PowerSeries ℚ := X * (inv1 * K)
  let A_s : PowerSeries ℚ := inv1 * K * (1 - Y)⁻¹
  have hY_inv : (1 - Y) * (1 - Y)⁻¹ = 1 := by
    apply PowerSeries.mul_inv_cancel
    simp [Y, constantCoeff_X]
  -- Prove `PowerSeries.mk a = A_s` coefficient by coefficient!
  have hA_eq : PowerSeries.mk a = A_s := by
    ext n
    rw [coeff_mk, a_eq_ballot_sum]
    dsimp only [A_s]
    rw [geom_inv_coeff Y (inv1 * K) rfl (inv1 * K) n]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    have hterm : inv1 * K * Y ^ k = X ^ k * inv1 ^ (k + 1) * subst v (C_s ^ (k + 1)) := by
      have hpow : subst v (C_s ^ (k + 1)) = K ^ (k + 1) := subst_pow hv_sub C_s (k + 1)
      rw [hpow]
      dsimp only [Y]; ring
    rw [hterm, mul_assoc, coeff_X_pow_mul', if_pos (by omega)]
    -- Wait: `coeff (n - k) (inv1 ^ (k + 1) * subst v (C_s ^ (k + 1)))`!
    -- Apply `coeff_subst_of_X_mul` by commuting `inv1 ^ (k + 1)` inside or expanding `subst v (C_s ^ (k + 1))`!
    let m := n - k
    have hsub_decomp : subst v (C_s ^ (k + 1)) =
        (∑ j ∈ Finset.range (m + 1), C (catBallot (k + 1) j) * v ^ j) +
          v ^ (m + 1) * subst v (PowerSeries.mk fun r => coeff (r + (m + 1)) (C_s ^ (k + 1))) := by
      let tail := PowerSeries.mk fun r => coeff (r + (m + 1)) (C_s ^ (k + 1))
      have hd : C_s ^ (k + 1) = (∑ j ∈ Finset.range (m + 1), C (catBallot (k + 1) j) * X ^ j) + X ^ (m + 1) * tail := by
        ext r
        rw [map_add, map_sum]
        by_cases hr : r ≤ m
        · rw [coeff_X_pow_mul', if_neg (by omega), add_zero]
          rw [Finset.sum_eq_single r]
          · rw [coeff_C_mul, coeff_X_pow, if_pos rfl, mul_one, coeff_C_s_pow]
          · intro j _ hjr; rw [coeff_C_mul, coeff_X_pow, if_neg (Ne.symm hjr), mul_zero]
          · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (by omega))
        · have h0 : ∑ j ∈ Finset.range (m + 1), coeff r (C (catBallot (k + 1) j) * X ^ j) = 0 :=
            Finset.sum_eq_zero fun j hj => by
              rw [Finset.mem_range] at hj
              rw [coeff_C_mul, coeff_X_pow, if_neg (by omega), mul_zero]
          rw [h0, zero_add, coeff_X_pow_mul', if_pos (by omega), coeff_mk]
          have hadd_r : r - (m + 1) + (m + 1) = r := by dsimp only [m] at hr ⊢; omega
          rw [hadd_r]
      have hsub_sum : ∀ (s : Finset ℕ) (g : ℕ → PowerSeries ℚ),
          subst v (∑ j ∈ s, g j) = ∑ j ∈ s, subst v (g j) := by
        intro s g
        induction s using Finset.cons_induction with
        | empty =>
          simp only [Finset.sum_empty]
          have h0 := subst_add hv_sub (0 : PowerSeries ℚ) 0
          rw [add_zero] at h0
          linear_combination -h0
        | cons a s hnot ih =>
          rw [Finset.sum_cons, Finset.sum_cons, subst_add hv_sub, ih]
      have h := congrArg (subst v) hd
      rw [subst_add hv_sub, hsub_sum, subst_mul hv_sub, subst_pow hv_sub X (m + 1), subst_X hv_sub] at h
      have htm : ∀ j ∈ Finset.range (m + 1),
          subst v (C (catBallot (k + 1) j) * X ^ j) = C (catBallot (k + 1) j) * v ^ j := fun j _ => by
        rw [subst_mul hv_sub, hsub_C, subst_pow hv_sub, subst_X hv_sub]
      rw [Finset.sum_congr rfl htm] at h
      exact h
    rw [hsub_decomp, mul_add, map_add, Finset.mul_sum, map_sum]
    have htail0 : coeff m (inv1 ^ (k + 1) * (v ^ (m + 1) * subst v (PowerSeries.mk fun r => coeff (r + (m + 1)) (C_s ^ (k + 1))))) = 0 := by
      dsimp only [v]
      rw [mul_pow]
      have hre : inv1 ^ (k + 1) * (X ^ (m + 1) * (C (4 : ℚ) * inv1 ^ 2) ^ (m + 1) *
          subst (X * (C (4 : ℚ) * inv1 ^ 2)) (PowerSeries.mk fun r => coeff (r + (m + 1)) (C_s ^ (k + 1)))) =
          X ^ (m + 1) * (inv1 ^ (k + 1) * (C (4 : ℚ) * inv1 ^ 2) ^ (m + 1) *
          subst (X * (C (4 : ℚ) * inv1 ^ 2)) (PowerSeries.mk fun r => coeff (r + (m + 1)) (C_s ^ (k + 1)))) := by ring
      rw [hre, coeff_X_pow_mul', if_neg (by omega)]
    rw [htail0, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    have hterm2 : inv1 ^ (k + 1) * (C (catBallot (k + 1) j) * v ^ j) =
        C (catBallot (k + 1) j * (4 : ℚ) ^ j) * (X ^ j * inv1 ^ (k + 2 * j + 1)) := by
      dsimp only [v]
      rw [map_mul, map_pow]; ring
    rw [hterm2, coeff_C_mul, coeff_X_pow_mul', if_pos (by omega)]
    rw [coeff_inv_one_sub_X_pow (k + 2 * j) (m - j)]
    have hadd : m - j + (k + 2 * j) = n + j := by omega
    rw [hadd]
  -- Now prove the algebraic identity `(1 - 3 X - (6 X + 4 X^2) A_s)^2 = 1 - 18 X + X^2`!
  rw [hA_eq]
  let B : PowerSeries ℚ := 1 - X - 8 * X * inv1 * K
  have hB_sq : B ^ 2 = 1 - 18 * X + X ^ 2 := by
    have h0 : ((1 - X) ^ 2 * B ^ 2) = (1 - X) ^ 2 * (1 - 18 * X + X ^ 2) := by
      have hB1 : (1 - X) * B = (1 - X) ^ 2 - 8 * X * K := by
        dsimp only [B]
        calc (1 - X) * (1 - X - 8 * X * inv1 * K)
            = (1 - X) ^ 2 - 8 * X * ((1 - X) * inv1) * K := by ring
          _ = (1 - X) ^ 2 - 8 * X * K := by rw [hinv1]; ring
      calc (1 - X) ^ 2 * B ^ 2 = ((1 - X) * B) ^ 2 := by ring
        _ = ((1 - X) ^ 2 - 8 * X * K) ^ 2 := by rw [hB1]
        _ = (1 - X) ^ 4 - 16 * X * (1 - X) ^ 2 * K + 16 * X * (4 * X * K ^ 2) := by ring
        _ = (1 - X) ^ 2 * (1 - 18 * X + X ^ 2) := by linear_combination -16 * X * hK_poly
    calc B ^ 2 = ((1 - X) * inv1) ^ 2 * B ^ 2 := by rw [hinv1]; ring
      _ = inv1 ^ 2 * ((1 - X) ^ 2 * B ^ 2) := by ring
      _ = inv1 ^ 2 * ((1 - X) ^ 2 * (1 - 18 * X + X ^ 2)) := by rw [h0]
      _ = ((1 - X) * inv1) ^ 2 * (1 - 18 * X + X ^ 2) := by ring
      _ = 1 - 18 * X + X ^ 2 := by rw [hinv1]; ring
  have hB_eq : 1 - 3 * X - (6 * X + 4 * X ^ 2) * A_s = B := by
    have hmul : (1 - X) ^ 2 * (1 - Y) * (1 - 3 * X - (6 * X + 4 * X ^ 2) * A_s - B) = 0 := by
      have h1Y : (1 - X) * (1 - Y) = 1 - X - X * K := by
        dsimp only [Y]
        calc (1 - X) * (1 - X * (inv1 * K)) = 1 - X - X * ((1 - X) * inv1) * K := by ring
          _ = 1 - X - X * K := by rw [hinv1]; ring
      have hA_cl : (1 - X) * (1 - Y) * A_s = K := by
        dsimp only [A_s]
        calc (1 - X) * (1 - Y) * (inv1 * K * (1 - Y)⁻¹)
            = ((1 - X) * inv1) * ((1 - Y) * (1 - Y)⁻¹) * K := by ring
          _ = K := by rw [hinv1, hY_inv]; ring
      have hB1 : (1 - X) * B = (1 - X) ^ 2 - 8 * X * K := by
        dsimp only [B]
        calc (1 - X) * (1 - X - 8 * X * inv1 * K)
            = (1 - X) ^ 2 - 8 * X * ((1 - X) * inv1) * K := by ring
          _ = (1 - X) ^ 2 - 8 * X * K := by rw [hinv1]; ring
      calc (1 - X) ^ 2 * (1 - Y) * (1 - 3 * X - (6 * X + 4 * X ^ 2) * A_s - B)
          = (1 - X) * (1 - 3 * X) * ((1 - X) * (1 - Y)) - (1 - X) * (6 * X + 4 * X ^ 2) * ((1 - X) * (1 - Y) * A_s) -
            ((1 - X) * (1 - Y)) * ((1 - X) * B) := by ring
        _ = (1 - X) * (1 - 3 * X) * (1 - X - X * K) - (1 - X) * (6 * X + 4 * X ^ 2) * K -
            (1 - X - X * K) * ((1 - X) ^ 2 - 8 * X * K) := by rw [hA_cl, h1Y, hB1]
        _ = 0 := by linear_combination 2 * X * hK_poly
    have hdiff : 1 - 3 * X - (6 * X + 4 * X ^ 2) * A_s - B = 0 := by
      calc 1 - 3 * X - (6 * X + 4 * X ^ 2) * A_s - B
          = ((1 - X) * inv1) ^ 2 * ((1 - Y) * (1 - Y)⁻¹) * (1 - 3 * X - (6 * X + 4 * X ^ 2) * A_s - B) := by
            rw [hinv1, hY_inv]; ring
        _ = inv1 ^ 2 * (1 - Y)⁻¹ * ((1 - X) ^ 2 * (1 - Y) * (1 - 3 * X - (6 * X + 4 * X ^ 2) * A_s - B)) := by ring
        _ = 0 := by rw [hmul, mul_zero]
    linear_combination hdiff
  rw [hB_eq, hB_sq]

private lemma proof_main : type_of% @OMA.S_oeis_a297705.main := by
  refine ⟨gf_eq, ?_⟩
  let B : PowerSeries ℚ := 1 - 3 * X - (6 * X + 4 * X ^ 2) * PowerSeries.mk a
  have hB2 : B ^ 2 = 1 - 18 * X + X ^ 2 := gf_eq
  have hderiv : (1 - 18 * X + X ^ 2) * (d⁄dX ℚ) B = (X - 9) * B := by
    have hd := congrArg (d⁄dX ℚ) hB2
    have hdR : (d⁄dX ℚ) (1 - 18 * X + X ^ 2 : PowerSeries ℚ) = 2 * X - 18 := by
      have h18 : (18 : PowerSeries ℚ) * X = C (18 : ℚ) * X := by rw [map_ofNat]
      rw [h18, map_add, map_sub, Derivation.map_one_eq_zero, Derivation.leibniz,
        derivative_C, derivative_pow, derivative_X]
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, smul_eq_mul, map_ofNat]
      ring
    rw [derivative_pow, hdR] at hd
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one] at hd
    have hBB' : B * (d⁄dX ℚ) B = X - 9 := by
      have h2 : (2 : PowerSeries ℚ) * (B * (d⁄dX ℚ) B - (X - 9)) = 0 := by linear_combination hd
      have h2' : C (2 : ℚ) * (B * (d⁄dX ℚ) B - (X - 9)) = 0 := by rw [map_ofNat]; exact h2
      have hzero : B * (d⁄dX ℚ) B - (X - 9) = 0 := by
        calc B * (d⁄dX ℚ) B - (X - 9)
            = C ((2 : ℚ)⁻¹) * (C (2 : ℚ) * (B * (d⁄dX ℚ) B - (X - 9))) := by
              rw [← mul_assoc, ← map_mul]; norm_num
          _ = 0 := by rw [h2', mul_zero]
      linear_combination hzero
    calc (1 - 18 * X + X ^ 2) * (d⁄dX ℚ) B = B ^ 2 * (d⁄dX ℚ) B := by rw [hB2]
      _ = B * (B * (d⁄dX ℚ) B) := by ring
      _ = (X - 9) * B := by rw [hBB']; ring
  have hcoeff_B : ∀ r : ℕ, 2 ≤ r → coeff r B = -(6 * a (r - 1) + 4 * a (r - 2)) := by
    intro r hr
    dsimp only [B]
    have h1 : coeff r (1 - 3 * X : PowerSeries ℚ) = 0 := by
      rw [map_sub, coeff_one, if_neg (by omega), show (3 : PowerSeries ℚ) * X = C 3 * X by rw [map_ofNat],
        coeff_C_mul, coeff_X, if_neg (by omega)]; ring
    rw [map_sub, h1, zero_sub, add_mul]
    rw [map_add, show (6 : PowerSeries ℚ) * X = C 6 * X by rw [map_ofNat],
      show (4 : PowerSeries ℚ) * X ^ 2 = C 4 * X ^ 2 by rw [map_ofNat],
      mul_assoc, mul_assoc, coeff_C_mul, coeff_C_mul]
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 2 := ⟨r - 2, by omega⟩
    rw [show r' + 2 = (r' + 1) + 1 by omega, coeff_succ_X_mul, coeff_X_pow_mul', if_pos (by omega)]
    simp only [coeff_mk, show r' + 1 + 1 - 1 = r' + 1 by omega, show r' + 1 + 1 - 2 = r' by omega]
  intro n
  have hcf := congrArg (coeff (n + 4)) hderiv
  have hL : coeff (n + 4) ((1 - 18 * X + X ^ 2) * (d⁄dX ℚ) B) =
      ((n : ℚ) + 5) * coeff (n + 5) B - 18 * ((n : ℚ) + 4) * coeff (n + 4) B +
        ((n : ℚ) + 3) * coeff (n + 3) B := by
    have hexp : (1 - 18 * X + X ^ 2) * (d⁄dX ℚ) B =
        (d⁄dX ℚ) B - C (18 : ℚ) * (X * (d⁄dX ℚ) B) + X ^ 2 * (d⁄dX ℚ) B := by
      rw [map_ofNat]; ring
    rw [hexp, map_add, map_sub, coeff_derivative, coeff_C_mul,
      show n + 4 = (n + 3) + 1 by omega, coeff_succ_X_mul, coeff_derivative,
      coeff_X_pow_mul', if_pos (by omega)]
    have hs : n + 3 + 1 - 2 = n + 2 := by omega
    rw [hs, coeff_derivative]
    push_cast; ring
  have hR : coeff (n + 4) ((X - 9) * B) = coeff (n + 3) B - 9 * coeff (n + 4) B := by
    have hexp : (X - 9) * B = X * B - C (9 : ℚ) * B := by rw [map_ofNat]; ring
    rw [hexp, map_sub, show n + 4 = (n + 3) + 1 by omega, coeff_succ_X_mul, coeff_C_mul]
  rw [hL, hR, hcoeff_B (n + 5) (by omega), hcoeff_B (n + 4) (by omega), hcoeff_B (n + 3) (by omega)] at hcf
  simp only [show n + 5 - 1 = n + 4 by omega, show n + 5 - 2 = n + 3 by omega,
    show n + 4 - 1 = n + 3 by omega, show n + 4 - 2 = n + 2 by omega,
    show n + 3 - 1 = n + 2 by omega, show n + 3 - 2 = n + 1 by omega] at hcf
  linarith

end OMA.P_oeis_a297705

theorem OMA.solution : type_of% @OMA.S_oeis_a297705.main :=
  OMA.P_oeis_a297705.proof_main
