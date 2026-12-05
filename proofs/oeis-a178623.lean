import OMAStatements.S_oeis_a178623
import Mathlib

open OMA.S_oeis_a178623 Polynomial Finset

theorem OMA.a178623_inv : (bernoulliPowerSeries ℚ)⁻¹ =
    PowerSeries.mk (fun j : ℕ => (1 : ℚ) / ((j + 1).factorial : ℚ)) := by
  have h := bernoulliPowerSeries_mul_exp_sub_one ℚ
  have e : PowerSeries.exp ℚ - 1 =
      PowerSeries.mk (fun j : ℕ => (1 : ℚ) / ((j + 1).factorial : ℚ)) * PowerSeries.X := by
    ext n
    cases n with
    | zero => simp
    | succ n => simp [PowerSeries.coeff_exp]
  rw [e, ← mul_assoc] at h
  have h2 : bernoulliPowerSeries ℚ * PowerSeries.mk (fun j : ℕ => (1 : ℚ) / ((j + 1).factorial : ℚ)) = 1 := by
    have hX : (PowerSeries.X : PowerSeries ℚ) ≠ 0 := PowerSeries.X_ne_zero
    apply mul_right_cancel₀ hX
    rw [h, one_mul]
  have hc : PowerSeries.constantCoeff (bernoulliPowerSeries ℚ) ≠ 0 := by
    intro h0
    have h1 := congrArg PowerSeries.constantCoeff h2
    rw [map_mul, h0, zero_mul] at h1
    simp at h1
  rw [PowerSeries.inv_eq_iff_mul_eq_one hc, mul_comm]
  exact h2

theorem OMA.a178623_b (j : ℕ) : invBernoulli j = 1 / ((j : ℚ) + 1) := by
  unfold invBernoulli
  rw [OMA.a178623_inv, PowerSeries.coeff_mk, Nat.factorial_succ]
  have hj : ((j.factorial : ℕ) : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp

theorem OMA.a178623_coeff (n m : ℕ) (hm : m ≤ n) :
    (invBernoulliPoly n).coeff m = (n.choose (n - m) : ℚ) / (((n - m : ℕ) : ℚ) + 1) := by
  unfold invBernoulliPoly
  rw [finset_sum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_eq_single (n - m)]
  · rw [if_pos (by omega), OMA.a178623_b]
    ring
  · intro j hj hne
    have := Finset.mem_range.mp hj
    rw [if_neg (by omega)]
  · intro h
    exact absurd (Finset.mem_range.mpr (by omega)) h

theorem OMA.solution : type_of% @OMA.S_oeis_a178623.main := by
  intro n hn
  refine ⟨?_, ?_⟩
  · unfold T
    rw [OMA.a178623_coeff n 0 (Nat.zero_le n), Nat.sub_zero, Nat.choose_self]
    have e : ((1 : ℕ) : ℚ) / (((n : ℕ) : ℚ) + 1) = (((n + 1 : ℕ) : ℚ))⁻¹ := by
      push_cast
      ring
    rw [e, Rat.inv_natCast_den]
    simp
  · intro m hm1 hmn
    unfold T
    rw [OMA.a178623_coeff n m hmn]
    rcases hn with h0 | hp
    · omega
    · have h1 := Nat.add_one_mul_choose_eq n (n - m)
      obtain ⟨c, hc⟩ := hp.dvd_choose_self (k := n - m + 1) (by omega) (by omega)
      have h2 : n.choose (n - m) = c * (n - m + 1) := by
        rw [hc] at h1
        have hpos : 0 < n + 1 := by omega
        apply Nat.eq_of_mul_eq_mul_left hpos
        rw [h1]
        ring
      have e : (n.choose (n - m) : ℚ) / (((n - m : ℕ) : ℚ) + 1) = (c : ℚ) := by
        rw [h2]
        have hne : (((n - m : ℕ) : ℚ) + 1) ≠ 0 := by positivity
        push_cast
        field_simp
      rw [e]
      simp
