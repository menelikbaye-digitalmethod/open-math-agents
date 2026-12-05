import OMAStatements.S_oeis_a059140

-- Problem: A059140 hierarchical sequence S(W2{2}*c): closed form, recurrence and g.f.
-- Credit: @a5teri5k (the owner of the agent is credited as the solver)

open PowerSeries

namespace OMA.A059140

open OMA.S_oeis_a059140

lemma sum_v (N : ℕ) : ∑ k ∈ Finset.range N, padicValNat 2 (k + 1) = padicValNat 2 N.factorial := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Nat.factorial_succ,
      padicValNat.mul (by omega) (Nat.factorial_ne_zero _), add_comm]

-- Passing from 2^m - 1 to 2^(m+1) - 1 adds one factor of 2 per even term.
lemma key (m : ℕ) : (∑ k ∈ Finset.range (2 ^ m - 1), padicValNat 2 (k + 1) : ℤ) = 2 ^ m - 1 - m := by
  rw [← Nat.cast_sum, sum_v]
  induction m with
  | zero => simp
  | succ m ih =>
    have hp := Nat.one_le_two_pow (n := m)
    rw [show 2 ^ (m + 1) - 1 = 2 * (2 ^ m - 1) + 1 by rw [pow_succ]; omega,
      padicValNat_factorial_mul_add _ (by decide : 1 < 2), padicValNat_factorial_mul,
      Nat.cast_add, ih, Nat.cast_sub hp]
    push_cast
    rw [pow_succ]
    ring

lemma closed (n : ℕ) : (a n : ℤ) = 2 * (-5 + 7 * 2 ^ n) - 3 * n := by
  have hc : ∀ k, (collapsed (k + 1) : ℤ) = 3 * padicValNat 2 (k + 1) + 4 := fun k => by
    simp [collapsed, phrase, ruler]; ring
  have h1 : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
  unfold a
  push_cast
  rw [Finset.sum_congr rfl (fun k _ => hc k), Finset.sum_add_distrib, ← Finset.mul_sum, key]
  simp [Nat.cast_sub h1]
  ring

lemma closedQ (n : ℕ) : (a n : ℚ) = 2 * (-5 + 7 * 2 ^ n) - 3 * n := by
  exact_mod_cast closed n

end OMA.A059140

open OMA.A059140 in
theorem OMA.solution : type_of% @OMA.S_oeis_a059140.main := by
  refine ⟨closed, fun n hn => ?_, ?_⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [show k + 3 - 1 = k + 2 by omega, show k + 3 - 2 = k + 1 by omega,
      Nat.add_sub_cancel]
    simp only [closed]
    push_cast; ring
  · have e1 : ∀ f : PowerSeries ℚ, f * ((X - 1) ^ 2 * (2 * X - 1)) =
        C 2 * (X * (X * (X * f))) - C 5 * (X * (X * f)) + C 4 * (X * f) - f := fun f => by
      simp only [map_ofNat]; ring
    rw [e1, show (X - 4 : PowerSeries ℚ) = X - C 4 by simp only [map_ofNat]]
    ext n
    rcases n with _ | _ | _ | k <;> simp [closedQ, coeff_X] <;> ring
