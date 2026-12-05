import OMAStatements.S_oeis_a192250
import Mathlib

def OMA.u : ℕ → ℤ × ℤ × ℤ × ℤ
  | 0 => (1, 0, 1, 0)
  | n+1 => ((u n).2.1, (u n).1 + (u n).2.1, (u n).2.2.1 + (n+1).centralBinom * (u n).2.1,
      (u n).2.2.2 + (n+1).centralBinom * ((u n).1 + (u n).2.1))

open Polynomial OMA OMA.S_oeis_a192250 in
theorem OMA.solution : type_of% @OMA.S_oeis_a192250.main := by
  have m : (X^2 - X - 1 : ℤ[X]).Monic := by monicity!
  have A (n : ℕ) : a (n+1) = (u n).2.2.1 := by
    have ⟨t, s, ht, hs⟩ : ∃ t s, (X:ℤ[X])^n = (X^2-X-1)*t + (C (u n).1 + C (u n).2.1 * X) ∧
        p n = (X^2-X-1)*s + (C (u n).2.2.1 + C (u n).2.2.2 * X) := by
      induction n with
      | zero => exact ⟨0, 0, by simp [u], by simp [p, u]⟩
      | succ n ih =>
        obtain ⟨t, s, ht, hs⟩ := ih
        have ht' : (X:ℤ[X])^(n+1) = (X^2-X-1)*(X*t + C (u n).2.1) +
            (C (u n).2.1 + C ((u n).1 + (u n).2.1) * X) := by
          rw [pow_succ, ht]
          simp
          ring
        refine ⟨_, s + C (((n+1).centralBinom : ℕ) : ℤ) * (X*t + C (u n).2.1), ht', ?_⟩
        rw [show p (n+1) = p n + C (((n+1).centralBinom : ℕ) : ℤ) * X^(n+1) from
          Finset.sum_range_succ _ _, hs, ht']
        simp [u]
        ring
    rw [a, Nat.add_sub_cancel, hs, add_modByMonic, self_mul_modByMonic m,
      (modByMonic_eq_self_iff m).2 ((show degree _ ≤ 1 by compute_degree).trans_lt (by
        rw [show (X^2-X-1 : ℤ[X]).degree = 2 by compute_degree!]
        norm_num))]
    simp [-eq_intCast, coeff_C]
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have e (j : ℕ) : ((j+1).centralBinom : ℚ) = 2*(2*j+1)/(j+1) * j.centralBinom := by
    have := j.succ_mul_centralBinom_succ
    qify at this
    field_simp
    linear_combination this
  simp [A, u]
  rw [← Int.cast_inj (α := ℚ)]
  push_cast
  simp only [e]
  push_cast
  field_simp
  ring
