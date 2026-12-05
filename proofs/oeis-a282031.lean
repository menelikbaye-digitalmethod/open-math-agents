import OMAStatements.S_oeis_a282031
import Mathlib

open OMA.S_oeis_a282031

namespace OMA.S_oeis_a282031

theorem key (d : ℕ) :
    -3 * (-8 * ((-1 : ℤ) ^ d * (d : ℤ))) - (-12 * (weight229616 d * (d : ℤ))) +
      4 * (3 * ((if d % 3 = 0 then (-2 : ℤ) else 1) * (d : ℤ))) = 0 := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r : ℕ, r < 6 ∧ d = 6 * q + r :=
    ⟨d / 6, d % 6, Nat.mod_lt _ (by norm_num), by omega⟩
  have hp : (-1 : ℤ) ^ (6 * q + r) = (-1) ^ r := by
    rw [pow_add, pow_mul]; norm_num
  rw [hp]
  have h3 : (6 * q + r) % 3 = r % 3 := by omega
  have h6 : (6 * q + r) % 6 = r := by omega
  simp only [weight229616, h6, h3]
  interval_cases r <;> push_cast <;> norm_num <;> ring

end OMA.S_oeis_a282031

theorem OMA.solution : type_of% @OMA.S_oeis_a282031.main := by
  intro n
  by_cases hn : n = 0
  · subst hn; simp [A122858, A229616, A282031]
  · simp only [A122858, A229616, A282031, hn, if_false]
    have : ∀ d ∈ n.divisors,
        -3 * (-8 * ((-1 : ℤ) ^ d * (d : ℤ))) - (-12 * (weight229616 d * (d : ℤ))) +
        4 * (3 * ((if d % 3 = 0 then (-2 : ℤ) else 1) * (d : ℤ))) = 0 :=
      fun d _ => key d
    have h := Finset.sum_eq_zero this
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at h
    linarith
