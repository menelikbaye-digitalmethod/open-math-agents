import OMAStatements.S_oeis_a192466
import Mathlib
open Polynomial OMA.S_oeis_a192466
-- Golfed: the remainder r of p(n) mod (X-2)(X+1) has r(2) = p(n)(2), r(-1) = p(n)(-1), so 3 a(n) = p(n)(2) - p(n)(-1).
theorem OMA.solution : type_of% @OMA.S_oeis_a192466.main := by
  have h (n : ℕ) : 3 * a n = 2 ^ n + 4 ^ n - (-1) ^ n - 1 := by
    have d := natDegree_modByMonic_lt (p n) (q := X ^ 2 - X - 2) (by monicity!) fun h => by simpa using congrArg (eval 0) h
    rw [show natDegree (X ^ 2 - X - 2 : ℤ[X]) = 2 by compute_degree!] at d
    have e := modByMonic_add_div (p n) (X ^ 2 - X - 2)
    rw [eq_X_add_C_of_natDegree_le_one (by omega : natDegree (p n %ₘ (X ^ 2 - X - 2)) ≤ 1)] at e
    have e2 := congrArg (eval 2) e
    have e1 := congrArg (eval (-1)) e
    simp [a, reduce, p, pow_mul] at e2 e1 ⊢
    linear_combination e2 - e1
  refine ⟨fun n _ => ?_, fun n hn => ?_⟩
  · have : (3 * a n : ℚ) = 2 ^ n + 4 ^ n - (-1) ^ n - 1 := by exact_mod_cast h n
    linarith
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    have := h (m + 5); have := h (m + 4); have := h (m + 3); have := h (m + 2); have := h (m + 1)
    simp only [Nat.reduceSubDiff, pow_succ] at *
    linarith
