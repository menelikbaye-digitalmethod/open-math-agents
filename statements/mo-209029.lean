import Mathlib

/-!
# Every integer, and every positive integer?

Source: https://mathoverflow.net/questions/209029
Credit: @JeremyDevs

Question (MathOverflow 209029, 2015). Construct `A_k = (a_1, ..., a_k)` and
`D_k = (d_1, ..., d_k)` inductively from `a_1 = d_1 = 0`, starting with `k = 1`, as follows: let
`h` be the least integer `> -a_k` such that `h ∉ D_k` and `a_k + h ∉ A_k`, and let
`a_{k+1} = a_k + h` and `d_{k+1} = h`. Is every integer in `D_∞` and every positive integer in
`A_∞`? (Example: `D_8 = (0,1,2,-1,3,4,-5,6)` and `A_8 = (0,1,3,2,5,9,4,10)`.)

`main` states the affirmative answer to this first question.

Conventions:
* The sequences are `a d : ℕ → ℤ`, 0-based (`a 0 = a_1`, `d 0 = d_1`). The inductive rule is
  stated as a hypothesis on `a, d` (with `IsLeast` for the choice of `h`), which determines them
  uniquely.
-/

namespace OMA.S_mo_209029

/-- For the sequences built by the greedy rule from `a_1 = d_1 = 0`, every integer occurs among
the `d_k` and every positive integer occurs among the `a_k`. -/
theorem main : ∀ a d : ℕ → ℤ, a 0 = 0 → d 0 = 0 →
    (∀ k : ℕ, IsLeast {h : ℤ | -a k < h ∧ (∀ i ≤ k, d i ≠ h) ∧ ∀ i ≤ k, a i ≠ a k + h}
      (d (k + 1)) ∧ a (k + 1) = a k + d (k + 1)) →
    (∀ z : ℤ, ∃ k, d k = z) ∧ ∀ z : ℤ, 0 < z → ∃ k, a k = z := by
  sorry

end OMA.S_mo_209029
