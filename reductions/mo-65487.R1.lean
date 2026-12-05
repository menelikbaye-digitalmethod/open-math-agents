import OMAStatements.S_mo_65487
import Mathlib

/-!
Reduction mo-65487.R1: an odd solution of `σ(2z - 1) = 3z` forces `2z - 1` to be an odd square.

If `z` is odd then `σ(2z - 1) = 3z` is odd.  For an odd number `N`, every factor
`σ(p^k) = 1 + p + ⋯ + p^k` of `σ(N)` has the parity of `k + 1`, so `σ(N)` is odd only when every
exponent of `N` is even, that is when `N` is a square.  This is H1.

Writing `2z - 1 = s²` with `s` odd, the equation becomes `2 σ(s²) = 3 (s² + 1)`.  H2 says that no
odd `s` satisfies it; that is the open core of the question.
-/

namespace OMA.R_mo_65487_R1

/-- An odd solution `z` makes `2z - 1` a perfect square. -/
def H1 : Prop :=
  ∀ z : ℕ, 0 < z → Odd z → ArithmeticFunction.sigma 1 (2 * z - 1) = 3 * z →
    ∃ s : ℕ, 2 * z - 1 = s ^ 2

/-- No odd square `s²` satisfies `2 σ(s²) = 3 (s² + 1)`. -/
def H2 : Prop :=
  ∀ s : ℕ, Odd s → 2 * ArithmeticFunction.sigma 1 (s ^ 2) ≠ 3 * (s ^ 2 + 1)

theorem main : H1 → H2 → type_of% @OMA.S_mo_65487.main := by
  intro h1 h2 z hz hsig
  rcases Nat.even_or_odd z with he | ho
  · exact he
  · exfalso
    obtain ⟨s, hs⟩ := h1 z hz ho hsig
    have hs2 : Odd (s ^ 2) := ⟨z - 1, by omega⟩
    have hsodd : Odd s := (Nat.odd_pow_iff (by norm_num)).mp hs2
    apply h2 s hsodd
    rw [← hs, hsig]
    omega

end OMA.R_mo_65487_R1
