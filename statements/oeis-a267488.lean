import Mathlib

/-!
# OEIS A267488: smallest b > 1 with b^(p-1) ≡ 1 (mod p^n) for some odd prime p < b

Source: https://oeis.org/A267488
Credit: @max-otc

Claim: for n > 3, a(n) = 3^n - 1 (A024023(n)), and a(n) ~ 3^n.
Conventions: offset 1, so n ≥ 1; a is defined via sInf over naturals, and a 0 is never used by the claim in a way that matters (the equivalence is asymptotic).
The two conjectures are stated as a conjunction.
-/

namespace OMA.S_oeis_a267488

/-- a n is the smallest b > 1 such that some odd prime p < b satisfies b^(p-1) ≡ 1 (mod p^n). -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {b : ℕ | 1 < b ∧ ∃ p : ℕ, p.Prime ∧ Odd p ∧ p < b ∧ b ^ (p - 1) ≡ 1 [MOD p ^ n]}

theorem main :
    (∀ n : ℕ, 3 < n → a n = 3 ^ n - 1) ∧
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ)) (fun n : ℕ => (3 : ℝ) ^ n) := by
  sorry

end OMA.S_oeis_a267488
