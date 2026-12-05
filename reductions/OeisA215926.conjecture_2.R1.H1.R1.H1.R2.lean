import OMAReductions.R_OeisA215926_conjecture_2_R1_H1_R1
import Mathlib

/-!
# Step `OeisA215926.conjecture_2.R1.H1.R1.H1`: local congruences for `σ(b²) + 1 = 2b²`
If `σ(b²) + 1 = 2b²` then `p ∣ σ(b²) + 1` for every prime `p ∣ b`. Writing `b² = p^e m` with
`p ∤ m`, `σ(b²) = σ(p^e) σ(m)` and `σ(p^e) ≡ 1 (mod p)`, so `p ∣ σ(b² / p^(v_p(b²))) + 1`.
* `H1`: some prime `p ∣ b` violates this congruence;
* `H2`: every prime `p ∣ b` satisfies it (the open core).
-/
-- Credit: @dogaozden

namespace OMA.R_OeisA215926_conjecture_2_R1_H1_R1_H1_R2

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-- Some prime fails the local congruence. -/
def H1 : Prop :=
  ∀ b r : ℕ, Odd b → 257 ≤ b → (∀ p e : ℕ, p.Prime → 0 < e → b ≠ p^e) →
    r.Prime → r ∣ b → ¬ r ∣ σ 1 (b^2 / r ^ (b^2).factorization r) + 1 →
    σ 1 (b^2)+1 = 2*b^2 → ∀ q : ℕ, q.Prime → 2^((b^2).log2+1) < q → 2*b^2 ≤ q

/-- Every prime satisfies the local congruence (the open core). -/
def H2 : Prop :=
  ∀ b : ℕ, Odd b → 257 ≤ b → (∀ p e : ℕ, p.Prime → 0 < e → b ≠ p^e) →
    (∀ r : ℕ, r.Prime → r ∣ b → r ∣ σ 1 (b^2 / r ^ (b^2).factorization r) + 1) →
    σ 1 (b^2)+1 = 2*b^2 → ∀ q : ℕ, q.Prime → 2^((b^2).log2+1) < q → 2*b^2 ≤ q

theorem main : H1 → H2 → OMA.R_OeisA215926_conjecture_2_R1_H1_R1.H1 := by
  intro h1 h2 b c1 c2 c3 he
  by_cases h : ∃ r : ℕ, r.Prime ∧ r ∣ b ∧ ¬ r ∣ σ 1 (b^2 / r ^ (b^2).factorization r) + 1
  · obtain ⟨r, hr, hrb, hnd⟩ := h
    exact h1 b r c1 c2 c3 hr hrb hnd he
  · push_neg at h
    exact h2 b c1 c2 c3 h he

end OMA.R_OeisA215926_conjecture_2_R1_H1_R1_H1_R2
