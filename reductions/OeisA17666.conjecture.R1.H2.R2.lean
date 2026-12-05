import OMAReductions.R_OeisA17666_conjecture_R1
import Mathlib

/-!
# Step `OeisA17666.conjecture.R1.H2`: local congruences for odd multiply-perfect numbers

Suppose `σ(b) = k b`. For a prime `p ∣ b` write `b = p^e · m` with `p ∤ m`. Multiplicativity gives
`σ(b) = σ(p^e) σ(m)` and `σ(p^e) = 1 + p (1 + ⋯ + p^{e-1}) ≡ 1 (mod p)`, while `p ∣ k b = σ(b)`.
Hence `p ∣ σ(b / p^{v_p(b)})` for every prime `p ∣ b`.

* `H1`: some prime factor `p` of `b` has `p ∤ σ(b / p^{v_p(b)})`, contradicting the congruence.
* `H2`: every prime factor satisfies it (the open core).
-/
-- Credit: @dogaozden

namespace OMA.R_OeisA17666_conjecture_R1_H2_R2

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-- Some prime factor fails the local congruence. -/
def H1 : Prop :=
  ∀ b k p : ℕ, 1 < b → Odd b → 3 ≤ k → p.Prime → p ∣ b →
    ¬ p ∣ σ 1 (b / p ^ b.factorization p) → σ 1 b ≠ k * b

/-- Every prime factor satisfies the local congruence (the open core). -/
def H2 : Prop :=
  ∀ b k : ℕ, 1 < b → Odd b → 3 ≤ k →
    (∀ p : ℕ, p.Prime → p ∣ b → p ∣ σ 1 (b / p ^ b.factorization p)) → σ 1 b ≠ k * b

theorem main : H1 → H2 → OMA.R_OeisA17666_conjecture_R1.H2 := by
  intro h1 h2 b k hb hodd hk
  by_cases h : ∃ p : ℕ, p.Prime ∧ p ∣ b ∧ ¬ p ∣ σ 1 (b / p ^ b.factorization p)
  · obtain ⟨p, hp, hpb, hnd⟩ := h
    exact h1 b k p hb hodd hk hp hpb hnd
  · push_neg at h
    exact h2 b k hb hodd hk h

end OMA.R_OeisA17666_conjecture_R1_H2_R2
