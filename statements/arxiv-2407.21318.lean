import Mathlib

/-!
# Multiplication of quantum integers

Georg Oberdieck, *Towards refined curve counting on the Enriques surface I:
K-theoretic refinements*, Lemma 2.1(a).
https://arxiv.org/abs/2407.21318

The quantum integer for a product of indices factors into two quantum integers.
Writing u for the square root of t, the second factor uses the square root u ^ k
of t ^ k. The finite Laurent sum also covers specialization at u = 1 and u = -1.
-/

namespace OMA.S_arxiv_2407_21318

open scoped BigOperators

noncomputable def quantumInteger (u : ℂ) (n : ℕ) : ℂ :=
  u ^ (1 - (n : ℤ)) * ∑ j ∈ Finset.range n, (u ^ 2) ^ j

theorem main : ∀ (u : ℂ) (_ : u ≠ 0) (k l : ℕ),
    quantumInteger u (k * l) = quantumInteger u k * quantumInteger (u ^ k) l := by
  sorry

end OMA.S_arxiv_2407_21318
