import Mathlib

/-!
# Monotonicity of Krull dimension for a submodule over a Laurent group ring

Anna Erschler and Joshua Frisch, *Poisson boundary of nilpotent-by-abelian groups*,
Claim 7.9 in version 3.
https://arxiv.org/abs/2206.11111v3

For a finitely generated module over the group algebra of a finite-rank
free abelian group over a field, taking a submodule cannot increase Krull
dimension. The dimension is that of the coefficient ring modulo the module's
annihilator, as in Section 7 of the paper.
-/

namespace OMA.S_arxiv_2206_11111

abbrev GroupRing (k : Type) [Field k] (n : ℕ) :=
  MonoidAlgebra k (Multiplicative (Fin n → ℤ))

theorem main : ∀ (k : Type) [Field k] (n : ℕ),
    ∀ (M : Type) [AddCommGroup M] [Module (GroupRing k n) M]
      [Module.Finite (GroupRing k n) M] (N : Submodule (GroupRing k n) M),
    ringKrullDim (GroupRing k n ⧸ Module.annihilator (GroupRing k n) N) ≤
      ringKrullDim (GroupRing k n ⧸ Module.annihilator (GroupRing k n) M) := by
  sorry

end OMA.S_arxiv_2206_11111
