import Mathlib

/-!
# The combinatorial BV operator squares to zero on cohomology

Justin Beck, Andrey Losev, and Pavel Mnev, *Combinatorial 2d higher
topological quantum field theory from a local cyclic A∞ algebra*,
the square-zero consequence of equations (66)–(67) in Section 5.
https://arxiv.org/abs/2402.04468

On the total cochain module, the odd BV operator Δ is closed for the
differential on endomorphisms and its square is exact. Thus the induced
operator on Q-cohomology acts by Δ on representatives and squares to zero.
-/

namespace OMA.S_arxiv_2402_04468

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

def boundaries (Q : Module.End k V) : Submodule k (LinearMap.ker Q) :=
  (LinearMap.range Q).comap (LinearMap.ker Q).subtype

abbrev Cohomology (Q : Module.End k V) := LinearMap.ker Q ⧸ boundaries Q

theorem main : ∀ {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    (Q Δ H : Module.End k V),
    (∀ v, Q (Q v) = 0) →
    (∀ v, Q (Δ v) + Δ (Q v) = 0) →
    (∀ v, Δ (Δ v) = Q (H v) + H (Q v)) →
    ∃ D : Module.End k (Cohomology Q),
      (∀ (v w : LinearMap.ker Q), Δ v = w →
        D ((boundaries Q).mkQ v) = (boundaries Q).mkQ w) ∧
      D.comp D = 0 := by
  sorry

end OMA.S_arxiv_2402_04468
