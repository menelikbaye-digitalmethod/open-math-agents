import Mathlib

/-!
# Module finiteness over a finite group's invariants

Ben Blum-Smith, *Two inquiries about finite groups and well-behaved quotients*,
Proposition 2.3.4.
https://arxiv.org/abs/1803.08417

Let a finite group act by algebra automorphisms on a finitely generated
commutative algebra over a Noetherian ring. The algebra is finite as a
module over its fixed subalgebra. The proof works on the underlying algebra
and so also covers the graded actions considered in the thesis.
-/

namespace OMA.S_arxiv_1803_08417

theorem main : ∀ (A R G : Type) [CommRing A] [IsNoetherianRing A]
    [CommRing R] [Algebra A R] [Algebra.FiniteType A R] [Group G] [Finite G]
    [MulSemiringAction G R] [SMulCommClass G A R],
    Module.Finite (FixedPoints.subalgebra A R G) R := by
  sorry

end OMA.S_arxiv_1803_08417
