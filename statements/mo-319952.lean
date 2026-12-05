import Mathlib

/-!
The question asks for a slightly noncommutative version of Nakayama's lemma. This file states the
commutative lemma: if N is a finitely generated submodule over a commutative ring R, I is contained
in the Jacobson radical of R and N ≤ I·N, then N = 0.

Source: https://mathoverflow.net/questions/319952
-/

namespace OMA.S_mo_319952

/-- Nakayama's lemma. -/
theorem main : ∀ (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] (I : Ideal R)
    (N : Submodule R M), N.FG → N ≤ I • N → I ≤ Ideal.jacobson ⊥ → N = ⊥ := by
  sorry

end OMA.S_mo_319952
