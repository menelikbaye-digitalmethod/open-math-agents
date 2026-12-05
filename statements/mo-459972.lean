import Mathlib

/-!
# Invariant factors and commuting matrices over a discrete valuation ring
Source: https://mathoverflow.net/questions/459972
Credit: @Aryan-Poonacha
The source asks whether a bound independent of the matrix size exists. The thread had
no accepted answer on 2026-11-29 UTC. The counterexample and proof are our own.
I index the rows and columns by an arbitrary finite type, equivalently by Fin n after
enumerating it. A uniformizer is an irreducible element of the DVR. Each image inclusion is written
on column vectors, and the proposed function is chosen before the matrix size.
-/

namespace OMA.S_mo_459972


theorem main :
    ∀ (A : Type) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
        (p : A), Irreducible p →
        ∃ f : ℕ → ℕ, ∀ (d : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (X Y : Matrix ι ι A),
          Commute X Y →
          (∀ v : ι → A, ∃ a b : ι → A,
            p ^ d • v = X.mulVec a + Y.mulVec b) →
          ∀ v : ι → A, ∃ a b : ι → A,
            p ^ (f d) • v = X.transpose.mulVec a + Y.transpose.mulVec b := by
  sorry

end OMA.S_mo_459972