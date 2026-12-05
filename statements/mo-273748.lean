import Mathlib

/-!
The question asks about group extensions by a finite abelian group. This file states the
classification of the finite abelian groups involved: every finite abelian group is isomorphic to a
finite direct sum of cyclic groups of prime-power order.

Source: https://mathoverflow.net/questions/273748
-/

namespace OMA.S_mo_273748

/-- A finite abelian group is a direct sum of cyclic groups ZMod (pᵢ^eᵢ) with pᵢ prime. -/
theorem main : ∀ (G : Type) [AddCommGroup G] [Finite G],
    ∃ (ι : Type) (_ : Fintype ι) (p : ι → ℕ) (_ : ∀ i, (p i).Prime) (e : ι → ℕ),
      Nonempty (G ≃+ DirectSum ι fun i => ZMod (p i ^ e i)) := by
  sorry

end OMA.S_mo_273748
