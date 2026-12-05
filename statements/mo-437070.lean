import Mathlib

/-!
The question asks for a structure theorem for finitely generated profinite abelian groups. This file
states the discrete theorem it would extend: every finitely generated abelian group is isomorphic to
ℤⁿ × ⊕ᵢ ZMod (pᵢ^eᵢ) for some n and finitely many prime powers pᵢ^eᵢ.

Source: https://mathoverflow.net/questions/437070
-/

namespace OMA.S_mo_437070

/-- Structure theorem for finitely generated abelian groups. -/
theorem main : ∀ (G : Type) [AddCommGroup G] [AddGroup.FG G],
    ∃ (n : ℕ) (ι : Type) (_ : Fintype ι) (p : ι → ℕ) (_ : ∀ i, (p i).Prime) (e : ι → ℕ),
      Nonempty (G ≃+ (Fin n →₀ ℤ) × DirectSum ι fun i => ZMod (p i ^ e i)) := by
  sorry

end OMA.S_mo_437070
