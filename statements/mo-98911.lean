import Mathlib

/-!
# Finite-index subfactors of the countably generated free group factor

Source: https://mathoverflow.net/questions/98911

Is every finite-index subfactor of `L(F∞)` isomorphic to `L(F∞)`?
Here `L(F∞)` is the bicommutant of the left translations on
`ℓ²(F∞)`. Finite Jones index is expressed by the Pimsner–Popa
lower bound for the trace-preserving conditional expectation.
-/

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

namespace OMA.S_mo_98911

open scoped InnerProductSpace

/-- The free group on countably many generators. -/
abbrev G := FreeGroup ℕ

/-- The Hilbert space of square-summable complex functions on `G`. -/
noncomputable abbrev H := lp (fun _ : G => ℂ) 2

/-- An operator is a left translation if it acts that way on each basis vector. -/
def leftTranslations : Set (H →L[ℂ] H) :=
  {T | ∃ g : G, ∀ h : G, T (lp.single 2 h 1) = lp.single 2 (g * h) 1}

/-- The canonical group trace, as the vector state at the identity. -/
noncomputable def groupTrace (T : H →L[ℂ] H) : ℂ :=
  let e : H := lp.single 2 (1 : G) 1
  ⟪e, T e⟫_ℂ

/-- A factor has only scalar operators in its center. -/
def IsFactor (N : VonNeumannAlgebra H) : Prop :=
  ∀ T ∈ N, (∀ S ∈ N, S * T = T * S) →
    ∃ c : ℂ, T = c • (1 : H →L[ℂ] H)

/-- A trace-preserving conditional expectation with a positive Pimsner–Popa bound. -/
def HasFiniteIndex (N M : VonNeumannAlgebra H) (h : N ≤ M) : Prop :=
  let i : N.toStarSubalgebra →⋆ₐ[ℂ] M.toStarSubalgebra :=
    StarSubalgebra.inclusion (fun _ hx => h hx)
  ∃ (E : M.toStarSubalgebra →L[ℂ] N.toStarSubalgebra) (c : ℝ), 0 < c ∧
    (∀ a, E (i a) = a) ∧
    (∀ a b : N.toStarSubalgebra, ∀ x : M.toStarSubalgebra,
      E (i a * x * i b) = a * E x * b) ∧
    (∀ x : M.toStarSubalgebra, groupTrace (E x) = groupTrace x) ∧
    (∀ x : M.toStarSubalgebra,
      ((E (star x * x) : H →L[ℂ] H) -
        (c : ℂ) • ((star x * x : M.toStarSubalgebra) : H →L[ℂ] H)).IsPositive)

/-- Every finite-index subfactor of the free group factor is star-isomorphic to it. -/
theorem main :
    ∀ (M N : VonNeumannAlgebra H) (h : N ≤ M),
      (M : Set (H →L[ℂ] H)) = Set.centralizer (Set.centralizer leftTranslations) →
      IsFactor N → HasFiniteIndex N M h →
      Nonempty (N.toStarSubalgebra ≃⋆ₐ[ℂ] M.toStarSubalgebra) := by
  sorry

end OMA.S_mo_98911
