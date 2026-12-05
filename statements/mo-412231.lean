import Mathlib
/-! # Representing Outer Automorphisms by Outer Matrix Conjugation for MCG?
Source: https://mathoverflow.net/questions/412231
-/
namespace OMA.S_mo_412231
open scoped MatrixGroups
/-- The genus `g` closed orientable surface group. -/
def Surface (g : ℕ) :=
  PresentedGroup
    ({(List.ofFn (fun i : Fin g =>
        FreeGroup.of (i, false) * FreeGroup.of (i, true) *
          (FreeGroup.of (i, false))⁻¹ * (FreeGroup.of (i, true))⁻¹)).prod} :
      Set (FreeGroup (Fin g × Bool)))
instance (g : ℕ) : Group (Surface g) := inferInstanceAs (Group (PresentedGroup _))
/-- A finite-dimensional representation whose normalizer quotient faithfully realizes
    a finite-index subgroup of the outer automorphism group. -/
def Works (G K : Type) [Group G] [Field K] (n : ℕ) (rep : G →* GL (Fin n) K) : Prop :=
  Function.Injective rep ∧
  (∀ M : GL (Fin n) K,
    (∃ h : G, ∀ x, M * rep x * M⁻¹ = rep (h * x * h⁻¹)) → M ∈ rep.range) ∧
  ∃ H : Subgroup (MulAut G), H.FiniteIndex ∧
    ∀ a ∈ H, ∃ M : GL (Fin n) K, ∀ x, rep (a x) = M * rep x * M⁻¹

theorem main :
    ∀ g : ℕ, 2 ≤ g →
      ∃ n : ℕ, 0 < n ∧
        ((∃ rep, Works (Surface g) ℝ n rep) ∨
         (∃ rep, Works (Surface g) ℂ n rep)) := by sorry
end OMA.S_mo_412231
