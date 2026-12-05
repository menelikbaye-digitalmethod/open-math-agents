import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# Holomorphic extensions from an affine quadric

Source: https://mathoverflow.net/questions/145621 (Piojo).
The main question asks for an entire extension preserving the quadratic form.
The author's separate follow-up asks whether every such map extends to a
biholomorphism of the ambient space. It imposes no condition on the quadratic form.
-/

namespace OMA.S_mo_145621

abbrev Space (n : ℕ) := Fin n → ℂ

noncomputable def quadratic {n : ℕ} (z : Space n) : ℂ := ∑ i, z i ^ 2

abbrev Quadric (n : ℕ) := {z : Space n // quadratic z = 1}

/-- On the smooth complex hypersurface, a holomorphic map locally has
holomorphic coordinate extensions to an open set in the ambient space. -/
def HolomorphicOnQuadric {n : ℕ} (g : Quadric n → Quadric n) : Prop :=
  ∀ x : Quadric n, ∃ U : Set (Space n), IsOpen U ∧ x.val ∈ U ∧
    ∃ F : Space n → Space n, DifferentiableOn ℂ F U ∧
      ∀ y : Quadric n, y.val ∈ U → F y.val = (g y).val

def IsBiholomorphic {n : ℕ} (g : Quadric n ≃ Quadric n) : Prop :=
  HolomorphicOnQuadric g ∧ HolomorphicOnQuadric g.symm

def Extends {n : ℕ} (F : Space n → Space n) (g : Quadric n ≃ Quadric n) : Prop :=
  ∀ x : Quadric n, F x.val = (g x).val

theorem main :
    ∀ n : ℕ, 0 < n → ∀ g : Quadric n ≃ Quadric n, IsBiholomorphic g →
      ∃ F : Space n → Space n, Differentiable ℂ F ∧ Extends F g ∧
        ∀ z : Space n, quadratic (F z) = quadratic z := by
  sorry

end OMA.S_mo_145621
