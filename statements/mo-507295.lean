import Mathlib

/-! # Symmetry-invariant (local) Hodge decomposition
https://mathoverflow.net/questions/507295

Coordinate counterexample on standard oriented Minkowski space. The action is the
full translation group: Lie derivatives of covariant tensor components along
the coordinate generators are ordinary directional derivatives. In particular
the constant metric diag(-1,1,1,1) and dx⁰ ∧ dx¹ are invariant. Only the 01
component of the proposed decomposition is needed: for the standard orientation
(*dC)₀₁ = (dC)₂₃. Potentials on an open patch are represented by component
functions extended arbitrarily outside the patch (all conditions are local).
-/
namespace OMA.S_mo_507295
abbrev E := Fin 4 → ℝ
abbrev Potential := Fin 4 → E → ℝ
noncomputable def partialAt (f : E → ℝ) (i : Fin 4) (x : E) : ℝ :=
  fderiv ℝ f x (Pi.single i 1)
def invariantOn (U : Set E) (A : Potential) : Prop :=
  ∀ x ∈ U, ∀ i j, partialAt (A j) i x = 0
noncomputable def curl (A : Potential) (i j : Fin 4) (x : E) : ℝ :=
  partialAt (A j) i x - partialAt (A i) j x

theorem main : ∀ U : Set E, IsOpen U → U.Nonempty →
  ¬ ∃ A C : Potential, (∀ i, ContDiffOn ℝ ⊤ (A i) U ∧ ContDiffOn ℝ ⊤ (C i) U) ∧
    invariantOn U A ∧ invariantOn U C ∧
    ∀ x ∈ U, curl A 0 1 x + curl C 2 3 x = 1 := by sorry
end OMA.S_mo_507295
