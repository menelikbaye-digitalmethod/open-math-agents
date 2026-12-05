import Mathlib
/-! # bundle over a chain
Source: https://mathoverflow.net/questions/62673
A chain is a finite integral sum of simplices. Pullback exists over every
simplex, and the bundle can be restricted to the union of the simplex images
with its subspace topology. The latter base is not invariant under homology.
The counterexample uses constant simplices, which are smooth whenever the
base has a smooth structure.
-/
namespace OMA.S_mo_62673
abbrev Simplex (X : Type) [TopologicalSpace X] (n : ℕ) := C(↥(stdSimplex ℝ (Fin (n+1))), X)
abbrev Chain (X : Type) [TopologicalSpace X] (n : ℕ) := Simplex X n →₀ ℤ
noncomputable def boundary {X : Type} [TopologicalSpace X] (n : ℕ) (c : Chain X (n+1)) : Chain X n :=
  c.sum fun s a => a • ∑ i : Fin (n+2), ((-1 : ℤ) ^ i.val) • Finsupp.single (s.comp ⟨stdSimplex.map i.succAbove, stdSimplex.continuous_map _⟩) 1
def imageSupport {X : Type} [TopologicalSpace X] {n : ℕ} (c : Chain X n) : Set X := {x | ∃ s, c s ≠ 0 ∧ ∃ t, s t = x}
theorem main :
    (∀ (X F : Type) (E : X → Type) [TopologicalSpace X] [TopologicalSpace F] [∀ x, TopologicalSpace (E x)] [TopologicalSpace (Bundle.TotalSpace F E)] [∀ x, Nonempty (E x)] [FiberBundle F E] (n : ℕ), (∀ s : Simplex X n, Nonempty (FiberBundle F (Bundle.Pullback s E))) ∧ (∀ c : Chain X n, Nonempty (FiberBundle F (Bundle.Pullback (fun p : imageSupport c => p.val) E)))) ∧
    (∀ (X : Type) [TopologicalSpace X] (x : X), ∃ d : Chain X 2, boundary 0 (boundary 1 d) = 0 ∧ x ∈ imageSupport (boundary 1 d) ∧ imageSupport (0 : Chain X 1) = ∅) := by sorry
end OMA.S_mo_62673
