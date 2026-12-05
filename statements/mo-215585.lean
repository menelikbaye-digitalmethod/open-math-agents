import Mathlib
/-! # Anabelian analogues of the Weil pairing?
https://mathoverflow.net/questions/215585

Example: the geometric group of the thrice-punctured projective line in characteristic zero, in its standard presentation as a free profinite group on two generators. We use its universal property for finite discrete groups. The target is the additive group of the two-element field with trivial Galois action (equivalently μ₂). Invariance under *all* continuous automorphisms gives equivariance even for an outer Galois action. -/
namespace OMA.S_mo_215585
abbrev F := ZMod 2
abbrev C := Multiplicative F

def FreePair {P : Type*} [Group P] [TopologicalSpace P] (a b : P) : Prop :=
  ∀ (D : Type) [Group D] [Finite D] [TopologicalSpace D] [DiscreteTopology D] (s t : D),
    ∃! f : P →ₜ* D, f a = s ∧ f b = t

theorem main : ∀ (P : Type*) [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P] (a b : P), FreePair a b →
    ∃ e : P → P → F, Continuous (fun z : P × P => e z.1 z.2) ∧
      (∀ x y z, e (x*y) z = e x z + e y z) ∧ (∀ x y z, e x (y*z) = e x y + e x z) ∧
      (∀ x, e x x = 0) ∧ e a b = 1 ∧
      (∀ (σ : P ≃ₜ* P) x y, e (σ x) (σ y) = e x y) := by sorry
end OMA.S_mo_215585
