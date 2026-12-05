import Mathlib

open scoped BigOperators

namespace OMA.S_mo_496509

/-- Hamming weight of the affine word described by its coordinate forms and offsets. -/
def weight {V : Type} [AddCommGroup V] [Module (ZMod 2) V] {m : ℕ}
    (l : Fin m → V →ₗ[ZMod 2] ZMod 2) (b : Fin m → ZMod 2) (x : V) : ℤ :=
  ∑ i, if l i x + b i = 0 then 0 else 1

/-- Signed multiplicity of a linear form among the coordinates. Offsets zero
and one contribute opposite signs. -/
noncomputable def signedMultiplicity {V : Type} [AddCommGroup V] [Module (ZMod 2) V] {m : ℕ}
    (l : Fin m → V →ₗ[ZMod 2] ZMod 2) (b : Fin m → ZMod 2)
    (f : V →ₗ[ZMod 2] ZMod 2) : ℤ := by
  classical
  exact ∑ i ∈ Finset.univ.filter (fun j => l j = f), if b i = 0 then 1 else -1

/-- To test equality of Hamming weights on an affine binary space, compare the
signed multiplicities of its restricted coordinate forms. Only the forms
actually occurring in either word need to be considered. -/
theorem main :
    ∀ (V : Type) [Fintype V] [AddCommGroup V] [Module (ZMod 2) V] (m : ℕ)
      (l₀ l₁ : Fin m → V →ₗ[ZMod 2] ZMod 2) (b₀ b₁ : Fin m → ZMod 2),
      (∀ x : V, weight l₀ b₀ x = weight l₁ b₁ x) ↔
        (∀ f : V →ₗ[ZMod 2] ZMod 2, signedMultiplicity l₀ b₀ f = signedMultiplicity l₁ b₁ f) := by
  sorry

end OMA.S_mo_496509
