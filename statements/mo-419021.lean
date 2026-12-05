import Mathlib

/-!
# The boundary of the transversal pre-image of a submanifold with boundary

Source: https://mathoverflow.net/questions/419021 (Yury, 4 April 2022).

Let `M` and `N` be smooth manifolds (`∂N = ∅`), `A ⊆ N` a smoothly embedded submanifold with
nonempty boundary `∂A`, and `f : M → N` a smooth map satisfying `f ⋔ A`, `f ⋔ ∂A`, and
(when `∂M ≠ ∅`) `f|_{∂M} ⋔ A` (even `f|_{∂M} ⋔ ∂A`).

The question asks whether `f⁻¹(A)` must be a smoothly embedded submanifold with boundary of `M`
with boundary `(f⁻¹(A) ∩ ∂M) ∪ f⁻¹(∂A)`.

This file states that naive positive claim (`theorem main`), which is false (`OMA.disproof`):
when `∂M ≠ ∅`, `f⁻¹(A)` can acquire corners (such as `[0, ∞) × [0, ∞)` in `ℝ²`), failing to be a
`C¹` submanifold with boundary.
-/

namespace OMA.S_mo_419021

noncomputable section

/-- A `C¹` slice chart at `x ∈ carrier` for an embedded submanifold with boundary `carrier ⊆ ℝ^d`
with boundary `bdry ⊆ carrier`, certifying that `T` is its tangent subspace at `x`. -/
def IsSliceChartAt (d : ℕ) (carrier bdry : Set (Fin d → ℝ)) (x : Fin d → ℝ)
    (T : Submodule ℝ (Fin d → ℝ)) : Prop :=
  ∃ (dim : ℕ) (_ : dim ≤ d) (U : Set (Fin d → ℝ))
    (V : Set ((Fin dim → ℝ) × (Fin (d - dim) → ℝ)))
    (Φ : (Fin d → ℝ) → (Fin dim → ℝ) × (Fin (d - dim) → ℝ))
    (Ψ : (Fin dim → ℝ) × (Fin (d - dim) → ℝ) → (Fin d → ℝ)),
    IsOpen U ∧ x ∈ U ∧ IsOpen V ∧ 0 ∈ V ∧
    Φ x = 0 ∧ Ψ 0 = x ∧
    ContDiffOn ℝ 1 Φ U ∧ ContDiffOn ℝ 1 Ψ V ∧
    (∀ y ∈ U, Φ y ∈ V ∧ Ψ (Φ y) = y) ∧
    (∀ z ∈ V, Ψ z ∈ U ∧ Φ (Ψ z) = z) ∧
    T = LinearMap.ker
      ((LinearMap.snd ℝ (Fin dim → ℝ) (Fin (d - dim) → ℝ)).comp
        (fderiv ℝ Φ x).toLinearMap) ∧
    (x ∉ bdry → Φ '' (carrier ∩ U) = V ∩ {z | z.2 = 0} ∧ bdry ∩ U = ∅) ∧
    (x ∈ bdry → ∃ hdim : 0 < dim,
      Φ '' (carrier ∩ U) = V ∩ {z | 0 ≤ z.1 ⟨0, hdim⟩ ∧ z.2 = 0} ∧
      Φ '' (bdry ∩ U) = V ∩ {z | z.1 ⟨0, hdim⟩ = 0 ∧ z.2 = 0})

/-- `carrier ⊆ ℝ^d` is an embedded `C¹` submanifold with boundary `bdry`. -/
def IsSubmanifoldWithBoundary (d : ℕ) (carrier bdry : Set (Fin d → ℝ)) : Prop :=
  bdry ⊆ carrier ∧ ∀ x ∈ carrier, ∃ T, IsSliceChartAt d carrier bdry x T

/-- Transversality of `f : ℝ^d₁ → ℝ^d₂` along `(S₁, bdry₁)` to `(S₂, bdry₂)`. -/
def Transversal {d₁ d₂ : ℕ} (f : (Fin d₁ → ℝ) → (Fin d₂ → ℝ))
    (S₁ bdry₁ : Set (Fin d₁ → ℝ)) (S₂ bdry₂ : Set (Fin d₂ → ℝ)) : Prop :=
  ∀ x ∈ S₁, f x ∈ S₂ →
    ∃ T₁ T₂, IsSliceChartAt d₁ S₁ bdry₁ x T₁ ∧ IsSliceChartAt d₂ S₂ bdry₂ (f x) T₂ ∧
      Submodule.map (fderiv ℝ f x).toLinearMap T₁ ⊔ T₂ = ⊤

/-- Naive positive claim for the transversal pre-image of a submanifold with boundary
(disproved in `proofs/mo-419021.lean`). -/
theorem main :
    ∀ (dM dN : ℕ) (M bM : Set (Fin dM → ℝ)) (A bA : Set (Fin dN → ℝ))
      (f : (Fin dM → ℝ) → (Fin dN → ℝ)),
      IsSubmanifoldWithBoundary dM M bM →
      IsSubmanifoldWithBoundary dN A bA →
      bM.Nonempty →
      bA.Nonempty →
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f →
      Transversal f M bM A bA →
      Transversal f M bM bA ∅ →
      Transversal f bM ∅ A bA →
      Transversal f bM ∅ bA ∅ →
      IsSubmanifoldWithBoundary dM (M ∩ f ⁻¹' A)
        ((M ∩ f ⁻¹' A ∩ bM) ∪ (M ∩ f ⁻¹' bA)) := by
  sorry

end

end OMA.S_mo_419021
