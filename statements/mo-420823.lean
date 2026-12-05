import Mathlib

/-!
# Natural isomorphisms between the two exterior-power tensors

Source: https://mathoverflow.net/questions/420823

Work over ℂ with the Hermitian inner products. Natural means compatible
with independent unitary changes of basis in the three summands. Already
independent scalar phases in the first and third summands rule out a
complex-linear intertwiner unless both of those summands are zero.
The finitary coordinates realize the same exterior powers and tensor
products as the three direct sums in the question.

A supplied identification of the first and third spaces does give an
isomorphism by functoriality. The metric alone supplies no nonzero vector
in a positive-dimensional determinant line.
-/

namespace OMA.S_mo_420823

open scoped TensorProduct

abbrev Coordinates (n : ℕ) := Fin n → ℂ

/-- The diagonal linear map with the given entries in the standard basis. -/
noncomputable def scale {n : ℕ} (a : Fin n → ℂ) : Coordinates n →ₗ[ℂ] Coordinates n where
  toFun x i := a i * x i
  map_add' x y := by ext i; simp [mul_add]
  map_smul' c x := by ext i; simp [mul_left_comm]

/-- The two-block diagonal weights for endpoint scalar multiplication. -/
noncomputable def pairWeights (d e : ℕ) (z : ℂ) (i : Fin (d + e)) : ℂ :=
  if i.val < d then z else 1

/-- The three-block diagonal weights for endpoint scalar multiplication. -/
noncomputable def tripleWeights (d e f : ℕ) (z w : ℂ) (i : Fin (d + e + f)) : ℂ :=
  if i.val < d then z else if i.val < d + e then 1 else w

abbrev W (d e f : ℕ) := (⋀[ℂ]^d (Coordinates (d + e))) ⊗[ℂ]
  (⋀[ℂ]^(d + e) (Coordinates (d + e + f)))

/-- Apply the endpoint scalar phases to the two exterior-power factors. -/
noncomputable def phases (d e f : ℕ) (z w : ℂ) : W d e f →ₗ[ℂ] W d e f :=
  TensorProduct.map (exteriorPower.map d (scale (pairWeights d e z)))
    (exteriorPower.map (d + e) (scale (tripleWeights d e f z w)))

/-- The tensor in the question formed from general summands. -/
abbrev ExteriorTensor (V₁ V₂ V₃ : Type*) [AddCommGroup V₁] [Module ℂ V₁]
    [AddCommGroup V₂] [Module ℂ V₂] [AddCommGroup V₃] [Module ℂ V₃] (d e : ℕ) :=
  (⋀[ℂ]^d (V₁ × V₂)) ⊗[ℂ] (⋀[ℂ]^(d + e) (V₁ × (V₂ × V₃)))

theorem main :
    (∀ d e f : ℕ,
      (∃ T : W d e f ≃ₗ[ℂ] W f e d,
        ∀ z w : ℂ, ‖z‖ = 1 → ‖w‖ = 1 → ∀ v : W d e f,
          T (phases d e f z w v) = phases f e d w z (T v)) ↔ d = 0 ∧ f = 0) ∧
    (∀ (V₁ V₂ V₃ : Type*) [AddCommGroup V₁] [Module ℂ V₁]
      [AddCommGroup V₂] [Module ℂ V₂] [AddCommGroup V₃] [Module ℂ V₃] (d e : ℕ),
      ∀ h : V₁ ≃ₗ[ℂ] V₃,
        ∃ E : ExteriorTensor V₁ V₂ V₃ d e ≃ₗ[ℂ] ExteriorTensor V₃ V₂ V₁ d e,
          ∀ (v : Fin d → V₁ × V₂) (w : Fin (d + e) → V₁ × (V₂ × V₃)),
            E ((exteriorPower.ιMulti ℂ d v) ⊗ₜ[ℂ] (exteriorPower.ιMulti ℂ (d + e) w)) =
              (exteriorPower.ιMulti ℂ d (fun i => (h (v i).1, (v i).2))) ⊗ₜ[ℂ]
                (exteriorPower.ιMulti ℂ (d + e) (fun i => (h (w i).1, (w i).2.1, h.symm (w i).2.2)))) := by
  sorry

end OMA.S_mo_420823
