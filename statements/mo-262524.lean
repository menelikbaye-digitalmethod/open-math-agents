import Mathlib

/-!
# Spectra on different spaces

Source: https://mathoverflow.net/questions/262524

If a bounded extension of an operator from ℓ¹ to ℓ² takes every ℓ²
vector into ℓ¹, the two operators have the same nonzero spectrum.
In particular the closed left half-plane bound passes to ℓ².
-/

namespace OMA.S_mo_262524

open scoped ENNReal

noncomputable abbrev Seq (p : ℝ≥0∞) := lp (fun _ : ℕ => ℂ) p

noncomputable def inclusion : Seq 1 →ₗ[ℂ] Seq 2 where
  toFun x := ⟨x, lp.monotone (by norm_num) x.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem main : ∀ (T₁ : Seq 1 →L[ℂ] Seq 1) (T₂ : Seq 2 →L[ℂ] Seq 2),
    (∀ x, T₂ (inclusion x) = inclusion (T₁ x)) →
    (∀ y, ∃ x, inclusion x = T₂ y) →
    ∀ z : ℂ, z ≠ 0 → (z ∈ spectrum ℂ T₂ ↔ z ∈ spectrum ℂ T₁) := by
  sorry

end OMA.S_mo_262524
