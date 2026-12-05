import Mathlib

/-! # How are the real-space RG transformations defined?
Source: https://mathoverflow.net/questions/224759

The normalized delta rule is the image law under `block`. Index each block by its lower corner `s*j` (a choice of origin). The first identity requires no symmetry; the single-site version holds for a translation-invariant microscopic law.
-/
namespace OMA.S_mo_224759
open MeasureTheory
abbrev Site (d : ℕ) := Fin d → ℤ
abbrev Spins (d : ℕ) := Site d → ℝ

def site {d : ℕ} (s : ℕ) (j : Site d) (u : Fin d → Fin s) : Site d :=
  fun k => s * j k + (u k : ℕ)

noncomputable def block {d : ℕ} (s : ℕ) (c : ℝ) (σ : Spins d) (j : Site d) : ℝ :=
  ((c * (s : ℝ)^d)⁻¹) * ∑ u : Fin d → Fin s, σ (site s j u)

theorem main : ∀ (d s : ℕ), 0 < d → 0 < s → ∀ c : ℝ, 0 < c →
    ∀ (P : Measure (Spins d)) [IsProbabilityMeasure P],
    (∀ x : Site d, Integrable (fun σ : Spins d => σ x) P) →
    ∀ j : Site d,
    let P' := Measure.map (block (d := d) s c) P
    (c * (∫ τ : Spins d, τ j ∂P') = ((s : ℝ)^d)⁻¹ * ∑ u : Fin d → Fin s, ∫ σ : Spins d, σ (site s j u) ∂P) ∧
    ((∀ t : Site d, Measure.map (fun (σ : Spins d) (x : Site d) => σ (x + t)) P = P) →
      ∀ x : Site d, (∫ σ : Spins d, σ x ∂P) = c * (∫ τ : Spins d, τ j ∂P')) := by sorry
end OMA.S_mo_224759
