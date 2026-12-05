import Mathlib

namespace OMA.S_mo_300700

open MeasureTheory
open scoped ContDiff

/-- Strictly increasing `k`-tuples in `Fin d`, indexing the standard basis of `⋀^k ℝ^d`. -/
abbrev MinorIdx (d k : ℕ) := { s : Fin k → Fin d // StrictMono s }

/-- The `k`-th compound matrix (matrix of `k × k` minors) representing `⋀^k A` in the standard
basis of `⋀^k ℝ^d`. -/
def compoundMatrix {d k : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (MinorIdx d k) (MinorIdx d k) ℝ :=
  fun I J => (A.submatrix I.1 J.1).det

/-- MathOverflow #300700 (Is a Sobolev map with invertible smooth minors smooth?):
Let `k, d` be even integers with `d ≥ 3` and `2 ≤ k ≤ d - 1`, let `Ω ⊆ ℝ^d` be open, and let
`f ∈ W^{1,p}(Ω, ℝ^d)` for some `p ≥ 1`. If `det df > 0` a.e. and the `k`-th exterior power
`⋀^k df ∈ GL(⋀^k ℝ^d)` is smooth on `Ω`, is `f` smooth on `Ω` (i.e., agrees a.e. on `Ω` with
a `C^∞` map)? -/
theorem main :
    ∀ (d k : ℕ) (p : ℝ) (Ω : Set (Fin d → ℝ))
      (f : (Fin d → ℝ) → (Fin d → ℝ))
      (df : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
      (M : (Fin d → ℝ) → Matrix (MinorIdx d k) (MinorIdx d k) ℝ),
      Even d →
      Even k →
      3 ≤ d →
      2 ≤ k →
      k ≤ d - 1 →
      1 ≤ p →
      IsOpen Ω →
      MemLp f (ENNReal.ofReal p) (volume.restrict Ω) →
      (∀ r i : Fin d, MemLp (fun x => df x r i) (ENNReal.ofReal p) (volume.restrict Ω)) →
      (∀ (r i : Fin d) (φ : (Fin d → ℝ) → ℝ),
        ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
        ∫ x in Ω, f x r * fderiv ℝ φ x (Pi.single i (1 : ℝ)) =
          -∫ x in Ω, df x r i * φ x) →
      (∀ᵐ x ∂(volume.restrict Ω), 0 < (df x).det) →
      (∀ I J : MinorIdx d k, ContDiffOn ℝ ∞ (fun x => M x I J) Ω) →
      (∀ x ∈ Ω, (M x).det ≠ 0) →
      (∀ᵐ x ∂(volume.restrict Ω), compoundMatrix (df x) = M x) →
      ∃ F : (Fin d → ℝ) → (Fin d → ℝ),
        ContDiffOn ℝ ∞ F Ω ∧ f =ᵐ[volume.restrict Ω] F := by
  sorry

end OMA.S_mo_300700
