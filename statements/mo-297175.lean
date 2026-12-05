import Mathlib
/-! # Solving classical parabolic equation by using Littlewood-Paley theory
https://mathoverflow.net/questions/297175

Test the necessary drift-free case in dimension one, p=2, with the usual Laplacian (symbol -ξ², angular frequency). By spatial Plancherel the data can equivalently be specified by their spatial Fourier transforms F. A zero-initial mild solution must have the indicated variation-of-constants transform at time t. We test unique solvability in spatial L² at positive times, even for real even Fourier data (thus real physical data). -/
namespace OMA.S_mo_297175
open MeasureTheory Set
noncomputable def mild (F : ℝ → ℝ → ℝ) (t ξ : ℝ) := ∫ s in (0:ℝ)..t, Real.exp ((t-s)*ξ^2) * F s ξ
/-- Necessary L² mild well-posedness assertion for zero drift, admissible for every Besov index. The outer L² condition is the Plancherel mixed-norm description of spacetime L². -/
theorem main : ∀ F : ℝ → ℝ → ℝ, Measurable (Function.uncurry F) → (∀ s ξ, F s (-ξ) = F s ξ) → (∀ s, MemLp (F s) 2 volume) → MemLp (fun s => eLpNorm (F s) 2 volume |>.toReal) 2 (volume.restrict (Ici 0)) → ∀ t : ℝ, 0 < t → ∃! U : Lp ℝ 2 (volume : Measure ℝ), (U : ℝ → ℝ) =ᵐ[volume] mild F t := by sorry
end OMA.S_mo_297175
