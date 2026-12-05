import Mathlib
/-! # On certain umbilic surfaces
https://mathoverflow.net/questions/407421

Coordinate test family on R³, with diagonal metric depending only on the third coordinate z. The surface is z=0. Curvature convention: g(R(N,ν)ν,N). -/
namespace OMA.S_mo_407421
noncomputable section
open scoped ContDiff
abbrev I := Fin 3
abbrev V := I → ℝ
abbrev MetricCoeffs := I → ℝ → ℝ
def D (i : I) (f : ℝ → ℝ) (z : ℝ) := if i = 2 then deriv f z else 0
def entry (g : MetricCoeffs) (i j : I) (z : ℝ) := if i = j then g i z else 0
def G (g : MetricCoeffs) (k i j : I) (z : ℝ) := (D i (entry g j k) z + D j (entry g i k) z - D k (entry g i j) z) / (2 * g k z)
def curv (g : MetricCoeffs) (v : V) : ℝ := ∑ i : I, ∑ k : I, v i * v k * g k 0 / g 2 0 * (D i (G g k 2 2) 0 - D 2 (G g k i 2) 0 + ∑ l : I, (G g k i l 0 * G g l 2 2 0 - G g k 2 l 0 * G g l i 2 0))
def nullTan (g : MetricCoeffs) (v : V) := v 2 = 0 ∧ (∑ i : I, g i 0 * v i ^ 2) = 0
theorem main : ∀ (g : MetricCoeffs) (c : ℝ → ℝ), (∀ i, ContDiff ℝ ∞ (g i)) → (∀ z, g 0 z < 0 ∧ 0 < g 1 z ∧ 0 < g 2 z) → ContDiff ℝ ∞ c → (∀ z, 0 < c z) → (∃ H : ℝ, ∀ i j : I, i ≠ 2 → j ≠ 2 → Real.sqrt (g 2 0) * G g 2 i j 0 = H * entry g i j 0) → (∀ v, nullTan g v → v ≠ 0 → ∀ k : I, (∑ i : I, ∑ j : I, G g k i j 0 * v i * v j) = 0) → let h : MetricCoeffs := fun i z => c z * g i z; (∀ i j : I, i ≠ 2 → j ≠ 2 → G h 2 i j 0 = 0) → ∀ v, nullTan g v → curv h v = 0 := by sorry
end
end OMA.S_mo_407421
