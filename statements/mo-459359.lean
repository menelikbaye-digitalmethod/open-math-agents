import Mathlib

/-!
MathOverflow 459359, Quadratic surjective map between spheres.
Write the positive integer n as k+1. Complex coordinates identify the real
source with C × C^k and the real target with R × C^k. A homogeneous
quadratic map is the diagonal of a real bilinear map.
-/
namespace OMA.S_mo_459359

abbrev Src (k : ℕ) := ℂ × (Fin k → ℂ)
abbrev Dst (k : ℕ) := ℝ × (Fin k → ℂ)

def sourceSphere (k : ℕ) : Set (Src k) :=
  {x | Complex.normSq x.1 + ∑ i, Complex.normSq (x.2 i) = 1}

def targetSphere (k : ℕ) : Set (Dst k) :=
  {y | y.1 ^ 2 + ∑ i, Complex.normSq (y.2 i) = 1}

theorem main : ∀ k : ℕ, (∃ B : Src k →ₗ[ℝ] Src k →ₗ[ℝ] Dst k,
    (fun x => B x x) '' sourceSphere k = targetSphere k) ↔ 0 < k := by sorry

end OMA.S_mo_459359
