import Mathlib

/-!
# Euclidean area of the unit ℓp sphere by bounded cube sampling
For a sphere in d+1 dimensions split each orthant into d+1 congruent
largest-coordinate graph patches. Coordinate-zero and tie loci are seams.
The usual Euclidean graph-area integral on one open patch, multiplied by
the number of patches, is the full area. The candidate estimator evaluates
only powers and square roots on the d-dimensional unit cube.
Source: https://mathoverflow.net/questions/293941
-/
namespace OMA.S_mo_293941
open Real Set MeasureTheory ProbabilityTheory
noncomputable section
open scoped Classical
abbrev X (d : ℕ) := Fin d → ℝ
def residual {d} (p : ℝ) (x : X d) := 1-∑ i, (x i)^p
def height {d} (p : ℝ) (x : X d) := (residual p x)^(1/p)
def patch {d} (p : ℝ) : Set (X d) :=
  {x | 0 < residual p x ∧ ∀ i, 0<x i ∧ x i<height p x}
def slope {d} (p : ℝ) (x : X d) (i : Fin d) :=
  deriv (fun t => height p (Function.update x i t)) (x i)
def copies (d : ℕ) : ℝ := 2^(d+1)*(d+1:ℕ)
def weight {d} (p : ℝ) (x : X d) : ℝ := if x ∈ patch p then
  sqrt (1+∑ i, ((x i/height p x)^(p-1))^2) else 0
def cube (d : ℕ) : Measure (X d) := volume.restrict (Icc 0 1)
def area (d : ℕ) (p : ℝ) := copies d *
  ∫ x in patch (d:=d) p, sqrt (1+∑ i, (slope p x i)^2)
def estimate {d N} (p : ℝ) (sample : Fin N → X d) := copies d / N * ∑ j, weight p (sample j)

theorem main : ∀ (d : ℕ) (p : ℝ), 1≤p →
    (∀ (x : X d) (y : ℝ), (x ∈ patch p ∧ y=height p x) ↔
      (0<y ∧ (∀ i, 0<x i ∧ x i<y) ∧ y^p+∑ i,(x i)^p=1)) ∧
    (∀ x ∈ patch (d:=d) p, ∀ i, slope p x i = -((x i/height p x)^(p-1))) ∧
    (∀ x : X d, weight p x ∈ Icc 0 (sqrt (d+1))) ∧
    (∀ i : Fin d, volume {x : X d | x i=0 ∨ (0<x i ∧ (x i)^p=residual p x)}=0) ∧
    (∀ N : ℕ, 0<N →
      (∫ sample, estimate (d:=d) (N:=N) p sample ∂Measure.pi (fun _ => cube d)) = area d p ∧
      variance (estimate (N:=N) p) (Measure.pi (fun _ => cube d)) ≤
        (copies d)^2*(d+1)/(4*N)) := by sorry
end
end OMA.S_mo_293941
