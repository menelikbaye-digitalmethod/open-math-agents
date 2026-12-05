import Mathlib

/-! # Finding metric to make a submanifold minimal
https://mathoverflow.net/questions/385941

Test the universal assertion on embedded plane graphs over arbitrary open sets.
In dimension one minimality is the unparametrized geodesic equation: covariant
acceleration is proportional to velocity. We use the first-kind Christoffel
formula to specify the Levi-Civita connection in Cartesian coordinates. -/
namespace OMA.S_mo_385941
open scoped ContDiff
abbrev P := ℝ × ℝ
abbrev Ix := Fin 2
def basisVec (i : Ix) : P := if i = 0 then (1,0) else (0,1)
structure MetricData where
  g : P → Ix → Ix → ℝ
  smooth : ∀ i j, ContDiff ℝ ∞ (fun p => g p i j)
  symm : ∀ p i j, g p i j = g p j i
  pos : ∀ p (u : Ix → ℝ), u ≠ 0 → 0 < ∑ i, ∑ j, u i * g p i j * u j
  G : P → Ix → Ix → Ix → ℝ
  cont : ∀ k i j, Continuous (fun p => G p k i j)
  koszul : ∀ p i j l, 2 * (∑ k, g p l k * G p k i j) =
    fderiv ℝ (fun q => g q j l) p (basisVec i) + fderiv ℝ (fun q => g q i l) p (basisVec j) - fderiv ℝ (fun q => g q i j) p (basisVec l)
noncomputable def bend (m : MetricData) (p : P) (v : ℝ) (k : Ix) :=
  m.G p k 0 0 + (m.G p k 0 1 + m.G p k 1 0)*v + m.G p k 1 1*v^2

theorem main : ∀ (U : Set ℝ) (f d a : ℝ → ℝ), IsOpen U → U.Nonempty → ContDiffOn ℝ ∞ f U →
    (∀ t ∈ U, HasDerivAt f (d t) t) → (∀ t ∈ U, HasDerivAt d (a t) t) →
    ∃ m : MetricData, ∀ t ∈ U, a t + bend m (t,f t) (d t) 1 = d t * bend m (t,f t) (d t) 0 := by sorry
end OMA.S_mo_385941
