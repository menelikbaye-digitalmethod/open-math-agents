import Mathlib
/-! # Integrability of connections with partially vanishing curvature
https://mathoverflow.net/questions/330872

Test the local assertion on a trivial real plane bundle with constant section e₁. Take connection columns (0,a dx+b dy) and (0,c dx+d dy). The curvature first column has just the displayed scalar coefficient. Write the inverse frame matrix in columns F,H. The transformed connection annihilates the transformed section precisely when dF = H (a dx+b dy).

The second assertion gives a necessary condition in arbitrary rank in a coordinate chart: wherever ∇V factors as s α with s nonzero, the scalar form α must locally admit a nowhere-zero integrating factor. W denotes the components of V in the proposed gauge and s the components of the line generator in that gauge. The condition on α does not refer to the gauge.
-/
namespace OMA.S_mo_330872
abbrev Pt := ℝ × ℝ
def Gauge (a b : Pt → ℝ) := ∃ U : Set Pt, IsOpen U ∧ (0 : Pt) ∈ U ∧ ∃ F H : Fin 2 → Pt → ℝ,
 (∀ i, ContDiffOn ℝ ⊤ (F i) U ∧ ContDiffOn ℝ ⊤ (H i) U) ∧
 ∀ p ∈ U, F 0 p * H 1 p - F 1 p * H 0 p ≠ 0 ∧ ∀ i w : _, fderiv ℝ (F i) p w = H i p * (a p*w.1+b p*w.2)
def Assertion := ∀ a b c d : Pt → ℝ, ContDiff ℝ ⊤ a → ContDiff ℝ ⊤ b → ContDiff ℝ ⊤ c → ContDiff ℝ ⊤ d →
 (∀ x y, deriv (fun t => b (t,y)) x - deriv (fun t => a (x,t)) y + c (x,y)*b (x,y)-d (x,y)*a (x,y)=0) → Gauge a b
theorem main : ¬ Assertion ∧ ∀ {m n : ℕ} [NeZero m] [NeZero n] (U : Set (Fin m → ℝ)) (p : Fin m → ℝ), IsOpen U → p ∈ U →
 ∀ (α : (Fin m → ℝ) → (Fin m → ℝ) →L[ℝ] ℝ) (W s : Fin n → (Fin m → ℝ) → ℝ),
 (∀ i, ContDiffOn ℝ ⊤ (W i) U ∧ ContDiffOn ℝ ⊤ (s i) U) → (∃ i, s i p ≠ 0) →
 (∀ x ∈ U, ∀ i v, fderiv ℝ (W i) x v = s i x * α x v) →
 ∃ O ⊆ U, IsOpen O ∧ p ∈ O ∧ ∃ μ f : (Fin m → ℝ) → ℝ, ContDiffOn ℝ ⊤ μ O ∧ ContDiffOn ℝ ⊤ f O ∧ ∀ x ∈ O, μ x ≠ 0 ∧ ∀ v, fderiv ℝ f x v = μ x * α x v := by sorry
end OMA.S_mo_330872
