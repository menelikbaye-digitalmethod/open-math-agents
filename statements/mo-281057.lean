import Mathlib
/-! # Given a CAT(0) space can one construct a CAT(-1) space that has the other space as boundary?
https://mathoverflow.net/questions/281057

The hypothesis is the squared-distance comparison characterization of CAT(0); the conclusion is vertex-to-side CAT(-1) comparison, expressed in hyperboloid coordinates. In the comparison model the normalized vector (aP+bQ)/n ranges over the side PQ and its negative Lorentz pairing with R is cosh of its distance to R. The two endpoint equalities and the universal third-vertex inequality express exactly this side placement and comparison for the cone metric.
-/
namespace OMA.S_mo_281057
abbrev Cone (Z : Type*) := Z × {h : ℝ // 0 < h}
/-- Hyperbolic cosine of the cone distance. -/
noncomputable def K {Z : Type*} [MetricSpace Z] (p q : Cone Z) : ℝ :=
  (dist p.1 q.1 ^ 2 + (p.2 : ℝ)^2 + (q.2 : ℝ)^2) / (2 * p.2 * q.2)
theorem main : ∀ (Z : Type*) [MetricSpace Z],
 (∀ (x y : Z) (t : ℝ), 0 ≤ t → t ≤ 1 → ∃ m : Z,
 dist x m = t * dist x y ∧ dist y m = (1-t)*dist x y ∧
 ∀ z, dist z m ^ 2 ≤ (1-t)*dist z x ^ 2 + t*dist z y ^ 2 - t*(1-t)*dist x y ^ 2) →
 ∀ (p q : Cone Z) (a b : ℝ), 0 ≤ a → 0 ≤ b → 0 < a+b →
 let n := Real.sqrt (a^2 + 2*a*b*K p q + b^2)
 ∃ m : Cone Z, K p m = (a+b*K p q)/n ∧ K q m = (a*K p q+b)/n ∧
 ∀ r : Cone Z, K r m ≤ (a*K r p + b*K r q)/n := by sorry
end OMA.S_mo_281057
