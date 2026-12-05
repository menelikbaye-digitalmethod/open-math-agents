import Mathlib
/-! # Lattices of Voronoi's first kind in differential geometry
https://mathoverflow.net/questions/489297

In universal-cover coordinates for a marked flat torus, `A` is the period basis.
The straight closed geodesic in winding class `u` has length `‖period A u‖`.
The criterion uses only this marked length function on a homology basis and
its pairwise sums. Uniform rescaling does not affect it.
-/
namespace OMA.S_mo_489297
open scoped BigOperators
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev H (n : ℕ) := Fin n → ℤ
noncomputable def period {n : ℕ} (A : Module.Basis (Fin n) ℝ (E n)) (u : H n) : E n :=
  ∑ i, (u i : ℝ) • A i
noncomputable def lengthMark {n : ℕ} (A : Module.Basis (Fin n) ℝ (E n)) (u : H n) := ‖period A u‖
theorem main : ∀ (n : ℕ), 0 < n → ∀ (A : Module.Basis (Fin n) ℝ (E n)),
  (∃ b : Module.Basis (Fin n) ℤ (H n), let v := fun i => period A (b i); (∀ i j, i ≠ j → inner ℝ (v i) (v j) ≤ 0) ∧ (∀ i, inner ℝ (v i) (-(∑ j, v j)) ≤ 0)) ↔
  (∃ b : Module.Basis (Fin n) ℤ (H n), let s := lengthMark A; let d := fun i j => s (b i + b j)^2 - s (b i)^2 - s (b j)^2; (∀ i j, i ≠ j → d i j ≤ 0) ∧ (∀ i, 0 ≤ ∑ j, d i j)) := by sorry
end OMA.S_mo_489297
