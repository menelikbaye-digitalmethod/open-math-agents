import Mathlib
/-! # Efficient integration over part of a compact group
https://mathoverflow.net/questions/251336

Use the real L² space for Haar measure restricted to the integration region as E.
The finite index flattens (α,j,i) in the trace expansion. Form the restricted Gram
matrix once; when invertible its inverse can be reused for every target.
-/
namespace OMA.S_mo_251336
open scoped BigOperators
noncomputable def fit {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v : I → E) (c : I → ℝ) := ∑ i, c i • v i

theorem main : ∀ {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v : I → E) (f : E),
  let G : Matrix I I ℝ := fun i j => inner ℝ (v i) (v j)
  let b := fun i => inner ℝ (v i) f
  (∀ c : I → ℝ, G.mulVec c = b → ∀ a : I → ℝ, ‖f - fit v c‖ ^ 2 ≤ ‖f - fit v a‖ ^ 2) ∧
  (IsUnit G.det → ∀ a : I → ℝ, ‖f - fit v (G⁻¹.mulVec b)‖ ^ 2 ≤ ‖f - fit v a‖ ^ 2) ∧
  (∀ d : I → ℝ, (∀ i, d i ≠ 0) → (∀ i j, G i j = if i = j then (d i)⁻¹ else 0) → ∀ a : I → ℝ, ‖f - fit v (fun i => d i * b i)‖ ^ 2 ≤ ‖f - fit v a‖ ^ 2) := by sorry
end OMA.S_mo_251336
