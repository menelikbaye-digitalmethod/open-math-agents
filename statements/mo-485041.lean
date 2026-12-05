import Mathlib
/-! # Spectral distributions in Gram matrices built from unit random vectors
Source: https://mathoverflow.net/questions/485041

The unit-norm assumption alone does not determine a spectral-gap law. More
strongly, for every 2 ≤ N ≤ d there is a genuinely random finite ensemble:
choose uniformly from the two Boolean outcomes. One outcome consists of
orthonormal coordinate vectors and has Gram matrix I, while the other consists
of identical unit vectors and has Gram matrix J. Each outcome has probability
1/2, so even the spectral distribution is not determined by unit norm alone.
-/
namespace OMA.S_mo_485041
 def gram {N d : ℕ} (V : Fin N → Fin d → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j => ∑ k, V i k * V j k
 def eigen {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (t : ℝ) : Prop :=
  ∃ x : Fin N → ℝ, x ≠ 0 ∧ M.mulVec x = t • x
 theorem main : ∀ N d : ℕ, 2 ≤ N → N ≤ d →
  ∃ X : Bool → Fin N → Fin d → ℝ,
   (∀ b i, ∑ k, X b i k * X b i k = 1) ∧
   gram (X false) = 1 ∧
   gram (X true) = (fun _ _ => 1) ∧
   X false ≠ X true ∧
   (∀ t, eigen (gram (X false)) t ↔ t = 1) ∧
   (∀ t, eigen (gram (X true)) t ↔ t = 0 ∨ t = (N : ℝ)) := by sorry
end OMA.S_mo_485041
