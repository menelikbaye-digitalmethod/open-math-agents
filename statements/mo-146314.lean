import Mathlib
/-! # Complex interpolation of a Banach space and its antidual when the space has a basis
https://mathoverflow.net/questions/146314 -/
namespace OMA.S_mo_146314
open Filter Topology
/-- Sequence realization of the Banach sum for a Schauder basis with basis constant K. -/
theorem main : ∀ (X S : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup S] [NormedSpace ℂ S] [CompleteSpace S]
    (e : ℕ → X) (c : ℕ → X →L[ℂ] ℂ) (K : ℝ)
    (i : X →L[ℂ] S) (j : (X →L⋆[ℂ] ℂ) →L[ℂ] S) (q : ℕ → S →L[ℂ] ℂ),
    (∀ n m, c n (e m) = if n = m then 1 else 0) →
    (∀ x, Tendsto (fun N => ∑ n ∈ Finset.range N, c n x • e n) atTop (𝓝 x)) →
    (∀ N x, ‖∑ n ∈ Finset.range N, c n x • e n‖ ≤ K * ‖x‖) →
    (∀ x n, q n (i x) = c n x) → (∀ f n, q n (j f) = f (e n)) →
    Function.Injective (fun s n => q n s) → (∀ s, ∃ x f, s = i x + j f) →
    ∃ C : ℝ, ∀ a : ℕ → ℂ, Summable (fun n => ‖a n‖ ^ 2) →
      ∃ s : S, (∀ n, q n s = a n) ∧ ‖s‖ ≤ C * Real.sqrt (∑' n, ‖a n‖ ^ 2) := by sorry
end OMA.S_mo_146314
