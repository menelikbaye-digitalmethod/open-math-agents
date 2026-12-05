import Mathlib

/-!
# Question about bidual normed space

Source: https://mathoverflow.net/questions/118438 (Terry Grashin, 9 January 2013)

Let `E` be a real Banach space and `u ∈ E''` be sequentially weak-star continuous on `E'`, i.e.,
whenever a sequence `(φₙ)` in `E'` converges weak-star to `φ ∈ E'` (`φₙ x → φ x` for every
`x ∈ E`), we have `u (φₙ) → u φ`. Must there exist `x ∈ E` such that `u f = f x` for all
`f ∈ E'`?

Conventions:
* Duals are spaces of continuous linear functionals `E →L[ℝ] ℝ`.
* Weak-star (`σ(E', E)`) sequential convergence of `φ : ℕ → (E →L[ℝ] ℝ)` to `φ₀ : E →L[ℝ] ℝ`
  means pointwise convergence `∀ x : E, Tendsto (fun n => φ n x) atTop (𝓝 (φ₀ x))`.
-/

namespace OMA.S_mo_118438

open Filter Topology

theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (u : (E →L[ℝ] ℝ) →L[ℝ] ℝ),
      (∀ (φ : ℕ → (E →L[ℝ] ℝ)) (φ₀ : E →L[ℝ] ℝ),
        (∀ x : E, Tendsto (fun n => φ n x) atTop (𝓝 (φ₀ x))) →
        Tendsto (fun n => u (φ n)) atTop (𝓝 (u φ₀))) →
      ∃ x : E, ∀ f : E →L[ℝ] ℝ, u f = f x := by
  sorry

end OMA.S_mo_118438
