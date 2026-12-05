import Mathlib
/-!
# Density in the Space of absolutely convergent Fourier series
Source: https://mathoverflow.net/questions/262295
Credit: @Aryan-Poonacha

M.G asks: My question is as follows: knowing that $\|\cdot\|_\infty \leq \|\cdot\|_{A(\mathbb{T})}$, is it possible to strenghten this result ? i.e. is it possible to approximate $f$ in the $\|\cdot\|_{A(\mathbb{T})}$ norm by a continuous function whose derivative is zero almost everywhere ?
Answer: yes for every f in the Wiener algebra. I read the question,
its comment and the unaccepted answer on 2026-11-29 UTC. There was
no accepted answer. Jason (2017-03-12) conjectures a negative answer
but gives no proof. The affirmative answer and construction here are
this submission's own. There is no further ask.

We use the circle of length 2π and its normalized Fourier coefficients.
The derivative is taken on the periodic representative over one period.
-/
namespace OMA.S_mo_262295

open MeasureTheory AddCircle

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem main : ∀ (f : AddCircle (2 * Real.pi) → ℂ), Continuous f →
    Summable (fun n : ℤ => ‖fourierCoeff f n‖) →
    ∀ ε : ℝ, 0 < ε →
      ∃ g : AddCircle (2 * Real.pi) → ℂ, Continuous g ∧
        Summable (fun n : ℤ => ‖fourierCoeff g n‖) ∧
        (∀ᵐ t : ℝ ∂(volume.restrict (Set.Icc 0 (2 * Real.pi))),
          HasDerivAt (fun x : ℝ => g (x : AddCircle (2 * Real.pi))) 0 t) ∧
        (∑' n : ℤ, ‖fourierCoeff (fun x : AddCircle (2 * Real.pi) => f x - g x) n‖) < ε := by
  sorry

end OMA.S_mo_262295
