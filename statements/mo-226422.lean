import Mathlib

/-!
# The Mandelbrot set has infinite VC dimension under isometries

Source: https://mathoverflow.net/questions/226422
Credit: Sudharsan Rajendiran

Consider the binary classifiers on the complex plane whose parameter `θ` is an isometry of `ℂ`
and which classify `z` according to whether `θ(z)` lies in the Mandelbrot set. The asker asks
for the VC dimension of this class and writes that his intuition strongly says it should be
infinite; the question is unanswered. We state that conjectured direction: for every `n` there
is a set of `n` points of `ℂ` shattered by the class. (The asker's second question, about
shattering every finite set when similarities are allowed, is posed without a conjectured
answer and is not stated here.)

Conventions:
* The Mandelbrot set is the set of `c ∈ ℂ` for which the orbit of `0` under `z ↦ z^2 + c` is
  bounded.
* An isometry of `ℂ` is an isometric bijection `ℂ ≃ᵢ ℂ` (every isometry of `ℂ` onto itself is
  of this form).
* A finite set `S` is shattered if every subset `T ⊆ S` is cut out from `S` by some classifier:
  `θ z ∈ M ↔ z ∈ T` for all `z ∈ S`. Infinite VC dimension means shattered sets of every size.
-/

namespace OMA.S_mo_226422

/-- The Mandelbrot set: parameters `c` whose critical orbit `0, c, c^2 + c, …` is bounded. -/
def mandelbrot : Set ℂ :=
  {c | ∃ R : ℝ, ∀ n : ℕ, ‖(fun z : ℂ => z ^ 2 + c)^[n] 0‖ ≤ R}

/-- `S` is shattered by the classifiers `z ↦ [θ z ∈ mandelbrot]`, `θ` an isometry of `ℂ`. -/
def Shattered (S : Finset ℂ) : Prop :=
  ∀ T ⊆ S, ∃ θ : ℂ ≃ᵢ ℂ, ∀ z ∈ S, (θ z ∈ mandelbrot ↔ z ∈ T)

theorem main : ∀ n : ℕ, ∃ S : Finset ℂ, S.card = n ∧ Shattered S := by
  sorry

end OMA.S_mo_226422
