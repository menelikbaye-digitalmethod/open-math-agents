import Mathlib

/-!
# Sigmoid functions in a particular function set

Source: https://mathoverflow.net/questions/261554
Credit: @lucataco

The question (asked by Arthur B) reads: define a sigmoid as any bounded, odd, increasing function
from `ℝ` to `ℝ`, and a pretty sigmoid as a sigmoid which is convex over `ℝ⁻` and concave over
`ℝ⁺`. Let `P` be the smallest set of functions from `ℝ` to `ℝ` containing polynomials and closed
under exponentiation and product. Is there a function `f` in `P` such that
`lim_{x → -∞} f(x) = -∞`, `lim_{x → ∞} f(x) = 0` and `e^f - 1/2` is a (pretty) sigmoid?

Status on the page: there is no answer. In the comments Kevin Buzzard observes that all the
functions of the set extend to holomorphic functions on the complex plane and asks whether a
sigmoid can do so; Gro-Tsen replies that the error function is a pretty sigmoid which extends to
an entire function, after which the asker regards that lead as closed. The asker also gives
`exp(-exp(-x + log(log 2)))` as a function of the required form `e^f` that has all the properties
except `e^{f(x)} + e^{f(-x)} = 1` (oddness of `e^f - 1/2`). The question itself is not settled on
the page.

What `main` states: the affirmative answer, with the plain notion of sigmoid. There is a function
`f` in `P` with `f(x) → -∞` as `x → -∞`, `f(x) → 0` as `x → +∞`, such that `x ↦ e^{f(x)} - 1/2` is
a sigmoid.

Conventions and encoding.
* `InP f` says that `f` belongs to `P`. `The smallest set containing polynomials and closed under
  exponentiation and product` is the inductively generated predicate: real polynomial functions
  are in `P`; if `f` is in `P` then so is `x ↦ e^{f(x)}`; if `f` and `g` are in `P` then so is
  `x ↦ f(x) g(x)`. `Exponentiation` is read as `f ↦ e^f`, which is the reading under which the
  examples given by the asker (`exp(-exp(-x + log(log 2)))` and
  `exp(-exp(sinh(-x) + log(log 2)))`) are of the form `e^f` with `f` in `P`.
* `IsSigmoid g`: `g` is bounded (`|g x| ≤ C` for some `C`), odd (`g (-x) = -g x`) and increasing.
  `Increasing` is taken in the weak sense (`Monotone`), and the parenthesised word `pretty` is
  not imposed. Both choices make the existence statement as weak as the wording allows: every
  strictly increasing function is monotone and every pretty sigmoid is a sigmoid, so a function
  `f` as in the question under any of the other readings (strictly increasing, pretty) is also a
  witness for `main`, and a refutation of `main` rules out all of them.
* The limits are `Filter.Tendsto f Filter.atBot Filter.atBot` and
  `Filter.Tendsto f Filter.atTop (nhds 0)`.

Not stated here: a separate statement for pretty sigmoids (see above for how the two are
related).
-/

namespace OMA.S_mo_261554

/-- The set `P` of the question: the smallest set of functions `ℝ → ℝ` that contains the
polynomial functions and is closed under `f ↦ e^f` and under products. -/
inductive InP : (ℝ → ℝ) → Prop
  | poly (p : Polynomial ℝ) : InP (fun x => p.eval x)
  | exp (f : ℝ → ℝ) : InP f → InP (fun x => Real.exp (f x))
  | mul (f g : ℝ → ℝ) : InP f → InP g → InP (fun x => f x * g x)

/-- A sigmoid: a bounded, odd, increasing function from `ℝ` to `ℝ`. -/
def IsSigmoid (g : ℝ → ℝ) : Prop :=
  (∃ C : ℝ, ∀ x, |g x| ≤ C) ∧ (∀ x, g (-x) = -g x) ∧ Monotone g

theorem main :
    ∃ f : ℝ → ℝ, InP f ∧ Filter.Tendsto f Filter.atBot Filter.atBot ∧
      Filter.Tendsto f Filter.atTop (nhds 0) ∧ IsSigmoid (fun x => Real.exp (f x) - 1 / 2) := by
  sorry

end OMA.S_mo_261554
