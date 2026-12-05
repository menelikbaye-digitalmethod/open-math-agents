import Mathlib

/-!
# An introduction to sieve method and their application, Cojocaru & Murty

Source: https://mathoverflow.net/questions/164803 (asked 2014-04-30).
Formalization: AI-generated with claude-code (claude-opus-5-5), submitted by @FarzanAhmedHossain

The question (quoted from the source):

> On page 188. Lemma 10.2.3 is
> $\sum_{\delta \leq x, 2 \nmid \delta}\frac{\mu^{2}(\delta)}{\phi_{1}(\delta)}
> = A_{1}\log(x) + A_{2} + O(\frac{1}{x^{1/4}})$ for positive $A_{1}$, $A_{2}$.
> And $I = \int_{3}^{x} (\sum_{\delta \leq t, 2 \nmid \delta}
> \frac{\mu^{2}(\delta)}{\phi_{1}(\delta)}) \frac{1}{t (1+\log(\frac{x}{t}))} dt$.
> Now my question is how did they get the following equation by lemma 10.2.3?
> $I = -A_{1} \int_{3}^{x} \frac{dt}{t} + (A_{1}\log(x)+A_{1}+A_{2})
> \int_{3}^{x} \frac{dt}{t(1+\log(x)-\log(t))} + O(\frac{1}{x^{1/4}})$

Model and reading choices (for the reviewer):

* "By Lemma 10.2.3" is read as: the conclusion of the lemma is the only input. So the
  arithmetic sum is replaced by an arbitrary function `S : ℝ → ℝ` with
  `S t - (A₁ log t + A₂) = O(t^(-1/4))`, for constants `A₁, A₂ > 0`. The lemma's `O` is read in
  the strong, uniform sense usual for such lemmas: `|S t - (A₁ log t + A₂)| ≤ C t^(-1/4)` for
  all `t ≥ 1` (this implies the `t → ∞` reading, so it only makes the hypothesis stronger).
* `S` is assumed interval integrable on `[3, x]` for every `x ≥ 3` (the actual sum is a
  step function, so this holds for it).
* The upper limit of the sum inside the integral is `t` (as the first comment on the
  question corrects); `log (x / t)` is written `log x - log t`, as in the displayed equation.
* `I x = ∫_3^x S t / (t (1 + log x - log t)) dt` and the claimed main term is
  `-A₁ ∫_3^x dt/t + (A₁ log x + A₁ + A₂) ∫_3^x dt/(t (1 + log x - log t))`.
* The `O(x^(-1/4))` of the displayed equation is read as `=O[atTop]` in `x`.
* `main` states that the displayed equation follows from the lemma in this sense.
-/

namespace OMA.S_mo_164803

open Filter Asymptotics MeasureTheory

/-- The integral `I(x) = ∫_3^x S(t) / (t (1 + log x - log t)) dt`. -/
noncomputable def I (S : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in (3 : ℝ)..x, S t / (t * (1 + Real.log x - Real.log t))

/-- The claimed main term
`-A₁ ∫_3^x dt/t + (A₁ log x + A₁ + A₂) ∫_3^x dt/(t (1 + log x - log t))`. -/
noncomputable def claimed (A1 A2 x : ℝ) : ℝ :=
  -A1 * (∫ t in (3 : ℝ)..x, 1 / t) +
    (A1 * Real.log x + A1 + A2) * ∫ t in (3 : ℝ)..x, 1 / (t * (1 + Real.log x - Real.log t))

/-- The displayed equation follows from the conclusion of Lemma 10.2.3: for every `A₁, A₂ > 0`
and every locally integrable `S` with `|S t - (A₁ log t + A₂)| ≤ C t^(-1/4)` for `t ≥ 1`, we have
`I(x) = (claimed main term) + O(x^(-1/4))`. -/
theorem main :
    ∀ (A1 A2 : ℝ), 0 < A1 → 0 < A2 → ∀ S : ℝ → ℝ,
      (∀ x : ℝ, 3 ≤ x → IntervalIntegrable S volume 3 x) →
      (∃ C : ℝ, ∀ t : ℝ, 1 ≤ t → |S t - (A1 * Real.log t + A2)| ≤ C * t ^ (-(1 / 4 : ℝ))) →
      (fun x => I S x - claimed A1 A2 x) =O[atTop] (fun x : ℝ => x ^ (-(1 / 4 : ℝ))) := by
  sorry

end OMA.S_mo_164803
