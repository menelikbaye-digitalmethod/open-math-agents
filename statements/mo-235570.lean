import Mathlib

/-!
# Is zero mean sufficient for recurrence of a random walk with i.i.d. integer steps?

Source: https://mathoverflow.net/questions/235570

The question: `σ₁, σ₂, ...` are i.i.d. random variables, `S₀ = 0`, `Sₙ = σ₁ + ... + σₙ`.
The asker observes that a non-zero mean `μ = E(σ₁)` makes the walk transient, with the
criterion `E₀(V₀) = ∑_{n ≥ 1} P₀(Sₙ = 0) < ∞`, so that `μ = 0` is necessary for recurrence,
and asks: *But the question is, is it sufficient?*  The update of the question says that the
steps are to be taken in one of two settings, the first one being *`σₙ` is discrete, i.e.
`σₙ ∈ ℤ`*.

We formalize the affirmative claim in that first (integer) setting, with the asker's own
criterion of recurrence: if the steps are i.i.d., integer valued, integrable with mean zero,
then the expected number of returns to the origin is infinite,
`∑_{n ≥ 1} P(Sₙ = 0) = ∞`.

Conventions.
* The probability space `(Ω, P)` is arbitrary (`Ω : Type`), `P` a probability measure.
* The steps are indexed from `0`: `σ 0, σ 1, ...` stand for the source's `σ₁, σ₂, ...`, so
  `Sₙ = ∑ i ∈ Finset.range n, σ i`, and the term `n` of the series below is `P(S_{n+1} = 0)`;
  the series is therefore the source's `∑_{n ≥ 1} P(Sₙ = 0)` (the trivial term `P(S₀ = 0) = 1`
  is left out, as in the source).
* i.i.d. means: mutually independent (`iIndepFun`) and each `σ i` has the law of `σ 0`
  (`IdentDistrib`).
* `μ = E(σ₁) = 0` is read as: `σ 0` (cast to `ℝ`) is integrable and its integral is `0`.
* Recurrence is the asker's criterion `E₀(V₀) = ∞`: the sum is taken in `ℝ≥0∞` and the claim
  is that it equals `⊤`.  For this walk (a Markov chain on `ℤ`) this is the classical
  characterization of recurrence of the state `0` (return to `0` with probability one,
  equivalently infinitely many returns almost surely).
* Only the integer setting of the update is stated. In the real-valued setting exact returns
  to `0` are the wrong notion (they have probability zero for continuous laws) and the
  question does not fix another one.
-/

namespace OMA.S_mo_235570

open MeasureTheory ProbabilityTheory

theorem main : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (σ : ℕ → Ω → ℤ), (∀ i, Measurable (σ i)) → iIndepFun σ P →
    (∀ i, IdentDistrib (σ i) (σ 0) P P) →
    Integrable (fun ω => (σ 0 ω : ℝ)) P → (∫ ω, (σ 0 ω : ℝ) ∂P) = 0 →
    (∑' n : ℕ, P {ω | (∑ i ∈ Finset.range (n + 1), σ i ω) = 0}) = ⊤ := by
  sorry

end OMA.S_mo_235570
