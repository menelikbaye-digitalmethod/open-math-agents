import Mathlib

/-!
# Modulus of continuity of Lévy process as jump size tends to zero

Source: https://mathoverflow.net/questions/255539
Credit: @xor2k

The question (MathOverflow 255539) reads:
  While reading Kallenberg's 'Foundations of Modern Probability Theory', 2nd edition, the
  following question regarding an argument in the proof of Lemma 15.19 occurred to me.
  Let X_n(t) be a sequence of Lévy processes converging in finite-dimensional distributions to a
  Lévy process X(t). Let Delta X_n(t) = X_n(t) - X_n(t-) be the jump component. The proof claims
    if sup_{t in [0,1]} |Delta X_n(t)| -> 0 in probability as n -> infinity,
    then w(X_n, h_n) -> 0 in probability
  for some sequence h_n decreasing to 0, where
    w(f, delta) := sup_{s_1, s_2 in [0,1], |s_1 - s_2| < delta} |f(s_1) - f(s_2)|
  is the modulus of continuity on [0,1].
  I don't understand how such h_n are found.
  I understand that for each càdlàg sample path f with jump size bounded by epsilon, one can find
  small delta > 0 so that w(f, delta) < 2 epsilon through a compactness argument. But I don't know
  how to get the desired h_n for sample paths constituting a large probability.

What is stated: the displayed claim (the step that the asker cannot prove), and it is stated for
every sequence of real càdlàg processes on one probability space: if the largest jump of X_n on
[0,1] tends to 0 in probability, then there is a sequence h_n of positive reals, strictly
decreasing with limit 0, such that w(X_n, h_n) tends to 0 in probability.

Reading choices:
* Generality. The two standing assumptions of the post that the X_n are Lévy processes
  (stationary independent increments, X_n(0) = 0) and that they converge in finite-dimensional
  distributions to a Lévy process X are NOT hypotheses of `main`: the claim holds without them,
  so `main` is stronger than the claim of the post and implies it. What is kept from the setting
  is exactly what a Lévy process provides for this step: each X_n is a stochastic process (every
  X_n(t) is a random variable, that is, measurable) with càdlàg paths.
* Time and values. Time is `ℝ≥0` (the half-line [0, infinity)) and the processes are real-valued:
  `X n ω t` is X_n(t) at the sample point ω. All X_n live on one probability space (Ω, P).
* Càdlàg (`IsCadlag`): for every time t the path is right-continuous at t and has a left limit
  at t; this is required for every sample point ω (not only almost every) and every t.
* Jumps. X(t-) is `Function.leftLim f t`, which for a càdlàg path and t > 0 is the left limit;
  at t = 0 it is `f 0` by definition (no points to the left of 0 in `ℝ≥0`), so the jump at 0 is
  0, the usual convention X(0-) = X(0). `supJump f` is the supremum of |f(t) - f(t-)| over all
  t in [0,1], including t = 1.
* Modulus. `modulus f δ` is literally the w(f, delta) of the post: the supremum over
  s_1, s_2 in [0,1] with |s_1 - s_2| < delta (strict). Both suprema are `sSup` of sets of reals;
  for a càdlàg path these sets are bounded (the path is bounded on [0,1]), so `sSup` is the true
  supremum.
* Convergence in probability to 0 is `MeasureTheory.TendstoInMeasure P · atTop (fun _ => 0)`: for
  every ε > 0 the probability of {ε ≤ |Y_n|} tends to 0.
* 'for some sequence h_n decreasing to 0': there exists `h : ℕ → ℝ` with `0 < h n` for all n,
  `StrictAnti h` and `h n → 0`. Positivity matters (w(f, 0) = 0 trivially); strict decrease is
  the stronger of the two readings of 'decreasing' and implies the other one.
* Measurability of each X_n(t) is a hypothesis because it is part of the setting (a process is
  a family of random variables) and the step rests on it: `TendstoInMeasure` itself does not ask
  for measurable functions, but the choice of h_n uses continuity from above of P along the
  decreasing events {w(X_n, 1/k) > c}, which are measurable for a càdlàg process (suprema over
  a countable dense set of times) and for which outer probabilities of non-measurable sets
  would not do. No measurability of the largest jump is assumed (for such processes it holds).

The page had no answers in the public data dump of April 2024 (later answers and edits were not
seen).
-/

namespace OMA.S_mo_255539

open MeasureTheory Filter Topology NNReal

/-- A càdlàg path on the half-line: right-continuous at every time `t`, with a left limit at
every time `t` (the condition on the left limit is empty at `t = 0`). -/
def IsCadlag (f : ℝ≥0 → ℝ) : Prop :=
  ∀ t : ℝ≥0, ContinuousWithinAt f (Set.Ici t) t ∧ ∃ l : ℝ, Tendsto f (𝓝[<] t) (𝓝 l)

/-- The largest jump on `[0,1]`: the supremum of `|f(t) - f(t-)|` over `0 ≤ t ≤ 1`. -/
noncomputable def supJump (f : ℝ≥0 → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ t : ℝ≥0, t ≤ 1 ∧ r = |f t - Function.leftLim f t|}

/-- The modulus of continuity on `[0,1]`:
`w(f, δ) = sup { |f(s₁) - f(s₂)| : s₁, s₂ ∈ [0,1], |s₁ - s₂| < δ }`. -/
noncomputable def modulus (f : ℝ≥0 → ℝ) (δ : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ s₁ s₂ : ℝ≥0, s₁ ≤ 1 ∧ s₂ ≤ 1 ∧ |(s₁ : ℝ) - (s₂ : ℝ)| < δ ∧
    r = |f s₁ - f s₂|}

/-- If the largest jump of the càdlàg processes `X n` on `[0,1]` tends to `0` in probability, then
`w(X n, h n)` tends to `0` in probability for some sequence `h n` decreasing to `0`. -/
theorem main :
    ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : ℕ → Ω → ℝ≥0 → ℝ),
      (∀ (n : ℕ) (t : ℝ≥0), Measurable fun ω => X n ω t) →
      (∀ (n : ℕ) (ω : Ω), IsCadlag (X n ω)) →
      TendstoInMeasure P (fun n ω => supJump (X n ω)) atTop (fun _ => 0) →
      ∃ h : ℕ → ℝ, (∀ n, 0 < h n) ∧ StrictAnti h ∧ Tendsto h atTop (𝓝 0) ∧
        TendstoInMeasure P (fun n ω => modulus (X n ω) (h n)) atTop (fun _ => 0) := by
  sorry

end OMA.S_mo_255539
