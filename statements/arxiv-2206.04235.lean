import Mathlib

/-!
# Tie and branching probability at an open vertex of the Drainage Network with Branching

Source: https://arxiv.org/abs/2206.04235 (Rafael Santos, Glauco Valle, Leonel Zuaznábar,
On the convergence of the drainage network with branching, Remark 3.2)

> Note that the probability of branching in an open vertex of the DNB depends on the parameter p,
> since the branching can occur only if we have a tie in the nearest open vertices at the next
> time level. It is straightforward to see that the probability of having this tie for an open
> vertex is p(1−p)/(2−p), and then, the probability of having a branching occurring in a vertex is
> p(1−p)/(2−p) ε.

Model (Section 3.1 of the paper): `(ω(z))_{z ∈ ℤ²}` are IID Bernoulli(p) (`z` is open iff
`ω(z) = 1`), `(θ(z))_{z ∈ ℤ²}` are IID on `{−1, 0, 1}` with `P(θ = 0) = ε`,
`P(θ = −1) = P(θ = 1) = (1 − ε)/2`, and the two families are independent. For an open vertex `z`,
`h(z, ±1)` are the nearest open vertices immediately above `z` (to the left / right when the nearest
one is not unique), and `Γ^l(z) ≠ Γ^r(z)` (a branching at `z`) happens exactly when there is such a
tie and `θ(z) = 0`.

What is stated: for every vertex `z = (x, t)`, `p ∈ (0, 1)` and `ε ∈ [0, 1]`, conditionally on `z`
being open, (1) the probability of a tie at level `t + 1` (no open vertex at `(x, t + 1)` and the
nearest open vertices of row `t + 1` at the same distance `d ≥ 1` on both sides of `x`) is
`p(1−p)/(2−p)`, and (2) the probability of a branching at `z` (a tie and `θ(z) = 0`) is
`p(1−p)/(2−p) · ε`. Both claims of the remark are stated, nothing more.

Conventions:
* The environment is `e = (ω, keep, side) : Env`, three functions `ℤ × ℤ → Bool`, under the product
  law `envLaw p ε`: the three families are independent, each one IID over `ℤ²`
  (`Measure.infinitePi`), with `ω z ~ Bernoulli(p)`, `keep z ~ Bernoulli(ε)`,
  `side z ~ Bernoulli(1/2)` (`bernoulliMeasure true false q` gives mass `q` to `true`).
* `θ(z)` is encoded as `theta e z = 0` if `keep z`, else `1` if `side z`, else `−1`; this has
  exactly the law of the paper (`P(θ = 0) = ε`, `P(θ = ±1) = (1 − ε)/2`) and is independent of `ω`.
* `true` = open. `tie e x t` is the tie event for the vertex `(x, t)` at the next time level.
* Probabilities conditional on `z` being open are `ProbabilityTheory.cond`
  (`μ[A | B] = μ(B)⁻¹ μ(B ∩ A)`), with values in `ℝ≥0∞`; `p, ε : unitInterval`.
-/

open MeasureTheory ProbabilityTheory

namespace OMA.S_arxiv_2206_04235

/-- The environment: `(ω, keep, side)`, each a function on the vertices `ℤ × ℤ`. -/
abbrev Env := (ℤ × ℤ → Bool) × (ℤ × ℤ → Bool) × (ℤ × ℤ → Bool)

/-- `1/2` as an element of the unit interval. -/
noncomputable def halfI : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

/-- Law of the environment: independent IID families `ω ~ Ber(p)`, `keep ~ Ber(ε)`,
`side ~ Ber(1/2)` over `ℤ²`. -/
noncomputable def envLaw (p ε : unitInterval) : Measure Env :=
  (Measure.infinitePi fun _ : ℤ × ℤ => bernoulliMeasure true false p).prod
    ((Measure.infinitePi fun _ : ℤ × ℤ => bernoulliMeasure true false ε).prod
      (Measure.infinitePi fun _ : ℤ × ℤ => bernoulliMeasure true false halfI))

/-- `θ(z) ∈ {−1, 0, 1}`: `0` with probability `ε`, `±1` with probability `(1 − ε)/2` each. -/
def theta (e : Env) (z : ℤ × ℤ) : ℤ := if e.2.1 z then 0 else if e.2.2 z then 1 else -1

/-- Tie in the nearest open vertices at the next time level for the vertex `(x, t)`. -/
def tie (e : Env) (x t : ℤ) : Prop :=
  ∃ d : ℕ, 0 < d ∧ e.1 (x + d, t + 1) = true ∧ e.1 (x - d, t + 1) = true ∧
    ∀ y : ℤ, |y| < d → e.1 (x + y, t + 1) = false

theorem main : ∀ (p ε : unitInterval), (0 : ℝ) < p → (p : ℝ) < 1 → ∀ x t : ℤ,
    cond (envLaw p ε) {e | e.1 (x, t) = true} {e | tie e x t} =
      ENNReal.ofReal (p * (1 - p) / (2 - p)) ∧
    cond (envLaw p ε) {e | e.1 (x, t) = true} {e | tie e x t ∧ theta e (x, t) = 0} =
      ENNReal.ofReal (p * (1 - p) / (2 - p) * ε) := by
  sorry

end OMA.S_arxiv_2206_04235
