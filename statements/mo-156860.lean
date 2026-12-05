import Mathlib

/-!
# Non-asymptotic large deviations for a convex set

Source: https://mathoverflow.net/questions/156860

Question (quoted): "Let $X_1,\dots,X_n$ be $n$ i.i.d random variables taking values in a Polish
vector space $\mathcal{X}$ and with (Borel) probability distribution $\mu$.
For any convex, compact $\Gamma \subset \mathcal{X}$, it can be proved using Sion's minimax
theorem (see for example Exercice 4.5.5 in Dembo and Zeitouni) that:
$$ \forall n \quad \mathbb{P}\left(\frac{1}{n}\sum_{k=1}^{n}{X_k} \in \Gamma\right) \leq
e^{-n \inf_{x\in \Gamma}{I(x)}}$$
with $I$ the Fenchel Legendre transform of the moment generating function. [...]
Actually, let me ask a more general question: are there examples of convex (measurable)
$\Gamma$ such that:
$$ \forall n \quad \mathbb{P}\left(\frac{1}{n}\sum_{k=1}^{n}{X_k} \in \Gamma\right) \leq
e^{-n \inf_{x\in \Gamma}{I(x)}}$$
doesn't hold?"

Formalization: AI-generated with claude-code (claude-opus-5-5), submitted by @FarzanAhmedHossain

Model and reading choices:
* "Polish vector space": a real topological vector space `E` (topological additive group with
  continuous scalar multiplication) whose topology is Polish, with its Borel σ-algebra.
  `E` ranges over `Type`.
* `μ` is any Borel probability measure on `E`; `X_1, ..., X_n` i.i.d. with law `μ` is modelled by
  the product measure `Measure.pi (fun _ : Fin n => μ)` on `Fin n → E`, and the event is
  `{x | (1/n) • ∑ i, x i ∈ Γ}`.
* `I` is the Fenchel-Legendre transform of the log-moment generating function over the
  topological dual: `I x = sup_{ℓ ∈ E'} (ℓ x - Λ ℓ)` with `Λ ℓ = log E[exp (ℓ X)]`. To avoid
  integrability junk values, `E[exp (ℓ X)]` is the lower Lebesgue integral in `[0, ∞]` and the
  logarithm is `ENNReal.log : [0, ∞] → [-∞, ∞]` (so `Λ ℓ = +∞` when the MGF is infinite); `I`
  takes values in `EReal`.
* The right-hand side `e^{-n inf_Γ I}` is `EReal.exp (-(n * ⨅ x ∈ Γ, I x)) ∈ [0, ∞]`, so
  `inf_Γ I = +∞` gives `0`, and `Γ = ∅` gives `+∞`.
* `n` ranges over positive naturals.
* The question "are there convex measurable `Γ` for which the bound fails?" is the negation of
  the universal claim `main` below: a disproof of `main` exhibits such `E, μ, Γ, n`.
-/

open MeasureTheory

namespace OMA.S_mo_156860

/-- The log-moment generating function `Λ ℓ = log ∫ exp (ℓ y) dμ(y)`, with the lower Lebesgue
integral (in `[0, ∞]`) and the extended logarithm `ENNReal.log` (in `[-∞, ∞]`). -/
noncomputable def logMGF {E : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [MeasurableSpace E] (μ : Measure E) (l : E →L[ℝ] ℝ) : EReal :=
  ENNReal.log (∫⁻ y, ENNReal.ofReal (Real.exp (l y)) ∂μ)

/-- The rate function: the Fenchel-Legendre transform of `logMGF μ` over the continuous dual,
`I x = sup_ℓ (ℓ x - Λ ℓ)`. -/
noncomputable def rate {E : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [MeasurableSpace E] (μ : Measure E) (x : E) : EReal :=
  ⨆ l : E →L[ℝ] ℝ, ((l x : ℝ) : EReal) - logMGF μ l

/-- The asker's bound for every convex measurable set: for every real Polish topological vector
space `E`, Borel probability measure `μ`, convex measurable `Γ` and `n ≥ 1`,
`P((1/n) ∑ X_i ∈ Γ) ≤ exp (-n inf_{x ∈ Γ} I x)`. The question asks whether this can fail. -/
theorem main :
    ∀ (E : Type) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
      [ContinuousSMul ℝ E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
      (μ : Measure E) [IsProbabilityMeasure μ] (Γ : Set E), Convex ℝ Γ → MeasurableSet Γ →
      ∀ n : ℕ, 0 < n →
        Measure.pi (fun _ : Fin n => μ) {x | ((n : ℝ)⁻¹ • ∑ i, x i) ∈ Γ} ≤
          EReal.exp (-((n : EReal) * ⨅ x ∈ Γ, rate μ x)) := by
  sorry

end OMA.S_mo_156860
