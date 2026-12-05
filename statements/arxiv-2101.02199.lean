import Mathlib

/-!
# The Efron–Stein inequality (as recorded in "Random-field random surfaces")

Source: https://arxiv.org/abs/2101.02199 (Paul Dario, Matan Harel, Ron Peled, Random-field random
surfaces, Section 3.2, Proposition 3.1 (Efron–Stein inequality); the paper refers to
Boucheron–Lugosi–Massart, Concentration inequalities, Theorem 3.1 for a proof)

> Let Λ be a finite set, let η, η̃ : Λ → ℝ be independent and identically distributed random vectors
> with independent coordinates, and let f : ℝ^Λ → ℝ be a measurable map satisfying E[f(η)^2] < ∞.
> For each x ∈ Λ, set η^x to be the field defined by the formula η^x(y) = η(y) if y ≠ x and
> η^x(x) = η̃(x). Then
>   Var[f] ≤ (1/2) Σ_{x ∈ Λ} E[(f(η) − f(η^x))^2].

What is stated: the full proposition, for an arbitrary finite index type `ι` (= Λ), an arbitrary
probability space `(Ω, P)`, and arbitrary (not necessarily identically distributed across sites)
coordinate laws.

Conventions: `η η' : Ω → ι → ℝ` are the two random vectors (measurable). The hypothesis "η and η̃ are
independent, identically distributed, each with independent coordinates" is stated in the equivalent
form: the `2|Λ|` real random variables `η(x)`, `η̃(x)` (`x ∈ Λ`), indexed by `ι ⊕ ι`, are mutually
independent (`iIndepFun`), and `η̃(x)` has the same law as `η(x)` for every `x` (`IdentDistrib`).
`E[f(η)^2] < ∞` is `MemLp (f ∘ η) 2 P` (equivalent since `f ∘ η` is measurable). `Var[f]` is
`variance (fun ω => f (η ω)) P`, the field `η^x` is `Function.update (η ω) x (η' ω x)`, and the
expectations on the right are Bochner integrals (the integrands are integrable since `f(η^x)` has the
same law as `f(η)`).
-/

open MeasureTheory ProbabilityTheory

namespace OMA.S_arxiv_2101_02199

theorem main : ∀ {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    (P : Measure Ω) [IsProbabilityMeasure P] (η η' : Ω → ι → ℝ) (f : (ι → ℝ) → ℝ),
    Measurable η → Measurable η' → Measurable f →
    iIndepFun (fun k : ι ⊕ ι => Sum.elim (fun x ω => η ω x) (fun x ω => η' ω x) k) P →
    (∀ x, IdentDistrib (fun ω => η ω x) (fun ω => η' ω x) P P) →
    MemLp (fun ω => f (η ω)) 2 P →
    variance (fun ω => f (η ω)) P ≤
      (1 / 2) * ∑ x, ∫ ω, (f (η ω) - f (Function.update (η ω) x (η' ω x))) ^ 2 ∂P := by
  sorry

end OMA.S_arxiv_2101_02199
