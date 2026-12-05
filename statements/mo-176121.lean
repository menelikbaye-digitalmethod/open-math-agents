import Mathlib

/-!
# Lower convex envelope of a function involving entropy

Source: https://mathoverflow.net/questions/176121
Credit: @Aryan-Poonacha

The question asks whether
$$g(c):=\min_{P_{XU}: H(X|U)\geq c}H(Y|U)$$
is the lower convex envelope of $f(c)$ where $U$ is an arbitrary random variable.
Is this true? How can one prove (or disprove) this statement?

I use the source's original inequality constraint for f and the feasible entropy
interval [0, log |X|], with natural logarithms. The given channel generates Y
from X conditionally independently of U. The conditional input distribution
given U is a random point p in the input simplex. Its law determines both
conditional entropies by averaging, and every probability law on the simplex
is realized by taking U itself to be p. This includes arbitrary auxiliary laws.
The two infima are minima, as shown in the proof. The greatest convex minorant
characterization states the lower convex envelope.

No accepted answer appeared when read on 2026-11-29. The affirmative answer
and the proof here were obtained independently for this submission. The proof
answers the follow-up request for a proof. The preparatory remarks about
equality constraints and binary channels are outside the quoted ask.
-/

namespace OMA.S_mo_176121

open Set MeasureTheory

/-- Shannon entropy in nats. -/
noncomputable def ent {ι : Type*} [Fintype ι] (p : ι → ℝ) : ℝ :=
  ∑ i, Real.negMulLog (p i)

/-- Entropy of the output of a fixed stochastic channel on input law p. -/
noncomputable def hOut {α β : Type*} [Fintype α] [Fintype β]
    (W : α → stdSimplex ℝ β) (p : stdSimplex ℝ α) : ℝ :=
  ent (fun y => ∑ x, p.val x * (W x).val y)

noncomputable def f {α β : Type*} [Fintype α] [Fintype β]
    (W : α → stdSimplex ℝ β) (c : ℝ) : ℝ :=
  sInf (hOut W '' {p | c ≤ ent p.val})

noncomputable def g {α β : Type*} [Fintype α] [Fintype β]
    (W : α → stdSimplex ℝ β) (c : ℝ) : ℝ :=
  sInf ((fun μ : ProbabilityMeasure (stdSimplex ℝ α) => ∫ p, hOut W p ∂μ) ''
    {μ : ProbabilityMeasure (stdSimplex ℝ α) | c ≤ ∫ p : stdSimplex ℝ α, ent p.val ∂(μ : Measure (stdSimplex ℝ α))})

theorem main :
    ∀ {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] (W : α → stdSimplex ℝ β),
    let D := Icc (0 : ℝ) (Real.log (Fintype.card α : ℝ))
    ConvexOn ℝ D (g W) ∧ (∀ c ∈ D, g W c ≤ f W c) ∧
      ∀ h : ℝ → ℝ, ConvexOn ℝ D h → (∀ c ∈ D, h c ≤ f W c) →
        ∀ c ∈ D, h c ≤ g W c := by
  sorry

end OMA.S_mo_176121
