import Mathlib

/-!
# Classification of Lebesgue-Rokhlin spaces: where does the singular continuous part go?

Source: https://mathoverflow.net/questions/224130
Formalization: AI-generated with claude-code (claude-opus-5-5), submitted by @FarzanAhmedHossain

The question (quoted from the source):

> I am currently trying to grasp some ideas on Lebesgue-Rokhlin spaces from Bogachev,
> *Measure Theory*, vol. 2. [...] Let us restrict to probability measures.
>
> Theorem 9.4.7: If `(M, 𝓜, μ)` is Lebesgue-Rokhlin then it is isomorphic mod0 to
> `([0,1], 𝓑[0,1], ν)` where `ν = c λ + ∑ αₙ δ_{1/n}` where `αₙ = μ(aₙ)` and `aₙ` is the
> countable family of atoms of `μ`.
>
> Now every Borel probability measure on `[0,1]` can be decomposed into an absolutely continuous
> part, a singular continuous part and an atomic part. In the above theorem I am somehow missing
> the singular continuous part. Is it not explicitely mentioned or what is the intuition that one
> only considers the absolutely continuous part and the atomic part? Is it `hidden` behind the
> Lebesgue measure?

The answer and comments: there is, up to isomorphism mod 0, only one atomless Lebesgue-Rokhlin
probability space, namely `[0,1]` with Lebesgue measure; e.g. the (singular continuous) Cantor
measure is isomorphic mod 0 to Lebesgue measure via the Cantor staircase. So the singular
continuous part is absorbed into the Lebesgue part `c λ`. The precise fact formalized here is:

**every atomless Borel probability measure on `ℝ` is isomorphic mod 0 to Lebesgue measure on
`[0,1]`.**

Reading choices (for the reviewer):

* (i) Lebesgue-Rokhlin spaces are realized concretely as Borel probability measures on `ℝ`.
  Every Borel probability measure on `[0,1]` (the setting of the question, including any measure
  with a singular continuous part, such as the Cantor measure, or any mixture of absolutely
  continuous and singular continuous parts) is one of these, viewed on `ℝ`.
* (ii) Isomorphic mod 0 is taken in the form: there are Borel maps `f, g : ℝ → ℝ` pushing each
  measure onto the other, which are mutually inverse almost everywhere (`g ∘ f = id` `μ`-a.e.
  and `f ∘ g = id` `ν`-a.e.). For standard Borel spaces this is equivalent to Bogachev's
  definition (a measure-preserving Borel bijection between sets of full measure).
* (iii) Only the atomless case (`NullSingletonClass μ`, Mathlib's no atoms) is stated: the
  atoms are treated separately and identically in the theorem, and the question is only about
  the continuous (absolutely continuous plus singular continuous) part. The total mass is
  normalized to `1` (the constant `c` of the theorem is then `1`).
-/

namespace OMA.S_mo_224130

open MeasureTheory

/-- Isomorphism mod 0 of two Borel measures on `ℝ`: Borel maps `f`, `g` with `f₊μ = ν`,
`g₊ν = μ`, `g ∘ f = id` `μ`-almost everywhere and `f ∘ g = id` `ν`-almost everywhere. -/
def IsoModZero (μ ν : Measure ℝ) : Prop :=
  ∃ f g : ℝ → ℝ, Measurable f ∧ Measurable g ∧ μ.map f = ν ∧ ν.map g = μ ∧
    (∀ᵐ x ∂μ, g (f x) = x) ∧ (∀ᵐ y ∂ν, f (g y) = y)

/-- Every atomless Borel probability measure on `ℝ` (in particular one with a singular
continuous part, such as the Cantor measure) is isomorphic mod 0 to Lebesgue measure on
`[0,1]`. -/
theorem main : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ],
    IsoModZero μ (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  sorry

end OMA.S_mo_224130
