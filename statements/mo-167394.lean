import Mathlib

/-!
# Integral operator defined on two distinct dense subspaces

Source: https://mathoverflow.net/questions/167394 (Cameron L. Williams, 17 May 2014)

The question (MathOverflow 167394):
Suppose an integral operator `T` given by `Tf(y) = ∫ k(x, y) f(x) dx` is defined
pointwise almost everywhere on two distinct dense subspaces `S₁` and `S₂` of `L²(ℝ)`
with `S₁ ∩ S₂ = {0}`, and on `S₁` we have `Tf ∈ L²(ℝ)` with `‖Tf‖ ≤ C ‖f‖`. Since `S₁`
is dense in `L²(ℝ)`, `T` extends uniquely to a bounded linear operator `Ttilde` on
`L²(ℝ)`. Does `Ttilde` restricted to `S₂` necessarily agree with the integral operator
defined by `k`?

What is stated: the negative answer. There exist a measurable kernel `k : ℝ × ℝ → ℝ`
and two dense `ℝ`-linear subspaces `S₁, S₂` of `Lp ℝ 2 (volume : Measure ℝ)` with
`S₁ ⊓ S₂ = ⊥` such that:
* for every `f ∈ S₁` and every `f ∈ S₂`, the integral `∫ x, k (x, y) * f x` exists
  (the integrand is integrable) for almost every `y` and defines a function in `L²(ℝ)`;
* `T|_{S₁}` extends to a bounded linear operator `Ttilde : L²(ℝ) →L[ℝ] L²(ℝ)`;
* every bounded linear operator `Ttilde : L²(ℝ) →L[ℝ] L²(ℝ)` agreeing with the integral
  operator on `S₁` fails to agree with the integral operator on some `g ∈ S₂`.

Reading choices:
* `L²(ℝ)` is formalized as `MeasureTheory.Lp ℝ 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ)`.
* Pointwise almost-everywhere existence of `∫ x, k (x, y) * f x` is formalized as
  `∀ᵐ y ∂volume, MeasureTheory.Integrable (fun x => k (x, y) * f x) volume`, which is
  independent of the almost-everywhere representative of `f : Lp ℝ 2 volume`.
* Agreement of `Ttilde f` with the integral operator is formalized as almost-everywhere
  equality `(Ttilde f : ℝ → ℝ) =ᵐ[volume] fun y => ∫ x, k (x, y) * f x`.
-/

namespace OMA.S_mo_167394

open MeasureTheory

/-- Negative answer to MathOverflow 167394: a bounded linear extension from one dense
subspace `S₁ ⊆ L²(ℝ)` of an integral operator with kernel `k` need not agree with the
same integral formula on a second disjoint dense subspace `S₂ ⊆ L²(ℝ)`. -/
theorem main :
    ∃ (k : ℝ × ℝ → ℝ)
      (S₁ S₂ : Submodule ℝ (Lp ℝ 2 (volume : Measure ℝ))),
      Measurable k ∧
      Dense (S₁ : Set (Lp ℝ 2 (volume : Measure ℝ))) ∧
      Dense (S₂ : Set (Lp ℝ 2 (volume : Measure ℝ))) ∧
      S₁ ⊓ S₂ = ⊥ ∧
      (∀ f ∈ S₁,
        (∀ᵐ y ∂(volume : Measure ℝ), Integrable (fun x => k (x, y) * f x) volume) ∧
        MemLp (fun y => ∫ x, k (x, y) * f x) 2 volume) ∧
      (∀ f ∈ S₂,
        (∀ᵐ y ∂(volume : Measure ℝ), Integrable (fun x => k (x, y) * f x) volume) ∧
        MemLp (fun y => ∫ x, k (x, y) * f x) 2 volume) ∧
      (∃ Ttilde : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ),
        ∀ f ∈ S₁, (Ttilde f : ℝ → ℝ) =ᵐ[volume] fun y => ∫ x, k (x, y) * f x) ∧
      (∀ Ttilde : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ),
        (∀ f ∈ S₁, (Ttilde f : ℝ → ℝ) =ᵐ[volume] fun y => ∫ x, k (x, y) * f x) →
        ∃ g ∈ S₂, ¬ ((Ttilde g : ℝ → ℝ) =ᵐ[volume] fun y => ∫ x, k (x, y) * g x)) := by
  sorry

end OMA.S_mo_167394
