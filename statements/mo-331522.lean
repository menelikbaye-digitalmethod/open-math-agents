import Mathlib

/-!
# Does this ideal in B(L₁) have a (bounded) right approximate identity?

Source: https://mathoverflow.net/questions/331522 (Yemon Choi, CC BY-SA 4.0).
Credit: @jeremyfo

The source: `L₁` is short-hand for `L₁([0,1])` with the Lebesgue measure on `[0,1]`, and
`L_∞(L₁)` denotes the space of essentially bounded, strongly measurable functions
`[0,1] → L₁` (modulo equivalence a.e.). An element `f` of `A = L_∞(L₁)`, regarded as a
function of two variables, defines `T_f ∈ B(L₁)` by `T_f(ξ)(s) = ∫₀¹ f(s,y) ξ(y) dy`. The
image `J` of `A` in `B(L₁)` is the set of representable operators from `L₁` to itself; it is
a two-sided ideal. Question: does `J` have a bounded right approximate identity?

`main` states the positive answer: there is a bounded net `(e_i)` in `J` such that
`T e_i → T` in norm for every `T ∈ J`.

Reading choices, where the source leaves something implicit:
* `L₁` is the real space `L₁([0,1])`.
* The operator `T_f` is written with the Bochner integral in `L₁`:
  `T_f(ξ) = ∫₀¹ ξ(y) f(·,y) dy`, where `y ↦ f(·,y)` is the strongly measurable, essentially
  bounded function `[0,1] → L₁`. This is the usual definition of a representable operator and
  agrees almost everywhere with the pointwise formula of the source.
* A right approximate identity of `J` is a net `(e_i)` in `J` with `T e_i → T` for every
  `T ∈ J`; here `T e_i` is the composition "first `e_i`, then `T`". The net is indexed by a
  directed set in `Type`; this loses nothing, as `J` has the cardinality of the continuum.

Status, from the comments under the source (not part of the statement): a comment by Bill
Johnson says the answer is yes, `J` has a contractive right approximate identity consisting of
idempotents (work with Phillips and Schechtman). The source itself shows that `J` has no left
approximate identity. No answer was posted.

Not stated here: the second question of the source (an unbounded right approximate identity),
which follows from a positive answer to this one.
-/

namespace OMA.S_mo_331522

open MeasureTheory

/-- Lebesgue measure on `[0,1]`. -/
noncomputable def μ : Measure ℝ := volume.restrict (Set.Icc 0 1)

/-- `L₁ = L₁([0,1])`. -/
abbrev L1 : Type := Lp ℝ 1 μ

/-- `T` is a representable operator on `L₁`: there is an essentially bounded, strongly
measurable `g : [0,1] → L₁` with `T ξ = ∫ ξ(t) g(t) dt` for every `ξ`. -/
def IsRepresentable (T : L1 →L[ℝ] L1) : Prop :=
  ∃ g : ℝ → L1, AEStronglyMeasurable g μ ∧ (∃ C : ℝ, ∀ᵐ t ∂μ, ‖g t‖ ≤ C) ∧
    ∀ ξ : L1, T ξ = ∫ t, ξ t • g t ∂μ

theorem main :
    ∃ (ι : Type) (_ : Preorder ι) (_ : IsDirected ι (· ≤ ·)) (_ : Nonempty ι)
      (e : ι → L1 →L[ℝ] L1),
      (∀ i, IsRepresentable (e i)) ∧ (∃ C : ℝ, ∀ i, ‖e i‖ ≤ C) ∧
      ∀ T : L1 →L[ℝ] L1, IsRepresentable T →
        Filter.Tendsto (fun i => T ∘L e i) Filter.atTop (nhds T) := by
  sorry

end OMA.S_mo_331522
