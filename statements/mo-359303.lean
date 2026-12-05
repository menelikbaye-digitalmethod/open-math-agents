import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Is Δφ a monotone operator on H^1(R^d) for monotone φ

Source: https://mathoverflow.net/questions/359303
Credit: @xor2k

The question, quoted: 'Let H^1(R^d) be the usual Sobolev space and let φ: R → R be a non
decreasing Lipschitz function with φ(0)=0. Is the operator Δ φ on H^1(R^d) monotone? i.e. Do we
have ⟨Δ φ(u) − Δ φ(v), u − v⟩ ≥ 0 (or ≤) for u,v ∈ H^1(R^d)?' The post then rewrites the pairing as
'⟨Δ φ(u) − Δ φ(v), u − v⟩ = −⟨∇ φ(u) − ∇ φ(v), ∇ u − ∇ v⟩' and notes that the case φ(x)=x is
easily verified.

Reading choices.

* Dimension. The claim is stated for `d = 1`, the simplest case of the question (the post leaves
  `d` free). Since the claim turns out to be false, refuting it for `d = 1` refutes the claim
  'for every `d`'; it does not by itself say anything about a fixed `d ≥ 2`.
* The space `H^1(R)`. `InH1 f g` says that `f` is in `H^1(R)` with weak derivative `g`: both are
  square integrable and `f b − f a = ∫_a^b g` for all `a, b`. On the real line this is the usual
  description of `H^1` (every class has an absolutely continuous representative, and that
  representative is the primitive of its weak derivative), so `u, u'` range over all of `H^1(R)`.
* The pairing. `Δ φ(u)` is in `H^{-1}`, and the pairing with `u − v` is, as in the post's own
  displayed identity, minus the `L^2` inner product of the weak derivatives:
  `−∫ (φ(u)' − φ(v)') (u' − v')`. For Lipschitz `φ` the composition `φ ∘ u` is again in `H^1`; its
  weak derivative is passed as `gu` (any `gu` with `InH1 (φ ∘ u) gu`; it is unique almost
  everywhere, so the integral does not depend on the choice).
* The sign. The post allows either sign ('≥ 0 (or ≤)'). So for each `φ` the claim is that one of
  the two signs holds for all `u, v`. For `φ(x) = x` the pairing is `−∫ (u' − v')^2 ≤ 0`, so the
  sign `≥` is not a serious candidate; stating the disjunction covers both readings, and a
  refutation must exhibit one `φ` for which both signs fail.
* Quantifiers. 'for monotone φ' is read as: for every non decreasing Lipschitz `φ` with
  `φ 0 = 0`.

The April 2024 data dump shows no answer to this question (so none was accepted); later answers
were not available.
-/

namespace OMA.S_mo_359303

open MeasureTheory

/-- `f` belongs to the Sobolev space `H^1(ℝ)` and `g` is its weak derivative: both are square
integrable and `f` is the primitive of `g`. -/
def InH1 (f g : ℝ → ℝ) : Prop :=
  MemLp f 2 volume ∧ MemLp g 2 volume ∧ ∀ a b : ℝ, f b - f a = ∫ x in a..b, g x

/-- The pairing `⟨Δ φ(u) − Δ φ(v), u − v⟩ = −⟨∇ φ(u) − ∇ φ(v), ∇ u − ∇ v⟩`, where `gu, gv` are
the weak derivatives of `φ ∘ u, φ ∘ v` and `u', v'` those of `u, v`. -/
noncomputable def pairing (gu gv u' v' : ℝ → ℝ) : ℝ :=
  -∫ x, (gu x - gv x) * (u' x - v' x)

/-- For every non decreasing Lipschitz `φ` with `φ 0 = 0`, the operator `Δ φ` is monotone on
`H^1(ℝ)` for one of the two sign conventions. -/
theorem main :
    ∀ φ : ℝ → ℝ, Monotone φ → (∃ K, LipschitzWith K φ) → φ 0 = 0 →
      (∀ u u' v v' gu gv : ℝ → ℝ, InH1 u u' → InH1 v v' → InH1 (φ ∘ u) gu → InH1 (φ ∘ v) gv →
          0 ≤ pairing gu gv u' v') ∨
      (∀ u u' v v' gu gv : ℝ → ℝ, InH1 u u' → InH1 v v' → InH1 (φ ∘ u) gu → InH1 (φ ∘ v) gv →
          pairing gu gv u' v' ≤ 0) := by
  sorry

end OMA.S_mo_359303
