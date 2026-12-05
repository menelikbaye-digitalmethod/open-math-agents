import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Squared transport cost with a common conditional mean

Source: https://mathoverflow.net/questions/307910

For two-point terminal marginals, the conditional means determine both
upper-atom probabilities at each source value. The conditional optimizer
is the comonotone Bernoulli coupling, with joint upper-atom probability
the smaller of the two probabilities. The formula works for any source
law supported on the intersection of the terminal intervals. For
symmetric supports ±A and ±B with 0 < A ≤ B, the optimal conditional cost
is (B-A)^2 + 2(B-A)|x|. If the source has mean zero, the unconditional
target weights are balanced and the second term measures the exact
excess over unconstrained transport after averaging over the source.

For general square-integrable terminal variables, the martingale
constraints give a lower bound from the reverse triangle inequality in
L². The bound is attained if both terminal innovations are nonnegative
multiples of a common noise. In particular, Gaussian marginals of common
mean and compatible variances admit an optimal construction by adding
to the Gaussian source the two appropriately scaled copies of one
independent standard Gaussian.

The binary construction is the Fréchet upper coupling. Here the squared
cost decreases strictly as the joint upper-atom probability increases.
For related conditional dependence results in vectorial martingale
transport, see Tongseok Lim, Example 4.3 in
https://arxiv.org/abs/1611.01496.
-/

namespace OMA.S_mo_307910

open MeasureTheory Set
open scoped MeasureTheory

structure Row where
  ll : ℝ
  lh : ℝ
  hl : ℝ
  hh : ℝ

def highY (r : Row) : ℝ := r.hl + r.hh

def highZ (r : Row) : ℝ := r.lh + r.hh

def feasible (a b c d x : ℝ) (r : Row) : Prop :=
  0 ≤ r.ll ∧ 0 ≤ r.lh ∧ 0 ≤ r.hl ∧ 0 ≤ r.hh ∧
  r.ll+r.lh+r.hl+r.hh=1 ∧
  a + (b-a)*highY r = x ∧ c + (d-c)*highZ r = x

def loss (a b c d : ℝ) (r : Row) : ℝ :=
  r.ll*(a-c)^2 + r.lh*(a-d)^2 + r.hl*(b-c)^2 + r.hh*(b-d)^2

noncomputable def comonotone (a b c d x : ℝ) : Row :=
  let p := (x-a)/(b-a)
  let q := (x-c)/(d-c)
  let t := min p q
  ⟨1-p-q+t, q-t, p-t, t⟩

noncomputable def second {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Ω → ℝ) : ℝ := ∫ ω, (X ω)^2 ∂μ

noncomputable def varianceBound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X Y Z : Ω → ℝ) : ℝ :=
  (Real.sqrt (second μ Y - second μ X) - Real.sqrt (second μ Z - second μ X))^2

theorem main :
    (∀ (a b c d x : ℝ), a < b → c < d → x ∈ Icc a b → x ∈ Icc c d →
      feasible a b c d x (comonotone a b c d x) ∧
      ∀ r : Row, feasible a b c d x r →
        loss a b c d (comonotone a b c d x) ≤ loss a b c d r ∧
        (loss a b c d r = loss a b c d (comonotone a b c d x) ↔ r = comonotone a b c d x)) ∧
    (∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (a b c d : ℝ),
      a < b → c < d → (∀ᵐ x ∂μ, x ∈ Icc a b ∧ x ∈ Icc c d) →
      ∀ r : ℝ → Row, Measurable (fun x => (r x).ll) → Measurable (fun x => (r x).lh) →
        Measurable (fun x => (r x).hl) → Measurable (fun x => (r x).hh) →
        (∀ᵐ x ∂μ, feasible a b c d x (r x)) →
        (∫ x, loss a b c d (comonotone a b c d x) ∂μ) ≤ ∫ x, loss a b c d (r x) ∂μ) ∧
    (∀ (A B x : ℝ), 0 < A → A ≤ B →
      loss (-A) A (-B) B (comonotone (-A) A (-B) B x) =
        (B-A)^2 + 2*(B-A)*|x|) ∧
    (∀ {Ω : Type*} (m : MeasurableSpace Ω) [m₀ : MeasurableSpace Ω]
      (μ : Measure Ω) [IsFiniteMeasure μ] (X Y Z : Ω → ℝ),
      m ≤ m₀ → AEStronglyMeasurable[m] X μ → MemLp X 2 μ → MemLp Y 2 μ → MemLp Z 2 μ →
      μ[Y | m] =ᵐ[μ] X → μ[Z | m] =ᵐ[μ] X →
      varianceBound μ X Y Z ≤ second μ (Y-Z) ∧
      (∀ (W : Ω → ℝ) (a b : ℝ), MemLp W 2 μ → 0 ≤ a → 0 ≤ b →
        (Y-X) =ᵐ[μ] (a • W) → (Z-X) =ᵐ[μ] (b • W) →
        second μ (Y-Z) = varianceBound μ X Y Z)) := by
  sorry

end OMA.S_mo_307910
