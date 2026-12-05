import Mathlib

/-!
# MathOverflow 289463: Does rate of convergence in probability come from a metric?

Source: https://mathoverflow.net/questions/289463
Credit: @YevhenDiachenko0

The question (part 1): is there a metric on the space of real-valued random variables that
induces convergence in probability and whose rate of convergence (Definition 1 of the post)
is the rate of convergence in probability `O_p(r_n)` (Definition 2 of the post)?

Conventions. The space of random variables on a probability space `(Ω, P)` is the space
`Ω →ₘ[P] ℝ` of random variables modulo almost sure equality (convergence in probability does
not separate a.s. equal variables, so a metric can only live there). The claim is stated for
every probability space. Definition 1, `limsup r_n⁻¹ d(x_n, x) < ∞`, is written as: the
ratios are eventually bounded by a real constant. Definition 2 is copied literally:
for all `ε > 0` there is `K > 0` with `P(r_n⁻¹ |X_n - X| > K) < ε` for all `n`.
As in the post, the two definitions are compared for sequences converging in probability and
rates `r_n > 0`, `r_n → 0`.
-/

namespace OMA.S_mo_289463

open MeasureTheory Filter Topology

/-- Definition 1 of the post: `x n → l` with rate `r` for the distance `d`, i.e.
`limsup (r n)⁻¹ * d (x n) l < ∞`. -/
def RateDef1 {M : Type} (d : M → M → ℝ) (x : ℕ → M) (l : M) (r : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ n in atTop, (r n)⁻¹ * d (x n) l ≤ C

/-- Definition 2 of the post: `|X n - Y| ∈ O_p(r n)`. -/
def RateDef2 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (X : ℕ → Ω → ℝ) (Y : Ω → ℝ)
    (r : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
    ∀ n, P {ω | K < (r n)⁻¹ * |X n ω - Y ω|} < ENNReal.ofReal ε

theorem main : ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P →
    ∃ d : MetricSpace (Ω →ₘ[P] ℝ),
      (∀ (X : ℕ → (Ω →ₘ[P] ℝ)) (Y : Ω →ₘ[P] ℝ),
        Tendsto (fun n => d.dist (X n) Y) atTop (𝓝 0) ↔
          TendstoInMeasure P (fun n => (X n : Ω → ℝ)) atTop (Y : Ω → ℝ)) ∧
      (∀ (X : ℕ → (Ω →ₘ[P] ℝ)) (Y : Ω →ₘ[P] ℝ) (r : ℕ → ℝ),
        TendstoInMeasure P (fun n => (X n : Ω → ℝ)) atTop (Y : Ω → ℝ) →
        (∀ n, 0 < r n) → Tendsto r atTop (𝓝 0) →
        (RateDef1 d.dist X Y r ↔ RateDef2 P (fun n => (X n : Ω → ℝ)) (Y : Ω → ℝ) r)) := by
  sorry

end OMA.S_mo_289463
