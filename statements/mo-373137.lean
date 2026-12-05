import Mathlib

/-!
# Failure of sublevel- and superlevel-restricted maximal gradient bounds

Source: https://mathoverflow.net/questions/373137, by Adi.

On the real line, give a compactly supported bounded Sobolev function whose
restricted maximal gradient is infinite throughout an open interval at k=0.
The gradient is certified by the distributional identity against compactly
supported continuously differentiable tests. Positive-measure slices alone
suffice to witness unbounded averages. For each prescribed interval of levels
containing zero, an exceptional set covering the infinite values has positive
measure and its complement fails to be dense. Negating the witness exchanges
superlevels with sublevels.
-/
open MeasureTheory Set
noncomputable section
namespace OMA.S_mo_373137

def slice (u : ℝ → ℝ) (k x R : ℝ) := Metric.ball x R ∩ {y | k ≤ u y}

def Blows (u g : ℝ → ℝ) (k x : ℝ) : Prop :=
  ∀ M : ℝ, ∃ R : ℝ, 0<R ∧ 0<volume.real (slice u k x R) ∧
    M*volume.real (slice u k x R) < ∫ y in slice u k x R, |g y|

def WeakDeriv (v g : ℝ → ℝ) : Prop :=
  ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
    (∫ x, v x * deriv φ x) = -(∫ x, g x * φ x)

def W12Bounded (v g : ℝ → ℝ) : Prop :=
  MemLp v 2 volume ∧ MemLp v ⊤ volume ∧ MemLp g 2 volume ∧ WeakDeriv v g

def BlowsBelow (v g : ℝ → ℝ) (k x : ℝ) : Prop :=
  ∀ M : ℝ, ∃ R : ℝ, 0<R ∧ 0<volume.real (Metric.ball x R ∩ {y | v y ≤ k}) ∧
    M * volume.real (Metric.ball x R ∩ {y | v y ≤ k}) <
      ∫ y in Metric.ball x R ∩ {y | v y ≤ k}, |g y|

def Failure (P : ℝ → ℝ → Prop) : Prop :=
  (∀ x ∈ Ioo (-1/4:ℝ) 0, P 0 x) ∧
  ∀ a b : ℝ, a ≤ 0 → 0 ≤ b → ∀ E : Set ℝ,
    (∀ k ∈ Icc a b, ∀ x, P k x → x∈E) → 0 < volume E ∧ ¬Dense Eᶜ

theorem main : ∃ (v g : ℝ → ℝ), HasCompactSupport v ∧ W12Bounded v g ∧
    W12Bounded (-v) (-g) ∧ Failure (BlowsBelow (-v) (-g)) ∧ Failure (Blows v g) := by sorry

end OMA.S_mo_373137
