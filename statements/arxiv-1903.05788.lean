import Mathlib

/-!
# On non-unique solutions in mean field games

Source: https://arxiv.org/abs/1903.05788v2
Credit: @marcusbuffett

Conjecture 1 compares the fluid limits of the finite games in Section II
with the locally attracting fixed points of the mean-field best-response map.
The finite Hamilton–Jacobi–Bellman equations use the number of other
players in the reference player's own state as the count coordinate.
-/

open Filter Set MeasureTheory
open scoped Topology ENNReal

noncomputable section

namespace OMA.S_arxiv_1903_05788

structure Game where
  T : ℝ
  pos_T : 0 < T
  eta : ℝ
  nonneg_eta : 0 ≤ eta
  initial : ℝ
  initial_mem : initial ∈ Icc 0 1
  residence : Bool → ℝ → ℝ
  terminal : Bool → ℝ → ℝ
  cost_regular : ∃ C : NNReal, (∀ i, LipschitzOnWith C (residence i) (Icc 0 1)) ∧
    (∀ i, LipschitzOnWith C (terminal i) (Icc 0 1))

def Game.interval (g : Game) : Set ℝ := Icc 0 g.T

def Game.massPath (g : Game) (x : ℝ → ℝ) : Prop :=
  x 0 = g.initial ∧ MapsTo x g.interval (Icc 0 1) ∧ ContinuousOn x g.interval

def positivePart (x : ℝ) : ℝ := max x 0

/-- The value difference is the cost in state 1 minus the cost in state 0. -/
def Game.response (g : Game) (x z : ℝ → ℝ) : Prop :=
  g.massPath x ∧ g.massPath z ∧ ∃ y : ℝ → ℝ,
    y g.T = g.terminal true (x g.T) - g.terminal false (x g.T) ∧
    ∀ t ∈ g.interval,
      HasDerivWithinAt y
        (g.residence false (x t) - g.residence true (x t) +
          y t * |y t| / 2 + 2 * g.eta * y t) g.interval t ∧
      HasDerivWithinAt z
        ((1 - z t) * (positivePart (y t) + g.eta) -
          z t * (positivePart (-y t) + g.eta)) g.interval t

def Game.supClose (g : Game) (x z : ℝ → ℝ) (ε : ℝ) : Prop :=
  ∀ t ∈ g.interval, |x t - z t| < ε

/-- Local attraction under the best-response iterations of Section IV(b),
in the uniform topology on paths. -/
def Game.stableFixedPoint (g : Game) (x : ℝ → ℝ) : Prop :=
  g.response x x ∧ ∃ δ > 0, ∀ z : ℕ → ℝ → ℝ,
    g.supClose (z 0) x δ → (∀ k, g.response (z k) (z (k + 1))) →
      ∀ ε > 0, ∀ᶠ k in atTop, g.supClose (z k) x ε

/-- Given the player's state and the number of others in that state,
recover the fraction of other players in state 0. -/
def otherZeroShare (N : ℕ) (i : Bool) (k : ℕ) : ℝ :=
  if i then ((N - k : ℕ) : ℝ) / N else (k : ℝ) / N

abbrev Value := Bool → ℕ → ℝ → ℝ

def control (u : Value) (N : ℕ) (i : Bool) (k : ℕ) (t : ℝ) : ℝ :=
  positivePart (u i k t - u (!i) (N-k) t)

def Game.finiteHJB (g : Game) (N : ℕ) (u : Value) : Prop :=
  ∀ i k, k ≤ N →
    u i k g.T = g.terminal i (otherZeroShare N i k) ∧
      ∀ t ∈ g.interval,
        HasDerivWithinAt (u i k)
          (-(g.residence i (otherZeroShare N i k) - (control u N i k t)^2 / 2 +
            g.eta * (u (!i) (N-k) t - u i k t) +
            (k : ℝ) * (control u N i k t + g.eta) * (u i (k-1) t - u i k t) +
            ((N-k : ℕ) : ℝ) * (control u N (!i) (N-k-1) t + g.eta) *
              (u i (k+1) t - u i k t))) g.interval t

/-- Rates for the number of zeros among all N+1 players. -/
def Game.countRate (g : Game) (u : Value) (N : ℕ) (t : ℝ) (k l : ℕ) : ℝ :=
  let up := ((N+1-k : ℕ) : ℝ) * (control u N true (N-k) t + g.eta)
  let down := (k : ℝ) * (control u N false (k-1) t + g.eta)
  if l = k then -(up + down)
  else if l = k+1 then up
  else if k = l+1 then down
  else 0

structure CountPath (N : ℕ) where
  counts : ℝ → Fin (N+2)
  rightContinuous : ∀ t : ℝ, ∃ δ > 0, ∀ r ∈ Ico t (t+δ), counts r = counts t
  leftLimits : ∀ t : ℝ, ∃ δ > 0, ∃ k, ∀ r ∈ Ioo (t-δ) t, counts r = k

instance (N : ℕ) : CoeFun (CountPath N) (fun _ => ℝ → ℕ) :=
  ⟨fun w r => (w.counts r).val⟩

instance (N : ℕ) : MeasurableSpace (CountPath N) :=
  MeasurableSpace.comap CountPath.counts inferInstance

/-- The Kolmogorov forward equations for time-dependent birth–death rates,
also after conditioning on any finite history. The marginals are taken
without dividing by the probability of the conditioning event. -/
def Game.countLaw (g : Game) (N : ℕ) (u : Value) (initial : ℕ)
    (μ : Measure (CountPath N)) : Prop :=
  IsProbabilityMeasure μ ∧
  (∀ᵐ w ∂μ, w 0 = initial) ∧
  ∀ (m : ℕ) (obs : Fin m → ℝ) (seen : Fin m → ℕ) (s : ℝ),
    s ∈ g.interval → (∀ j, obs j ∈ Icc 0 s) →
    ∀ t ∈ Icc s g.T, ∀ l ≤ N+1,
      HasDerivWithinAt
        (fun r => (μ {w | (∀ j, w (obs j) = seen j) ∧ w r = l}).toReal)
        (∑ k ∈ Finset.range (N+2),
          (μ {w | (∀ j, w (obs j) = seen j) ∧ w t = k}).toReal *
            g.countRate u N t k l) (Icc s g.T) t

/-- Definition II.1: convergence in probability, uniform over the time interval. -/
def Game.fluidLimit (g : Game) (x : ℝ → ℝ) : Prop :=
  g.massPath x ∧ ∃ (initial : ℕ → ℕ) (u : ℕ → Value) (μ : (N : ℕ) → Measure (CountPath N)),
    (∀ N > 0, initial N ≤ N+1 ∧ g.finiteHJB N (u N) ∧
      g.countLaw N (u N) (initial N) (μ N)) ∧
    Tendsto (fun N : ℕ => (initial N : ℝ) / ((N+1 : ℕ) : ℝ)) atTop (𝓝 g.initial) ∧
    ∀ ε > 0, Tendsto (fun N : ℕ =>
      ((μ N) {w | ∀ t ∈ g.interval, |(w t : ℝ) / ((N+1 : ℕ) : ℝ) - x t| < ε}).toReal)
      atTop (𝓝 1)

theorem main : ¬ (∀ (g : Game) (x : ℝ → ℝ),
    g.fluidLimit x ↔ g.stableFixedPoint x) := by
  sorry

end OMA.S_arxiv_1903_05788
