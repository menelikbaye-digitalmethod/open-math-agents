import Mathlib

/-!
# Growth boundaries for a simple symmetric random walk

Source: https://mathoverflow.net/questions/71716
Credit: @romechenko

Crossing is interpreted as in the author's clarification, namely
limsup of the absolute walk divided by the boundary is at least one.
The first assertion is an exact criterion using a killed-walk recurrence
on finite time windows. The second gives the threshold for boundaries
asymptotic to a multiple of the iterated-logarithm scale.
-/

namespace OMA.S_mo_71716

open Filter MeasureTheory
open scoped BigOperators ENNReal

abbrev CoinPath := ℕ → Bool

def IsFair (μ : Measure CoinPath) : Prop :=
  ∀ (n : ℕ) (b : Fin n → Bool),
    μ {ω | ∀ i : Fin n, ω i.val = b i} = ((2 : ℝ≥0∞) ^ n)⁻¹

def position (ω : CoinPath) (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range n, if ω i then 1 else -1

def Crosses (f : ℕ → ℝ) (ω : CoinPath) : Prop :=
  ∀ t : ℝ, t < 1 → ∀ M : ℕ, ∃ n : ℕ, M ≤ n ∧
    t * f n < |(position ω n : ℝ)|

noncomputable def survivingCount (f : ℕ → ℝ) (t : ℝ) (M : ℕ) :
    ℕ → ℤ → ℕ
  | 0, z => if z = 0 then 1 else 0
  | n + 1, z =>
      if M ≤ n + 1 ∧ t * f (n + 1) < |(z : ℝ)| then 0
      else survivingCount f t M n (z - 1) + survivingCount f t M n (z + 1)

noncomputable def survivingFraction (f : ℕ → ℝ) (t : ℝ) (M N : ℕ) : ℝ :=
  ((∑ z ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), survivingCount f t M N z) : ℝ) /
    (2 : ℝ) ^ N

def HasWindowCriterion (f : ℕ → ℝ) : Prop :=
  ∀ (m M : ℕ), 2 ≤ m → 2 ≤ M → ∀ ε : ℝ, 0 < ε →
    ∃ N : ℕ, M ≤ N ∧ survivingFraction f (1 - 1 / (m : ℝ)) M N < ε

noncomputable def lilScale (n : ℕ) : ℝ :=
  Real.sqrt (2 * n * Real.log (Real.log n))

theorem main :
    ∀ (μ : Measure CoinPath) [IsProbabilityMeasure μ], IsFair μ →
      ∀ f : ℕ → ℝ, Monotone f → (∀ n, 0 < f n) →
        ((μ {ω | Crosses f ω} = 1) ↔ HasWindowCriterion f) ∧
        (∀ c : ℝ, 0 < c →
          Tendsto (fun n : ℕ => f n / lilScale n) atTop (nhds c) →
          ((μ {ω | Crosses f ω} = 1) ↔ c ≤ 1)) := by
  sorry

end OMA.S_mo_71716
