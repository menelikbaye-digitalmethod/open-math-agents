import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Data.Nat.Dist
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Bounds for the range of a planar random-walk excursion

Source: https://mathoverflow.net/questions/499047/distribution-of-the-range-of-a-2d-random-walk-excursion

For a walk observed at times 0 through T-1, let R be its number of distinct
sites, and Q(n) the probability that T is at least n. The generic theorem
bounds the tail and point mass of R in terms of Q and the lagged collision
probabilities of the path. It gives a leading tail constant and an explicit
point-mass bound when the time tail has a logarithmic expansion.

For the simple symmetric walk on the square lattice, Erdős and Taylor
(Acta Mathematica 103 (1960), equations (2.5) and (2.6)) give the two input
estimates. Equation (2.5) gives Q(n) = π/log n + O(1/log² n), while (2.6)
and stationarity of increments give a bound C/(1 + |i-j|) on the probability
of a collision at times i and j. The transfer proved here yields
log(n) P(R ≥ n) → π and P(R = n) = O(log log n / log² n).
The last conjunct gives the same point bound when the initial site is omitted.
-/

namespace OMA.S_mo_499047

noncomputable section

open Set MeasureTheory Filter
open scoped BigOperators Topology

section

variable {V : Type*} [DecidableEq V]

def visited (path : ℕ → V) (n : ℕ) : Finset V := (Finset.range n).image path

def rangeSize (path : ℕ → V) (n : ℕ) : ℕ := (visited path n).card

def visitCount (path : ℕ → V) (n : ℕ) (x : V) : ℕ :=
  ((Finset.range n).filter (fun i => path i = x)).card

def collisions (path : ℕ → V) (n : ℕ) : ℝ :=
  ∑ x ∈ visited path n, (visitCount path n x : ℝ) ^ 2

end

section

variable {Ω V : Type*} [MeasurableSpace Ω] [MeasurableSpace V] [MeasurableEq V] [DecidableEq V]

def eventProb (μ : Measure Ω) (E : Ω → Prop) : ℝ := μ.real {ω | E ω}

def collisionExpectation (μ : Measure Ω) (path : Ω → ℕ → V) (n : ℕ) : ℝ :=
  ∫ ω, collisions (path ω) n ∂μ

end

section

variable {Ω V : Type*} [MeasurableSpace Ω] [MeasurableSpace V] [MeasurableEq V] [DecidableEq V]

/-- A tail beginning at the integer time `n`, including that time. -/
def timeTail (μ : Measure Ω) (T : Ω → ℕ) (n : ℕ) : ℝ := eventProb μ (fun ω => n ≤ T ω)

def collisionError (C : ℝ) (r N : ℕ) : ℝ := 2 * C * (r : ℝ) * (1 + Real.log N) / (N : ℝ)

end

theorem main :
    ∀ (Ω V : Type*) [MeasurableSpace Ω] [MeasurableSpace V] [MeasurableEq V] [DecidableEq V]
      (μ : Measure Ω) [IsFiniteMeasure μ] (path : Ω → ℕ → V)
      (_hm : ∀ n, Measurable (fun ω => path ω n)) (T : Ω → ℕ) (_hT : Measurable T)
      (C : ℝ), 0 ≤ C →
      (∀ i j, eventProb μ (fun ω => path ω i = path ω j) ≤ C / (↑(i.dist j) + 1)) →
      (∀ N, collisionExpectation μ path N ≤ 2 * C * (N : ℝ) * (1 + Real.log N)) ∧
      (∀ N, 0 < N → ∀ r, r ≤ N →
        timeTail μ T N - collisionError C r N ≤
          eventProb μ (fun ω => r ≤ rangeSize (path ω) (T ω)) ∧
        eventProb μ (fun ω => r ≤ rangeSize (path ω) (T ω)) ≤ timeTail μ T r ∧
        eventProb μ (fun ω => rangeSize (path ω) (T ω) = r) ≤
          timeTail μ T r - timeTail μ T N + collisionError C r N) ∧
      ∀ A E : ℝ, 0 ≤ A → 0 ≤ E →
        (∀ r : ℕ, 1 ≤ Real.log r →
          (∀ n : ℕ, r ≤ n → |timeTail μ T n - A / Real.log n| ≤ E / (Real.log n) ^ 2) →
          let L := Real.log r
          |eventProb μ (fun ω => r ≤ rangeSize (path ω) (T ω)) - A / L| ≤
            A * (1 + 3 * Real.log L) / L ^ 2 + (E + 12 * C) / L ^ 2 ∧
          eventProb μ (fun ω => rangeSize (path ω) (T ω) = r) ≤
            A * (1 + 3 * Real.log L) / L ^ 2 + (2 * E + 12 * C) / L ^ 2) ∧
        ((∀ᶠ n : ℕ in atTop, |timeTail μ T n - A / Real.log n| ≤ E / (Real.log n) ^ 2) →
          Tendsto (fun r : ℕ => Real.log r * eventProb μ (fun ω => r ≤ rangeSize (path ω) (T ω)))
            atTop (𝓝 A)) ∧
        ((∀ᵐ ω ∂μ, 0 < T ω) → ∀ r : ℕ, 1 ≤ Real.log (r + 1 : ℕ) →
          (∀ n : ℕ, r + 1 ≤ n → |timeTail μ T n - A / Real.log n| ≤ E / (Real.log n) ^ 2) →
          let L := Real.log (r + 1 : ℕ)
          eventProb μ (fun ω => rangeSize (path ω) (T ω) - 1 = r) ≤
            A * (1 + 3 * Real.log L) / L ^ 2 + (2 * E + 12 * C) / L ^ 2) := by
  sorry

end

end OMA.S_mo_499047
