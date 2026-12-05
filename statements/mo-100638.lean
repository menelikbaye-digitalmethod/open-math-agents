import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Population-constrained log objectives in equitable allocation

Source: https://mathoverflow.net/questions/100638

For the maximin weighted-utility certificate on divisible resources, see
Dall'Aglio, *The Dubins–Spanier optimization problem*
(https://doi.org/10.1016/S0377-0427(99)00393-3).

A positive weighted-utility certificate for an allocation transfers to
a log-utility certificate at its population quotas. Each agent's log
weight contributes a term depending only on that agent's quota.
Equality of log objectives occurs precisely when the two allocations
choose the same weighted utility almost everywhere.

Tie regions can prevent the optimizer sets from being equal. On the
unit interval both agents have the continuous positive density 1 + 6x.
Giving the left two thirds to the first agent gives utilities (2, 2),
which is maximin. Giving the right two thirds to the first agent keeps
both population quotas and the optimal log score, with utilities
(10/3, 2/3). Both allocations use contiguous parcels.
-/

namespace OMA.S_mo_100638

open MeasureTheory Set
open scoped BigOperators

def piece {Ω Agent : Type*} (a : Ω → Agent) (i : Agent) : Set Ω :=
  {x | a x = i}

def measurablePieces {Ω Agent : Type*} [MeasurableSpace Ω] (a : Ω → Agent) : Prop :=
  ∀ i, MeasurableSet (piece a i)

noncomputable def population {Ω Agent : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (a : Ω → Agent) (i : Agent) : ℝ :=
  μ.real (piece a i)

noncomputable def logScore {Ω Agent : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (u : Agent → Ω → ℝ) (a : Ω → Agent) : ℝ :=
  ∫ x, Real.log (u (a x) x) ∂μ

noncomputable def resource : Measure ℝ := volume.restrict (Ioc 0 1)

def density (_ : Bool) (x : ℝ) : ℝ := 1 + 6 * x

noncomputable def leftCut (c x : ℝ) : Bool := if x ≤ c then true else false

noncomputable def rightCut (c x : ℝ) : Bool := if x ≤ c then false else true

noncomputable def payoff (a : ℝ → Bool) (i : Bool) : ℝ :=
  ∫ x in piece a i, density i x ∂resource

noncomputable def minimumPayoff (a : ℝ → Bool) : ℝ :=
  min (payoff a true) (payoff a false)

theorem main :
    (∀ {Ω Agent : Type*} [MeasurableSpace Ω] [Fintype Agent]
      (μ : Measure Ω) [IsFiniteMeasure μ] (u : Agent → Ω → ℝ) (weights : Agent → ℝ)
      (a b : Ω → Agent), measurablePieces a → measurablePieces b →
      (∀ i, 0 < weights i) → (∀ᵐ x ∂μ, ∀ i, 0 < u i x) →
      (∀ᵐ x ∂μ, ∀ i, weights i * u i x ≤ weights (a x) * u (a x) x) →
      (∀ i, population μ a i = population μ b i) →
      Integrable (fun x => Real.log (u (a x) x)) μ →
      Integrable (fun x => Real.log (u (b x) x)) μ →
      logScore μ u b ≤ logScore μ u a ∧
        (logScore μ u b = logScore μ u a ↔
          (fun x => weights (b x) * u (b x) x) =ᵐ[μ] (fun x => weights (a x) * u (a x) x))) ∧
    (let a := leftCut (2 / 3)
     let b := rightCut (1 / 3)
     measurablePieces a ∧ measurablePieces b ∧
     (∀ i, Continuous (density i) ∧ ∀ x ∈ Ioc (0 : ℝ) 1, 0 < density i x) ∧
     (∀ i, population resource a i = population resource b i) ∧
     payoff a true = 2 ∧ payoff a false = 2 ∧
     payoff b true = 10 / 3 ∧ payoff b false = 2 / 3 ∧
     (∀ c : ℝ → Bool, measurablePieces c → minimumPayoff c ≤ minimumPayoff a) ∧
     (∀ c : ℝ → Bool, Integrable (fun x => Real.log (density (c x) x)) resource ∧
       logScore resource density c = logScore resource density b) ∧
     minimumPayoff b < minimumPayoff a) := by
  sorry

end OMA.S_mo_100638
