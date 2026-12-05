import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Exceptional first vacations with a server monitoring window

Source: https://mathoverflow.net/questions/96878/modelling-a-gi-g-1-queue-with-exceptional-first-vacation-and-multiple-vacations

A busy period is followed by an exceptional first vacation. When the server
returns to an empty queue it waits for a fixed observation window before
taking an ordinary repeat vacation. An arrival in that window starts service.

The pathwise recursion handles any residual first-arrival time and any
sequence of vacation lengths. The Poisson specialization computes the
one-phase generating function and exponential integrals, the geometric
aggregation of the phases, and the algebra of the regenerative waiting-time
formula when the workload balance holds. The final comparison demonstrates
that longer observation can increase the stationary delay contribution of
vacations. The full steady-state GI/G/1 distribution is a separate question.
-/

namespace OMA.S_mo_96878

noncomputable section

open MeasureTheory

/-- Time from an empty-system epoch to the next service commencement given a
residual time to first arrival, a post-vacation observation window, and the
ordered vacation lengths. The first entry may follow a different law. When
the list expires the server remains available. -/
def firstService (h : ℝ) : List ℝ → ℝ → ℝ
  | [], r => r
  | v :: remaining, r =>
      if r ≤ v+h then max r v
      else v+h + firstService h remaining (r-(v+h))

def miss (rate h v : ℝ) : ℝ := Real.exp (-rate*(v+h))
def noArrival (rate v : ℝ) : ℝ := Real.exp (-rate*v)

def phasePgf (rate h v z : ℝ) : ℝ :=
  Real.exp (-rate*v*(1-z)) - noArrival rate v + (noArrival rate v - miss rate h v)*z

def phaseIdle (rate h v : ℝ) : ℝ := v + (noArrival rate v - miss rate h v)/rate

def phaseWait (rate v : ℝ) : ℝ := v - (1 - noArrival rate v)/rate

def meanFor {V : Type*} [Fintype V] (p : V → ℝ) (f : V → ℝ) : ℝ :=
  ∑ v, p v * f v

def repeatReward (a b : ℝ) : ℝ := ∑' n : ℕ, b^n*a

def departureCycle (firstReward firstMiss againReward againMiss : ℝ) : ℝ :=
  firstReward + firstMiss * repeatReward againReward againMiss

/-- The vacation contribution after eliminating the probability of another
round from the expected idle length and the sum of squared vacation lengths. -/
def penalty (rate firstMean firstSecond regularMean regularSecond firstQuiet regularQuiet y : ℝ) : ℝ :=
  (firstSecond * (1-y*regularQuiet) + y*firstQuiet*regularSecond) /
    (2 * (firstMean * (1-y*regularQuiet) + firstQuiet * (y*regularMean + (1-y)/rate)))

theorem main :
    (∀ (h r : ℝ) (vacations : List ℝ), r ≤ firstService h vacations r) ∧
    (∀ (h r : ℝ) (vacations after : List ℝ), 0 < r →
      r ≤ (vacations.map (fun v => v+h)).sum →
      firstService h (vacations ++ after) r = firstService h vacations r) ∧
    (∀ (h r B : ℝ) (vacations : List ℝ), 0 ≤ r → 0 ≤ B →
      (∀ v ∈ vacations, v ≤ B) → firstService h vacations r - r ≤ B) ∧
    (∀ (a z : ℝ), (∑' n : ℕ, Real.exp (-a) * (a^n/(n.factorial : ℝ)) * z^n) =
      Real.exp (-a*(1-z))) ∧
    (∀ (rate v : ℝ), 0 < rate →
      (∫ r in (0:ℝ)..v, (v-r)*(rate*Real.exp (-rate*r))) = phaseWait rate v) ∧
    (∀ (rate h v : ℝ), 0 < rate →
      v + (∫ t in v..(v+h), Real.exp (-rate*t)) = phaseIdle rate h v) ∧
    (∀ (a₀ b₀ a b : ℝ), 0 ≤ b → b < 1 →
      departureCycle a₀ b₀ a b = a₀ + b₀*a/(1-b)) ∧
    (∀ {F R : Type*} [Fintype F] [Fintype R],
      ∀ (p₀ : F → ℝ) (p : R → ℝ) (v₀ : F → ℝ) (v : R → ℝ),
      (∑ f, p₀ f = 1) → (∑ r, p r = 1) → ∀ (rate h : ℝ),
      0 ≤ meanFor p (fun r => miss rate h (v r)) →
      meanFor p (fun r => miss rate h (v r)) < 1 →
      departureCycle (meanFor p₀ (fun f => phasePgf rate h (v₀ f) 1))
        (meanFor p₀ (fun f => miss rate h (v₀ f)))
        (meanFor p (fun r => phasePgf rate h (v r) 1))
        (meanFor p (fun r => miss rate h (v r))) = 1) ∧
    (∀ (rate serviceSecond load idle cycle squaredVacation workload wait : ℝ),
      load < 1 → 0 < idle → cycle = idle/(1-load) →
      (1-load)*workload = rate*serviceSecond/2 + load*squaredVacation/(2*cycle) →
      wait = workload + squaredVacation/(2*cycle) →
      wait = rate*serviceSecond/(2*(1-load)) + squaredVacation/(2*idle)) ∧
    (∀ (rate firstMean firstSecond regularMean regularSecond firstQuiet regularQuiet y : ℝ),
      0 ≤ y*regularQuiet → y*regularQuiet < 1 → 0 < rate →
      departureCycle firstSecond (y*firstQuiet) regularSecond (y*regularQuiet) /
        (2 * departureCycle (firstMean + firstQuiet*(1-y)/rate) (y*firstQuiet)
          (regularMean + regularQuiet*(1-y)/rate) (y*regularQuiet)) =
      penalty rate firstMean firstSecond regularMean regularSecond firstQuiet regularQuiet y) ∧
    (∀ (n₀ n₁ d₀ d₁ x y : ℝ), 0 < d₀+d₁*x → 0 < d₀+d₁*y →
      ((n₀+n₁*x)/(d₀+d₁*x) < (n₀+n₁*y)/(d₀+d₁*y) ↔ 0 < (y-x)*(n₁*d₀-n₀*d₁))) ∧
    (∀ h₁ h₂ : ℝ, 0 ≤ h₁ → h₁ < h₂ →
      penalty 1 10 100 1 1 (Real.exp (-10)) (Real.exp (-1)) (Real.exp (-h₁)) <
        penalty 1 10 100 1 1 (Real.exp (-10)) (Real.exp (-1)) (Real.exp (-h₂))) := by
  sorry

end

end OMA.S_mo_96878
