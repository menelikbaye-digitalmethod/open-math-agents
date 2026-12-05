import Mathlib

/-!
# A single-server queue with a returning anti-customer

Source: https://mathoverflow.net/questions/210007
Credit: @strickvl

State 0 is empty with a waiting anti-customer. State 1 is empty while the
anti-customer travels. State k+1 has k customers for k ≥ 1. Independent marks
are sampled with probabilities proportional to the four exponential rates.
A deletion counts either a fresh arrival at state 0 or an anti-customer's
arrival when the server is busy. Total removals also count ordinary completions.
-/

namespace OMA.S_mo_210007

namespace AntiStationary
noncomputable section


structure Balance (lam mu α v : ℝ) (p : ℕ → ℝ) : Prop where
  at_zero : p 0*(v+lam) = p 1*α
  at_one : p 1*(α+lam) = p 0*(v+lam) + p 2*(mu+α)
  interior (k : ℕ) : p (k+2)*(mu+α+lam) = p (k+1)*lam + p (k+3)*(mu+α)

structure Stationary (lam mu α v : ℝ) (p : ℕ → ℝ) : Prop where
  nonneg (k : ℕ) : 0 ≤ p k
  mass : HasSum p 1
  balance : Balance lam mu α v p

noncomputable def rho (lam mu α : ℝ) : ℝ := lam/(mu+α)

noncomputable def theta (lam α v : ℝ) : ℝ := α/(v+lam)

noncomputable def Z (lam mu α v : ℝ) : ℝ := theta lam α v + 1/(1-rho lam mu α)

noncomputable def law (lam mu α v : ℝ) : ℕ → ℝ
  | 0 => theta lam α v / Z lam mu α v
  | k+1 => rho lam mu α ^ k / Z lam mu α v

end
end AntiStationary

namespace AntiFlux
noncomputable section


def busy (p : ℕ → ℝ) := ∑' k : ℕ, p (k+2)

def removed (lam α : ℝ) (p : ℕ → ℝ) := lam*p 0 + α*busy p

def completed (mu : ℝ) (p : ℕ → ℝ) := mu*busy p

def deletionFraction (lam mu α v : ℝ) :=
  α*(mu+α+v)/((mu+α)*(v+α)+mu*lam)

end
end AntiFlux

namespace AntiDynamics
noncomputable section


def scale (lam mu a v : ℝ) := lam+mu+a+v

def waitMove : ℕ → ℕ | 0 => 1 | k+1 => k+1

def serviceMove : ℕ → ℕ | 0 => 0 | 1 => 1 | k+2 => k+1

end
end AntiDynamics

namespace AntiPath
noncomputable section
open Finset AntiDynamics

structure Rates where
  lam : ℝ
  mu : ℝ
  a : ℝ
  v : ℝ

inductive Event | arrival | service | anti | leave deriving DecidableEq

instance : Fintype Event := ⟨{Event.arrival,Event.service,Event.anti,Event.leave}, by intro e; cases e <;> simp⟩

open Event
abbrev Word (N : ℕ) := Fin N → Event

def move (s : ℕ) : Event → ℕ
  | arrival => s+1 | service => serviceMove s | anti => s-1 | leave => waitMove s

def probability (r : Rates) (e : Event) : ℝ :=
  (match e with | arrival => r.lam | service => r.mu | anti => r.a | leave => r.v)/scale r.lam r.mu r.a r.v

def deleted (s : ℕ) : Event → ℝ
  | arrival => if s=0 then 1 else 0 | anti => if 2 ≤ s then 1 else 0 | _ => 0

def removed (s : ℕ) (e : Event) : ℝ :=
  deleted s e + (if e=service ∧ 2 ≤ s then 1 else 0)

def count (c : ℕ → Event → ℝ) : (N : ℕ) → ℕ → Word N → ℝ
  | 0,_,_ => 0
  | N+1,s,w => c s (w 0)+count c N (move s (w 0)) (Fin.tail w)

def endpoint : (N : ℕ) → ℕ → Word N → ℕ
  | 0,s,_ => s
  | N+1,s,w => endpoint N (move s (w 0)) (Fin.tail w)

abbrev deletions := count deleted

abbrev removals := count removed

def weight (r : Rates) {N : ℕ} (w : Word N) : ℝ := ∏ j, probability r (w j)

def expectation (r : Rates) (N : ℕ) (f : Word N → ℝ) : ℝ := ∑ w, weight r w * f w

end
end AntiPath

namespace AntiStream
noncomputable section
open MeasureTheory ProbabilityTheory AntiPath
open scoped ENNReal

instance eventMeasurableSpace : MeasurableSpace Event := ⊤

instance eventDiscrete : DiscreteMeasurableSpace Event := ⟨fun _ => trivial⟩

def atomMeasure (r : Rates) : Measure Event :=
  ∑ e : Event, ENNReal.ofReal (probability r e) • Measure.dirac e

def streamLaw (r : Rates) : Measure (ℕ → Event) :=
  Measure.infinitePi (fun _ : ℕ => atomMeasure r)

structure Positive (r : Rates) : Prop where
  lam : 0 < r.lam
  mu : 0 < r.mu
  a : 0 < r.a
  v : 0 < r.v

def firstEvents (n : ℕ) (ω : ℕ → Event) : Word n := fun i => ω i

end
end AntiStream

open Filter MeasureTheory AntiPath AntiStream
open scoped Topology

theorem main : ∀ (r : Rates), Positive r →
    (∀ p, AntiStationary.Stationary r.lam r.mu r.a r.v p ↔
      r.lam < r.mu+r.a ∧ p=AntiStationary.law r.lam r.mu r.a r.v) ∧
    (∀ p, AntiStationary.Stationary r.lam r.mu r.a r.v p →
      AntiFlux.removed r.lam r.a p + AntiFlux.completed r.mu p = r.lam ∧
      AntiFlux.removed r.lam r.a p / (AntiFlux.removed r.lam r.a p + AntiFlux.completed r.mu p)
        = AntiFlux.deletionFraction r.lam r.mu r.a r.v) ∧
    (∀ s : ℕ, ∀ᵐ ω ∂streamLaw r,
      Tendsto (fun n : ℕ => deletions n s (firstEvents n ω) / removals n s (firstEvents n ω))
        atTop (𝓝 (if r.mu+r.a < r.lam then r.a/(r.mu+r.a)
          else AntiFlux.deletionFraction r.lam r.mu r.a r.v))) ∧
    (r.lam ≤ r.mu+r.a → ∀ N s : ℕ,
      expectation r N (fun w => (deletions N s w -
        AntiFlux.deletionFraction r.lam r.mu r.a r.v * removals N s w)^2) ≤ 21*N+6*(s:ℝ)^2 ∧
      expectation r N (fun w => (removals N s w -
        (N:ℝ)*(r.lam/AntiDynamics.scale r.lam r.mu r.a r.v))^2) ≤ 21*N+6*(s:ℝ)^2) := by
  sorry

end OMA.S_mo_210007
