import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-!
# Optimal road-number laws in Number Master

Source: https://mathoverflow.net/questions/449250

In each round the current wealth gains the largest affordable road number. With one
draw it must use that number; with a pair it chooses the better affordable member.
A round with no affordable number loses the game. The initial wealth is one. All
draws come independently from the same Borel probability distribution.

For either game and any horizon, the optimizers can be found on a finite integer
alphabet by maximizing a displayed polynomial with integer coefficients over the
simplex. Its optimal vectors yield genuine globally optimal original laws. A
finite search through rational probability vectors provides an explicit accuracy
guarantee at any chosen denominator.
-/

namespace OMA.S_mo_449250
open Finset
noncomputable section

def simplex {α : Type*} [Fintype α] (p : α → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

def iidYield {α : Type*} [Fintype α] (k : ℕ) (p : α → ℝ) (f : (Fin k → α) → ℝ) : ℝ :=
  ∑ v : Fin k → α, (∏ i, p (v i)) * f v

end
end OMA.S_mo_449250

namespace OMA.S_mo_449250
noncomputable section

/-- Road level i means the positive integer i+1. -/
abbrev Level (N : ℕ) := Fin (2^N)

def denom (N : ℕ) (i : Level N) : ℕ := i.val+1

def roundLevel (N : ℕ) (x : ℝ) : Level N :=
  ⟨min (⌈x⌉₊-1) (2^N-1), by
    have h : 0 < 2^N := by positivity
    exact (min_le_right _ _).trans_lt (by omega)⟩

/-- Choose the larger affordable item, or lose when neither is affordable.
Repeating one item in both slots implements the one-draw rule. -/
def pick {α : Type*} [LinearOrder α] (x a b : α) : Option α :=
  if a ≤ x then if b ≤ x then some (max a b) else some a
  else if b ≤ x then some b else none

/-- The final wealth is the score, with zero on losing. -/
def play : (n : ℕ) → ℝ → (Fin n → ℝ × ℝ) → ℝ
  | 0,x,_ => x
  | n+1,x,v => match pick x (v 0).1 (v 0).2 with
    | none => 0
    | some a => play n (x+a) (fun i => v i.succ)

def firstIndex {n : ℕ} (i : Fin n) : Fin (2*n) := ⟨2*i.val, by omega⟩
def secondIndex {n : ℕ} (i : Fin n) : Fin (2*n) := ⟨2*i.val+1, by omega⟩

def layers (two : Bool) (n : ℕ) (v : Fin (2*n) → ℝ) (i : Fin n) : ℝ × ℝ :=
  (v (firstIndex i), if two then v (secondIndex i) else v (firstIndex i))

def score (two : Bool) (n : ℕ) (v : Fin (2*n) → ℝ) : ℝ := play n 1 (layers two n v)

def discreteScore (two : Bool) (n : ℕ) (v : Fin (2*n) → Level n) : ℝ :=
  score two n (fun i => denom n (v i))

end
end OMA.S_mo_449250

namespace OMA.S_mo_449250
open MeasureTheory Finset
noncomputable section

/-- Expected score of the actual independent draws from one Borel road-number law. -/
def expectedScore (two : Bool) (n : ℕ) (P : Measure ℝ) : ℝ :=
  ∫ v, score two n v ∂Measure.pi (fun _ : Fin (2*n) => P)

/-- A law on the explicitly bounded positive road levels. -/
def roadLaw (n : ℕ) (p : Level n → ℝ) : Measure ℝ :=
  ∑ i, (ENNReal.ofReal (p i)) • Measure.dirac (denom n i : ℝ)

end
end OMA.S_mo_449250

namespace OMA.S_mo_449250
open MeasureTheory Finset
noncomputable section
variable {α : Type*} [Fintype α]

def gridLaw (K : ℕ) (c : α → ℕ) (i : α) : ℝ := (c i : ℝ) / K


def countGrid (α : Type*) [Fintype α] (K : ℕ) :=
  {c : α → Fin (K+1) // ∑ i, (c i).val = K}


def objective (two : Bool) (n : ℕ) (p : Level n → ℝ) : ℝ :=
  iidYield (2*n) p (discreteScore two n)


theorem main : ∀ (two : Bool) (n : ℕ),
    (∃ p : Level n → ℝ, simplex p ∧ IsProbabilityMeasure (roadLaw n p) ∧
      expectedScore two n (roadLaw n p) = objective two n p ∧
      ∀ (P : Measure ℝ), IsProbabilityMeasure P →
        expectedScore two n P ≤ expectedScore two n (roadLaw n p)) ∧
    (∀ p : Level n → ℝ, simplex p →
      ((∀ q, simplex q → objective two n q ≤ objective two n p) ↔
       (∀ (P : Measure ℝ), IsProbabilityMeasure P →
         expectedScore two n P ≤ expectedScore two n (roadLaw n p)))) ∧
    (∀ K : ℕ, 0<K → ∃ c : countGrid (Level n) K,
      (∀ d : countGrid (Level n) K,
        objective two n (gridLaw K (fun i => (d.val i).val)) ≤
        objective two n (gridLaw K (fun i => (c.val i).val))) ∧
      ∀ (P : Measure ℝ), IsProbabilityMeasure P →
        expectedScore two n P ≤ objective two n (gridLaw K (fun i => (c.val i).val)) +
          (2*(n:ℝ))*(2:ℝ)^n*(2:ℝ)^n/K) := by
  sorry

end
end OMA.S_mo_449250
