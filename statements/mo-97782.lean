import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators

/-!
# First-return winding probabilities on a square lattice torus

Source: https://mathoverflow.net/questions/97782

A simple walk starts at the origin on the square torus of side L. Each directed step
has probability 1/4. Lift those steps to the integer plane. The positive-time return
to the torus origin occurs upon first reaching an L-lattice point after the initial
step. Returning at L*w is precisely winding vector w, including the contractible
case w = (0,0). A finite four-neighbor recursion gives its probability to any
prescribed accuracy, with an explicit geometric truncation bound.
-/

namespace OMA.S_mo_97782
open Finset
noncomputable section

abbrev Site := ℤ × ℤ
abbrev Move := Fin 4

def advance (z : Site) (d : Move) : Site :=
  if d = 0 then (z.1+1,z.2) else if d = 1 then (z.1-1,z.2)
  else if d = 2 then (z.1,z.2+1) else (z.1,z.2-1)

def trap (L : ℕ) (z : Site) : Prop := (L : ℤ) ∣ z.1 ∧ (L : ℤ) ∣ z.2

instance (L : ℕ) (z : Site) : Decidable (trap L z) := by unfold trap; infer_instance

def target (L : ℕ) (w : Site) : Site := ((L:ℤ)*w.1,(L:ℤ)*w.2)

def payout (h z : Site) : ℝ := if z=h then 1 else 0

/-- Indicator that the first L-lattice point hit by this finite path equals h. -/
def pathHit (L : ℕ) (h : Site) : (k : ℕ) → Site → (Fin k → Move) → ℝ
  | 0,z,_ => if trap L z then payout h z else 0
  | k+1,z,v => if trap L z then payout h z else pathHit L h k (advance z (v 0)) (fun i => v i.succ)

/-- All directed step words of a given length have equal weight under the simple random walk. -/
def wordMean (n : ℕ) (f : (Fin n → Move) → ℝ) : ℝ := (∑ v, f v) / 4^n

/-- The initial step is forced before testing for return. The supremum takes the union
of the increasing finite-time events. The lifted endpoint L*w has winding vector w. -/
def windingProbability (L : ℕ) (w : Site) : ℝ :=
  ⨆ k : ℕ, wordMean (k+1) (fun v => pathHit L (target L w) k (advance (0,0) (v 0)) (fun i => v i.succ))

def average (f : Site → ℝ) (z : Site) : ℝ := (∑ d : Move, f (advance z d)) / 4

/-- Backward four-neighbor recursion, started from the first directed step. -/
def value (L : ℕ) (h : Site) : ℕ → Site → ℝ
  | 0,z => if trap L z then payout h z else 0
  | k+1,z => if trap L z then payout h z else average (value L h k) z


/-- Certified probabilities of any prescribed winding at the first positive-time
return to the origin, including the probability of a contractible loop. -/
theorem main : ∀ (L : ℕ), 0 < L → ∀ (w : Site) (j : ℕ),
    average (value L (target L w) (j * (2*L))) (0,0) ≤ windingProbability L w ∧
    windingProbability L w ≤ average (value L (target L w) (j * (2*L))) (0,0) +
      (1 - (1/4 : ℝ)^(2*L))^j := by
  sorry

end
end OMA.S_mo_97782
