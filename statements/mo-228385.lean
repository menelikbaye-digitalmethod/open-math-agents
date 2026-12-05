import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Order statistics of a finite Markov sample path

Source: https://mathoverflow.net/questions/228385
Credit: Abhishek Halder (original problem), @davidNbreslauer (formalization).

The common path has n observations and arbitrary initial law p and transition
matrix P. States, ranks and marked times are zero based. Sorting is ascending
and retains the multiplicities of all observations. The marked probability
compares values, so all ties for the specified order statistic count.
-/

namespace OMA.S_mo_228385
open Finset
noncomputable section

/-- Probability of a whole observed word, starting at distribution p. -/
def weight {m : ℕ} (P : Fin m → Fin m → ℝ) :
    (n : ℕ) → (Fin m → ℝ) → (Fin n → Fin m) → ℝ
  | 0, _, _ => 1
  | n+1, p, w => p (w 0) * weight P n (P (w 0)) (Fin.tail w)

/-- Number of observations falling in C. -/
def visits {m n : ℕ} (C : Fin m → Bool) (w : Fin n → Fin m) : ℕ :=
  ∑ i, if C (w i) then 1 else 0

/-- Dynamic program for at least r visits to C, with optional observed-state
restrictions B at individual times. -/
def threshold {m : ℕ} (P : Fin m → Fin m → ℝ) (C : Fin m → Bool) :
    (n : ℕ) → (Fin m → ℝ) → (Fin n → Fin m → Bool) → ℕ → ℝ
  | 0, _, _, r => if r=0 then 1 else 0
  | n+1, p, B, r => ∑ x, if B 0 x then
      p x * threshold P C n (P x) (Fin.tail B) (r - (if C x then 1 else 0)) else 0

/-- Finite probability of an event of the observed path. -/
def pathProb {m n : ℕ} (p : Fin m → ℝ) (P : Fin m → Fin m → ℝ)
    (E : (Fin n → Fin m) → Prop) [DecidablePred E] : ℝ :=
  ∑ w, if E w then weight P n p w else 0

end
end OMA.S_mo_228385

namespace OMA.S_mo_228385
open Finset
noncomputable section
/-- The j-th observation after sorting the actual observations, in ascending order. -/
def kth {m n : ℕ} (w : Fin n → Fin m) (j : Fin n) : Fin m := w (Tuple.sort w j)

/-- Difference of inclusive and strict threshold counts, with the specified
time-dependent observation mask. Rank j is zero based. -/
def rankMass {m n : ℕ} (p : Fin m → ℝ) (P : Fin m → Fin m → ℝ)
    (B : Fin n → Fin m → Bool) (j : Fin n) (i : Fin m) : ℝ :=
  threshold P (fun x => decide (x≤i)) n p B (j.val+1) -
    threshold P (fun x => decide (x<i)) n p B (j.val+1)

/-- Keep precisely those paths whose observation at time t is i. -/
def atState {m n : ℕ} (t : Fin n) (i : Fin m) (s : Fin n) (x : Fin m) : Bool :=
  decide (s≠t ∨ x=i)


theorem main : ∀ (m n : ℕ) (p : Fin m → ℝ) (P : Fin m → Fin m → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x=1)
    (hP : ∀ x y, 0 ≤ P x y) (hP1 : ∀ x, ∑ y, P x y=1) (j t : Fin n),
    (∀ w : Fin n → Fin m, 0 ≤ weight P n p w) ∧
    (∑ w : Fin n → Fin m, weight P n p w)=1 ∧
    (∀ i : Fin m, pathProb p P (fun w => kth w j=i) =
      rankMass p P (fun _ _ => true) j i) ∧
    (pathProb p P (fun w => w t=kth w j) =
      ∑ i : Fin m, rankMass p P (atState t i) j i) := by
  sorry

end
end OMA.S_mo_228385
