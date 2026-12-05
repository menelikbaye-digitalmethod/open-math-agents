import Mathlib

/-!
# A372288. Eventual ones in the Jacobsthal-digit array
Source: https://oeis.org/A372288
Credit: @hristovassilev

A372282 starts its columns at the positive odd numbers and iterates A371094,
which replaces each trailing zero in the binary expansion of 3x+1 by 01.
A265745 counts the summands in a greedy decomposition into positive Jacobsthal
numbers. The relation below records each greedy choice, including repeated
summands. Row and column indices start at one.
-/

namespace OMA.S_oeis_a372288

def collatzStep (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else 3*x+1

/-- Replace each trailing zero in the binary expansion of m by the pair 01. -/
def expandBits (m : ℕ) : ℕ :=
  if h : 0 < m ∧ m % 2 = 0 then 4 * expandBits (m/2) + 1 else m
termination_by m
decreasing_by omega

def inflated (x : ℕ) : ℕ := expandBits (3*x+1)

def jacobsthal : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n+2 => jacobsthal (n+1) + 2 * jacobsthal n

/-- A265745 expressed by the number of terms in its greedy sum. Each step
chooses the greatest positive Jacobsthal number at most the remaining input. -/
inductive GreedyCount : ℕ → ℕ → Prop where
  | zero : GreedyCount 0 0
  | add {j rem cnt : ℕ} (positive : 0 < jacobsthal j)
      (largest : ∀ i, jacobsthal i ≤ jacobsthal j + rem → jacobsthal i ≤ jacobsthal j)
      (rest : GreedyCount rem cnt) : GreedyCount (jacobsthal j + rem) (cnt + 1)

def CollatzConjecture : Prop := ∀ x : ℕ, 0 < x → ∃ t : ℕ, (collatzStep^[t]) x = 1

def ColumnCondition : Prop := ∀ k : ℕ, 0 < k → ∃ N : ℕ, 1 < N ∧ ∀ n : ℕ, N ≤ n →
  GreedyCount ((inflated^[n-1]) (2*k-1)) 1

theorem main : CollatzConjecture ↔ ColumnCondition := by
  sorry

end OMA.S_oeis_a372288
