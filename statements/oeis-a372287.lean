import Mathlib

/-!
# A372287. Collatz convergence and the columns of Karttunen's array
Source: https://oeis.org/A372287
Credit: @hristovassilev

The unaccelerated Collatz map uses one division by two on each even input.
A372283 iterates the odd part of three times the input plus one, starting its
columns at the positive odd numbers. A371092 encodes each entry according to
its column in A257852. The array uses one-based row and column indices.
-/

namespace OMA.S_oeis_a372287

def collatzStep (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else 3*x+1

def oddPart (x : ℕ) : ℕ :=
  if h : 0 < x ∧ x % 2 = 0 then oddPart (x/2) else x
termination_by x
decreasing_by omega

def reduced (x : ℕ) : ℕ := oddPart (3*x+1)

def entry (n k : ℕ) : ℕ := (reduced ((reduced^[n-1]) (2*k-1)) + 5) / 6

def CollatzConjecture : Prop := ∀ x : ℕ, 0 < x → ∃ t : ℕ, (collatzStep^[t]) x = 1

def ColumnCondition : Prop := ∀ k : ℕ, 0 < k → ∃ n : ℕ, 0 < n ∧ entry n k = 1

theorem main : CollatzConjecture ↔ ColumnCondition := by
  sorry

end OMA.S_oeis_a372287
