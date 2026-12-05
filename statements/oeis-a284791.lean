import Mathlib

/-!
# OEIS A284791: positions of 1 in A284789 (the {1001->0}-transform of Thue-Morse)

Source: https://oeis.org/A284791

Credit: @max-otc

Claim: a(n) - a(n-1) is in {1,2,4,5} for n ≥ 2, and a(n)/n tends to 3.
Conventions: offset 1. The Thue-Morse word is t(0), t(1), ... with t(0)=0. Each occurrence of 1001 is replaced by 0.
Occurrences of 1001 in Thue-Morse do not overlap, so the replacement is well defined.
The transformed word is indexed from 1 and a(n) is the position of its n-th 1.
-/

namespace OMA.S_oeis_a284791

/-- Thue-Morse sequence A010060: parity of the binary digit sum. -/
def tm (n : ℕ) : ℕ := (Nat.digits 2 n).sum % 2

/-- An occurrence of 1001 in the Thue-Morse word starts at position i. -/
def inS (i : ℕ) : Prop := tm i = 1 ∧ tm (i+1) = 0 ∧ tm (i+2) = 0 ∧ tm (i+3) = 1

/-- Position i is one of the last three letters of an occurrence of 1001 (these are deleted). -/
def tail (i : ℕ) : Prop := ∃ j, j < i ∧ i ≤ j + 3 ∧ inS j

/-- Position i of Thue-Morse survives in the transformed word. -/
def keep (i : ℕ) : Prop := ¬ tail i

open Classical in
/-- Letter contributed by Thue-Morse position i: 0 if an occurrence of 1001 starts there, else tm i. -/
noncomputable def letter (i : ℕ) : ℕ := if inS i then 0 else tm i

/-- The 0-indexed transformed word (A284789 shifted to start at index 0). -/
noncomputable def bval (k : ℕ) : ℕ := letter (Nat.nth keep k)

/-- A284791 with offset 1: position (1-indexed) of the n-th 1 in the transformed word. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth (fun k => bval k = 1) (n - 1) + 1

theorem main :
    (∀ n : ℕ, 2 ≤ n → ((a n : ℤ) - (a (n-1) : ℤ)) ∈ ({1, 2, 4, 5} : Set ℤ)) ∧
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (n : ℝ)) Filter.atTop (nhds 3) := by
  sorry

end OMA.S_oeis_a284791
