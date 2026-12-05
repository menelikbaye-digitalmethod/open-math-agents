import Mathlib

/-!
# J. Lowell's density conjecture for OEIS A240911

The sequence begins with 1 at index 1. From a positive term x, let q be
the least integer at least two that does not divide x. The next term is
the least multiple of q strictly greater than x. Below every cutoff, the
number of missing positive integers never exceeds the number of sequence
members. We include Charles R. Greathouse IV’s indexed form a(n) < 2n.
The value at index zero only completes the Lean function.

Source: https://oeis.org/A240911. Credit: J. Lowell (sequence and conjecture),
Charles R. Greathouse IV (indexed formulation and PARI code), Charlie Neder
(earlier heuristic for the mean first difference), Robert Leshner
(@rleshner, formalization).
-/

namespace OMA.S_oeis_a240911

def leastNondivisor (x : ℕ) : ℕ :=
  if hx : 0 < x then
    Nat.find (show ∃ q : ℕ, 2 ≤ q ∧ ¬ q ∣ x from
      ⟨x+1, by omega, Nat.not_dvd_of_pos_of_lt hx (Nat.lt_succ_self _)⟩)
  else 2

def nextTerm (x : ℕ) : ℕ := (x / leastNondivisor x + 1) * leastNondivisor x

def a : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n+2 => nextTerm (a (n+1))

/-- Sequence members below an exclusive cutoff, using the original positive indexing. -/
noncomputable def membersBelow (N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ico 1 N).filter (fun x => ∃ i : ℕ, 0 < i ∧ a i = x)

theorem main :
    (∀ N : ℕ, ((Finset.Ico 1 N) \ membersBelow N).card ≤ (membersBelow N).card) ∧
    (∀ n : ℕ, 0 < n → a n < 2*n) := by sorry

end OMA.S_oeis_a240911
