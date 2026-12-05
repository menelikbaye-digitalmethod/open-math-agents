import Mathlib

/-!
# A073942: Indices of unit gaps in the Klarner-Rado sequence.

Source: https://oeis.org/A073942
Credit: @jsnider3

Benoit Cloitre, Nov 20 2002:
Conjecture : a(n) is asymptotic to c*n where c is around 3.8...

Conventions:
* A002977 lists in increasing order the closure of 1 under m ↦ 2m+1 and
  m ↦ 3m+1. After j terms have been emitted, the least pending value is
  the next term. Equal values from different parents occur just once.
* Both OEIS sequences start at 1. A073942 lists indices k ≥ 2 of the
  upper endpoint of a unit gap. Index 3 is the first, since 4 follows 3.
  The zero-based rank used by Nat.nth is one less than the OEIS index.
* The ratio and limit are real. We interpret the approximate value
  `around 3.8...` by the indicated leading digits, 3.8 ≤ c < 3.9.
-/

namespace OMA.S_oeis_a073942

def pending : ℕ → Finset ℕ
  | 0 => {1}
  | j + 1 =>
    let s := pending j
    let m := s.min.getD 0
    insert (2 * m + 1) (insert (3 * m + 1) (s.erase m))

def klarnerRado (k : ℕ) : ℕ := (pending (k - 1)).min.getD 0

def unitGap (k : ℕ) : Prop := 2 ≤ k ∧ klarnerRado k = klarnerRado (k - 1) + 1

noncomputable def a (n : ℕ) : ℕ := Nat.nth unitGap (n - 1)

theorem main :
    ∃ c : ℝ, 3.8 ≤ c ∧ c < 3.9 ∧
      Filter.Tendsto (fun n : ℕ => (a n : ℝ) / n) Filter.atTop (nhds c) := by
  sorry

end OMA.S_oeis_a073942
