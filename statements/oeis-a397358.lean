import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Order.Lattice.Nat

/-!
# A397358: the inverse of A400792 has no -1 terms

Source: https://oeis.org/A397358
Credit: @marcusbuffett

A397358(n) (offset 1) is the unique k >= 1 such that A400792(k) = n, or -1 if no such k exists.
The entry's comment: "A400792 is conjectured to be a permutation of the positive integers, so
there should not be any -1 terms." `main` states that every positive integer n is A400792(k) for
exactly one k >= 1, i.e. that every term of A397358 is a positive integer.

The definition of A400792 follows its entry https://oeis.org/A400792 (Paolo Xausa and Michael
De Vlieger) and the formalization of that entry: the first term is 1 and each subsequent term is
the least unused positive integer whose number of smaller coprime predecessors exceeds its number
of larger noncoprime predecessors by exactly one. `a` below is indexed from zero, and
`A400792 k = a (k - 1)` restores the entry's offset 1.
-/

namespace OMA.S_oeis_a397358

def good (s : Finset ℕ) (k : ℕ) : ℕ :=
  (s.filter fun x => x < k ∧ Nat.Coprime x k).card

def bad (s : Finset ℕ) (k : ℕ) : ℕ :=
  (s.filter fun x => k < x ∧ ¬ Nat.Coprime x k).card

def eligible (s : Finset ℕ) (k : ℕ) : Prop :=
  0 < k ∧ k ∉ s ∧ good s k = bad s k + 1

noncomputable def pick (s : Finset ℕ) : ℕ := sInf {k | eligible s k}

noncomputable def seen : ℕ → Finset ℕ
  | 0 => {1}
  | t + 1 => insert (pick (seen t)) (seen t)

noncomputable def a : ℕ → ℕ
  | 0 => 1
  | t + 1 => pick (seen t)

/-- A400792(k) with the entry's offset 1: `a` above is indexed from zero. -/
noncomputable def A400792 (k : ℕ) : ℕ := a (k - 1)

/-- The comment's claim on A397358: there are no -1 terms, that is, every positive integer n
is A400792(k) for exactly one k >= 1. -/
theorem main : ∀ n : ℕ, 0 < n → ∃! k : ℕ, 1 ≤ k ∧ A400792 k = n := by
  sorry

end OMA.S_oeis_a397358
