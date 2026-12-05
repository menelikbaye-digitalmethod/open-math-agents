import Mathlib

/-!
# Gregory L. Simay's eventual excess conjecture for A008642

For an odd partition of n, its small parts up to 2k+1 are an unordered
multiset. The large parts form an ordered list. Thus each odd partition
contributes one object for each distinct permutation of its large parts.
Simay explicitly illustrates this convention in A090764 and A275592.

A000009 counts partitions into distinct parts. The target A008642, indexed
from zero, consists of quarter-squares repeated. We use the formula
⌊(n+4)/4⌋⌊(n+6)/4⌋ given by Ridouane Oudra. In the assertion as k tends to
infinity the excess index h = n−4k−8 is held fixed, so n = 4k+8+h.

Sources: https://oeis.org/A008642, https://oeis.org/A000009,
https://oeis.org/A090764, https://oeis.org/A275592.
Credit: Gregory L. Simay (conjecture), N. J. A. Sloane (A008642),
Robert Leshner (@rleshner, formalization).
-/

namespace OMA.S_oeis_a008642

def repeatedQuarter (h : ℕ) := ((h+4)/4)*((h+6)/4)

def largeParts {n : ℕ} (k : ℕ) (p : n.Partition) : Multiset ℕ :=
  p.parts.filter fun x => 2*k+1 < x

def orders (m : Multiset ℕ) : ℕ :=
  (m.sort (· ≤ ·)).permutations'.toFinset.card

noncomputable def restrictedCount (k n : ℕ) : ℕ :=
  ∑ p ∈ Nat.Partition.odds n, orders (largeParts k p)

noncomputable def strictCount (n : ℕ) := (Nat.Partition.distincts n).card

theorem main : ∀ h : ℕ, ∃ K : ℕ, ∀ k ≥ K,
    restrictedCount k (4*k+8+h) - strictCount (4*k+8+h) = repeatedQuarter h := by sorry

end OMA.S_oeis_a008642
