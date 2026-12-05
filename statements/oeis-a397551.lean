import Mathlib

/-!
# Primitive supports and repeated Pascal subset sums (OEIS A397551)

Sources: https://oeis.org/A397551 and https://oeis.org/A397559.
Felix Huber conjectures that the number of distinct repeated sums in the
first half of row n equals the sum of 2^(number of free indices) over
primitive supports. Following A397559, minimality is by inclusion among
all nonempty balanced supports of the same row.
-/

namespace OMA.S_oeis_a397551

open Finset

def weightSum (weight : ℕ → ℕ) (s : Finset ℕ) : ℕ := ∑ i ∈ s, weight i

def signedWeight (weight : ℕ → ℕ) (a b : Finset ℕ) : ℤ :=
  (weightSum weight a : ℤ) - weightSum weight b

def subsets (k : ℕ) : Finset (Finset ℕ) := (range k).powerset

def representations (weight : ℕ → ℕ) (k s : ℕ) : Finset (Finset ℕ) :=
  (subsets k).filter (fun a => weightSum weight a=s)

def repeatedValues (weight : ℕ → ℕ) (k : ℕ) : Finset ℕ :=
  ((subsets k).image (weightSum weight)).filter (fun s => 1 < (representations weight k s).card)

noncomputable def balancedSupports (weight : ℕ → ℕ) (k : ℕ) : Finset (Finset ℕ) := by
  classical
  exact (subsets k).filter fun s => ∃ a b : Finset ℕ,
    a ∪ b=s ∧ a≠b ∧ Disjoint a b ∧ signedWeight weight a b=0

def minimalSupports (supports : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  supports.filter (fun s => (supports.filter (fun t => t ⊂ s)).card=0)

def weightedSupports (k : ℕ) (supports : Finset (Finset ℕ)) : ℕ :=
  ∑ s ∈ minimalSupports supports, 2^(k-s.card)

def halfSize (n : ℕ) : ℕ := (n-1)/2+1

def a (n : ℕ) : ℕ := (repeatedValues (n.choose ·) (halfSize n)).card

noncomputable def primitiveWeight (n : ℕ) : ℕ :=
  weightedSupports (halfSize n) (balancedSupports (n.choose ·) (halfSize n))

theorem main : ∀ n : ℕ, 0 < n → a n=primitiveWeight n := by
  sorry

end OMA.S_oeis_a397551
