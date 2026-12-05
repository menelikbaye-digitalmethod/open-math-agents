import Mathlib

/-!
# A397740: Partial sums of the city-building sequence

Source: https://oeis.org/A397740
-- Credit: @julianibarz

Statement:
Conjecture: limsup_{n->oo} a(n)/n <= 3.

Conventions:
- Both A397740 and A400000 have offset 1. The list cityPrefix n contains
  A400000(1), ..., A400000(n), and a n is its sum; a 0 is the empty sum.
- A400000 chooses the least nonnegative integer height h that sees exactly h
  earlier buildings. Every intervening top must lie on or below the joining
  line, so collinear tops are visible. See https://oeis.org/A400000.
- Internal list positions start at 0; translating all positions by 1 leaves
  visibility unchanged. The inequality below clears a positive denominator.
- Searching heights 0 through the number of earlier buildings is exhaustive:
  a height equal to its visible count cannot exceed that number. The source
  proves that a suitable height always exists; getD 0 only totalizes the search.
- Ratios use real division, then are embedded in the extended reals to take
  limsup along the natural numbers at infinity, including a possible infinity.
-/

namespace OMA.S_oeis_a397740

def visibleCount (buildings : List ℕ) (h : ℕ) : ℕ :=
  ((Finset.range buildings.length).filter fun i =>
    ∀ k ∈ Finset.Ioo i buildings.length,
      (buildings.length - i) * buildings[k]! ≤
        (buildings.length - k) * buildings[i]! + (k - i) * h).card

def nextHeight (buildings : List ℕ) : ℕ :=
  ((List.range (buildings.length + 1)).find?
    fun h => decide (visibleCount buildings h = h)).getD 0

def cityPrefix : ℕ → List ℕ
  | 0 => []
  | n + 1 => let buildings := cityPrefix n
             buildings ++ [nextHeight buildings]

def a (n : ℕ) : ℕ := (cityPrefix n).sum

theorem main :
    Filter.limsup (fun n : ℕ => (((a n : ℝ) / (n : ℝ)) : EReal))
      Filter.atTop ≤ (3 : EReal) := by
  sorry

end OMA.S_oeis_a397740
