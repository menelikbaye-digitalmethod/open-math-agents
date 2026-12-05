import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Order.Interval.Finset.Nat

namespace OMA.S_mo_325148

open Finset

def left (n : ℕ) : ℚ :=
  ∑ s ∈ Icc 1 n, ∑ j ∈ Icc (n-s+1) n,
    ((n.choose j : ℚ)^2 * ((n+j).choose n : ℚ) / ((s : ℚ)-n+j)) *
      ((∑ t ∈ Icc 1 n, 1 / ((j : ℚ)+t)) +
        2 * ∑ t ∈ (range (n+1)).erase j, 1 / ((t : ℚ)-j))

def right (n : ℕ) : ℚ :=
  ∑ s ∈ range (n+1), ∑ r ∈ Icc (s+1) n,
    ((n.choose r : ℚ) * (n.choose s : ℚ) * (-1 : ℚ)^(r+s) / ((r : ℚ)-s)) *
      (((n+r).choose n : ℚ) + ((n+s).choose n : ℚ)) *
      ∑ t ∈ Icc (s+1) r, 1 / (t : ℚ)

/-- The harmonic double-sum identity from the source question. -/
theorem main :
    ∀ n : ℕ, 3 ≤ n → left n = right n := by
  sorry

end OMA.S_mo_325148
