import Mathlib

/-!
# The dispersion formula for OEIS A088827

The positive even squares and the positive doubles of squares are indexed
from 1. The dispersion in A191432 starts its rows with the increasing
positive complement of the floor map. Subsequent columns iterate that
map. Row and column indices here start at 0.

Conjectured by John Tyler Rascoe, July 12, 2022.
Sources: https://oeis.org/A088827 and https://oeis.org/A191432.
-/

namespace OMA.S_oeis_a088827

def good (x : ℕ) : Prop :=
  ∃ k : ℕ, 0<k ∧ (x=2*k^2 ∨ x=4*k^2)

noncomputable def a (n : ℕ) := Nat.nth good (n-1)

noncomputable def step (n : ℕ) := ⌊(n : ℝ)*Real.sqrt 2+1/Real.sqrt 2⌋₊

def start (n : ℕ) := 0<n ∧ ¬∃ k : ℕ, 0<k ∧ step k=n

noncomputable def entry (r c : ℕ) := step^[c] (Nat.nth start r)

theorem main : ∀ r c : ℕ, a (entry r c)=(2*r+1)^2*2^(c+1) := by
  sorry

end OMA.S_oeis_a088827
