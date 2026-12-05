import Mathlib

/-!
# A191432: Dispersion of ([n*x+1/x]), where x=sqrt(2) and [ ]=floor, by antidiagonals.

Source: https://oeis.org/A191432
Credit: @marcusbuffett

Conjecture in the comments of the entry (John Tyler Rascoe, July 12, 2022): this sequence is related
to the even numbers with odd abundance A088827. Looking at the table format, if the columns
represent the powers of 2 (starting at 2^1) and the rows represent the squares of odd numbers, then
taking the product of a term's row and column gives the n-th term in A088827, where n is the term.
Example: A088827(67) = (7^2) * (2^6) = 3136.

Formalization notes:
* A088827, the even numbers with odd abundance, are the positive even squares and the positive
  doubles of squares, indexed from 1 (`a`).
* The dispersion starts its rows with the increasing positive complement of the floor map
  `step n = floor(n*sqrt 2 + 1/sqrt 2)`; subsequent columns iterate that map (`entry r c`).
  Row and column indices here start at 0, so row r carries the odd square (2r+1)^2 and column c
  carries 2^(c+1).
* The same conjecture is recorded in https://oeis.org/A088827; the definitions below follow the
  merged statement of that entry.
-/

namespace OMA.S_oeis_a191432

def good (x : ℕ) : Prop :=
  ∃ k : ℕ, 0<k ∧ (x=2*k^2 ∨ x=4*k^2)

noncomputable def a (n : ℕ) := Nat.nth good (n-1)

noncomputable def step (n : ℕ) := ⌊(n : ℝ)*Real.sqrt 2+1/Real.sqrt 2⌋₊

def start (n : ℕ) := 0<n ∧ ¬∃ k : ℕ, 0<k ∧ step k=n

noncomputable def entry (r c : ℕ) := step^[c] (Nat.nth start r)

theorem main : ∀ r c : ℕ, a (entry r c)=(2*r+1)^2*2^(c+1) := by
  sorry

end OMA.S_oeis_a191432
