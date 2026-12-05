import Mathlib

/-!
# A167809: admissible bases in the postage stamp problem for n denominations and h = 2 stamps

Source: https://oeis.org/A167809
Credit: @marcusbuffett

A basis 1 = b_1 < b_2 < ... < b_n is admissible if every value 1 <= x <= b_n is a sum of at most
two (not necessarily distinct) elements of the basis. a(n) is the number of admissible bases with
n elements. Conjecture (Michael Chu, May 16 2022, from the entry): a(n) >= A000108(n), the n-th
Catalan number.

Formalization notes:
* A basis is a finite set `B` of positive integers containing `1`; `B.sup id` is its largest
  element `b_n`, and the condition is checked for every `x` in `[1, b_n]`.
* An admissible basis has `b_(i+1) <= 2 b_i + 1` (the value `b_(i+1) - 1` is a sum of two smaller
  elements), so `b_n <= 2^n - 1`; counting the subsets of `[1, 2^n]` therefore counts all of them.
* Controls (computed): a(1..7) = 1, 2, 5, 17, 65, 292, 1434, as in the entry.
-/

namespace OMA.S_oeis_a167809

/-- `B` is an admissible basis for two stamps. -/
def Admissible (B : Finset ℕ) : Prop :=
  1 ∈ B ∧ ∀ x ∈ Finset.Icc 1 (B.sup id), x ∈ B ∨ ∃ u ∈ B, ∃ v ∈ B, u + v = x

instance (B : Finset ℕ) : Decidable (Admissible B) := by
  unfold Admissible; infer_instance

/-- A167809(n): the number of admissible bases with `n` denominations. -/
def a (n : ℕ) : ℕ :=
  ((Finset.Icc 1 (2 ^ n)).powerset.filter (fun B => B.card = n ∧ Admissible B)).card

/-- Chu's conjecture: `a(n) ≥ C_n`. -/
theorem main : ∀ n : ℕ, 1 ≤ n → catalan n ≤ a n := by
  sorry

end OMA.S_oeis_a167809
