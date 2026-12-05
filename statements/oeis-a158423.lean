import Mathlib

/-!
# A158423: Number of permutations of 1..n containing the relative rank sequence { 23145 } at any spacing.

Source: https://oeis.org/A158423
Credit: @ivillar

Status: known result (Doron Zeilberger and Yonah Biers-Ariel, Feb 26 2019, as recorded in
A116485: 23145 and 31245 are inverse patterns).

Conjecture (Benedict W. J. Irwin, Mar 15 2016), in the formula section of A158423:
a(n) + A116485(n) = n!.

Conventions:
* a(n) = A158423(n) counts the permutations of {1, ..., n} containing the pattern 23145, i.e.
  having a subsequence (at any spacing) order-isomorphic to 2, 3, 1, 4, 5. Offset 5
  (data: 1, 26, 459, 7034, ...), so the conjecture is stated for n ≥ 5.
* A116485(n) counts the permutations of {1, ..., n} avoiding the pattern 12453
  (data: 1, 1, 2, 6, 24, 119, 694, ...).
* Permutations of `Fin n` and of `Fin 5` are used, so values are 0-based: 23145 is
  ![1, 2, 0, 3, 4] and 12453 is ![0, 1, 3, 4, 2]. An order embedding `Fin 5 ↪o Fin n` is a choice
  of positions `i_1 < ... < i_5`.
-/

namespace OMA.S_oeis_a158423

open Equiv Finset

/-- `π` contains the pattern `σ`: some positions `f 0 < ... < f (k-1)` carry values of `π` in the
same relative order as `σ`. -/
def Contains {n k : ℕ} (π : Perm (Fin n)) (σ : Perm (Fin k)) : Prop :=
  ∃ f : Fin k ↪o Fin n, ∀ i j, π (f i) < π (f j) ↔ σ i < σ j

/-- The pattern 23145. -/
def pat23145 : Perm (Fin 5) where
  toFun := ![1, 2, 0, 3, 4]
  invFun := ![2, 0, 1, 3, 4]
  left_inv := by decide
  right_inv := by decide

/-- The pattern 12453. -/
def pat12453 : Perm (Fin 5) where
  toFun := ![0, 1, 3, 4, 2]
  invFun := ![0, 1, 4, 2, 3]
  left_inv := by decide
  right_inv := by decide

open Classical in
/-- A158423: the number of permutations of `Fin n` containing 23145. -/
noncomputable def a (n : ℕ) : ℕ :=
  (univ.filter fun π : Perm (Fin n) => Contains π pat23145).card

open Classical in
/-- A116485: the number of permutations of `Fin n` avoiding 12453. -/
noncomputable def b (n : ℕ) : ℕ :=
  (univ.filter fun π : Perm (Fin n) => ¬ Contains π pat12453).card

/-- Irwin's conjecture: `a(n) + A116485(n) = n!` for `n ≥ 5` (the range of A158423). -/
theorem main : ∀ n : ℕ, 5 ≤ n → a n + b n = n.factorial := by
  sorry

end OMA.S_oeis_a158423
