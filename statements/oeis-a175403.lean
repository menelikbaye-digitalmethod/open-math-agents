import Mathlib

/-!
# OEIS A175403: finiteness conjecture

Source: https://oeis.org/A175403
Credit: @max-otc

Claim: the sequence is finite. Here a(n) is the smallest m that needs exactly n iterations of the map
r ↦ ((D_1^D_2)^D_3)^...^D_k (D_i the decimal digits of r, most significant first) to reach a one-digit number.
Conventions: a(n) exists exactly when some m needs exactly n iterations, so 'the sequence is finite'
is stated as: only finitely many n are the iteration count of some m. The iteration count of m is the
least n such that the n-th iterate is below 10 (0 for one-digit m).
Not stated here: the remark about a(4) being the last term, which depends on unproven assumptions.
-/

namespace OMA.S_oeis_a175403

/-- Left-fold power tower of a list of digits: ((d1^d2)^d3)^... -/
def foldPow : List ℕ → ℕ
  | [] => 0
  | d :: ds => ds.foldl (fun acc x => acc ^ x) d

/-- One step of the map: digits taken most significant first, powers associated to the left. -/
def step (r : ℕ) : ℕ := foldPow (Nat.digits 10 r).reverse

/-- `Needs m n`: m reaches a one-digit number after exactly n iterations of `step`. -/
def Needs (m n : ℕ) : Prop :=
  (step^[n] m < 10) ∧ ∀ j < n, 10 ≤ step^[j] m

/-- The sequence A175403 has only finitely many terms. -/
theorem main : Set.Finite {n : ℕ | ∃ m : ℕ, Needs m n} := by
  sorry

end OMA.S_oeis_a175403
