import Mathlib

/-!
# OEIS A399306: Lucas-odd numbers (minimal Lucas representation ending in 1 or 1010)

Source: https://oeis.org/A399306
Credit: Sudharsan Rajendiran

A399306 lists the integers whose minimal Lucas representation (A130310) does not end in a 0 which if
removed results in a valid minimal Lucas representation of another integer; equivalently (entry comment),
those whose minimal Lucas representation ends either in 1 or in 1010. The entry notes the similarity with
A094350 (numbers `k` such that A094291(k) is not a square, where
A094291(k) = max of `C(i, j) * C(k-j, k-i)` over `0 ≤ j ≤ i ≤ k`) and conjectures that the terms of this
sequence comprise a subset of the terms of A094350. We state this inclusion.

Conventions: Lucas numbers `L(0) = 2, L(1) = 1, L(i+2) = L(i+1) + L(i)`. A minimal Lucas representation of
`n` is a finite set `S` of indices with `∑_{i ∈ S} L(i) = n`, no two consecutive indices, and not both
`0 ∈ S` and `2 ∈ S` (each `n` has exactly one such representation). In the binary notation of A130310 the
last digit is the coefficient of `L(0)`, the one before it of `L(1)`, and so on, so ending in 1 means
`0 ∈ S`, and ending in 1010 means `3 ∈ S`, `2 ∉ S`, `1 ∈ S`, `0 ∉ S`.
-/

namespace OMA.S_oeis_a399306

/-- The Lucas numbers A000032. -/
def lucas : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | n + 2 => lucas (n + 1) + lucas n

/-- `S` is the minimal Lucas representation of `n`. -/
def IsMinLucasRep (n : ℕ) (S : Finset ℕ) : Prop :=
  ∑ i ∈ S, lucas i = n ∧ (∀ i ∈ S, i + 1 ∉ S) ∧ ¬ (0 ∈ S ∧ 2 ∈ S)

/-- Membership in A399306: the minimal Lucas representation ends in 1 or in 1010. -/
def InA399306 (n : ℕ) : Prop :=
  ∃ S : Finset ℕ, IsMinLucasRep n S ∧ (0 ∈ S ∨ (3 ∈ S ∧ 2 ∉ S ∧ 1 ∈ S ∧ 0 ∉ S))

/-- A094291(k): the maximal value of `C(i, j) * C(k-j, k-i)` for `0 ≤ j ≤ i ≤ k`. -/
def M (k : ℕ) : ℕ :=
  (((Finset.range (k + 1)) ×ˢ (Finset.range (k + 1))).filter fun p : ℕ × ℕ => p.2 ≤ p.1).sup
    fun p => Nat.choose p.1 p.2 * Nat.choose (k - p.2) (k - p.1)

theorem main : ∀ n : ℕ, InA399306 n → ¬ IsSquare (M n) := by
  sorry

end OMA.S_oeis_a399306
