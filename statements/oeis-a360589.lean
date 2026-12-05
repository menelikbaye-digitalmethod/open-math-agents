import Mathlib

/-!
# OEIS A360589: records of A355432

Source: https://oeis.org/A360589
Credit: Sudharsan Rajendiran

A360589 lists the numbers `k` that set records in A355432, where A355432(n) is the number of
`k < n` with `rad(k) = rad(n)` such that `k` does not divide `n`. Michael De Vlieger conjectures
(Oct 2024) that for `n > 2`, A360589(n) is in A364702: the numbers `k` in A361098 (the
intersection of A360765 and A360768) that are not divisible by `rad(k)^2`.

Definitions used (from the entries): `k` is in A126706 if it is neither squarefree nor a prime
power; A360765: `k` in A126706 with `rad(k) * A053669(k) < k`, where A053669(k) is the smallest
prime not dividing `k`; A360768: `k` in A126706 with `k / rad(k) ≥ q`, where `q = A119288(k)` is
the second smallest prime factor of `k` (it exists since `k` is not a prime power).

Conventions: `k` sets a record if `1 ≤ k` and `A355432(j) < A355432(k)` for all `1 ≤ j < k`
(so A360589(1) = 1); A360589(n) is the `(n-1)`-th such `k` in `Nat.nth` (0-indexed), offset 1.
A355432 counts only `k ≥ 1`.
-/

namespace OMA.S_oeis_a360589

/-- `rad(k)`, the squarefree kernel. -/
def rad (k : ℕ) : ℕ := ∏ p ∈ k.primeFactors, p

/-- A355432(n). -/
def f (n : ℕ) : ℕ := ((Finset.Ico 1 n).filter fun k => rad k = rad n ∧ ¬ k ∣ n).card

/-- `k` sets a record in A355432. -/
def IsRecord (k : ℕ) : Prop := 1 ≤ k ∧ ∀ j, 1 ≤ j → j < k → f j < f k

/-- A360589(n), offset 1. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth IsRecord (n - 1)

/-- A126706: neither squarefree nor a prime power (and positive). -/
def InA126706 (k : ℕ) : Prop := 0 < k ∧ ¬ Squarefree k ∧ ¬ IsPrimePow k

/-- A053669(k): the smallest prime not dividing `k`. -/
noncomputable def spnd (k : ℕ) : ℕ := sInf {p | p.Prime ∧ ¬ p ∣ k}

/-- A119288(k): the second smallest prime factor of `k`. -/
noncomputable def q2 (k : ℕ) : ℕ := sInf {p | p.Prime ∧ p ∣ k ∧ k.minFac < p}

/-- A364702: in A360765 and A360768, and not divisible by `rad(k)^2`. -/
def InA364702 (k : ℕ) : Prop :=
  InA126706 k ∧ rad k * spnd k < k ∧ q2 k ≤ k / rad k ∧ ¬ rad k ^ 2 ∣ k

theorem main : ∀ n : ℕ, 3 ≤ n → InA364702 (a n) := by
  sorry

end OMA.S_oeis_a360589
