import Mathlib

/-!
# A242807: Smallest lesser of twin primes (A001359) with index n, or a(n)=0, if there are no such twin primes.

Source: https://oeis.org/A242807
Credit: @frylouis

The index of a twin prime pair is defined in A242767: if `{p, p + 2}` is a pair of twin primes,
then `p + 3` occurs in A242758, and the number of times it occurs there is the index of the pair.

A242758 (offset 2) is the smallest even `k` such that `lpf(k - 1) > lpf(k - 3) ≥ prime(n)`, where
`lpf` is the least prime factor (A020639). Here `lpf` is `Nat.minFac` and `prime(n)`, the 1-indexed
n-th prime of A000040, is `Nat.nth Nat.Prime (n - 1)`. The bound `4 ≤ k` only rules out `k = 2`,
which never satisfies the condition, and avoids truncated subtraction.

Shevelev conjectures that for every `n` (offset 1), `a(n) > 0`: every positive integer is the index
of some pair of twin primes.
-/

namespace OMA.S_oeis_a242807

/-- The condition defining A242758(n): `k` is even and `lpf(k - 1) > lpf(k - 3) ≥ prime(n)`. -/
def Admissible (n k : ℕ) : Prop :=
  4 ≤ k ∧ Even k ∧ Nat.nth Nat.Prime (n - 1) ≤ Nat.minFac (k - 3) ∧
    Nat.minFac (k - 3) < Nat.minFac (k - 1)

/-- A242758(n), for `n ≥ 2`: the smallest admissible even `k` (0 if there is none). -/
noncomputable def A242758 (n : ℕ) : ℕ := by
  classical
  exact if h : ∃ k, Admissible n k then Nat.find h else 0

/-- A242767: the index of the twin prime pair `{p, p + 2}`, the number of `m ≥ 2` with
`A242758(m) = p + 3`. -/
noncomputable def index (p : ℕ) : ℕ :=
  Nat.card {m : ℕ | 2 ≤ m ∧ A242758 m = p + 3}

/-- `p` is the lesser of a pair of twin primes (A001359) with index `n`. -/
def Qualifies (n p : ℕ) : Prop :=
  p.Prime ∧ (p + 2).Prime ∧ index p = n

/-- A242807(n): the smallest lesser twin prime with index `n`, or 0 if there is none. -/
noncomputable def a (n : ℕ) : ℕ := by
  classical
  exact if h : ∃ p, Qualifies n p then Nat.find h else 0

theorem main : ∀ n : ℕ, 1 ≤ n → 0 < a n := by
  sorry

end OMA.S_oeis_a242807
