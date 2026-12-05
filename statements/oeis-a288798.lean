import Mathlib

/-!
# A288798: consecutive absolute differences with at least 5 distinct prime factors

Source: https://oeis.org/A288798 (Rémy Sigrist, Jun 16 2017)
Credit: @Ciphore

A288798 (offset 1): Lexicographically earliest sequence of distinct positive terms such that the absolute
difference of two consecutive terms has at least 5 distinct prime factors.
Data: 1, 2311, 4621, 331, 2641, 4951, 121, 2431, ...

Claim in the entry: Conjecturally: this sequence is a permutation of the natural numbers, and a(n) ~ n.

Conventions:
- The absolute difference of `x` and `k` is `Nat.dist x k` (`= x - k + (k - x)` with truncated subtraction), and
  the number of distinct prime factors of `s` is `s.primeFactors.card` (Mathlib's `Nat.primeFactors`).
- `pre n` is the list `[a(1), ..., a(n)]` of the first `n` terms, and `a n` is its last entry. So `a 0 = 0` is a
  junk value outside the offset; only `n ≥ 1` is used.
- The greedy rule: `pre 1 = [1]`, and for `n ≥ 1` the next term `a(n+1)` is the least `k` with `1 ≤ k`,
  `k ∉ pre n` and `5 ≤ (Nat.dist a(n) k).primeFactors.card`, written as `sInf` of that set of naturals
  (`(pre n).getLastD 0` is `a(n)`). Positivity is `1 ≤ k`; distinctness is `k ∉ pre n`.
- Why the greedy rule gives the lexicographically earliest sequence: `a(1) = 1` is the least positive term. Every
  finite list of distinct positive terms can be extended: for `x` its last entry and `t` large, `x + 2310 * t` is
  positive, is not in the list, and its distance `2310 * t` to `x` is divisible by `2, 3, 5, 7, 11`. So the set
  above is never empty, and `sInf` is its least element. When every admissible prefix extends, taking the least
  admissible term at each step gives the lexicographically earliest infinite sequence. This rule reproduces the
  data of the entry (checked numerically for the first 20 terms).
- A permutation of the natural numbers (offset 1, terms `≥ 1`) means: every `a n` with `n ≥ 1` is `≥ 1`, `a` is
  injective on the indices `n ≥ 1`, and every `m ≥ 1` equals `a n` for some `n ≥ 1`.
- The entry's sentence contains two conjectures. Only the first one (the sequence is a permutation of the natural
  numbers) is stated here. The second one, the asymptotic `a(n) ~ n`, is a separate claim and is not stated here.
-/

namespace OMA.S_oeis_a288798

/-- `pre n` is the list `[a(1), ..., a(n)]` of the first `n` terms of the greedy sequence. -/
noncomputable def pre : ℕ → List ℕ
  | 0 => []
  | 1 => [1]
  | n + 2 => pre (n + 1) ++
      [sInf {k : ℕ | 1 ≤ k ∧ k ∉ pre (n + 1) ∧
        5 ≤ (Nat.dist ((pre (n + 1)).getLastD 0) k).primeFactors.card}]

/-- `a n` is the `n`-th term (offset 1): the last entry of `pre n`. -/
noncomputable def a (n : ℕ) : ℕ := (pre n).getLastD 0

theorem main :
    (∀ n : ℕ, 1 ≤ n → 1 ≤ a n) ∧
    (∀ i j : ℕ, 1 ≤ i → 1 ≤ j → a i = a j → i = j) ∧
    (∀ m : ℕ, 1 ≤ m → ∃ n : ℕ, 1 ≤ n ∧ a n = m) := by
  sorry

end OMA.S_oeis_a288798
