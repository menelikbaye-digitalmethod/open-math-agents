import Mathlib

/-!
# OEIS A092920: Number of strongly monotone partitions of [n]

Source: https://oeis.org/A092920
Credit: Sudharsan Rajendiran

A092920(n) is the number of set partitions of `[n] = {1, ..., n}` that are strongly monotone: the
blocks can be written in increasing order of their least elements and increasing order of their
greatest elements simultaneously. Mikhail Kurkov conjectured (Apr 2023) that
`a(n) = Sum_{k=0..2^(n-1) - 1} b(k)` for `n > 0`, where `b(0) = 1` and
`b(2^m (2n+1)) = Sum_{k=0..[m > 0](m-1)} binomial(m-1, k) b(2^k n)` for `m, n ≥ 0`.

Conventions: `[n]` is `Fin n`, a set partition is a `Finpartition` of `Finset.univ`, and strong
monotonicity is: for any two blocks `B`, `C`, if `min B < min C` then `max B < max C` (blocks are
nonempty, so `Finset.min` and `Finset.max` are genuine elements). The recursion for `b` determines
`b` uniquely (every positive integer is uniquely `2^m (2n+1)`, and `2^k n < 2^m (2n+1)`), so we state
the conjecture for every `b : ℕ → ℕ` satisfying these equations. For `m = 0` the sum has the single
term `k = 0`, with `binomial(-1, 0) = 1`; in `ℕ` this is `Nat.choose (0 - 1) 0 = 1`.
-/

namespace OMA.S_oeis_a092920

/-- A set partition of `Fin n` is strongly monotone if ordering blocks by least element also orders
them by greatest element. -/
def StronglyMonotone {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n))) : Prop :=
  ∀ B ∈ P.parts, ∀ C ∈ P.parts, B.min < C.min → B.max < C.max

instance {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n))) :
    Decidable (StronglyMonotone P) := by
  unfold StronglyMonotone; infer_instance

/-- A092920(n): the number of strongly monotone set partitions of `[n]`. -/
def a (n : ℕ) : ℕ :=
  (Finset.univ.filter fun P : Finpartition (Finset.univ : Finset (Fin n)) =>
    StronglyMonotone P).card

theorem main :
    ∀ b : ℕ → ℕ, b 0 = 1 →
      (∀ m n : ℕ, b (2 ^ m * (2 * n + 1)) =
        ∑ k ∈ Finset.range (if 0 < m then m else 1), (m - 1).choose k * b (2 ^ k * n)) →
      ∀ n : ℕ, 0 < n → a n = ∑ k ∈ Finset.range (2 ^ (n - 1)), b k := by
  sorry

end OMA.S_oeis_a092920
