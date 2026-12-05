import Mathlib

/-!
# OEIS A247284: subrecords in A048673

Source: https://oeis.org/A247284
Credit: Sudharsan Rajendiran

A048673(n) = (A003961(n) + 1)/2, where A003961 is the completely multiplicative function sending
each prime to the next prime. A247284 lists the subrecords of A048673: for each pair of
consecutive record positions of A048673 with at least one position strictly between them, the
maximum value of A048673 over those intermediate positions, in order. Chai Wah Wu conjectured
(Jul 2020) that `a(n) = a(n-1) + 3a(n-2) - 3a(n-3)` for `n > 7`, and the g.f.
`x(-10x^6 + 10x^5 - x^4 - x^3 - 5x^2 + 2x + 4)/((x - 1)(3x^2 - 1))`. We state both, the g.f. as an
identity of formal power series over `ℚ` with the denominator multiplied across. The offset is 1,
so the series is `Sum_{n>=1} a(n) x^n` (coefficient `0` at `n = 0`).

Conventions: the next prime after `p` is the least prime `q > p`; A003961(n) is
`∏ p^e ∈ factorization n, nextPrime(p)^e` (so A003961(1) = 1). A record position is `k ≥ 1` with
A048673(j) < A048673(k) for all `1 ≤ j < k`; `recPos i` is the `i`-th one (0-indexed). Gaps with
no position in between (the first records occur at 1, 2, 3, 4) give no subrecord, matching the
OEIS example. The records are infinite since A048673 is unbounded.
-/

namespace OMA.S_oeis_a247284

/-- The least prime greater than `p`. -/
noncomputable def nextPrime (p : ℕ) : ℕ := sInf {q | q.Prime ∧ p < q}

/-- A003961: the completely multiplicative function shifting each prime to the next prime. -/
noncomputable def A003961 (n : ℕ) : ℕ := n.factorization.prod fun p e => nextPrime p ^ e

/-- A048673(n) = (A003961(n) + 1)/2. -/
noncomputable def f (n : ℕ) : ℕ := (A003961 n + 1) / 2

/-- `k` is a record position of A048673. -/
def IsRecordPos (k : ℕ) : Prop := 1 ≤ k ∧ ∀ j, 1 ≤ j → j < k → f j < f k

/-- The `i`-th record position of A048673 (0-indexed). -/
noncomputable def recPos (i : ℕ) : ℕ := Nat.nth IsRecordPos i

/-- The gap after the `i`-th record contains at least one position. -/
def HasGap (i : ℕ) : Prop := recPos i + 1 < recPos (i + 1)

/-- A247284(n) for `n ≥ 1`: the maximum of A048673 strictly between the two record positions
bounding the `n`-th nonempty gap. -/
noncomputable def a (n : ℕ) : ℕ :=
  let i := Nat.nth HasGap (n - 1)
  (Finset.Ioo (recPos i) (recPos (i + 1))).sup f

open PowerSeries in
theorem main :
    (∀ n : ℕ, 7 < n →
      (a n : ℤ) = a (n - 1) + 3 * a (n - 2) - 3 * a (n - 3)) ∧
    (PowerSeries.mk fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
        ((X - 1) * (3 * X ^ 2 - 1)) =
      X * (-10 * X ^ 6 + 10 * X ^ 5 - X ^ 4 - X ^ 3 - 5 * X ^ 2 + 2 * X + 4) := by
  sorry

end OMA.S_oeis_a247284
