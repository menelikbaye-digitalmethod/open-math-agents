import Mathlib

/-!
# OEIS A251411: Fixed points of the Yellowstone permutation A098550

Source: https://oeis.org/A251411
Credit: Sudharsan Rajendiran

A098550 (the Yellowstone permutation, offset 1): `a(n) = n` for `n ≤ 3`; for `n > 3`, `a(n)` is
the smallest number not yet in the sequence which shares a factor with `a(n-2)` and has no common
factor with `a(n-1)`. A251411 lists the numbers `k` such that `A098550(k) = k`
(data: 1, 2, 3, 4, 12, 50, 86); the entry records a strong conjecture that there are no further
terms.

Conventions: candidates are positive integers; sharing a factor is `1 < Nat.gcd`, no common
factor is `Nat.gcd = 1`. The set of admissible candidates is always nonempty (for a prime `q`
dividing `a(n-2)` but not `a(n-1)`, which exists since consecutive terms are coprime and
`a(n-2) > 1`, all large multiples `q * r` with `r` a large prime qualify), and the next term is
taken as its `sInf`. `terms k` lists the first `k + 3` terms, newest first.
-/

namespace OMA.S_oeis_a251411

/-- The term of A098550 following the earlier terms `l` (listed newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ k ∉ l ∧ Nat.gcd k (l.getD 0 0) = 1 ∧ 1 < Nat.gcd k (l.getD 1 0)}

/-- The first `k + 3` terms of A098550, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [3, 2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A098550(n) for `n ≥ 1` (`a 0 = 0` is a placeholder outside the offset). -/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0 else (terms n).reverse.getD (n - 1) 0

theorem main : {k : ℕ | 1 ≤ k ∧ a k = k} = ({1, 2, 3, 4, 12, 50, 86} : Set ℕ) := by
  sorry

end OMA.S_oeis_a251411
