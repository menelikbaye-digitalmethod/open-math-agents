import Mathlib

/-!
# OEIS A367750: a prime-driven least-novel-multiple sequence

Source: https://oeis.org/A367750
Credit: Sudharsan Rajendiran

A367750 starts `a(1) = 1, a(2) = 2`. For `n > 2` let `i = a(n-2)`, `j = a(n-1)`. If exactly one of
`i, j` is prime, call it `p` and the other one `m`: if `p` does not divide `m`, then `a(n)` is the
least novel multiple of `p` (the least multiple of `p` not occurring earlier); if `p` divides `m`,
then `a(n) = p * m`. If neither of `i, j` is prime, `a(n)` is the least novel multiple of the
smallest prime not dividing `i * j`. The entry conjectures that the sequence is a permutation of the
positive integers with the primes occurring in increasing order. We state: `a` is injective on
`n ≥ 1`, every `k ≥ 1` is some `a(n)` with `n ≥ 1`, and if `1 ≤ n < m` and `a(n)`, `a(m)` are both
prime then `a(n) < a(m)`.

Conventions: `terms k` is the list `[a(k+2), ..., a(2), a(1)]` (newest first). The case of two
primes cannot occur (see the entry); our `next` treats it like the case of two nonprimes, as the
Mathematica program of the entry does. Least novel multiples and the smallest prime not dividing
`i * j` are taken with `sInf` (both sets are nonempty, since `i * j > 0` throughout). This
reproduces the 16384 terms of the b-file.
-/

namespace OMA.S_oeis_a367750

/-- The least positive multiple of `p` not in the list `l`. -/
noncomputable def lnm (l : List ℕ) (p : ℕ) : ℕ := sInf {k : ℕ | 0 < k ∧ p ∣ k ∧ k ∉ l}

/-- The term after the previous terms `l` (newest first), with `j = a(n-1)` and `i = a(n-2)`. -/
noncomputable def next (l : List ℕ) : ℕ :=
  let j := l.headD 0
  let i := l.tail.headD 0
  if i.Prime ∧ ¬ j.Prime then (if i ∣ j then i * j else lnm l i)
  else if j.Prime ∧ ¬ i.Prime then (if j ∣ i then i * j else lnm l j)
  else lnm l (sInf {q : ℕ | q.Prime ∧ ¬ q ∣ i * j})

/-- `terms k = [a(k+2), ..., a(2), a(1)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A367750(n), for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (terms (n - 1)).reverse.getD (n - 1) 0

/-- Conjecture: `a` is a permutation of the positive integers, and the primes occur in increasing
order. -/
theorem main :
    (∀ n m : ℕ, 1 ≤ n → 1 ≤ m → a n = a m → n = m) ∧
    (∀ k : ℕ, 1 ≤ k → ∃ n : ℕ, 1 ≤ n ∧ a n = k) ∧
    (∀ n m : ℕ, 1 ≤ n → n < m → (a n).Prime → (a m).Prime → a n < a m) := by
  sorry

end OMA.S_oeis_a367750
