import Mathlib

/-!
# OEIS A369271: Smallest unused positive multiple of the least prime not dividing n

Source: https://oeis.org/A369271
Credit: Sudharsan Rajendiran

A369271 (offset 1): `a(n)` is the smallest positive number that has not yet appeared in the
sequence and is a multiple of the smallest prime that does not divide `n`. The OEIS entry states
the conjecture that the sequence is a permutation of the positive integers; as noted in the entry
(Michael De Vlieger, Jan 24 2024), the number `1` never appears, since every term is a multiple of a
prime. We therefore state the conjecture in its intended form: the sequence is a bijection from the
indices `n ≥ 1` onto the integers `m ≥ 2`.

Conventions: `lp n` is the least prime not dividing `n` (the set is nonempty since there are
infinitely many primes). `terms k` lists the first `k` terms, newest first, and `terms (k + 1)`
prepends the term for index `k + 1`, the `sInf` of the (nonempty) set of unused positive multiples
of `lp (k + 1)`. `a 0 = 0` is a placeholder outside the offset.
-/

namespace OMA.S_oeis_a369271

/-- The smallest prime that does not divide `n`. -/
noncomputable def lp (n : ℕ) : ℕ := sInf {p : ℕ | p.Prime ∧ ¬ p ∣ n}

/-- The term for index `n`, given the earlier terms `l` (listed newest first). -/
noncomputable def next (n : ℕ) (l : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ l ∧ lp n ∣ m}

/-- The first `k` terms of A369271, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => []
  | k + 1 => next (k + 1) (terms k) :: terms k

/-- A369271(n) for `n ≥ 1` (`a 0 = 0` is a placeholder outside the offset). -/
noncomputable def a (n : ℕ) : ℕ := (terms n).headD 0

theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 2 ≤ m} := by
  sorry

end OMA.S_oeis_a369271
