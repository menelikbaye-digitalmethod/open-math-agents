import Mathlib

/-!
# OEIS A361929: smallest k > 1 coprime to the last gcd(n-1, a(n-1)) terms

Source: https://oeis.org/A361929
Credit: Sudharsan Rajendiran

A361929 (offset 1): `a(1) = 2`; for `n > 1`, `a(n)` is the smallest positive integer `> 1` not to
share a factor with the terms `a(n-c), ..., a(n-1)`, where `c = gcd(n-1, a(n-1))`
(2, 3, 2, 3, 2, 3, 5, 2, 3, 7, ...). The entry conjectures that all primes will occur. We state:
every prime `p` equals `a(n)` for some `n ≥ 1`.

Conventions: `terms k` lists the first `k + 1` terms, newest first; the next term has index
`n = k + 2`, so `c = gcd(k + 1, a(k + 1))`, and the terms `a(n-c), ..., a(n-1)` are the first `c`
entries of the list (`1 ≤ c ≤ k + 1`, so they all exist). Not sharing a factor means coprime. The
set in `sInf` is nonempty (a large prime). `a 0 = 0` is a placeholder outside the offset.
-/

namespace OMA.S_oeis_a361929

/-- The term following the earlier terms `l` (newest first), where `l` has `k + 1` entries. -/
noncomputable def next (k : ℕ) (l : List ℕ) : ℕ :=
  sInf {m : ℕ | 1 < m ∧ ∀ i : ℕ, i < Nat.gcd (k + 1) (l.headD 0) → Nat.Coprime m (l.getD i 0)}

/-- The first `k + 1` terms of A361929, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2]
  | k + 1 => next k (terms k) :: terms k

/-- A361929(n) for `n ≥ 1` (`a 0 = 0` is a placeholder outside the offset). -/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0 else (terms (n - 1)).headD 0

theorem main : ∀ p : ℕ, p.Prime → ∃ n : ℕ, 1 ≤ n ∧ a n = p := by
  sorry

end OMA.S_oeis_a361929
