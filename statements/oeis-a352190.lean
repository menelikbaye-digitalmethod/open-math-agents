import Mathlib

/-!
# A352190: Indices of records in A352188.

Source: https://oeis.org/A352190
Credit: @lightsmite

A352187: `a(1) = 1`, `a(2) = 2`; thereafter `a(n)` is the smallest number `m` not yet in the
sequence such that `gcd(m, a(n-1)) > 1` and `gcd(m, a(n-2)) = 1`, except that the second
condition is ignored if it would imply that no choice for `m` were possible.
A352188(n) is when `n` appears in A352187, or `-1` if `n` never appears.
A352190 lists the indices of records in A352188.

Conjecture (N. J. A. Sloane, A352187, Conjecture 2, Mar 2022): the primes are the slowest numbers
to appear in A352187, i.e. the record high points in A352188 are exactly the primes and 1.
R. J. Mathar (A352190, Mar 20 2022): if this is true, A352190 is A008578 (1 together with the
primes). The theorem states that the record indices of A352188 are exactly 1 and the primes.

Formalization notes:
* `terms k` is the list of the first `k + 2` terms of A352187, newest first; `seq n` (offset 1)
  reads term `n` from it. Candidates are positive integers (`0 < m`), as in the source.
* "The second condition is ignored if it would imply that no choice were possible" is rendered
  literally: if no unused positive `m` meets both conditions, the least unused positive `m`
  meeting the first condition is taken.
* `pos n` is the first index `i ≥ 1` with `seq i = n`, and `0` if `n` never appears. The value `0`
  replaces the source's `-1`; both lie below every actual index, so the records are the same.
* `n ≥ 1` is a record index of A352188 when `pos m < pos n` for all `1 ≤ m < n` (so `n = 1` is
  always a record).
* The definitions reproduce the listed data of A352187, A352188 and A352190 (checked numerically
  for 20000 terms of A352187).
-/

namespace OMA.S_oeis_a352190

open Classical in
/-- The next term of A352187 after the list `L` (newest first): the least unused positive `m`
with `gcd(m, L[0]) > 1` and `gcd(m, L[1]) = 1`; if there is none, the least unused positive `m`
with `gcd(m, L[0]) > 1`. -/
noncomputable def next (L : List ℕ) : ℕ :=
  let first : Set ℕ := {m | 0 < m ∧ m ∉ L ∧ 1 < Nat.gcd m (L.getD 0 0)}
  let both : Set ℕ := {m | m ∈ first ∧ Nat.gcd m (L.getD 1 0) = 1}
  if both.Nonempty then sInf both else sInf first

/-- The first `k + 2` terms of A352187, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A352187(n) (offset 1). -/
noncomputable def seq (n : ℕ) : ℕ := (terms n).reverse.getD (n - 1) 0

/-- A352188(n): the index at which `n` appears in A352187, with `0` standing for the source's
`-1` when `n` never appears. -/
noncomputable def pos (n : ℕ) : ℕ := sInf {i : ℕ | 1 ≤ i ∧ seq i = n}

theorem main :
    ∀ n : ℕ, 1 ≤ n →
      ((∀ m : ℕ, 1 ≤ m → m < n → pos m < pos n) ↔ (n = 1 ∨ n.Prime)) := by
  sorry

end OMA.S_oeis_a352190
