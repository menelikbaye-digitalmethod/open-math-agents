import Mathlib

/-!
# A300859: positions of records in A045763

Source: https://oeis.org/A300859
Credit: @gaudinfrederic

Definition (OEIS): numbers `k` where records occur in A045763, the
count of "unrelated" numbers `m < n` — `m` neither a divisor of `n`
nor coprime to `n`. By the OEIS formula of A045763,
`A045763(n) = 1 + n - φ(n) - τ(n)`.

Conjecture (verbatim in the comments of A300859, conjecture 1 based
on 1255 terms): there are no prime powers `p^e > 1` in `a(n)`, i.e.
the intersection of this sequence and A000961 (prime powers, including
`1`) is `{1}`.

## Encoding

* `f n = 1 + n - totient n - #divisors n` is A045763 (natural-number
  subtraction; for `n = 0` it is `0`).
* `rec_ k` says `f` attains a strict record at `k`.
* `main` states the conjecture: no `k = p^e` with `e ≥ 1` is a record
  position.
-/

namespace OMA.S_oeis_a300859

/-- A045763: the number of `m < n` neither dividing `n` nor coprime to
`n`. -/
def f (n : ℕ) : ℕ := 1 + n - n.totient - n.divisors.card

/-- `k` is a position where `f` reaches a strict record value. -/
def rec_ (k : ℕ) : Prop := ∀ j : ℕ, j < k → f j < f k

/-- The conjecture of A300859: no prime power `p^e` with `e ≥ 1` is a
record position of A045763 (the only prime power in the sequence is
`1`). -/
theorem main :
    ∀ k : ℕ, (∃ p e : ℕ, p.Prime ∧ 1 ≤ e ∧ k = p ^ e) → ¬ rec_ k := by
  sorry

end OMA.S_oeis_a300859
