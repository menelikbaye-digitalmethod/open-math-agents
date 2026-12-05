import Mathlib

/-!
# OEIS A075594: alternating composite/prime greedy sequence

Source: https://oeis.org/A075594
Credit: Sudharsan Rajendiran

A075594: `a(1) = 1`, `a(2n)` composite, `a(2n+1)` prime, and the sum of two successive terms is
alternately prime or composite (`a(1) + a(2)` prime, `a(2) + a(3)` composite, ...), each term being
the smallest number not already used with these properties. Its companion A075593 is defined the
same way with the roles swapped: `a(1) = 1`, `a(2n)` prime, `a(2n+1)` composite, and the successive
sums alternately composite or prime (`a(1) + a(2)` composite). The entry conjectures that
`A075594(n + r) = A075593(n)` for all `n > k`, for some `k` and some shift `r`; we state this as
the existence of `k : ℕ` and an integer shift `r` (the sign of `r` is not specified in the entry).

Conventions: both sequences are generated greedily, as in the entry's example (Bill McEachen):
term `n ≥ 2` is the least `c ≥ 2` not used before with the required primality of `c` and of
`a(n-1) + c`; `composite` means `c ≥ 2` and not prime. The definition reproduces the listed data of
both sequences. `seq e m` is the list `[a(m+1), ..., a(1)]` (newest first); `e = false` gives
A075594 and `e = true` gives A075593. (`sInf ∅ = 0` is a junk value never reached in practice.)
-/

namespace OMA.S_oeis_a075594

/-- Requirements on term number `n` with value `c` after the previous term `x`:
for `e = false` (A075594) `c` is prime iff `n` is odd and `x + c` is prime iff `n` is even;
for `e = true` (A075593) the roles are swapped. -/
def ok (e : Bool) (n x c : ℕ) : Prop :=
  2 ≤ c ∧ (c.Prime ↔ (Even n ↔ e = true)) ∧ ((x + c).Prime ↔ ¬ (Even n ↔ e = true))

/-- `seq e m = [a(m+1), ..., a(1)]`, newest first. -/
noncomputable def seq (e : Bool) : ℕ → List ℕ
  | 0 => [1]
  | m + 1 => sInf {c | c ∉ seq e m ∧ ok e (m + 2) ((seq e m).headD 0) c} :: seq e m

/-- A075594(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ :=
  (seq false (n - 1)).headD 0

/-- A075593(n) for `n ≥ 1`. -/
noncomputable def b (n : ℕ) : ℕ :=
  (seq true (n - 1)).headD 0

theorem main :
    ∃ k : ℕ, ∃ r : ℤ, ∀ n : ℕ, k < n → 0 < (n : ℤ) + r ∧ a ((n + r).toNat) = b n := by
  sorry

end OMA.S_oeis_a075594
