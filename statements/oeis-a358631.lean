import Mathlib

/-!
# OEIS A358631: extended Stirling numbers of the first kind via binary expansion

Source: https://oeis.org/A358631
Credit: Sudharsan Rajendiran

A358631 is the irregular triangle `T(n, k)`, `n ≥ 0`, `1 ≤ k ≤ wt(n) + 2` (where `wt(n)` is the
binary weight A000120), given by `T(n, k) = P(n, wt(n) - k + 3)` with `P` defined by the recursion
in the entry (we transcribe the PARI program literally; `b1`, `b2` are its helper functions).
Mikhail Kurkov conjectured (2022):
1. `T(n, 1) = (wt(n) + 1)! * A347205(n)` for `n ≥ 0`;
2. `∑_{k=1}^{wt(n)+2} (-1)^k T(n, k) = 0` for `n ≥ 0`;
3. `∑_{k=0}^{2^n - 1} ∑_{j=1}^{wt(k)+2} T(k, j) = 2 * A052852(n + 1)` for `n ≥ 0`;
4. `∑_{i=1}^{wt(k)+2} m^(i-1) T(k, i) = (wt(k) + 1)! * A347205(2^m (2k + 1))` for `m, k ≥ 0`.
We state all four as a conjunction.

Conventions:
- `Nat.log 2 n` is PARI's `logint(n, 2)` (and `0` for `n = 0`, where it is not used).
- `P` is computed with an explicit fuel argument: every recursive call strictly decreases `n`
  (both `A = n - 2^L` and `b2(A)` are `< n`), so fuel `n + 1` is always enough and `P n k` agrees
  with the PARI recursion.
- A347205 is defined by its own recursion `a(0) = 1`, `a(2n+1) = a(n)`,
  `a(2n) = a(n) + a(n - 2^v(n))` (`v` the 2-adic valuation), again with sufficient fuel.
- A052852 (e.g.f. `(x/(1-x)) exp(x/(1-x))`) is defined by its D-finite recurrence from the
  entry: `a(0) = 0`, `a(1) = 1`, `a(n+2) = (2n + 4) a(n+1) - (n^2 + 2n) a(n)`.
-/

namespace OMA.S_oeis_a358631

/-- Binary weight `wt(n)` (A000120). -/
def wt (n : ℕ) : ℕ := (Nat.digits 2 n).sum

/-- PARI helper `b1`: for `n > 0` with `A = n - 2^logint(n,2) > 0`, `logint(A, 2) + 1`; else `0`. -/
def b1 (n : ℕ) : ℕ :=
  if 0 < n ∧ 0 < n - 2 ^ Nat.log 2 n then Nat.log 2 (n - 2 ^ Nat.log 2 n) + 1 else 0

/-- PARI helper `b2`: for `n > 0`, `n + 2^(A-1)` if `A = b1(3 * 2^logint(n,2) - n - 1) > 0`,
and `n` otherwise; `0` for `n = 0`. -/
def b2 (n : ℕ) : ℕ :=
  if 0 < n then
    n + (if 0 < b1 (3 * 2 ^ Nat.log 2 n - n - 1) then 2 ^ (b1 (3 * 2 ^ Nat.log 2 n - n - 1) - 1)
      else 0)
  else 0

/-- The PARI recursion for `P(n, k)`, with fuel `f`. -/
def Pf : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | f + 1, n, k =>
    if n = 0 ∨ k = 1 then
      (if n = 0 ∧ k < 3 then 1 else 0) + (if k = 1 ∧ 0 < n then 1 else 0)
    else
      (wt (n - 2 ^ Nat.log 2 n) + 2) * Pf f (n - 2 ^ Nat.log 2 n) (k - 1) *
          (Nat.log 2 n - b1 n + 1) +
        Pf f (b2 (n - 2 ^ Nat.log 2 n)) k

/-- `P(n, k)` (fuel `n + 1` suffices). -/
def P (n k : ℕ) : ℕ := Pf (n + 1) n k

/-- A358631: `T(n, k) = P(n, wt(n) - k + 3)` for `1 ≤ k ≤ wt(n) + 2`. -/
def T (n k : ℕ) : ℕ := P n (wt n + 3 - k)

/-- The A347205 recursion with fuel `f`. -/
def af : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, n =>
    if n = 0 then 1
    else if n % 2 = 1 then af f (n / 2)
    else af f (n / 2) + af f (n / 2 - 2 ^ padicValNat 2 (n / 2))

/-- A347205(n) (fuel `n + 1` suffices, since every recursive argument is `< n`). -/
def A347205 (n : ℕ) : ℕ := af (n + 1) n

/-- A052852 via its D-finite recurrence. -/
def A052852 : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => (2 * (n : ℤ) + 4) * A052852 (n + 1) - ((n : ℤ) ^ 2 + 2 * n) * A052852 n

theorem main :
    (∀ n : ℕ, T n 1 = (wt n + 1).factorial * A347205 n) ∧
    (∀ n : ℕ, ∑ k ∈ Finset.Icc 1 (wt n + 2), (-1 : ℤ) ^ k * (T n k : ℤ) = 0) ∧
    (∀ n : ℕ, ∑ k ∈ Finset.range (2 ^ n), ∑ j ∈ Finset.Icc 1 (wt k + 2), (T k j : ℤ) =
      2 * A052852 (n + 1)) ∧
    (∀ m k : ℕ, ∑ i ∈ Finset.Icc 1 (wt k + 2), m ^ (i - 1) * T k i =
      (wt k + 1).factorial * A347205 (2 ^ m * (2 * k + 1))) := by
  sorry

end OMA.S_oeis_a358631
