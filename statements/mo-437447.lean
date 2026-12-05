import Mathlib

/-!
# Closed form for the sum of the integer coefficients

Source: https://mathoverflow.net/questions/437447
-- Credit: @max-otc

Let `a(n) = ∑_{k=0}^{n} k! * C(n,k)^2` (OEIS A002720). Let `wt(n)` be the binary weight of `n`
(A000120), `ℓ(n) = ⌊log₂ n⌋`, `f(n) = n - 2^ℓ(n)`,
`g(2^k) = k`, otherwise `g(n) = g(⌊n/2⌋)`,
`h(2^k - 1) = 0`, otherwise `h(n) = h(⌊n/2⌋) + 1`,
`s(n) = n + [h(n) > 0] 2^(h(n) - 1)`.
The integer coefficients `T(n,k)` (for `k ≥ 1`) are given by
`T(0,1) = T(0,2) = 1`, `T(0,k) = 0` for `k > 2`, `T(n,1) = 1` for `n > 0`, and otherwise
`T(n,k) = (wt(f(n)) + 2) (g(n) + 1) T(f(n), k-1) + T(s(f(n)), k)`.

Conjecture: `∑_{k=0}^{2^n - 1} ∑_{j=1}^{wt(k)+2} T(k,j) = 2 (n+1) a(n)`.

Conventions: `T` is computed by structural recursion on a fuel argument. Since `f(n) < n` and
`s(f(n)) < n` for `n > 0`, the fuel `n + 1` is sufficient. The values `T(n,0)` and `g(0)`, which
the source does not define and the claim does not use, are set to `0`.
-/

namespace OMA.S_mo_437447

/-- A002720: `a(n) = ∑_{k=0}^{n} k! * C(n,k)^2`. -/
def a (n : ℕ) : ℕ := ∑ k ∈ Finset.range (n + 1), k.factorial * (n.choose k) ^ 2

/-- A000120: the number of `1`s in the binary expansion of `n`. -/
def wt (n : ℕ) : ℕ := (Nat.digits 2 n).sum

/-- `ℓ(n) = ⌊log₂ n⌋`. -/
def ell (n : ℕ) : ℕ := Nat.log 2 n

/-- `f(n) = n - 2^ℓ(n)`. -/
def f (n : ℕ) : ℕ := n - 2 ^ ell n

/-- `g(2^k) = k`, otherwise `g(n) = g(⌊n/2⌋)`. The value at `0` is a junk value. -/
def g (n : ℕ) : ℕ :=
  if hn : n = 0 then 0
  else if n = 2 ^ Nat.log 2 n then Nat.log 2 n
  else g (n / 2)
termination_by n
decreasing_by omega

/-- `h(2^k - 1) = 0`, otherwise `h(n) = h(⌊n/2⌋) + 1`. Note that `0 = 2^0 - 1`. -/
def h (n : ℕ) : ℕ :=
  if hn : n = 0 then 0
  else if n = 2 ^ Nat.size n - 1 then 0
  else h (n / 2) + 1
termination_by n
decreasing_by omega

/-- `s(n) = n + [h(n) > 0] 2^(h(n) - 1)`. -/
def s (n : ℕ) : ℕ := n + if 0 < h n then 2 ^ (h n - 1) else 0

/-- The recursion for `T(n,k)`, with a fuel argument as the first parameter. -/
def TAux : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | fuel + 1, n, k =>
    if k = 0 then 0
    else if n = 0 then (if k ≤ 2 then 1 else 0)
    else if k = 1 then 1
    else (wt (f n) + 2) * (g n + 1) * TAux fuel (f n) (k - 1) + TAux fuel (s (f n)) k

/-- The integer coefficients `T(n,k)`. -/
def T (n k : ℕ) : ℕ := TAux (n + 1) n k

theorem main : ∀ n : ℕ,
    ∑ k ∈ Finset.range (2 ^ n), ∑ j ∈ Finset.Icc 1 (wt k + 2), T k j =
      2 * (n + 1) * a n := by
  sorry

end OMA.S_mo_437447
