import Mathlib

/-!
# A208679: Kashaev's invariant for the (5,2)-torus knot (Solomon's seal knot).

Source: https://oeis.org/A208679
Credit: @trnorga

A208679 (offset 1): 1, 71, 14641, 6242711, 4555133281, 5076970085351, 8024733763147921, ...
with e.g.f. `(1/2) * sin(2*x) / cos(5*x) = x + 71*x^3/3! + 14641*x^5/5! + ...`.

The sequence is defined here by the recurrence recorded in the entry (Peter Bala, Dec 20 2021):

  a(1) = 1,   a(n) = (-4)^(n-1) - Sum_{k=1..n} (-25)^k * C(2*n-1, 2*k) * a(n-k).

The summand for `k = n` vanishes since `C(2*n-1, 2*n) = 0`, so no value `a(0)` is used; it is
fixed to `0` below.  The recurrence reproduces the entry's data.

The conjecture stated is item 2 of Peter Bala's comment of Dec 20 2021: writing
`a_i(n) = a(n+i)` for `i >= 0`, the Gauss congruences

  a_i(n*p^k) == a_i(n*p^(k-1))  (mod p^k)

hold for every prime `p` and all positive integers `n` and `k`.
-/

namespace OMA.S_oeis_a208679

/-- `a n` = A208679(n) for `n >= 1`, through the entry's recurrence
`a(n) = (-4)^(n-1) - Sum_{k=1..n} (-25)^k * C(2*n-1, 2*k) * a(n-k)` with `a(1) = 1`.
The summand with `k = n` is zero, so the (unused) value at `n = 0` is set to `0`. -/
noncomputable def a : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 =>
      (-4 : ℤ) ^ (n + 1) -
        (Finset.range (n + 2)).sum (fun j =>
          let k := j + 1
          ((-25 : ℤ) ^ k) * (Nat.choose (2 * (n + 2) - 1) (2 * k) : ℤ) *
            (if h : k < n + 2 then a (n + 2 - k) else 0))
termination_by n => n
decreasing_by omega

/-- `a_i(n) = a(n+i)`: the shifted sequence of the entry. -/
noncomputable def aShift (i n : ℕ) : ℤ := a (n + i)

/-- Peter Bala's Gauss congruences: for every `i >= 0`,
`a_i(n*p^k) == a_i(n*p^(k-1)) (mod p^k)` for every prime `p` and all `n, k >= 1`. -/
theorem main : ∀ (i p n k : ℕ), p.Prime → 0 < n → 0 < k →
    aShift i (n * p ^ k) ≡ aShift i (n * p ^ (k - 1)) [ZMOD (p : ℤ) ^ k] := by
  sorry

end OMA.S_oeis_a208679
