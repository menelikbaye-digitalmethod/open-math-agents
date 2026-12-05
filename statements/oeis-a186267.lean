import Mathlib

/-!
# OEIS A186267: zeros of a gcd-subtraction process with 3-periodic shift [-1, 1, 5]

Source: https://oeis.org/A186267
Credit: Sudharsan Rajendiran

Let `u(1) = 1` and `u(n) = |u(n-1) - gcd(u(n-1), n + f(n))|` for `n ≥ 2`, where `f` is the
3-periodic sequence with period `[f(1), f(2), f(3)] = [-1, 1, 5]`. A186267 lists, in increasing
order, the indices `k ≥ 1` with `u(k) = 0` (offset 1, so `a(1) = 2`). The entry (Benoit Cloitre)
states: it appears `[a(n), a(n) + 2, a(n) + 6]` is a prime triple for `n ≥ 14` (`a(n) ≥ 2657`).
We state this conjecture (the separate asymptotic conjecture `a(n) ~ c 2^n` is not included).

Conventions: `f k = ![-1, 1, 5] ((k + 2) % 3)` so that `f 1 = -1`, `f 2 = 1`, `f 3 = 5`;
`u : ℕ → ℤ` with the unused junk value `u 0 = 0`; the zero set is restricted to `k ≥ 1`, and
`a n` is its `(n-1)`-th element in increasing order via `Nat.nth`.
-/

namespace OMA.S_oeis_a186267

/-- The 3-periodic shift with period `[-1, 1, 5]`, indexed from `k = 1`. -/
def f (k : ℕ) : ℤ := ![-1, 1, 5] ⟨(k + 2) % 3, Nat.mod_lt _ (by norm_num)⟩

/-- The process `u(1) = 1`, `u(n) = |u(n-1) - gcd(u(n-1), n + f(n))|` for `n ≥ 2` (`u 0` is junk). -/
def u : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | (n + 2) => |u (n + 1) - (Int.gcd (u (n + 1)) ((n + 2 : ℤ) + f (n + 2)) : ℤ)|

/-- A186267(n): the `n`-th index `k ≥ 1` (in increasing order) with `u(k) = 0`. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth (fun k => 1 ≤ k ∧ u k = 0) (n - 1)

theorem main : ∀ n : ℕ, 14 ≤ n → (a n).Prime ∧ (a n + 2).Prime ∧ (a n + 6).Prime := by
  sorry

end OMA.S_oeis_a186267
