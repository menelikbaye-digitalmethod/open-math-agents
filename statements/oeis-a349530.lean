import Mathlib

/-!
# OEIS A349530: least m with k(k^4+1), k = 1..n, pairwise distinct modulo m^2

Source: https://oeis.org/A349530
Credit: Sudharsan Rajendiran

A349530(n) is the least positive integer `m` such that the `n` numbers `k(k^4+1)` (`k = 1..n`) are
pairwise distinct modulo `m^2` (offset 1). Zhi-Wei Sun (Nov 2021) states three conjectures, all of
which we state as a conjunction:
1. Suppose that `5^a < sqrt(n) <= 5^(a+1)`. Then `a(n) = 3 5^a` if `sqrt(n) <= sqrt(3) 5^a`, and
   `a(n) = 5^(a+1)` otherwise.
2. Let `f(n)` be the least positive integer `m` such that the `n` numbers `18k(k^4+1)` (`k = 1..n`)
   are pairwise distinct modulo `m^2`. Then `f(n)` is the least power of 5 not smaller than
   `sqrt(n)`, except for `25 < n <= 45` (and in this case `f(n) = 19`).
3. Let `n` be a positive integer not among 26, 27, 28, 626, 627, 628, 629, 630, and define `D(n)` as
   the least positive integer `m` such that the `n` numbers `k(k^4+1)` (`k = 1..n`) are pairwise
   distinct modulo `m`. If `5^a < n <= 3 5^a`, then `D(n) = 3 5^a`. If `3 5^a < n <= 5^(a+1)`, then
   `D(n) = 5^(a+1)`.

Conventions: `leastMod c n e` is the least positive `m` such that `k ↦ c k (k^4+1) mod m^e` is
injective on `{1, ..., n}` (an `sInf`; such `m` exists, e.g. any `m` with `m^e` larger than all
the values). Then `a n = leastMod 1 n 2`, `f n = leastMod 18 n 2`, `D n = leastMod 1 n 1`.
The square-root conditions are rewritten exactly in integers: `5^a < sqrt n <= 5^(a+1)` iff
`25^a < n <= 25^(a+1)`, `sqrt n <= sqrt 3 5^a` iff `n <= 3 25^a`, and the least power of 5 not
smaller than `sqrt n` is the least `5^j` with `n <= (5^j)^2`. The exponent `a` ranges over `ℕ`.
-/

namespace OMA.S_oeis_a349530

/-- The least positive `m` such that `c k (k^4+1)`, `k = 1..n`, are pairwise distinct mod `m^e`. -/
noncomputable def leastMod (c n e : ℕ) : ℕ :=
  sInf {m | 0 < m ∧ Set.InjOn (fun k => c * k * (k ^ 4 + 1) % m ^ e) (Finset.Icc 1 n : Set ℕ)}

/-- A349530(n). -/
noncomputable def a (n : ℕ) : ℕ := leastMod 1 n 2

/-- Sun's `f(n)`: the analog of A349530 for `18 k (k^4+1)`. -/
noncomputable def f (n : ℕ) : ℕ := leastMod 18 n 2

/-- Sun's `D(n)`: the analog of A349530 modulo `m` instead of `m^2`. -/
noncomputable def D (n : ℕ) : ℕ := leastMod 1 n 1

/-- The least power of 5 that is at least `sqrt n`. -/
noncomputable def pow5ge (n : ℕ) : ℕ := sInf {q | (∃ j : ℕ, q = 5 ^ j) ∧ n ≤ q ^ 2}

theorem main :
    (∀ n e : ℕ, 25 ^ e < n → n ≤ 25 ^ (e + 1) →
      a n = if n ≤ 3 * 25 ^ e then 3 * 5 ^ e else 5 ^ (e + 1)) ∧
    (∀ n : ℕ, 1 ≤ n → f n = if 25 < n ∧ n ≤ 45 then 19 else pow5ge n) ∧
    (∀ n e : ℕ, 1 ≤ n → n ∉ ({26, 27, 28, 626, 627, 628, 629, 630} : Finset ℕ) →
      (5 ^ e < n → n ≤ 3 * 5 ^ e → D n = 3 * 5 ^ e) ∧
      (3 * 5 ^ e < n → n ≤ 5 ^ (e + 1) → D n = 5 ^ (e + 1))) := by
  sorry

end OMA.S_oeis_a349530
