import Mathlib

/-!
# OEIS A266191: least unused number making the product of three consecutive terms fibbinary

Source: https://oeis.org/A266191
Credit: Sudharsan Rajendiran

A266191 begins with `a(1) = 1, a(2) = 2, a(3) = 3`, and then after each new term `a(n)` is
selected as the least unused number for which `a(n) * a(n-1) * a(n-2)` is a fibbinary number
(A003714), i.e., has no adjacent 1's in its base-2 representation (offset 1). The entry states
the conjecture that the sequence is not only injective but also surjective on `N`, i.e., that it is
a permutation of the natural numbers. We state that `a` is a bijection from the positive integers
onto the positive integers: injective on `n ≥ 1`, and every `k ≥ 1` equals some `a(n)`, `n ≥ 1`.

Conventions: `k` is fibbinary iff `k &&& (k >>> 1) = 0` (no two adjacent 1 bits). `terms n` is the
list `[a(1), ..., a(n+3)]`; the next term after a list `L` is the least `m > 0` not in `L` such
that `m * (last of L) * (second to last of L)` is fibbinary, taken as `sInf` of that set (if the
set were empty the value would be `0`, which is not a positive integer, so the statement would
fail; the definition in the entry presupposes that such `m` always exist).
-/

namespace OMA.S_oeis_a266191

/-- `k` is fibbinary: no two adjacent 1's in binary. -/
def IsFibbinary (k : ℕ) : Prop := k &&& (k >>> 1) = 0

/-- The term after the list `L` of previous terms. -/
noncomputable def next (L : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ L ∧ IsFibbinary (m * L.getLastD 0 * L.dropLast.getLastD 0)}

/-- `terms n = [a(1), ..., a(n+3)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1, 2, 3]
  | n + 1 => terms n ++ [next (terms n)]

/-- A266191(n), for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (terms (n - 1)).getD (n - 1) 0

/-- Conjecture: `a` is a permutation of the positive integers. -/
theorem main :
    (∀ n m : ℕ, 1 ≤ n → 1 ≤ m → a n = a m → n = m) ∧
    (∀ k : ℕ, 1 ≤ k → ∃ n : ℕ, 1 ≤ n ∧ a n = k) := by
  sorry

end OMA.S_oeis_a266191
