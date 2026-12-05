import Mathlib

/-!
# OEIS A367082: least novel multiple of the greatest prime dividing exactly one of the last two terms

Source: https://oeis.org/A367082
Credit: Sudharsan Rajendiran

A367082: `a(1) = 1`, `a(2) = 2`. Thereafter `a(n)` is the least novel multiple of the greatest prime
which divides precisely one of `a(n-1)`, `a(n-2)`; if no such prime exists, `a(n)` is the least
novel multiple of the smallest prime dividing neither `a(n-1)` nor `a(n-2)` (offset 1; data 1, 2,
4, 3, 6, 8, 9, 12, 10, 5, ...). The entry (David James Sycamore) conjectures that this is a
permutation of the positive integers, with the primes appearing in increasing order.

Conventions: `terms k` is `[a(1), ..., a(k+2)]` in index order; `next L` computes the next term from
the list `L` of earlier terms, with `x = a(n-1)` the last and `y = a(n-2)` the second to last
entry. The set of primes dividing exactly one of `x, y` is finite (all terms are positive), so its
greatest element is `sSup`. Primes in order: if `a(i)` and `a(j)` are primes with `a(i) < a(j)`
then `i < j`.
-/

namespace OMA.S_oeis_a367082

open Classical in
/-- The prime whose least novel multiple is the next term, given the last two terms `x`, `y`. -/
noncomputable def q (x y : ℕ) : ℕ :=
  if (∃ p : ℕ, p.Prime ∧ (p ∣ x ↔ ¬ p ∣ y)) then sSup {p : ℕ | p.Prime ∧ (p ∣ x ↔ ¬ p ∣ y)}
  else sInf {p : ℕ | p.Prime ∧ ¬ p ∣ x ∧ ¬ p ∣ y}

/-- The next term after the list `L = [a(1), ..., a(n-1)]`. -/
noncomputable def next (L : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ L ∧ q (L.getLastD 0) (L.dropLast.getLastD 0) ∣ m}

/-- `terms k = [a(1), ..., a(k+2)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1, 2]
  | k + 1 => terms k ++ [next (terms k)]

/-- A367082(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (terms n).getD (n - 1) 0

theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} ∧
    ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → (a i).Prime → (a j).Prime → a i < a j → i < j := by
  sorry

end OMA.S_oeis_a367082
