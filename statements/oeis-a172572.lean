import Mathlib

/-!
# OEIS A172572: 3n X 6 binary arrays with row sums 2 and column sums n

Source: https://oeis.org/A172572
Credit: Sudharsan Rajendiran

A172572(n) is the number of `3n X 6` `0..1` arrays with row sums 2 and column sums `n`. Conjectured
in the entry: a linear recurrence of order 3 and degree 9 (Christoph Koutschan), and, from Peter
Bala (Oct 28 2024), the congruences `a(p) ≡ 90 (mod p^2)` for all primes `p` and
`a(n p^r) ≡ a(n p^(r-1)) (mod p^(2r))` for all primes `p` and all positive integers `n` and `r`.
We state the recurrence and both congruences as a conjunction (the asymptotic claim is omitted).

Conventions: offset 1 (the recurrence is stated for `n ≥ 1`). A row with sum 2 is identified with
the 2-element set of its columns containing a 1, so an array is `f : Fin (3 * n) → Finset (Fin 6)`
with every `f i` of cardinality 2, and the column sum of column `j` is the number of rows `i` with
`j ∈ f i`.
-/

namespace OMA.S_oeis_a172572

/-- A172572(n). -/
noncomputable def a (n : ℕ) : ℕ :=
  ((Fintype.piFinset fun _ : Fin (3 * n) => (Finset.univ : Finset (Fin 6)).powersetCard 2).filter
    (fun f => ∀ j : Fin 6, (Finset.univ.filter fun i => j ∈ f i).card = n)).card

/-- The conjectured recurrence and Bala's congruences. -/
theorem main :
    (∀ n : ℕ, 1 ≤ n →
      ((n : ℤ) + 2) * (n + 3) ^ 5 * (2 * n + 5) * (62 * n ^ 2 + 217 * n + 191) * a (n + 3) -
        9 * ((n : ℤ) + 2) * (3 * n + 7) * (3 * n + 8) *
          (5084 * n ^ 6 + 68634 * n ^ 5 + 383756 * n ^ 4 + 1137319 * n ^ 3 + 1884032 * n ^ 2 +
            1653960 * n + 601185) * a (n + 2) -
        9 * (3 * (n : ℤ) + 4) * (3 * n + 5) * (3 * n + 7) * (3 * n + 8) *
          (31372 * n ^ 5 + 313720 * n ^ 4 + 1227805 * n ^ 3 + 2354425 * n ^ 2 + 2220988 * n +
            827860) * a (n + 1) +
        20250 * ((n : ℤ) + 1) * (3 * n + 1) * (3 * n + 2) * (3 * n + 4) * (3 * n + 5) *
          (3 * n + 7) * (3 * n + 8) * (62 * n ^ 2 + 341 * n + 470) * a n = 0) ∧
    (∀ p : ℕ, p.Prime → (a p : ℤ) ≡ 90 [ZMOD (p : ℤ) ^ 2]) ∧
    (∀ p n r : ℕ, p.Prime → 1 ≤ n → 1 ≤ r →
      (a (n * p ^ r) : ℤ) ≡ a (n * p ^ (r - 1)) [ZMOD (p : ℤ) ^ (2 * r)]) := by
  sorry

end OMA.S_oeis_a172572
