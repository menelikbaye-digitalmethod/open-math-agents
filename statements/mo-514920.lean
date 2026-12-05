import Mathlib

/-!
# When do two binary strings have the same characteristic polynomial?

Source: https://mathoverflow.net/questions/514920 (Philip Weiss, 4 September 2026).

For a binary string `b = b_1 ... b_n ∈ {0, 1}^n`, let `H_b` be the `n × n` symmetric tridiagonal
matrix with `b` on the main diagonal and `1` immediately above and below it, and let `a_n` be the
number of distinct characteristic polynomials `det (X • I - H_b)` as `b` ranges over `{0, 1}^n`.

This statement formalizes the core structural and counting results from the MathOverflow
discussion:

1. Reversal invariance: `H_{b.reverse}` has the same characteristic polynomial as `H_b`.
2. Reversal-orbit upper bound: for every `n ≥ 1`,
   `a_n ≤ 2 ^ (n - 1) + 2 ^ ((n + 1) / 2 - 1)`, the number `r_n` of reversal orbits in `{0, 1}^n`.
3. General block-switching identity: for every binary word `w` and bits `x, y`,
   `w ++ [x] ++ w ++ [y] ++ w` and `w ++ [y] ++ w ++ [x] ++ w` yield the same characteristic
   polynomial, and are neither equal nor reverses whenever `x ≠ y` and `w ≠ w.reverse`.
4. Exponentially large cospectral families: for every `j : ℕ`, there is a set `S` of `2 ^ (j + 1)`
   distinct non-palindromic binary strings of length `3 ^ (j + 1) - 1`, closed under reversal
   (`2 ^ j` reversal orbits), all sharing the same characteristic polynomial.
5. Deficit below the reversal bound at lengths `3 * k + 2`: for every `k ≥ 1`,
   `r_{3k+2} - a_{3k+2} ≥ 2 ^ (k - 1) - 2 ^ ((k + 1) / 2 - 1)`.
6. Non-reversal cospectral pairs at all even lengths `2 * k + 6 ≥ 8`, extending the `n = 8` pair
   `00011011` and `00100111`.
-/

namespace OMA.S_mo_514920

/-- The `n × n` symmetric tridiagonal matrix `H_b` associated with a binary list `b`,
having `b_i ∈ {0, 1}` on the main diagonal and `1` on the super- and subdiagonals. -/
def tridiagMat (b : List Bool) : Matrix (Fin b.length) (Fin b.length) ℤ :=
  fun i j =>
    if i = j then (if b[i] then 1 else 0)
    else if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then 1
    else 0

/-- `distinctCharpolyCount n` is `a_n`, the number of distinct characteristic polynomials
of `H_b` as `b` ranges over `{0, 1}^n`. -/
noncomputable def distinctCharpolyCount (n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin n → Bool)).image fun b =>
    (tridiagMat (List.ofFn b)).charpoly).card

theorem main :
    (∀ b : List Bool, (tridiagMat b.reverse).charpoly = (tridiagMat b).charpoly) ∧
    (∀ n : ℕ, 0 < n → distinctCharpolyCount n ≤ 2 ^ (n - 1) + 2 ^ ((n + 1) / 2 - 1)) ∧
    (∀ (w : List Bool) (x y : Bool),
      (tridiagMat (w ++ [x] ++ w ++ [y] ++ w)).charpoly =
        (tridiagMat (w ++ [y] ++ w ++ [x] ++ w)).charpoly ∧
      (x ≠ y → w ≠ w.reverse →
        w ++ [x] ++ w ++ [y] ++ w ≠ w ++ [y] ++ w ++ [x] ++ w ∧
        (w ++ [x] ++ w ++ [y] ++ w).reverse ≠ w ++ [y] ++ w ++ [x] ++ w)) ∧
    (∀ j : ℕ, ∃ S : Finset (List Bool),
      S.card = 2 ^ (j + 1) ∧
      (∀ w ∈ S, w.length = 3 ^ (j + 1) - 1 ∧ w.reverse ∈ S ∧ w ≠ w.reverse) ∧
      ∃ p : Polynomial ℤ, ∀ w ∈ S, (tridiagMat w).charpoly = p) ∧
    (∀ k : ℕ, 1 ≤ k →
      distinctCharpolyCount (3 * k + 2) + (2 ^ (k - 1) - 2 ^ ((k + 1) / 2 - 1)) ≤
        2 ^ (3 * k + 1) + 2 ^ ((3 * k + 3) / 2 - 1)) ∧
    (∀ k : ℕ, 1 ≤ k → ∃ u v : List Bool,
      u.length = 2 * k + 6 ∧ v.length = 2 * k + 6 ∧
      u ≠ v ∧ u.reverse ≠ v ∧
      (tridiagMat u).charpoly = (tridiagMat v).charpoly) := by
  sorry

end OMA.S_mo_514920
