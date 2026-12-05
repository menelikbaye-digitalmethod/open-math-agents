import Mathlib

/-!
# OEIS A181198: 4 X n arrays increasing along rows, columns, diagonals and antidiagonals

Source: https://oeis.org/A181198
Credit: Sudharsan Rajendiran

A181198(n) is the number of 4 X n matrices containing a permutation of `1..4n` in increasing order
rowwise, columnwise, diagonally and (downwards) antidiagonally. Christoph Koutschan conjectured
(February 2023) the order-2 recurrence
`3(n+1)(2n+3)(3n+4)(3n+5)(7n^2-1)(n+2)^3 a(n+2) - 8(n+1)(2n+1)(4n+3)(4n+5)(364n^5+84n^4-1025n^3-534n^2+157n+54) a(n+1) - 64(2n-1)^2(2n+1)(4n-1)(4n+1)(4n+3)(4n+5)(7n^2+14n+6) a(n) = 0`
and, for `n > 1`, the closed form
`a(n) = (-64)^n (n-1) (-1/2)_{2n} (1/2)_n / (4 (3n)!) * (-1 + 3 Sum_{k=2..n-1} (-4)^k (7k^2-1) / ((k-1) k (k+1)^2 (2k-1)^2 (2k+1)^3) binomial(3k,2k) binomial(k+1/2,k))`,
with `(x)_m` the Pochhammer symbol (rising factorial). We state both: the recurrence over `ℤ` for
`n ≥ 1` (the offset of the sequence is 1) and the closed form over `ℚ` for `n ≥ 2`.

Conventions: a matrix is `M : Fin 4 → Fin n → ℕ` with entries in `1..4n` and pairwise distinct
entries (so the entries are a permutation of `1..4n`); increasing means `M i j < M i (j+1)`,
`M i j < M (i+1) j`, `M i j < M (i+1) (j+1)` and, downwards along antidiagonals,
`M i (j+1) < M (i+1) j`. The rising factorial `(x)_m` is `(ascPochhammer ℚ m).eval x` and the
generalized binomial `binomial(x, k)` is `(descPochhammer ℚ k).eval x / k!`.
-/

namespace OMA.S_oeis_a181198

/-- The increasing conditions on a 4 X n matrix. -/
def Incr (n : ℕ) (M : Fin 4 → Fin n → ℕ) : Prop :=
  (∀ i : Fin 4, ∀ j j' : Fin n, j.val + 1 = j'.val → M i j < M i j') ∧
  (∀ i i' : Fin 4, ∀ j : Fin n, i.val + 1 = i'.val → M i j < M i' j) ∧
  (∀ i i' : Fin 4, ∀ j j' : Fin n, i.val + 1 = i'.val → j.val + 1 = j'.val →
    M i j < M i' j' ∧ M i j' < M i' j)

open Classical in
/-- A181198(n): the number of such 4 X n matrices. -/
noncomputable def a (n : ℕ) : ℕ :=
  ((Fintype.piFinset fun _ : Fin 4 => Fintype.piFinset fun _ : Fin n => Finset.Icc 1 (4 * n)).filter
    (fun M => Function.Injective (fun p : Fin 4 × Fin n => M p.1 p.2) ∧ Incr n M)).card

/-- The rising factorial (Pochhammer symbol) `(x)_m`. -/
noncomputable def poch (x : ℚ) (m : ℕ) : ℚ := (ascPochhammer ℚ m).eval x

/-- The generalized binomial coefficient `binomial(x, k)`. -/
noncomputable def gbinom (x : ℚ) (k : ℕ) : ℚ := (descPochhammer ℚ k).eval x / (k.factorial : ℚ)

theorem main :
    (∀ n : ℕ, 1 ≤ n →
      3 * ((n : ℤ) + 1) * (2 * n + 3) * (3 * n + 4) * (3 * n + 5) * (7 * n ^ 2 - 1) * (n + 2) ^ 3 *
          (a (n + 2) : ℤ)
        - 8 * ((n : ℤ) + 1) * (2 * n + 1) * (4 * n + 3) * (4 * n + 5) *
          (364 * n ^ 5 + 84 * n ^ 4 - 1025 * n ^ 3 - 534 * n ^ 2 + 157 * n + 54) * (a (n + 1) : ℤ)
        - 64 * (2 * (n : ℤ) - 1) ^ 2 * (2 * n + 1) * (4 * n - 1) * (4 * n + 1) * (4 * n + 3) *
          (4 * n + 5) * (7 * n ^ 2 + 14 * n + 6) * (a n : ℤ) = 0) ∧
    (∀ n : ℕ, 2 ≤ n →
      (a n : ℚ) = (-64 : ℚ) ^ n * ((n : ℚ) - 1) * poch (-1 / 2) (2 * n) * poch (1 / 2) n /
        (4 * ((3 * n).factorial : ℚ)) *
        (-1 + 3 * ∑ k ∈ Finset.Ico 2 n,
          (-4 : ℚ) ^ k * (7 * (k : ℚ) ^ 2 - 1) /
            (((k : ℚ) - 1) * k * (k + 1) ^ 2 * (2 * k - 1) ^ 2 * (2 * k + 1) ^ 3) *
            ((Nat.choose (3 * k) (2 * k) : ℕ) : ℚ) * gbinom ((k : ℚ) + 1 / 2) k)) := by
  sorry

end OMA.S_oeis_a181198
