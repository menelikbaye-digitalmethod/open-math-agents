import Mathlib

/-!
# OEIS A268369: 3 X n arrays containing n copies of 0..2 with equal row sums

Source: https://oeis.org/A268369
Credit: Sudharsan Rajendiran

A268369(n) is the number of `3 X n` arrays containing `n` copies of each of `0, 1, 2` with all
row sums equal (offset 1). R. J. Mathar conjectured (Feb 2016) the P-recurrence
`n^4 (1057 n^2 - 3473 n + 2902) a(n)
 - (n-1) (14798 n^5 - 63420 n^4 + 104199 n^3 - 81821 n^2 + 31698 n - 4968) a(n-1)
 + (-235711 n^6 + 1717323 n^5 - 5084885 n^4 + 7773081 n^3 - 6422772 n^2 + 2716308 n - 472176) a(n-2)
 - 96 (6n - 11) (6n - 13) (1057 n^2 - 1359 n + 486) (n-2)^2 a(n-3) = 0`.
No range is given; we state it for all `n ≥ 4`, where every index is `≥ 1` (it holds numerically
for `4 ≤ n ≤ 39`).

Conventions: an array is `A : Fin 3 → Fin n → Fin 3` (row, column, entry); each value `v` occurs
exactly `n` times among the `3 n` entries, and all three row sums (entries read as naturals) are
equal. The recurrence is stated over `ℤ`.
-/

namespace OMA.S_oeis_a268369

/-- A268369(n): the number of `3 X n` arrays over `{0, 1, 2}` with `n` copies of each value and
equal row sums. -/
def a (n : ℕ) : ℕ :=
  (((Finset.univ : Finset (Fin 3 → Fin n → Fin 3)).filter fun A =>
      ∀ v : Fin 3, ((Finset.univ : Finset (Fin 3 × Fin n)).filter fun p => A p.1 p.2 = v).card = n).filter
    fun A => ∀ i j : Fin 3, ∑ k, (A i k : ℕ) = ∑ k, (A j k : ℕ)).card

theorem main : ∀ n : ℕ, 4 ≤ n →
    (n : ℤ) ^ 4 * (1057 * n ^ 2 - 3473 * n + 2902) * a n
      - (n - 1) * (14798 * n ^ 5 - 63420 * n ^ 4 + 104199 * n ^ 3 - 81821 * n ^ 2 + 31698 * n - 4968)
        * a (n - 1)
      + (-235711 * n ^ 6 + 1717323 * n ^ 5 - 5084885 * n ^ 4 + 7773081 * n ^ 3 - 6422772 * n ^ 2
        + 2716308 * n - 472176) * a (n - 2)
      - 96 * (6 * n - 11) * (6 * n - 13) * (1057 * n ^ 2 - 1359 * n + 486) * (n - 2) ^ 2 * a (n - 3)
      = 0 := by
  sorry

end OMA.S_oeis_a268369
