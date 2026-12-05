import Mathlib

/-!
# OEIS A224292: permutations avoiding 1234 with exactly one 1243

Source: https://oeis.org/A224292
Credit: Sudharsan Rajendiran

A224292(n) (offset 1) is the number of permutations of length `n` avoiding the pattern 1234 and
containing exactly 1 occurrence of the pattern 1243. The OEIS entry lists three exact conjectures
(November 2026):
* (Pedro Ferreira Pereira) D-finite with recurrence
  `3(n+2)(n-4)a(n) - (17n^2-58n+75)a(n-1) - 3(n^2-8n+18)a(n-2) + (n-3)(n-5)a(n-3) = 0`;
* (Vaclav Kotesovec) for `n ≥ 3`,
  `(n-4)(n+2)(14n-37)a(n) = 6(14n^3-86n^2+185n-140)a(n-1) - (n-4)(n-2)(14n-23)a(n-2)`;
* (Pedro Ferreira Pereira) g.f.
  `(1 - 10x + 29x^2 - 24x^3 + 4x^4 - (1 - 7x + 12x^2 - 4x^3) sqrt(1 - 6x + x^2)) / (8x^2)`.
We state all three as a conjunction (the asymptotic conjecture is omitted).

Formalization conventions: a permutation of length `n` is `σ : Equiv.Perm (Fin n)`; an occurrence
of a pattern `q : Fin 4 → ℕ` is a strictly increasing choice of 4 positions `idx : Fin 4 → Fin n`
such that `σ (idx i) < σ (idx j) ↔ q i < q j` for all `i, j`. Recurrences are over `ℤ`; the first
recurrence is stated for `n ≥ 4` (the smallest `n` for which `a(n-3)` lies in the offset range),
the second for `n ≥ 3` as stated. The g.f. is `Sum_{n ≥ 1} a(n) x^n` (the constant term is 0),
over `ℚ`; the square root is the unique power series `S` with `S^2 = 1 - 6x + x^2` and constant
term 1, and the division by `8x^2` is multiplied across.
-/

namespace OMA.S_oeis_a224292

/-- The number of occurrences of the pattern `q` (given by its values on `Fin 4`) in `σ`. -/
def occ {n : ℕ} (σ : Equiv.Perm (Fin n)) (q : Fin 4 → ℕ) : ℕ :=
  (Finset.univ.filter (fun idx : Fin 4 → Fin n =>
    (∀ i j : Fin 4, i < j → idx i < idx j) ∧
      ∀ i j : Fin 4, (σ (idx i) < σ (idx j) ↔ q i < q j))).card

/-- A224292(n): permutations of length `n` avoiding 1234 with exactly one occurrence of 1243. -/
def a (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
    occ σ ![1, 2, 3, 4] = 0 ∧ occ σ ![1, 2, 4, 3] = 1)).card

open PowerSeries in
theorem main :
    (∀ n : ℕ, 4 ≤ n →
      3 * ((n : ℤ) + 2) * ((n : ℤ) - 4) * a n - (17 * (n : ℤ) ^ 2 - 58 * n + 75) * a (n - 1)
        - 3 * ((n : ℤ) ^ 2 - 8 * n + 18) * a (n - 2) + ((n : ℤ) - 3) * ((n : ℤ) - 5) * a (n - 3)
        = 0) ∧
    (∀ n : ℕ, 3 ≤ n →
      ((n : ℤ) - 4) * ((n : ℤ) + 2) * (14 * (n : ℤ) - 37) * a n =
        6 * (14 * (n : ℤ) ^ 3 - 86 * n ^ 2 + 185 * n - 140) * a (n - 1)
          - ((n : ℤ) - 4) * ((n : ℤ) - 2) * (14 * (n : ℤ) - 23) * a (n - 2)) ∧
    (∀ S : PowerSeries ℚ, S ^ 2 = 1 - 6 * X + X ^ 2 → constantCoeff S = 1 →
      8 * X ^ 2 * (PowerSeries.mk fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) =
        (1 - 10 * X + 29 * X ^ 2 - 24 * X ^ 3 + 4 * X ^ 4)
          - (1 - 7 * X + 12 * X ^ 2 - 4 * X ^ 3) * S) := by
  sorry

end OMA.S_oeis_a224292
