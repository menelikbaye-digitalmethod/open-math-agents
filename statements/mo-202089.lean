import Mathlib

/-!
# Time to generate a filled-in sub-checkered board (Zarankiewicz problem)

Source: https://mathoverflow.net/questions/202089

On an `m × n` checkered board, pieces are placed on empty squares one at a time,
forming a subset `E : Finset (Fin m × Fin n)`. A filled `s × t` sub-board (with
not necessarily adjacent rows or columns) is a Cartesian product `A ×ˢ B ⊆ E` with
`A.card = s` and `B.card = t`. The minimum number of pieces guaranteeing an `s × t`
filled sub-board is the Zarankiewicz number `z(m, n; s, t)` (with no closed form
known in general).

This theorem formalizes the classical Zarankiewicz / Kővári–Sós–Turán
characterization and bounds:
1. Exact `s = 1` threshold (`z(m, n; 1, t) = m * (t - 1) + 1`): for `1 ≤ t ≤ n`,
   every set `E` with `m * (t - 1) < E.card` contains a `1 × t` sub-board, and this
   is sharp (there exists `E` of size `m * (t - 1)` avoiding `1 × t`).
2. General Kővári–Sós–Turán upper bound: for `1 ≤ s`, `1 ≤ t`, and any `E` avoiding
   an `s × t` sub-board, both the integer-binomial double-counting inequality
   `∑ c, Nat.choose d(c) s ≤ (t - 1) * Nat.choose m s`, the explicit real-power bound
   `E.card ≤ (t - 1)^(1/s) * m * n^(1 - 1/s) + (s - 1) * n`, and its symmetric
   row/column dual hold.
3. Sharper Reiman bound for `s = t = 2` (`K_{2,2}`-free): for `0 < n` and any `E`
   avoiding a `2 × 2` sub-board,
   `E.card ≤ (n / 2) * (1 + √(1 + 4 * m * (m - 1) / n))`.
4. Exact Fano-plane sharpness `z(7, 7; 2, 2) = 22`: every `E` on `7 × 7` with
   `22 ≤ E.card` contains a `2 × 2` sub-board, while there exists `E` (from the Fano
   plane incidence matrix) with `E.card = 21` and no `2 × 2` sub-board.
-/

namespace OMA.S_mo_202089

/-- `E` contains a filled `s × t` sub-board (not necessarily adjacent rows or columns). -/
def HasSubboard {m n : ℕ} (E : Finset (Fin m × Fin n)) (s t : ℕ) : Prop :=
  ∃ A : Finset (Fin m), ∃ B : Finset (Fin n),
    A.card = s ∧ B.card = t ∧ A ×ˢ B ⊆ E

theorem main :
    -- (1) Exact threshold for s = 1: z(m, n; 1, t) = m * (t - 1) + 1
    (∀ m n t : ℕ, 1 ≤ t → t ≤ n →
      (∀ E : Finset (Fin m × Fin n), m * (t - 1) < E.card → HasSubboard E 1 t) ∧
      (∃ E : Finset (Fin m × Fin n), E.card = m * (t - 1) ∧ ¬ HasSubboard E 1 t)) ∧
    -- (2) General Kővári–Sós–Turán upper bound (double-counting, explicit real-power, and symmetric)
    (∀ m n s t : ℕ, 1 ≤ s → 1 ≤ t →
      ∀ E : Finset (Fin m × Fin n), ¬ HasSubboard E s t →
        (∑ c : Fin n, Nat.choose ((E.filter (fun p => p.2 = c)).card) s ≤
          (t - 1) * Nat.choose m s) ∧
        ((E.card : ℝ) ≤
          ((t : ℝ) - 1) ^ (1 / (s : ℝ)) * (m : ℝ) * (n : ℝ) ^ (1 - 1 / (s : ℝ)) +
            ((s : ℝ) - 1) * (n : ℝ)) ∧
        ((E.card : ℝ) ≤
          ((s : ℝ) - 1) ^ (1 / (t : ℝ)) * (n : ℝ) * (m : ℝ) ^ (1 - 1 / (t : ℝ)) +
            ((t : ℝ) - 1) * (m : ℝ))) ∧
    -- (3) Sharper Reiman bound for s = t = 2
    (∀ m n : ℕ, 0 < n →
      ∀ E : Finset (Fin m × Fin n), ¬ HasSubboard E 2 2 →
        (E.card : ℝ) ≤
          ((n : ℝ) / 2) * (1 + Real.sqrt (1 + 4 * (m : ℝ) * ((m : ℝ) - 1) / (n : ℝ)))) ∧
    -- (4) Exact Fano-plane sharpness: z(7, 7; 2, 2) = 22
    ((∀ E : Finset (Fin 7 × Fin 7), 22 ≤ E.card → HasSubboard E 2 2) ∧
      (∃ E : Finset (Fin 7 × Fin 7), E.card = 21 ∧ ¬ HasSubboard E 2 2)) := by
  sorry

end OMA.S_mo_202089
