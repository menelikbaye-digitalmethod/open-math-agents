import OMAStatements.S_oeis_a292764

-- Reduction oeis-a292764.R1 of A292764: Minimal number of moves for the cyclic variant of Hanoi's tower for 4 pegs and n disks, with the final peg two steps away.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A292764: Zimmermann's recurrence plus initial values give Barker's formulas

* `H1` (open core): minimal move counts `a n` exist for every `n` and satisfy Zimmermann's
  recurrence `a(n) = a(n-1) + 2 a(n-3) + c(n)` for `n ≥ 9` (`c = 18` for odd `n`, `14` for even).
* `H2` (finite, provable by search over the `4 ^ n` configurations): the exact minima for
  `n ≤ 8` are `0, 2, 8, 18, 36, 66, 120, 210, 360`. A BFS with exactly these move rules confirms
  them (64501 states visited for `n = 8`), and they match the OEIS data.

`main` derives everything else:
* `a 9 = 618` and `a 10 = 1052` from the recurrence;
* Barker's five-term recurrence for `n > 10`, as the difference of the recurrence at `n` and
  `n - 2` (where `c(n) = c(n-2)`);
* the generating-function identity, coefficient by coefficient. Coefficients up to `10` come from
  the values; beyond `10` they vanish by the five-term recurrence.

This is the same shape as the reduction of the three-step sibling `oeis-a338089` (PR #113894).
-/

namespace OMA.R_oeis_a292764_R1

open OMA.S_oeis_a292764 PowerSeries

/-- Minimal move counts exist and satisfy Zimmermann's recurrence from `n = 9` on. -/
def H1 : Prop :=
  ∃ a : ℕ → ℕ, (∀ n, IsLeast {moves | CanTransfer n moves} (a n)) ∧
    (∀ n ≥ 9, a n = a (n - 1) + 2 * a (n - 3) + (if Odd n then 18 else 14))

/-- The exact minima for at most eight disks. -/
def H2 : Prop :=
  IsLeast {moves | CanTransfer 0 moves} 0 ∧ IsLeast {moves | CanTransfer 1 moves} 2 ∧
    IsLeast {moves | CanTransfer 2 moves} 8 ∧ IsLeast {moves | CanTransfer 3 moves} 18 ∧
    IsLeast {moves | CanTransfer 4 moves} 36 ∧ IsLeast {moves | CanTransfer 5 moves} 66 ∧
    IsLeast {moves | CanTransfer 6 moves} 120 ∧ IsLeast {moves | CanTransfer 7 moves} 210 ∧
    IsLeast {moves | CanTransfer 8 moves} 360

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a292764.main := by
  rintro ⟨a, ha, hrec⟩ ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
  have e0 : a 0 = 0 := (ha 0).unique h0
  have e1 : a 1 = 2 := (ha 1).unique h1
  have e2 : a 2 = 8 := (ha 2).unique h2
  have e3 : a 3 = 18 := (ha 3).unique h3
  have e4 : a 4 = 36 := (ha 4).unique h4
  have e5 : a 5 = 66 := (ha 5).unique h5
  have e6 : a 6 = 120 := (ha 6).unique h6
  have e7 : a 7 = 210 := (ha 7).unique h7
  have e8 : a 8 = 360 := (ha 8).unique h8
  have e9 : a 9 = 618 := by
    have r := hrec 9 (by norm_num)
    rw [if_pos (by decide : Odd 9)] at r
    rw [r, show 9 - 1 = 8 by rfl, show 9 - 3 = 6 by rfl, e8, e6]
  have e10 : a 10 = 1052 := by
    have r := hrec 10 (by norm_num)
    rw [if_neg (by decide : ¬ Odd 10)] at r
    rw [r, show 10 - 1 = 9 by rfl, show 10 - 3 = 7 by rfl, e9, e7]
  have h5term : ∀ n > 10, a n + 2 * a (n - 5) = a (n - 1) + a (n - 2) + a (n - 3) := by
    intro n hn
    have r1 := hrec n (by omega)
    have r2 := hrec (n - 2) (by omega)
    rw [show n - 2 - 1 = n - 3 by omega, show n - 2 - 3 = n - 5 by omega] at r2
    have hodd : Odd n ↔ Odd (n - 2) := by
      rw [Nat.odd_iff, Nat.odd_iff]
      omega
    simp only [hodd] at r1
    split_ifs at r1 r2 <;> omega
  refine ⟨a, ha, hrec, h5term, ?_⟩
  dsimp only
  have hD : ((1 - X) * (1 + X) * (1 - X - 2 * X ^ 3) * PowerSeries.mk (fun n => (a n : ℚ)) :
      PowerSeries ℚ) =
      PowerSeries.mk (fun n => (a n : ℚ)) - X ^ 1 * PowerSeries.mk (fun n => (a n : ℚ)) -
        X ^ 2 * PowerSeries.mk (fun n => (a n : ℚ)) - X ^ 3 * PowerSeries.mk (fun n => (a n : ℚ)) +
        C (2 : ℚ) * (X ^ 5 * PowerSeries.mk (fun n => (a n : ℚ))) := by
    simp only [map_ofNat]
    ring
  have hR : (2 * X * (1 + 3 * X + 4 * X ^ 2 + 4 * X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5 + 2 * X ^ 6 -
      2 * X ^ 9) : PowerSeries ℚ) =
      C (2 : ℚ) * X ^ 1 + C (6 : ℚ) * X ^ 2 + C (8 : ℚ) * X ^ 3 + C (8 : ℚ) * X ^ 4 +
        C (4 : ℚ) * X ^ 5 + C (4 : ℚ) * X ^ 6 + C (4 : ℚ) * X ^ 7 - C (4 : ℚ) * X ^ 10 := by
    simp only [map_ofNat]
    ring
  rw [hD, hR]
  ext n
  simp only [map_sub, map_add, coeff_mk, coeff_X_pow_mul', coeff_C_mul, coeff_X_pow]
  rcases (show n ≤ 10 ∨ 11 ≤ n by omega) with hn | hn
  · interval_cases n <;> simp [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10] <;> norm_num
  · have h := h5term n (by omega)
    have hq : ((a n + 2 * a (n - 5) : ℕ) : ℚ) = ((a (n - 1) + a (n - 2) + a (n - 3) : ℕ) : ℚ) := by
      rw [h]
    push_cast at hq
    rw [if_pos (by omega : 1 ≤ n), if_pos (by omega : 2 ≤ n), if_pos (by omega : 3 ≤ n),
      if_pos (by omega : 5 ≤ n), if_neg (by omega : n ≠ 1), if_neg (by omega : n ≠ 2),
      if_neg (by omega : n ≠ 3), if_neg (by omega : n ≠ 4), if_neg (by omega : n ≠ 5),
      if_neg (by omega : n ≠ 6), if_neg (by omega : n ≠ 7), if_neg (by omega : n ≠ 10)]
    linarith

end OMA.R_oeis_a292764_R1
