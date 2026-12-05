import OMAReductions.R_Brocard_brocard_conjecture_ferreira_large_n_R2_H2_R2

/-!
# Lower bound for the odd-cutoff sieve density

When the cutoff increases from u to u+2, at most the odd number u+2 enters the
prime product. Its squared factor satisfies (u+2)(1−1/(u+2))² ≥ u.
-/

open Finset

theorem OMA.solution : OMA.R_Brocard_brocard_conjecture_ferreira_large_n_R2_H2_R2.H1 := by
  intro m
  induction m with
  | zero =>
    change 1 ≤ 4 * (3 : ℝ) * (∏ r ∈ Nat.primesLE 3, (1 - 1 / (r : ℝ))) ^ 2
    have hset : Nat.primesLE 3 = {2, 3} := by decide
    norm_num [hset]
  | succ m ih =>
    let u := 2 * m + 3
    let P := ∏ r ∈ Nat.primesLE u, (1 - 1 / (r : ℝ))
    change 1 ≤ 4 * (u : ℝ) * P ^ 2 at ih
    have hs : 2 * (m + 1) + 3 = u + 2 := by dsimp [u]; omega
    dsimp only
    rw [hs]
    have hn : ¬ (u + 1).Prime := by
      intro hp
      rcases hp.eq_two_or_odd with h | h <;> dsimp [u] at h <;> omega
    have hsame : Nat.primesLE (u + 1) = Nat.primesLE u := by
      rw [Nat.primesLE_succ, if_neg hn]
    by_cases hp : (u + 2).Prime
    · have hset : Nat.primesLE (u + 2) = insert (u + 2) (Nat.primesLE u) := by
        rw [Nat.primesLE_succ, if_pos hp, hsame]
      have hnot : u + 2 ∉ Nat.primesLE u := by simp [Nat.mem_primesLE]
      rw [hset, prod_insert hnot]
      push_cast
      change 1 ≤ 4 * ((u : ℝ) + 2) *
        ((1 - 1 / ((u : ℝ) + 2)) * P) ^ 2
      have hu : 0 < (u : ℝ) + 2 := by positivity
      have hstep : (u : ℝ) ≤ (u + 2) * (1 - 1 / ((u : ℝ) + 2)) ^ 2 := by
        field_simp
        nlinarith
      nlinarith only [ih, mul_le_mul_of_nonneg_right hstep (sq_nonneg P)]
    · have hset : Nat.primesLE (u + 2) = Nat.primesLE u := by
        rw [Nat.primesLE_succ, if_neg hp, hsame]
      rw [hset]
      push_cast
      change 1 ≤ 4 * ((u : ℝ) + 2) * P ^ 2
      nlinarith [sq_nonneg P]
