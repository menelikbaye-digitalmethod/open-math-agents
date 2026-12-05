import OMAReductions.R_oeis_a389835_R1

-- Reduction oeis-a389835.R1.H2.R1 of step oeis-a389835.R1.H2

namespace OMA.R_oeis_a389835_R1_H2_R1

open OMA.S_oeis_a389835

/-- Integer bound on the finite interval above 4366. -/
def H1 : Prop :=
  ∀ k : ℕ, 4366 < k → k ≤ 3000000 → 87 * wt (Nat.fib k) ≤ 32 * k

/-- The proportion of ones in the binary expansion is at most 21/40. -/
def H2 : Prop :=
  ∀ k : ℕ, 3000000 < k → 40 * wt (Nat.fib k) ≤ 21 * (Nat.fib k).size

private theorem fib_step (n : ℕ) : Nat.fib (n + 13) ≤ 128 * Nat.fib (n + 3) := by
  have h3 := Nat.fib_add n 2
  have h4 := Nat.fib_add n 3
  have h13 := Nat.fib_add (n + 3) 9
  change Nat.fib (n + 3) = Nat.fib n * 1 + Nat.fib (n + 1) * 2 at h3
  change Nat.fib (n + 4) = Nat.fib n * 2 + Nat.fib (n + 1) * 3 at h4
  change Nat.fib (n + 13) = Nat.fib (n + 3) * 34 + Nat.fib (n + 4) * 55 at h13
  have hmono := Nat.fib_le_fib_succ (n := n)
  omega

private theorem fib_block_bound (q : ℕ) : Nat.fib (10 * q + 3) < 2 ^ (7 * q + 2) := by
  induction q with
  | zero => decide
  | succ q ih =>
    rw [show 10 * (q + 1) + 3 = 10 * q + 13 by omega,
      show 7 * (q + 1) + 2 = (7 * q + 2) + 7 by omega, pow_add]
    exact (fib_step (10 * q)).trans_lt (by
      simpa [Nat.mul_comm] using Nat.mul_lt_mul_of_pos_left ih (show 0 < 2 ^ 7 by decide))

private theorem fib_size_bound (k : ℕ) : 10 * (Nat.fib k).size ≤ 7 * k + 90 := by
  have hindex : k ≤ 10 * (k / 10 + 1) + 3 := by omega
  have hsize := Nat.size_le.mpr ((Nat.fib_mono hindex).trans_lt (fib_block_bound (k / 10 + 1)))
  omega

theorem main : H1 → H2 → OMA.R_oeis_a389835_R1.H2 := by
  intro hfinite hdensity k hk
  by_contra h
  have hlow : 4366 < k := Nat.lt_of_not_ge h
  have hweight : 87 * wt (Nat.fib k) ≤ 32 * k := by
    by_cases hcut : k ≤ 3000000
    · exact hfinite k hlow hcut
    · have hd := hdensity k (Nat.lt_of_not_ge hcut)
      have hs := fib_size_bound k
      omega
  have hreal : (87 : ℝ) * (wt (Nat.fib k) : ℝ) ≤ 32 * (k : ℝ) := by
    exact_mod_cast hweight
  have he : Real.exp 1 ≤ (87 : ℝ) / 32 := by
    exact Real.exp_one_lt_d9.le.trans (by norm_num)
  have hprod := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (wt (Nat.fib k)))
  change 0 < k ∧ (k : ℝ) < (wt (Nat.fib k) : ℝ) * Real.exp 1 at hk
  linarith [hk.2]

end OMA.R_oeis_a389835_R1_H2_R1
