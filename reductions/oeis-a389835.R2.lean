import OMAStatements.S_oeis_a389835

-- Reduction oeis-a389835.R2: an explicit binary-length bound for Fibonacci numbers.
-- Credit: @perturbedmuffin

namespace OMA.R_oeis_a389835_R2

open OMA.S_oeis_a389835

/-- The proposed last term satisfies the strict inequality. This is the finite
witness from the first reduction. -/
def H1 : Prop :=
  4366 ∈ S

/-- The density of ones in the binary expansion is at most 9/17 after the
proposed last term. This is a pointwise bound on digits and contains no
real-number or Fibonacci growth estimate. -/
def H2 : Prop :=
  ∀ k : ℕ, 4366 < k → 17 * wt (Nat.fib k) ≤ 9 * (Nat.digits 2 (Nat.fib k)).length

/-- The 36-step growth bound follows from two initial comparisons and the same
second-order recurrence on both sides. -/
theorem fib_block (n : ℕ) :
    Nat.fib (n + 5 + 36) ≤ 2 ^ 25 * Nat.fib (n + 5) := by
  refine Nat.twoStepInduction (by decide) (by decide) ?_ n
  intro m h0 h1
  rw [show m + 2 + 5 + 36 = m + 5 + 36 + 2 by omega,
    show m + 2 + 5 = m + 5 + 2 by omega,
    Nat.fib_add_two (n := m + 5 + 36), Nat.fib_add_two (n := m + 5), mul_add]
  exact Nat.add_le_add h0 (by
    simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h1)

/-- For indices at least five, the binary length is at most floor(25 n / 36). -/
theorem fib_lt_pow : ∀ n : ℕ, 5 ≤ n → Nat.fib n < 2 ^ (25 * n / 36) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hsmall : n < 41
    · interval_cases n <;> decide
    · let m := n - 36
      have hm : 5 ≤ m := by omega
      have hpow := ih m (by omega) hm
      have hstep := fib_block (m - 5)
      rw [Nat.sub_add_cancel hm, show m + 36 = n by omega] at hstep
      calc
        Nat.fib n ≤ 2 ^ 25 * Nat.fib m := hstep
        _ < 2 ^ 25 * 2 ^ (25 * m / 36) :=
          Nat.mul_lt_mul_of_pos_left hpow (by decide)
        _ = 2 ^ (25 * n / 36) := by
          rw [← pow_add]
          congr 1
          omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a389835.main := by
  intro hRecord hDensity
  refine ⟨hRecord, ?_⟩
  intro k hk
  by_contra! hlarge
  have hLength := (Nat.digits_length_le_iff (by decide : 1 < 2) (Nat.fib k)).2
    (fib_lt_pow k (by omega))
  have hDensityNat := hDensity k hlarge
  have hWeight : 68 * wt (Nat.fib k) ≤ 25 * k := by omega
  have hWeightReal : (68 : ℝ) * (wt (Nat.fib k) : ℝ) ≤ 25 * (k : ℝ) := by
    exact_mod_cast hWeight
  have hExp : Real.exp 1 ≤ (68 : ℝ) / 25 := by
    have := Real.exp_one_lt_d9
    linarith
  have hBound := mul_le_mul_of_nonneg_left hExp (by positivity : 0 ≤ (wt (Nat.fib k) : ℝ))
  exact (not_lt_of_ge (show (wt (Nat.fib k) : ℝ) * Real.exp 1 ≤ (k : ℝ) by linarith)) hk.2

end OMA.R_oeis_a389835_R2
