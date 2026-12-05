import OMAStatements.S_oeis_a371761

open OMA.S_oeis_a371761

private lemma azero (n : ℕ) : A (n+1) 0 = 0 := by
  simp [A]

private lemma logpred (n : ℕ) : Nat.log2 (2^(n+1)-1) = n := by
  have hp : 0 < 2^n := pow_pos (by decide) _
  have he : 2^(n+1) = 2 * 2^n := by rw [pow_succ]; omega
  apply (Nat.log2_eq_iff (by omega)).2
  constructor <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a371761.main := by
  intro n
  induction n with
  | zero => intro k; cases k <;> simp [A, B]
  | succ n ih =>
    have hp : 1 < 2 ^ (n + 1) := one_lt_pow₀ (by decide) (Nat.succ_ne_zero _)
    intro k
    rw [B]
    simp only [hp.not_ge, if_false, logpred]
    cases k with
    | zero => simp [azero]
    | succ k =>
      have hsub : 2 ^ (n + 1) - 2 ^ n = 2 ^ n := by simp [pow_succ, Nat.mul_two]
      simp only [if_neg (by omega : ¬ n + 1 + (k + 1) ≤ n + 1), hsub,
        show n + 1 + (k + 1) - n - 1 = k + 1 by omega]
      rw [A]
      exact Finset.sum_congr rfl fun j _ => by rw [ih j]
