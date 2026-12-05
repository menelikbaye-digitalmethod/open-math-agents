import OMAReductions.R_Andrica_andrica_conjecture_R3

theorem OMA.solution : OMA.R_Andrica_andrica_conjecture_R3.H1 := by
  intro h n
  have hmono : n.nth Nat.Prime < (n + 1).nth Nat.Prime :=
    Nat.nth_strictMono Nat.infinite_setOf_prime (Nat.lt_succ_self n)
  set p := n.nth Nat.Prime
  set q := (n + 1).nth Nat.Prime
  set g := q - p - 1
  have hq : q = p + 1 + g := by omega
  have hg2 : g ^ 2 < 4 * p := h n
  have hg2R : (g : ℝ) ^ 2 < 4 * (p : ℝ) := by exact_mod_cast hg2
  have hsq : Real.sqrt (p : ℝ) ^ 2 = (p : ℝ) := Real.sq_sqrt (Nat.cast_nonneg p)
  have hsqrt_nn : 0 ≤ Real.sqrt (p : ℝ) := Real.sqrt_nonneg _
  have hg_lt : (g : ℝ) < 2 * Real.sqrt (p : ℝ) := by
    by_contra hge
    push_neg at hge
    have : (2 * Real.sqrt (p : ℝ)) ^ 2 ≤ (g : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hqR : (q : ℝ) = (p : ℝ) + 1 + (g : ℝ) := by exact_mod_cast hq
  have hq_lt : (q : ℝ) < (Real.sqrt (p : ℝ) + 1) ^ 2 := by nlinarith
  have hsqrt_q : Real.sqrt (q : ℝ) < Real.sqrt (p : ℝ) + 1 := by
    rw [Real.sqrt_lt' (by positivity)]
    exact hq_lt
  linarith
