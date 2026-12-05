import OMAReductions.R_Erdos396_erdos_396_R6_H2_R3_H2_R1_H2_R1

/-!
# Exponential savings from digit pairs absorb the logarithmic weight
-/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R6_H2_R3_H2_R1_H2_R1.H1 := by
  intro k M
  have hquad : ∀ n : ℕ, n * (n + 5) ≤ 16 * 2 ^ n := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      by_cases h : n ≤ 1
      · interval_cases n <;> norm_num
      · have hstep : 2 * n + 6 ≤ n * (n + 5) := by nlinarith
        rw [pow_succ]
        nlinarith
  have hexp : ∀ B d : ℕ, B + 4 ≤ d → B * (d + 1) ≤ 2 ^ d := by
    intro B d hd
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hd
    clear hd
    induction r with
    | zero =>
      have h1 := hquad B
      have h2 : 2 ^ (B + 4) = 16 * 2 ^ B := by rw [pow_add]; ring
      nlinarith
    | succ r ih =>
      calc
        B * (B + 4 + (r + 1) + 1) ≤ B * (2 * (B + 4 + r + 1)) :=
          Nat.mul_le_mul_left B (by omega)
        _ = 2 * (B * (B + 4 + r + 1)) := by ring
        _ ≤ 2 * 2 ^ (B + 4 + r) := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (B + 4 + (r + 1)) := by rw [← Nat.add_assoc, pow_succ]; ring
  let L_M : ℕ := Nat.log 2 M + 1
  let B : ℕ := (L_M + 10) * (2 * (k + 1))
  let v : ℕ := 4 * (B + 4) + 1
  refine ⟨v, by omega, ?_⟩
  intro p T hp hpT
  let e : ℕ := Nat.log p T
  let d : ℕ := (e - 1) / 4
  have hT_pos : 0 < T := lt_of_lt_of_le (Nat.pow_pos (by omega : 0 < p)) hpT
  have hv_le : v ≤ e := Nat.le_log_of_pow_le (by omega) hpT
  have h4d_le : 4 * d + 1 ≤ e := by omega
  have he_le : e ≤ 4 * d + 4 := by omega
  have hBd : B + 4 ≤ d := by omega
  refine ⟨d, ?_, ?_⟩
  · exact (Nat.pow_le_pow_right (by omega : 0 < p) h4d_le).trans (Nat.pow_log_le_self p (by omega))
  · by_cases hM : M = 0
    · subst hM
      simp
    · let L_p : ℕ := Nat.log 2 p
      have hLp_pos : 1 ≤ L_p := Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega)
      have hp_lt : p < 2 ^ (2 * L_p) :=
        (Nat.lt_pow_succ_log_self (by decide : 1 < 2) p).trans_le
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
      have hM_lt : M < 2 ^ L_M := Nat.lt_pow_succ_log_self (by decide : 1 < 2) M
      have hT_lt : T < p ^ (e + 1) := Nat.lt_pow_succ_log_self (by omega : 1 < p) T
      have hMT_lt : M * T < 2 ^ (L_M + 2 * L_p * (e + 1)) := by
        calc
          M * T < 2 ^ L_M * p ^ (e + 1) := Nat.mul_lt_mul'' hM_lt hT_lt
          _ ≤ 2 ^ L_M * (2 ^ (2 * L_p)) ^ (e + 1) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp_lt.le _)
          _ = 2 ^ (L_M + 2 * L_p * (e + 1)) := by rw [← Nat.pow_mul, ← Nat.pow_add]
      have hlog_le : Nat.log 2 (M * T) ≤ L_M + 2 * L_p * (e + 1) :=
        (Nat.log_lt_of_lt_pow (Nat.mul_ne_zero hM (by omega)) hMT_lt).le
      have hLM_le : L_M ≤ L_p * L_M := Nat.le_mul_of_pos_left L_M (by omega)
      have hlog_fac : Nat.log 2 (M * T) ≤ L_p * (L_M + 2 * (e + 1)) := by nlinarith
      have hlin : L_M + 2 * (e + 1) ≤ (L_M + 10) * (d + 1) := by nlinarith
      have hB_step : (L_M + 2 * (e + 1)) * (2 * (k + 1)) ≤ B * (d + 1) := by
        calc
          (L_M + 2 * (e + 1)) * (2 * (k + 1)) ≤ (L_M + 10) * (d + 1) * (2 * (k + 1)) :=
            Nat.mul_le_mul_right _ hlin
          _ = B * (d + 1) := by dsimp [B]; ring
      calc
        Nat.log 2 (M * T) * (2 * (k + 1)) ≤ L_p * (L_M + 2 * (e + 1)) * (2 * (k + 1)) :=
          Nat.mul_le_mul_right _ hlog_fac
        _ = L_p * ((L_M + 2 * (e + 1)) * (2 * (k + 1))) := by ring
        _ ≤ L_p * (B * (d + 1)) := Nat.mul_le_mul_left _ hB_step
        _ ≤ L_p * 2 ^ d := Nat.mul_le_mul_left _ (hexp B d hBd)
