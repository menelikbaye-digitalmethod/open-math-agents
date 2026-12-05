import OMAReductions.R_Erdos396_erdos_396_R11_H2_R1_H2_R1

-- Step Erdős 396 R11.H2.R1.H2.R1.H1.
-- Credit: @parton69, Codex (GPT-6.2 Astra).

/-!
For a number of the form `p ^ e * q + i`, deleting the first `e` digits preserves
the upper-digit count when `i ≤ p / 2`. Above the cube-root threshold, at most
the units digit of `q` contributes to the count.
-/

namespace OMA.R_Erdos396_erdos_396_R11_H2_R1_H2_R1

private def high (p n : ℕ) : ℕ := ((Nat.digits p n).filter fun d => p / 2 < d).length

private theorem high_add {p x y : ℕ} (hp : 2 ≤ p) (hx : x ≤ p / 2) (hy : 0 < y) :
    high p (x + p * y) = high p y := by
  unfold high
  rw [Nat.digits_add p (by omega) x y (by omega) (Or.inr hy.ne')]
  simp [not_lt.mpr hx]

private theorem high_mul_power {p q : ℕ} (hp : 2 ≤ p) (hq : 0 < q) (e : ℕ) :
    high p (p ^ e * q) = high p q := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ', mul_assoc, ← zero_add (p * (p ^ e * q))]
    exact (high_add hp (Nat.zero_le _) (by positivity)).trans ih

private theorem high_small {p q : ℕ} (hp : 2 ≤ p) (hq : q ≤ p / 2) :
    high p q = 0 := by
  by_cases hz : q = 0
  · simp [high, hz]
  · rw [high, Nat.digits_of_lt _ _ hz (by omega)]
    simp [not_lt.mpr hq]

private theorem high_of_two_digits {p q : ℕ} (hp : 2 ≤ p) (hq : 0 < q)
    (hquot : q / p ≤ p / 2) :
    high p q = if p / 2 < q % p then 1 else 0 := by
  have ht := high_small hp hquot
  unfold high at ht ⊢
  rw [Nat.digits_def' (by omega) hq]
  by_cases h : p / 2 < q % p <;> simp [h, ht]

theorem certified_digits : H1 := by
  intro p n e q i hp he hq hi hn
  change high p n = high p q ∧
    (2 * n < p ^ 3 → (e ≤ high p q ↔ e = 1 ∧ p / 2 < q % p))
  have hval : high p n = high p q := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
    rw [hn, pow_succ', mul_assoc, add_comm (p * (p ^ d * q)) i]
    exact (high_add hp hi (by positivity)).trans (high_mul_power hp hq d)
  refine ⟨hval, ?_⟩
  intro hcube
  have hpn : p * q ≤ n := by
    calc p * q = p ^ 1 * q := by rw [pow_one]
      _ ≤ p ^ e * q := Nat.mul_le_mul_right q (Nat.pow_le_pow_right (by omega) (by omega))
      _ ≤ n := by omega
  have hqdiv : p ^ 2 * (q / p) ≤ n := by
    calc p ^ 2 * (q / p) = p * (p * (q / p)) := by ring
      _ ≤ p * q := Nat.mul_le_mul_left p (Nat.mul_div_le q p)
      _ ≤ n := hpn
  have hquot : q / p ≤ p / 2 := by
    have hmul : p ^ 2 * (2 * (q / p)) < p ^ 2 * p := by
      calc p ^ 2 * (2 * (q / p)) = 2 * (p ^ 2 * (q / p)) := by ring
        _ ≤ 2 * n := Nat.mul_le_mul_left 2 hqdiv
        _ < p ^ 2 * p := by rw [← pow_succ]; exact hcube
    have hsmall := Nat.lt_of_mul_lt_mul_left hmul
    omega
  rw [high_of_two_digits hp hq hquot]
  split <;> omega

end OMA.R_Erdos396_erdos_396_R11_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R11_H2_R1_H2_R1.H1 :=
  OMA.R_Erdos396_erdos_396_R11_H2_R1_H2_R1.certified_digits
