import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R2_H1_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R2_H1_R1.H1 := by
  intro T k h n hT hn
  let good (a : ℕ) := ∀ d : ℕ, d ∣ a → d % 3 = 1
  have one : good 1 := by
    intro d hd
    rw [Nat.eq_one_of_dvd_one hd]
  have prime {p : ℕ} (hp : Nat.Prime p) (hr : p % 3 = 1) : good p := by
    intro d hd
    rcases (Nat.dvd_prime hp).mp hd with rfl | rfl
    · decide
    · exact hr
  have mul {a b : ℕ} (ha : good a) (hb : good b) : good (a * b) := by
    intro d hd
    obtain ⟨x, y, hx, hy, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
    rw [Nat.mul_mod, ha x hx, hb y hy]
  have power {a : ℕ} (ha : good a) (e : ℕ) : good (a ^ e) := by
    induction e with
    | zero => simpa using one
    | succ e ih => simpa only [pow_succ] using mul ih ha
  have product : good (∏ p ∈ T, p) := by
    apply Finset.prod_induction
    · exact fun _ _ => mul
    · exact one
    · intro p hp
      exact prime (hT p hp).1 (hT p hp).2
  exact mul (mul (power (prime (by norm_num : Nat.Prime 19) (by decide)) k)
    (power (prime (by norm_num : Nat.Prime 181) (by decide)) h)) product n hn
