import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R4_H2_R2

theorem OMAgcd_L2 (T : Finset ℕ) (e : ℕ → ℕ) (m : ℕ) :
    Nat.gcd (∏ q ∈ T, q ^ e q) m ∣ ∏ q ∈ T, Nat.gcd (q ^ e q) m := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have h := Nat.gcd_mul_right_dvd_mul_gcd m (a ^ e a) (∏ q ∈ s, q ^ e q)
    rw [Nat.gcd_comm (a ^ e a * _) m, Nat.gcd_comm (a ^ e a) m]
    exact h.trans (Nat.mul_dvd_mul_left _ (by rw [Nat.gcd_comm]; exact ih))

theorem OMAgcd_L1 (T : Finset ℕ) (e : ℕ → ℕ) (m B : ℕ) (hp : ∀ q ∈ T, q.Prime)
    (hB : ∀ q ∈ T, Nat.gcd (q ^ e q) m ≤ B) :
    ∏ q ∈ T, Nat.gcd (q ^ e q) m ∣ B.factorial := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hpa : a.Prime := hp a (Finset.mem_insert_self a s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hp q (Finset.mem_insert_of_mem hq)
    have ih' := ih hs (fun q hq => hB q (Finset.mem_insert_of_mem hq))
    have hpos : 0 < Nat.gcd (a ^ e a) m := Nat.gcd_pos_of_pos_left _ (pow_pos hpa.pos _)
    have h1 : Nat.gcd (a ^ e a) m ∣ B.factorial :=
      Nat.dvd_factorial hpos (hB a (Finset.mem_insert_self a s))
    have hcop : Nat.Coprime (Nat.gcd (a ^ e a) m) (∏ q ∈ s, Nat.gcd (q ^ e q) m) := by
      apply Nat.Coprime.prod_right
      intro q hq
      have hne : a ≠ q := fun h => ha (h ▸ hq)
      have hc : Nat.Coprime (a ^ e a) (q ^ e q) :=
        Nat.Coprime.pow _ _ ((Nat.coprime_primes hpa (hs q hq)).mpr hne)
      exact Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_left _ _)
        (Nat.Coprime.coprime_dvd_right (Nat.gcd_dvd_left _ _) hc)
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h1 ih'

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R4_H2_R2.H1 := by
  intro T e m B hp hB
  exact (OMAgcd_L2 T e m).trans (OMAgcd_L1 T e m B hp hB)
