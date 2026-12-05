import OMAReductions.R_Erdos1094_erdos_1094_R1_H1_R1
import Mathlib

-- Step Erdos1094.erdos_1094.R1.H1.R1.H2
theorem OMA.solution : OMA.R_Erdos1094_erdos_1094_R1_H1_R1.H2 := by
  intro n k hk h2k hmin
  have hdesc : ∀ K j : ℕ, j < K → (n - j) ∣ n.descFactorial K := by
    intro K
    induction K with
    | zero => intro j hj; omega
    | succ K ih =>
      intro j hj
      rw [Nat.descFactorial_succ]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
      · exact Dvd.dvd.mul_left (ih j h) _
      · subst h; exact Dvd.intro _ rfl
  have hdm := Nat.div_add_mod n k
  have hmod := Nat.mod_lt n hk
  have hq : 2 ≤ n / k := (Nat.le_div_iff_mul_le hk).mpr (by linarith)
  set m := k * (n / k) with hm
  have hmdvd : m ∣ k.factorial * n.choose k := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    have := hdesc k (n % k) hmod
    rwa [show n - n % k = m by omega] at this
  have hcop : Nat.Coprime m (n.choose k) := by
    apply Nat.coprime_of_dvd
    intro p hp hpm hpc
    have h1 : (n.choose k).minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le hpc
    have h2 : max (n / k) k < p := lt_of_lt_of_le hmin h1
    rcases (Nat.Prime.dvd_mul hp).mp hpm with h | h
    · have := Nat.le_of_dvd hk h
      have := le_max_right (n / k) k
      omega
    · have := Nat.le_of_dvd (by omega) h
      have := le_max_left (n / k) k
      omega
  have hmf : m ∣ k.factorial := hcop.dvd_of_dvd_mul_right hmdvd
  have := Nat.le_of_dvd (Nat.factorial_pos k) hmf
  omega
