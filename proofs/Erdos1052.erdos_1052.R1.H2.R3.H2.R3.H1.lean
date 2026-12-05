import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R3

/-!
# Step Erdos1052.erdos_1052.R1.H2.R3.H2.R3.H1

`1 + 2 ^ a` divides the left side, hence `2 ^ (a + 1) * ∏ p ^ e p`; for `a ≥ 1` it is odd, so coprime to `2 ^ (a + 1)`, and divides `∏ p ^ e p`. A prime `q ∣ 1 + 2 ^ a` then divides some `p ^ e p`, hence `p`, so `q = p ∈ P`.
-/

-- Step Erdos1052.erdos_1052.R1.H2.R3.H2.R3.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R3.H2.R3
-- Credit: @SulkBash

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R3.H1 := by
  intro a P e ha hP h
  have hodd : ¬ 2 ∣ 1 + 2 ^ a := by
    have h2 : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
    generalize 2 ^ a = w at h2 ⊢
    omega
  have hcop2 : Nat.Coprime (1 + 2 ^ a) 2 :=
    Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd)
  have hcop : Nat.Coprime (1 + 2 ^ a) (2 ^ (a + 1)) := Nat.Coprime.pow_right _ hcop2
  have hdvd : 1 + 2 ^ a ∣ 2 ^ (a + 1) * ∏ p ∈ P, p ^ e p := by
    rw [← h]; exact dvd_mul_right _ _
  have hmain : 1 + 2 ^ a ∣ ∏ p ∈ P, p ^ e p := hcop.dvd_of_dvd_mul_left hdvd
  refine ⟨hmain, fun q hq hqd => ?_⟩
  obtain ⟨p, hpP, hqp⟩ := (Prime.dvd_finsetProd_iff hq.prime (fun p => p ^ e p)).mp (hqd.trans hmain)
  have hqp' : q ∣ p := hq.dvd_of_dvd_pow hqp
  have : q = p := (Nat.prime_dvd_prime_iff_eq hq (hP p hpP)).mp hqp'
  rw [this]; exact hpP
