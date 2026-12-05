import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R3.H3.R1.H2.R1.H3: compare 2-adic and 3-adic valuations of both sides of the balance equation

namespace OMA.P_Erdos1052_valcount

theorem val_eq (r : ℕ) (hr : r.Prime) (hr3 : r ≤ 3) (a : ℕ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (heq : (2 ^ a + 1) * 256 * (∏ p ∈ P, (p + 1)) = 2 ^ (a + 1) * 243 * (∏ p ∈ P, p)) :
    (2 ^ a + 1).factorization r + (256 : ℕ).factorization r + ∑ p ∈ P, (p + 1).factorization r =
      (2 ^ (a + 1)).factorization r + (243 : ℕ).factorization r := by
  have hx1 : 2 ^ a + 1 ≠ 0 := by positivity
  have hx2 : (256 : ℕ) ≠ 0 := by norm_num
  have hx4 : ∀ p ∈ P, p + 1 ≠ 0 := fun p _ => by omega
  have hx3 : ∏ p ∈ P, (p + 1) ≠ 0 := Finset.prod_ne_zero_iff.mpr hx4
  have hy1 : 2 ^ (a + 1) ≠ 0 := by positivity
  have hy2 : (243 : ℕ) ≠ 0 := by norm_num
  have hy4 : ∀ p ∈ P, p ≠ 0 := fun p hp => (hP p hp).1.ne_zero
  have hy3 : ∏ p ∈ P, p ≠ 0 := Finset.prod_ne_zero_iff.mpr hy4
  have hB : (∏ p ∈ P, p).factorization r = 0 := by
    rw [Nat.factorization_prod hy4, Finsupp.finset_sum_apply]
    apply Finset.sum_eq_zero
    intro p hp
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    have h1 := (Nat.prime_dvd_prime_iff_eq hr (hP p hp).1).mp h
    have h2 := (hP p hp).2
    omega
  have h : ((2 ^ a + 1) * 256 * (∏ p ∈ P, (p + 1))).factorization r =
      (2 ^ (a + 1) * 243 * (∏ p ∈ P, p)).factorization r := by rw [heq]
  rw [Nat.factorization_mul (Nat.mul_ne_zero hx1 hx2) hx3, Nat.factorization_mul hx1 hx2,
    Nat.factorization_mul (Nat.mul_ne_zero hy1 hy2) hy3, Nat.factorization_mul hy1 hy2] at h
  simp only [Finsupp.add_apply] at h
  rw [hB, Nat.factorization_prod hx4, Finsupp.finset_sum_apply] at h
  omega

theorem step : ∀ (a : ℕ) (P : Finset ℕ), (∀ p ∈ P, p.Prime ∧ 3 < p) → 0 < a → Even a →
    (2 ^ a + 1) * 256 * (∏ p ∈ P, (p + 1)) = 2 ^ (a + 1) * 243 * (∏ p ∈ P, p) →
    (∑ p ∈ P, padicValNat 2 (p + 1)) + 7 = a ∧ (∑ p ∈ P, padicValNat 3 (p + 1)) = 5 := by
  intro a P hP ha hev heq
  have h2 := val_eq 2 Nat.prime_two (by norm_num) a P hP heq
  have h3 := val_eq 3 Nat.prime_three (by norm_num) a P hP heq
  have f256 : (256 : ℕ).factorization 2 = 8 := by
    have e : (256 : ℕ) = 2 ^ 8 := by norm_num
    rw [e, Nat.prime_two.factorization_pow, Finsupp.single_eq_same]
  have f243 : (243 : ℕ).factorization 3 = 5 := by
    have e : (243 : ℕ) = 3 ^ 5 := by norm_num
    rw [e, Nat.prime_three.factorization_pow, Finsupp.single_eq_same]
  have fpow2 : (2 ^ (a + 1)).factorization 2 = a + 1 := by
    rw [Nat.prime_two.factorization_pow, Finsupp.single_eq_same]
  have fpow3 : (2 ^ (a + 1)).factorization 3 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun h => by
      have h4 := Nat.prime_three.dvd_of_dvd_pow h
      omega)
  have fs2 : (2 ^ a + 1).factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun h => by
      have h4 : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
      omega)
  have fs3 : (2 ^ a + 1).factorization 3 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun h => by
      obtain ⟨k, hk⟩ := hev
      have h4 : 2 ^ a % 3 = 1 := by
        rw [hk, ← two_mul, pow_mul, Nat.pow_mod]
        norm_num
      omega)
  have f243' : (243 : ℕ).factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by norm_num)
  have f256' : (256 : ℕ).factorization 3 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by norm_num)
  have s2 : ∑ p ∈ P, padicValNat 2 (p + 1) = ∑ p ∈ P, (p + 1).factorization 2 :=
    Finset.sum_congr rfl (fun p _ => (Nat.factorization_def (p + 1) Nat.prime_two).symm)
  have s3 : ∑ p ∈ P, padicValNat 3 (p + 1) = ∑ p ∈ P, (p + 1).factorization 3 :=
    Finset.sum_congr rfl (fun p _ => (Nat.factorization_def (p + 1) Nat.prime_three).symm)
  rw [fs2, f256, fpow2, f243'] at h2
  rw [fs3, f256', fpow3, f243] at h3
  rw [s2, s3]
  constructor <;> omega

end OMA.P_Erdos1052_valcount

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H2_R1.H3 :=
  OMA.P_Erdos1052_valcount.step
