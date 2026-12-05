import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R3

/-!
# Reduction of H2 via forced prime factors 41 and 7

Splits the pointwise 2-adic bound into the elementary inequality `(p + 1).factorization 2 ≤ m`
and bounding `m` in the balance equation once `41 ∈ P` and `7 ∈ P` are extracted from `1 + 3 ^ 764`.
-/

-- Credit: @sauronsoul-bit
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R3_H2_R1

private lemma dvd_one_add_pow_764 : 41 ∣ 1 + 3 ^ 764 := by
  have h2 : (764 : ℕ) = 4 * 191 := by decide
  rw [h2, pow_mul, Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod]
  have h3 : 3 ^ 4 % 41 = 40 := by decide
  rw [h3]

private lemma prime_mem_of_dvd_balance {m e q : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q ≠ 3)
    (heq : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hdvd : q ∣ (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1)) : q ∈ P := by
  rw [heq, mul_assoc] at hdvd
  have hcop2 : q.Coprime (2 ^ (m + 1)) :=
    Nat.Coprime.pow_right (m + 1) ((Nat.coprime_primes hq Nat.prime_two).mpr hq2)
  have hcop3 : q.Coprime (3 ^ e) :=
    Nat.Coprime.pow_right e ((Nat.coprime_primes hq Nat.prime_three).mpr hq3)
  have hdvd_prod : q ∣ ∏ p ∈ P, p := hcop3.dvd_of_dvd_mul_left (hcop2.dvd_of_dvd_mul_left hdvd)
  obtain ⟨p, hpP, hqp⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp hdvd_prod
  have hqp_eq : q = p := (Nat.prime_dvd_prime_iff_eq hq (hP p hpP).1).mp hqp
  rwa [hqp_eq]

def H1 : Prop :=
  ∀ m : ℕ, 0 < m → m % 2 = 0 → ∀ P : Finset ℕ,
    (∀ p ∈ P, p.Prime ∧ p ≠ 2) → 3 ∉ P →
    (2 ^ m + 1) * (1 + 3 ^ 764) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 3 ^ 764 * ∏ p ∈ P, p →
    ∀ p ∈ P, 3 ∣ p + 1 → (p + 1).factorization 2 ≤ m

def H2 : Prop :=
  ∃ M : ℕ, ∀ m : ℕ, 0 < m → m % 2 = 0 → ∀ P : Finset ℕ,
    (∀ p ∈ P, p.Prime ∧ p ≠ 2) → 3 ∉ P →
    41 ∈ P → 7 ∈ P →
    (2 ^ m + 1) * (1 + 3 ^ 764) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 3 ^ 764 * ∏ p ∈ P, p →
    m ≤ M

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R3.H2 := by
  intro h1 ⟨M, h2⟩
  refine ⟨M, fun m hm heven P hP hnot3 heq p hpP h3p => ?_⟩
  have h41_dvd : 41 ∣ (2 ^ m + 1) * (1 + 3 ^ 764) * ∏ q ∈ P, (q + 1) :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right dvd_one_add_pow_764 _) _
  have h41P : 41 ∈ P :=
    prime_mem_of_dvd_balance (e := 764) hP (by decide) (by decide) (by decide) heq h41_dvd
  have h7_dvd : 7 ∣ (2 ^ m + 1) * (1 + 3 ^ 764) * ∏ q ∈ P, (q + 1) :=
    dvd_mul_of_dvd_right
      ((by decide : 7 ∣ 41 + 1).trans (Finset.dvd_prod_of_mem (fun q => q + 1) h41P)) _
  have h7P : 7 ∈ P :=
    prime_mem_of_dvd_balance (e := 764) hP (by decide) (by decide) (by decide) heq h7_dvd
  exact (h1 m hm heven P hP hnot3 heq p hpP h3p).trans (h2 m hm heven P hP hnot3 h41P h7P heq)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R3_H2_R1
