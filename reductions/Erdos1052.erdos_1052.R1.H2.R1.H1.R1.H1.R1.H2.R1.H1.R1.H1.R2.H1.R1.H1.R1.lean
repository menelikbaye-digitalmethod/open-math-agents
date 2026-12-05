import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R1

-- The primes p ≡ 1 (mod 3) in the odd part of the 2-valuation fall into four classes modulo 24.
-- Those classes are the four residues modulo 8, so the quadratic character of 2 is different in each.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R1_H1_R1

def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 →
    padicValNat 2 n % 2 = 1 →
    262 ≤ padicValNat 2 n →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 2, 3, 5, 7, 8, 9, 11, 13, 269, 271, 311, 313, 347, 353, 383} : Finset ℕ) →
      padicValNat 2 n % (2 * d) ≠ d) →
    (((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 7) →
    ((padicValNat 2 n).primeFactorsList.filter (fun p => p % 3 != 1)).length ≤ 7 →
    ∀ p ∈ ((padicValNat 2 n).primeFactorsList.filter (fun p => p % 3 == 1)), p % 24 = 1 → p ≤ A

def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 →
    padicValNat 2 n % 2 = 1 →
    262 ≤ padicValNat 2 n →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 2, 3, 5, 7, 8, 9, 11, 13, 269, 271, 311, 313, 347, 353, 383} : Finset ℕ) →
      padicValNat 2 n % (2 * d) ≠ d) →
    (((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 7) →
    ((padicValNat 2 n).primeFactorsList.filter (fun p => p % 3 != 1)).length ≤ 7 →
    ∀ p ∈ ((padicValNat 2 n).primeFactorsList.filter (fun p => p % 3 == 1)), p % 24 = 7 → p ≤ A

def H3 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 →
    padicValNat 2 n % 2 = 1 →
    262 ≤ padicValNat 2 n →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 2, 3, 5, 7, 8, 9, 11, 13, 269, 271, 311, 313, 347, 353, 383} : Finset ℕ) →
      padicValNat 2 n % (2 * d) ≠ d) →
    (((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 7) →
    ((padicValNat 2 n).primeFactorsList.filter (fun p => p % 3 != 1)).length ≤ 7 →
    ∀ p ∈ ((padicValNat 2 n).primeFactorsList.filter (fun p => p % 3 == 1)), p % 24 = 13 → p ≤ A

def H4 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 →
    padicValNat 2 n % 2 = 1 →
    262 ≤ padicValNat 2 n →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 2, 3, 5, 7, 8, 9, 11, 13, 269, 271, 311, 313, 347, 353, 383} : Finset ℕ) →
      padicValNat 2 n % (2 * d) ≠ d) →
    (((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 7) →
    ((padicValNat 2 n).primeFactorsList.filter (fun p => p % 3 != 1)).length ≤ 7 →
    ∀ p ∈ ((padicValNat 2 n).primeFactorsList.filter (fun p => p % 3 == 1)), p % 24 = 19 → p ≤ A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R1.H1 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩ ⟨A4, h4⟩
  refine ⟨max A1 (max A2 (max A3 A4)), ?_⟩
  intro n hn hsq hfac hodd h262 hsieve hcard hlen p hp
  have hpair := List.mem_filter.mp hp
  have hmem : p ∈ (padicValNat 2 n).primeFactorsList := hpair.1
  have hpr : p.Prime := Nat.prime_of_mem_primeFactorsList hmem
  have hmod3 : p % 3 = 1 := by simpa using hpair.2
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact absurd hmod3 (by decide)
  have hmod2 : p % 2 = 1 := by
    have hne : p % 2 ≠ 0 := by
      intro hzero
      exact hp2 (((Nat.prime_dvd_prime_iff_eq Nat.prime_two hpr).mp
        ((Nat.dvd_iff_mod_eq_zero (m := 2) (n := p)).mpr hzero)).symm)
    have hlt : p % 2 < 2 := Nat.mod_lt p (by decide)
    omega
  have hmod6 : p % 6 = 1 := by omega
  have hdiv : p = 6 * (p / 6) + 1 := by
    have := Nat.div_add_mod p 6
    omega
  set m : ℕ := p / 6
  have hmul : (6 * m) % 24 = 6 * (m % 4) := Nat.mul_mod_mul_left 6 m 4
  have hres : p % 24 = 6 * (m % 4) + 1 := by
    rw [hdiv]
    have hadd : (6 * m + 1) % 24 = ((6 * m) % 24 + 1 % 24) % 24 := Nat.add_mod (6 * m) 1 24
    rw [hadd, hmul, show (1 : ℕ) % 24 = 1 by decide]
    have hsmall : 6 * (m % 4) + 1 < 24 := by
      have hlt : m % 4 < 4 := Nat.mod_lt m (by decide)
      omega
    exact Nat.mod_eq_of_lt hsmall
  have hk4 : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by
    have hlt : m % 4 < 4 := Nat.mod_lt m (by decide)
    omega
  have hA1 : A1 ≤ max A1 (max A2 (max A3 A4)) := Nat.le_max_left _ _
  have hA2 : A2 ≤ max A1 (max A2 (max A3 A4)) :=
    (Nat.le_max_left _ _).trans (Nat.le_max_right _ _)
  have hA3 : A3 ≤ max A1 (max A2 (max A3 A4)) :=
    (Nat.le_max_left _ _).trans ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _))
  have hA4 : A4 ≤ max A1 (max A2 (max A3 A4)) :=
    (Nat.le_max_right _ _).trans ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _))
  rcases hk4 with hk | hk | hk | hk
  · have hp24 : p % 24 = 1 := by rw [hres, hk]
    exact (h1 n hn hsq hfac hodd h262 hsieve hcard hlen p hp hp24).trans hA1
  · have hp24 : p % 24 = 7 := by rw [hres, hk]
    exact (h2 n hn hsq hfac hodd h262 hsieve hcard hlen p hp hp24).trans hA2
  · have hp24 : p % 24 = 13 := by rw [hres, hk]
    exact (h3 n hn hsq hfac hodd h262 hsieve hcard hlen p hp hp24).trans hA3
  · have hp24 : p % 24 = 19 := by rw [hres, hk]
    exact (h4 n hn hsq hfac hodd h262 hsieve hcard hlen p hp hp24).trans hA4

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R1_H1_R1
