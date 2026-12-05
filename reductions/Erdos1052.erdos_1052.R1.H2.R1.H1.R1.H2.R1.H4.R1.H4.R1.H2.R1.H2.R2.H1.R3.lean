import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R2.H1.R3 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R2.H1
-- Credit: @MacChan1203

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R3

/-!
The binary component is squarefree and cannot supply the repeated prime.
Consequently its entire prime power must divide the product of the successors
of the simple odd primes. The two remaining bounds distinguish an individual
successor supplying the full power from a distribution over distinct primes.
The balance and multiplicity lemmas are from the merged ancestor reductions.
-/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (kernel_balance_one prime_dvd_prime_pow facts five_dvd_two_pow_add_one one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime →
    z ∈ ({23, 37, 41, 53, 61, 71, 79, 83} : Finset ℕ) →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    n.factorization z % 32 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 →
    (¬ z ∣ 2 ^ padicValNat 2 n + 1) →
    (∀ q : ℕ, q.Prime → ¬ q * q ∣ 2 ^ padicValNat 2 n + 1) →
    z ^ n.factorization z ∣ (∏ p ∈ ((n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ))), (p + 1)) →
    (∃ p ∈ ((n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ))), z ^ n.factorization z ∣ p + 1) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime →
    z ∈ ({23, 37, 41, 53, 61, 71, 79, 83} : Finset ℕ) →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    n.factorization z % 32 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 →
    (¬ z ∣ 2 ^ padicValNat 2 n + 1) →
    (∀ q : ℕ, q.Prime → ¬ q * q ∣ 2 ^ padicValNat 2 n + 1) →
    z ^ n.factorization z ∣ (∏ p ∈ ((n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ))), (p + 1)) →
    (∀ p ∈ ((n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ))), ¬ z ^ n.factorization z ∣ p + 1) →
    (∃ p ∈ ((n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ))), ∃ q ∈ ((n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ))), p ≠ q ∧ z ∣ p + 1 ∧ z ∣ q + 1) →
    padicValNat 2 n ≤ A

theorem power_cycle {b k d q : ℕ} (hq : 1 < q) (h : b ^ d % q = 1) :
    (b ^ k + 1) % q = (b ^ (k % d) + 1) % q := by
  have hv : b ^ k % q = b ^ (k % d) % q := by
    calc
      b ^ k % q = ((b ^ d) ^ (k / d) * b ^ (k % d)) % q := by
        rw [← pow_mul, ← pow_add, Nat.div_add_mod]
      _ = b ^ (k % d) % q := by
        rw [Nat.mul_mod, Nat.pow_mod (b ^ d), h, one_pow, Nat.mod_eq_of_lt hq, one_mul, Nat.mod_mod]
  exact Nat.add_mod_eq_add_mod_right 1 hv

theorem impossible_residue {z a : ℕ}
    (hz : z ∈ ({23,37,41,53,61,71,79,83} : Finset ℕ)) (ha : a % 4 = 2)
    (hd : z ∣ 2 ^ a + 1) :
    a % 20 = 10 ∨ a % 36 = 18 ∨ a % 52 = 26 := by
  let m := a / 2
  have ham : a = 2 * m := by dsimp [m]; omega
  have hm : (4 ^ m + 1) % z = 0 := by
    have h := Nat.mod_eq_zero_of_dvd hd
    rw [ham, pow_mul] at h
    exact h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [power_cycle (d := 11) (by decide) (by decide +kernel)] at hm
    have tab : ∀ j : Fin 11, (4 ^ (j : ℕ) + 1) % 23 ≠ 0 := by decide +kernel
    exact False.elim (tab ⟨m % 11, Nat.mod_lt _ (by decide)⟩ hm)
  · rw [power_cycle (d := 18) (by decide) (by decide +kernel)] at hm
    have tab : ∀ j : Fin 18, (4 ^ (j : ℕ) + 1) % 37 = 0 → (j : ℕ) = 9 := by decide +kernel
    have ht : m % 18 = 9 := tab ⟨m % 18, Nat.mod_lt _ (by decide)⟩ hm
    omega
  · rw [power_cycle (d := 10) (by decide) (by decide +kernel)] at hm
    have tab : ∀ j : Fin 10, (4 ^ (j : ℕ) + 1) % 41 = 0 → (j : ℕ) = 5 := by decide +kernel
    have ht : m % 10 = 5 := tab ⟨m % 10, Nat.mod_lt _ (by decide)⟩ hm
    omega
  · rw [power_cycle (d := 26) (by decide) (by decide +kernel)] at hm
    have tab : ∀ j : Fin 26, (4 ^ (j : ℕ) + 1) % 53 = 0 → (j : ℕ) = 13 := by decide +kernel
    have ht : m % 26 = 13 := tab ⟨m % 26, Nat.mod_lt _ (by decide)⟩ hm
    omega
  · rw [power_cycle (d := 30) (by decide) (by decide +kernel)] at hm
    have tab : ∀ j : Fin 30, (4 ^ (j : ℕ) + 1) % 61 = 0 → (j : ℕ) = 15 := by decide +kernel
    have ht : m % 30 = 15 := tab ⟨m % 30, Nat.mod_lt _ (by decide)⟩ hm
    omega
  · rw [power_cycle (d := 35) (by decide) (by decide +kernel)] at hm
    have tab : ∀ j : Fin 35, (4 ^ (j : ℕ) + 1) % 71 ≠ 0 := by decide +kernel
    exact False.elim (tab ⟨m % 35, Nat.mod_lt _ (by decide)⟩ hm)
  · rw [power_cycle (d := 39) (by decide) (by decide +kernel)] at hm
    have tab : ∀ j : Fin 39, (4 ^ (j : ℕ) + 1) % 79 ≠ 0 := by decide +kernel
    exact False.elim (tab ⟨m % 39, Nat.mod_lt _ (by decide)⟩ hm)
  · rw [power_cycle (d := 41) (by decide) (by decide +kernel)] at hm
    have tab : ∀ j : Fin 41, (4 ^ (j : ℕ) + 1) % 83 ≠ 0 := by decide +kernel
    exact False.elim (tab ⟨m % 41, Nat.mod_lt _ (by decide)⟩ hm)

theorem two_distinct_suppliers {P : Finset ℕ} {z e : ℕ} (hz : z.Prime) (he : 0 < e)
    (hprod : z ^ e ∣ ∏ p ∈ P, (p + 1))
    (hn : ∀ p ∈ P, ¬ z ^ e ∣ p + 1) :
    ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ z ∣ p + 1 ∧ z ∣ q + 1 := by
  classical
  have hdiv : z ∣ ∏ p ∈ P, (p + 1) := (dvd_pow_self z he.ne').trans hprod
  obtain ⟨p, hp, hzp⟩ := (Prime.dvd_finsetProd_iff hz.prime _).mp hdiv
  have hd : z ∣ ∏ q ∈ P.erase p, (q + 1) := by
    by_contra hbad
    have hcop := (hz.coprime_iff_not_dvd.mpr hbad).pow_left e
    rw [← Finset.mul_prod_erase P (fun t => t + 1) hp] at hprod
    exact hn p hp (hcop.dvd_of_dvd_mul_right hprod)
  obtain ⟨q, hq, hzq⟩ := (Prime.dvd_finsetProd_iff hz.prime _).mp hd
  exact ⟨p, hp, q, Finset.mem_of_mem_erase hq, (Finset.ne_of_mem_erase hq).symm, hzp, hzq⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2.H1 := by
  classical
  rintro ⟨A, ha⟩ ⟨B, hb⟩
  refine ⟨max A B, ?_⟩
  intro n h z hz hzset hS he h20 h28 h4
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf : z ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  have hzlo : 23 ≤ z := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzset
    omega
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by omega) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ))
  let a := padicValNat 2 n
  let e := n.factorization z
  change (2 ^ a + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * z ^ e * ∏ p ∈ P, p at E
  change ∀ p ∈ P, p.Prime ∧ p ≠ 2 at hP
  change a % 4 = 2 at h4
  change a % 20 ≠ 10 at h20
  have hepos : 0 < e := hz.factorization_pos_of_dvd h.2.ne' hzn
  obtain ⟨_, seed, unique, block, square, _, _, _⟩ :=
    facts hP (prime_dvd_prime_pow (e := e) hz) E
  have outside {q : ℕ} (hq : q ≠ z) : q ∉ ({z} : Finset ℕ) :=
    fun h => hq (Finset.mem_singleton.mp h)
  have hfive := five_dvd_two_pow_add_one h4
  have h5 : 5 ∈ P := seed 5 (by norm_num) (by decide) (outside (by omega)) hfive
  have h109 : ¬ 109 ∣ 2 ^ a + 1 := by
    intro hdiv
    have h109z : 109 ≠ z := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzset
      omega
    have hp := seed 109 (by norm_num) (by decide) (outside h109z) hdiv
    exact block 5 (by decide) (by decide) (outside (by omega)) hfive 109 hp (by decide)
  have h1613 : ¬ 1613 ∣ 2 ^ a + 1 := by
    intro hdiv
    have hz1613 : 1613 ≠ z := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzset
      omega
    have hp := seed 1613 (by norm_num) (by decide) (outside hz1613) hdiv
    have hf : (1613 : ℕ) = 5 :=
      unique 3 (by decide) (by decide) (outside (by omega)) 1613 hp 5 h5 (by decide) (by decide)
    omega
  have hzs : ¬ z ∣ 2 ^ a + 1 := by
    intro hdiv
    rcases impossible_residue hzset h4 hdiv with hmod | hmod | hmod
    · exact h20 hmod
    · have ht := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 18) hmod
      apply h109
      exact (by decide : 109 ∣ (1 + 2 ^ 18 : ℕ)).trans (by simpa only [Nat.add_comm 1] using ht)
    · have ht := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 26) hmod
      apply h1613
      exact (by decide : 1613 ∣ (1 + 2 ^ 26 : ℕ)).trans (by simpa only [Nat.add_comm 1] using ht)
  have hsq : ∀ q : ℕ, q.Prime → ¬ q * q ∣ 2 ^ a + 1 := by
    intro q hq
    by_cases hqz : q = z
    · subst q
      exact fun hd => hzs ((dvd_mul_right z z).trans hd)
    by_cases hq2 : q = 2
    · subst q
      have hpow : 2 ∣ (2 : ℕ) ^ a := dvd_pow_self 2 (by omega)
      intro hdiv
      omega
    exact square q hq hq2 (outside hqz)
  have hze : z ∣ z ^ e := dvd_pow_self z hepos.ne'
  have hzcore : ¬ z ∣ 1 + z ^ e := by
    intro hd
    have heq : z = 1 := Nat.dvd_one.mp ((Nat.dvd_add_left hze).mp hd)
    omega
  have hcop := ((hz.coprime_iff_not_dvd.mpr hzs).mul_right
      (hz.coprime_iff_not_dvd.mpr hzcore)).pow_left e
  have hprod : z ^ e ∣ ∏ p ∈ P, (p + 1) := by
    apply hcop.dvd_of_dvd_mul_left
    rw [E]
    exact ((dvd_mul_left (z ^ e) (2 ^ (a + 1))).mul_right _)
  by_cases hfull : ∃ p ∈ P, z ^ e ∣ p + 1
  · exact (ha n h z hz hzset hS he h20 h28 h4 hzs hsq hprod hfull).trans (le_max_left _ _)
  · push_neg at hfull
    exact (hb n h z hz hzset hS he h20 h28 h4 hzs hsq hprod hfull
      (two_distinct_suppliers hz hepos hprod hfull)).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R3
