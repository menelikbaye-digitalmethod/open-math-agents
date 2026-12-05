import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R3_H3_R1

-- Proof of Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H2.R3.H3.R1.H2
-- Credit: @tsik2011-dev

/-!
Unconditional proof of global 2-adic balance, parity-1 valuation law, simple-prime
support split, and `mod 3` class budget for `R2.H2.R3.H3.R1.H2`.
-/

namespace OMA.Proof_R2_H2_R3_H3_R1_H2

open scoped BigOperators

theorem factorization_prod_apply {α : Type*} (s : Finset α) (f : α → ℕ)
    (hf : ∀ x ∈ s, f x ≠ 0) (q : ℕ) :
    (∏ x ∈ s, f x).factorization q = ∑ x ∈ s, (f x).factorization q := by
  rw [Nat.factorization_prod hf, Finsupp.finsetSum_apply]

theorem step_proof : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R3_H3_R1.H2 := by
  intro n hn S hS
  have hn0 : n ≠ 0 := hn.2.ne'
  have hfac2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have hbal :
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 =
        padicValNat 2 n + 1 := by
    have hprod := congrArg (fun t : ℕ => t.factorization 2)
      (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn)
    rw [factorization_prod_apply n.primeFactors (fun p => 1 + p ^ n.factorization p)
      (fun _ _ => by positivity) 2] at hprod
    have hrhs : (2 * n).factorization 2 = padicValNat 2 n + 1 := by
      rw [Nat.factorization_mul two_ne_zero hn0, Finsupp.add_apply,
        Nat.prime_two.factorization_self, hfac2]
      omega
    by_cases h2mem : 2 ∈ n.primeFactors
    · have h2pos : 1 ≤ n.factorization 2 :=
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ h2mem))
      rw [← Finset.add_sum_erase n.primeFactors
        (fun p => (1 + p ^ n.factorization p).factorization 2) h2mem] at hprod
      have hself2 : (1 + 2 ^ n.factorization 2).factorization 2 = 0 := by
        apply Nat.factorization_eq_zero_of_not_dvd
        intro hd
        have hpow2 : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 (by omega)
        exact Nat.prime_two.not_dvd_one ((Nat.dvd_add_iff_left hpow2).mpr hd)
      omega
    · rw [Finset.erase_eq_of_notMem h2mem, hprod, hrhs]
  have hval : ∀ p ∈ n.primeFactors.erase 2, (Even (n.factorization p) ∨ p % 4 = 1) →
      (1 + p ^ n.factorization p).factorization 2 = 1 := by
    intro p hp hcond
    obtain ⟨hp2, hpn⟩ := Finset.mem_erase.mp hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpn
    have hp_odd_mod : p % 2 = 1 := (hpp.eq_two_or_odd).resolve_left hp2
    have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
    have hpow_mod : p ^ n.factorization p % 4 = 1 := by
      rcases hcond with heven | hp1
      · obtain ⟨k, hk⟩ := heven
        have hsq : p ^ 2 % 4 = 1 := by
          rw [Nat.pow_mod]
          rcases hp4 with h | h <;> simp [h]
        have hpow_eq : p ^ n.factorization p = (p ^ 2) ^ k := by
          rw [hk, ← two_mul, pow_mul]
        rw [hpow_eq, Nat.pow_mod, hsq]
        simp
      · rw [Nat.pow_mod, hp1]
        simp
    have h2_dvd : 2 ∣ 1 + p ^ n.factorization p := by omega
    have h4_ndvd : ¬ 2 ^ 2 ∣ 1 + p ^ n.factorization p := by omega
    have hge1 : 1 ≤ (1 + p ^ n.factorization p).factorization 2 :=
      (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp h2_dvd
    have hlt2 : ¬ 2 ≤ (1 + p ^ n.factorization p).factorization 2 := by
      intro hle
      exact h4_ndvd ((Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mpr hle)
    omega
  have hSsub : S ⊆ n.primeFactors.erase 2 := by
    intro p hp
    obtain ⟨hpp, hp2, hpsq⟩ := (hS p).mp hp
    have hdvd : p ∣ n := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hpsq
    exact Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr ⟨hpp, hdvd, hn0⟩⟩
  have hsimp : ∀ p ∈ (n.primeFactors.erase 2) \ S, n.factorization p = 1 := by
    intro p hp
    obtain ⟨hpE, hpnS⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hp2, hpn⟩ := Finset.mem_erase.mp hpE
    have hpp := Nat.prime_of_mem_primeFactors hpn
    have hpos := hpp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hpn)
    by_contra hne
    have hge2 : 2 ≤ n.factorization p := by omega
    exact hpnS ((hS p).mpr ⟨hpp, hp2, (hpp.pow_dvd_iff_le_factorization hn0).mpr hge2⟩)
  have hmod3 : (n.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))).card ≤
      n.factorization 3 := by
    have hprod3 := congrArg (fun t : ℕ => t.factorization 3)
      (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn)
    rw [factorization_prod_apply n.primeFactors (fun p => 1 + p ^ n.factorization p)
      (fun _ _ => by positivity) 3] at hprod3
    have h23 : (2 : ℕ).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
    have hrhs3 : (2 * n).factorization 3 = n.factorization 3 := by
      rw [Nat.factorization_mul two_ne_zero hn0, Finsupp.add_apply, h23, zero_add]
    rw [hrhs3] at hprod3
    rw [← hprod3]
    calc
      (n.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))).card
          = ∑ _p ∈ n.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p)), 1 := by
        simp
      _ ≤ ∑ p ∈ n.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p)),
            (1 + p ^ n.factorization p).factorization 3 := by
        refine Finset.sum_le_sum fun p hp => ?_
        obtain ⟨_hp_mem, hp3, hpodd⟩ := Finset.mem_filter.mp hp
        obtain ⟨k, hk⟩ := hpodd
        have hsq : p ^ 2 % 3 = 1 := by
          rw [Nat.pow_mod, hp3]
        have hpow_mod : p ^ n.factorization p % 3 = 2 := by
          rw [hk, pow_add, pow_mul, pow_one, Nat.mul_mod, Nat.pow_mod, hsq, hp3]
          simp
        have h3dvd : 3 ∣ 1 + p ^ n.factorization p := by omega
        exact (Nat.prime_three.dvd_iff_one_le_factorization (by positivity)).mp h3dvd
      _ ≤ ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 3 := by
        exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  exact ⟨hbal, hval, hSsub, hsimp, hmod3⟩

end OMA.Proof_R2_H2_R3_H3_R1_H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R3_H3_R1.H2 :=
  OMA.Proof_R2_H2_R3_H3_R1_H2.step_proof
