import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R1_H3_R1_H2_R2

/-! A prime divisor of the phase-832 cofactor lies outside the prescribed set. -/

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R2.H2.R1.H3.R1.H2.R2.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R2.H2.R1.H3.R1.H2.R2
-- Credit: @asieke
-- H2 := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →     ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →     (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →     ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →     4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →     (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →       ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →       (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧       ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →     16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →     31 ∣ n →     (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →       q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →     223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →     2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →     S.card ≤ 7 → 137089 ∈ S →     (¬ 137089 ∣ 2 ^ padicValNat 2 n + 1) →     let D := n.primeFactors.filter fun p => p ≠ 2 ∧ p ≠ 137089 ∧ 137089 ∣ p^(n.factorization p % (137089-1))+1     (2 ≤ D.card ∧ D.card ≤ n.factorization 137089 ∧ (∀ p ∈ D, ¬ 137089 ∣ n.factorization p) ∧       n.factorization 137089 = ∑ p ∈ D, padicValNat 137089 (p^(137089-1)-1)) → let a := padicValNat 2 n     ((2^a+1).primeFactors.filter (fun q => q%3=2)).card ≤ 6 →     a%8192 ≠ 4096 → a%24800 ≠ 12400 → a%49280 ≠ 24640 → a%1664 = 832 → S=({137089,3329,67280421310721}:Finset ℕ) → a ≤ A

lemma OMA.phase832_prime_outside :
    ∃ q : ℕ, q.Prime ∧ q % 3 = 2 ∧ q ∣ 2 ^ 832 + 1 ∧
      q ∉ ({137089, 3329, 67280421310721} : Finset ℕ) := by
  let c : ℕ := ((1 <<< 832) + 1) / (3329 * 67280421310721)
  have hc : c % 3 = 2 := by unfold c; decide
  have hdiv : c ∣ 2 ^ 832 + 1 := by
    rw [← Nat.one_shiftLeft]
    unfold c
    decide
  obtain ⟨q, hp, hqc, hmod⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 c hc
  refine ⟨q, hp, hmod, hqc.trans hdiv, ?_⟩
  intro hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl
  · exact (by unfold c; decide : ¬ 137089 ∣ c) hqc
  · exact (by unfold c; decide : ¬ 3329 ∣ c) hqc
  · exact (by unfold c; decide : ¬ 67280421310721 ∣ c) hqc

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R1_H3_R1_H2_R2.H2 := by
  refine ⟨0, ?_⟩
  intro n hn _ S hS big _ h4 _ h5 _ _ _ _ _ _ _ _ _ _ h48 _ _ _ _
  dsimp only
  intro _ _ _ _ _ phase kernel
  obtain ⟨q, hp, hmod, hdiv, hout⟩ := OMA.phase832_prime_outside
  have hseed : q ∣ 2 ^ padicValNat 2 n + 1 :=
    hdiv.trans
      (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R1_H3_R1_H2_R2.phase_seed phase)
  have hmem :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R1_H3_R1.NovemberThickFermat.seed_mem
      hn hS (fun z hz => (big z hz).1) h5 (lt_of_lt_of_le (by decide : 0 < 48) h48) h4 q hp hmod hseed
  rw [kernel] at hmem
  exact (hout hmem).elim

