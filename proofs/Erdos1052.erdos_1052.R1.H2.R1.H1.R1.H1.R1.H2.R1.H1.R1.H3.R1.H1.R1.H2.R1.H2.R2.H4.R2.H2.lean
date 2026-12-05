import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H4_R2
/-! Four classes of the exponent of two force a repeated odd prime other than three. -/
-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R2.H4.R2.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R2.H4.R2
-- Credit: @asieke
-- H2 := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →     (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →     (∃ k ∈ ({383, 397, 409, 419} : Finset ℕ), padicValNat 2 n % (16 * k) = 8 * k) →     padicValNat 2 n ≤ A
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (kernel_balance_one facts prime_dvd_three_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1
  (two_pow_add_one_dvd_of_odd_mul)
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H4_R2.H2 := by
  refine ⟨0, ?_⟩
  rintro n hperfect hrepeat ⟨k, hk, hmod⟩
  exfalso
  have hn : n ≠ 0 := hperfect.2.ne'
  have hthree : 3 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_three,
      dvd_trans (by decide : 3 ∣ 3 ^ 2) ((hrepeat 3).mpr rfl).2.2, hn⟩
  have hsimple : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → n.factorization p = 1 := by
    intro p hp hp2 hp3
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hpos := hprime.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)
    have hlt : ¬ 2 ≤ n.factorization p := fun h =>
      hp3 ((hrepeat p).mp ⟨hprime, hp2, (hprime.pow_dvd_iff_le_factorization hn).mpr h⟩)
    omega
  obtain ⟨hP, balance⟩ := kernel_balance_one hperfect hthree (by decide) hsimple
  rw [Nat.factorization_def n Nat.prime_two] at balance
  obtain ⟨child, root, uniqueSource, _, _, noSquare, _, _⟩ :=
    facts hP prime_dvd_three_pow balance
  have hfactor := two_pow_add_one_dvd_of_odd_mul (d := 8 * k)
    (by simpa only [← Nat.mul_assoc] using hmod)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · have := uniqueSource 11 (by norm_num) (by decide) (by decide) 122561
      (root 122561 (by norm_num) (by decide) (by decide)
        (dvd_trans (by decide +kernel : 122561 ∣ 2 ^ (8 * 383) + 1) hfactor)) 43
      (child 43 (by norm_num) (by decide) (by decide) 257
        (root 257 (by norm_num) (by decide) (by decide)
          (dvd_trans (by decide +kernel : 257 ∣ 2 ^ (8 * 383) + 1) hfactor)) (by decide))
      (by decide) (by decide)
    omega
  · have h38113 := root 38113 (by norm_num) (by decide) (by decide)
      (dvd_trans (by decide +kernel : 38113 ∣ 2 ^ (8 * 397) + 1) hfactor)
    have := uniqueSource 5 (by norm_num) (by decide) (by decide) 19
      (child 19 (by norm_num) (by decide) (by decide) 38113 h38113 (by decide)) 59
      (child 59 (by norm_num) (by decide) (by decide) 38113 h38113 (by decide)) (by decide) (by decide)
    omega
  · have h261761 := root 261761 (by norm_num) (by decide) (by decide)
      (dvd_trans (by decide +kernel : 261761 ∣ 2 ^ (8 * 409) + 1) hfactor)
    have h43627 := child 43627 (by norm_num) (by decide) (by decide) 261761 h261761 (by decide)
    have := uniqueSource 7 (by norm_num) (by decide) (by decide) 839
      (child 839 (by norm_num) (by decide) (by decide) 43627 h43627 (by decide)) 13
      (child 13 (by norm_num) (by decide) (by decide) 43627 h43627 (by decide)) (by decide) (by decide)
    omega
  · exact noSquare 5 (by norm_num) (by decide) (by decide) 80449
      (root 80449 (by norm_num) (by decide) (by decide)
        (dvd_trans (by decide +kernel : 80449 ∣ 2 ^ (8 * 419) + 1) hfactor)) (by decide)
