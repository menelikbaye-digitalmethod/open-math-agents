import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R3

open Finset OMA.R_Erdos1052_erdos_1052_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R3.H1 := by
  intro n hn h3
  have hpos := hn.2.ne'
  have h2dvd : 2 ∣ n := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hv := OMA.R_Erdos1052_erdos_1052_R1_H2_R2.two_dvd_of_isUnitaryPerfect hn
    simpa using (padicValNat_dvd_iff_le hpos).mpr hv
  have h2m := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,h2dvd,hpos⟩
  have h3m : 3 ∈ n.primeFactors.erase 2 :=
    mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr ⟨Nat.prime_three,h3,hpos⟩⟩
  let f (p : ℕ) : ℚ := 1 + ((p : ℚ)^n.factorization p)⁻¹
  have hprod : ∏ p ∈ n.primeFactors, f p = 2 := by
    have hnum : (∏ p ∈ n.primeFactors, (1+(p:ℚ)^n.factorization p)) = 2*n := by
      exact_mod_cast prod_eq_two_mul hn
    have hden : (∏ p ∈ n.primeFactors, (p:ℚ)^n.factorization p) = n := by
      exact_mod_cast prod_primeFactors_pow_self hpos
    calc
      _ = ∏ p ∈ n.primeFactors, (1+(p:ℚ)^n.factorization p)/((p:ℚ)^n.factorization p) := by
        apply prod_congr rfl
        intro p hp
        have hpp : (p:ℚ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
        dsimp [f]
        field_simp
        <;> ring
      _ = 2 := by
        rw [prod_div_distrib,hnum,hden]
        field_simp [show (n:ℚ) ≠ 0 by exact_mod_cast hpos]
  have h := hprod
  rw [← mul_prod_erase _ f h2m, ← mul_prod_erase _ f h3m, ←mul_assoc] at h
  simpa only [f, Nat.factorization_def n Nat.prime_two, Nat.cast_ofNat] using h
