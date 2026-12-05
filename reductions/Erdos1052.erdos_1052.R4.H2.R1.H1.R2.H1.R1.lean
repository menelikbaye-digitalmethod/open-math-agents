import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R2

/-! Count the cofactor primes whose own components supply a factor of three
by charging them against the exponent of three in the balance equation. -/

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R2_H1_R1

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.factorization 3 ≤ A

def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.filter (fun p => p % 4 = 1 ∧ ¬ 3 ∣ 1 + p ^ n.factorization p)).card ≤ B

open OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R2 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R2.H1 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨A + B, fun n hn => ?_⟩
  let S := n.primeFactors.filter (fun q => q ≠ 2 ∧ Even (n.factorization q))
  let P := S.image (fun q => ((1 + q ^ n.factorization q) / 2).minFac)
  let feeds := fun p : ℕ => 3 ∣ 1 + p ^ n.factorization p
  have hP : ∀ p ∈ P, p ∈ n.primeFactors ∧ p % 4 = 1 := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hmem, hodd, hev⟩ := Finset.mem_filter.mp hq
    have hprime := Nat.prime_of_mem_primeFactors hmem
    have hpos := hprime.factorization_pos_of_dvd hn.2.ne' (Nat.mem_primeFactors.mp hmem).2.1
    have htwo : 2 ≤ n.factorization q := by
      obtain ⟨k, hk⟩ := hev
      omega
    obtain ⟨hp, hmod, hd⟩ := least_cofactor_prime hprime hodd htwo hev
      (OMA.R_Erdos1052_erdos_1052_R4_H2_R1.two_val_one_add_odd_pow_even
        (hprime.odd_of_ne_two hodd) hev)
    have hpow := pow_card_dvd hn hp (by omega) {q} (by simpa using hmem)
      (by simpa using hd)
    exact ⟨Nat.mem_primeFactors.mpr ⟨hp, by simpa using hpow, hn.2.ne'⟩, hmod⟩
  have ht := pow_card_dvd hn Nat.prime_three (by decide) (P.filter feeds)
    (fun p hp => (hP p (Finset.mem_filter.mp hp).1).1)
    (fun _ hp => (Finset.mem_filter.mp hp).2)
  have h₁ := ((Nat.prime_three.pow_dvd_iff_le_factorization hn.2.ne').mp ht).trans (hA n hn)
  have h₂ : (P.filter (fun p => ¬ feeds p)).card ≤ B := by
    apply le_trans _ (hB n hn)
    apply Finset.card_le_card
    intro p hp
    obtain ⟨hm, hf⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨(hP p hm).1, (hP p hm).2, hf⟩
  change P.card ≤ A + B
  rw [← Finset.card_filter_add_card_filter_not (s := P) feeds]
  exact Nat.add_le_add h₁ h₂

end OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R2_H1_R1
