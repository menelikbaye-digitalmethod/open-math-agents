import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R3

/-! Assemble a uniform gcd bound from finite prime support and local exponent bounds. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R3_H1_R2

open Finset

def H1 : Prop :=
  ∃ S : Finset ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    let C := ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = 1),
      p ^ n.factorization p
    let E := ∏ q ∈ n.primeFactors.filter (fun q => Even (n.factorization q)),
      (1 + q ^ n.factorization q)
    ∀ p : ℕ, p.Prime → p ∣ C → p ∣ E → p ∈ S

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → ∃ b : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    let C := ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = 1),
      p ^ n.factorization p
    let E := ∏ q ∈ n.primeFactors.filter (fun q => Even (n.factorization q)),
      (1 + q ^ n.factorization q)
    ∀ k : ℕ, p ^ k ∣ C → p ^ k ∣ E → k ≤ b

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R3.H1 := by
  classical
  rintro ⟨S, hS⟩ h
  let b (p : ℕ) := if hp : p.Prime then (h p hp).choose else 0
  refine ⟨∏ p ∈ S, p ^ b p, ?_⟩
  intro n hn hs C E
  let d := Nat.gcd C E
  have he : 0 < E := Finset.prod_pos fun q _ => by omega
  have hd : d ≠ 0 := (Nat.gcd_pos_of_pos_right C he).ne'
  have hsub : d.primeFactors ⊆ S := by
    intro p hp
    obtain ⟨hpp, hpd, _⟩ := Nat.mem_primeFactors.mp hp
    exact hS n hn hs p hpp (hpd.trans (Nat.gcd_dvd_left C E))
      (hpd.trans (Nat.gcd_dvd_right C E))
  have hdiv : d ∣ ∏ p ∈ S, p ^ b p := by
    calc
      d = ∏ p ∈ d.primeFactors, p ^ d.factorization p :=
        (OMA.R_Erdos1052_erdos_1052_R2.prod_primeFactors_pow_self hd).symm
      _ ∣ ∏ p ∈ d.primeFactors, p ^ b p := by
        apply Finset.prod_dvd_prod_of_dvd
        intro p hp
        have hpp := Nat.prime_of_mem_primeFactors hp
        have hpow := Nat.ordProj_dvd d p
        apply pow_dvd_pow
        simpa [b, hpp] using (h p hpp).choose_spec n hn hs (d.factorization p)
          (hpow.trans (Nat.gcd_dvd_left C E)) (hpow.trans (Nat.gcd_dvd_right C E))
      _ ∣ ∏ p ∈ S, p ^ b p := Finset.prod_dvd_prod_of_subset _ _ _ hsub
  apply Nat.le_of_dvd _ hdiv
  apply Finset.prod_pos
  intro p hp
  by_cases hzero : p = 0
  · simp [hzero, b]
  · exact pow_pos (Nat.pos_of_ne_zero hzero) _

end OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R3_H1_R2
