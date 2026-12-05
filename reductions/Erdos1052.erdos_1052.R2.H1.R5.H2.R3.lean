import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R5

/-! Split the unitary balance product according to the parity of the exponent
in each prime power. A prime congruent to 3 modulo 4 cannot divide an
even-exponent shift, so the odd-exponent shifts must supply its full power. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R3

open Finset

/-- Bound the part of the repeated 1 mod 4 core supplied by even-exponent shifts. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    let C := ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = 1),
      p ^ n.factorization p
    let E := ∏ q ∈ n.primeFactors.filter (fun q => Even (n.factorization q)),
      (1 + q ^ n.factorization q)
    Nat.gcd C E ≤ A

/-- Bound the part of the entire repeated odd core supplied by odd-exponent shifts. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    let C := ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
      p ^ n.factorization p
    let O := ∏ q ∈ n.primeFactors.filter (fun q => ¬ Even (n.factorization q)),
      (1 + q ^ n.factorization q)
    Nat.gcd C O ≤ B

private lemma coprime_even_shift {p q e : ℕ} (hp : p.Prime) (h3 : p % 4 = 3)
    (he : Even e) : p.Coprime (1 + q ^ e) := by
  obtain ⟨k, rfl⟩ := he
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  have : Fact p.Prime := ⟨hp⟩
  have hz := (ZMod.natCast_eq_zero_iff (1 + q ^ (k + k)) p).mpr hd
  push_cast at hz
  rw [pow_add] at hz
  exact ZMod.exists_sq_eq_neg_one_iff.mp ⟨(q : ZMod p) ^ k, by linear_combination -hz⟩ h3

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R5.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨A * B, B, ?_⟩
  intro n hn hs _ _ _ _ _
  let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  let S := fun r : ℕ =>
    n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = r)
  let f := fun p : ℕ => p ^ n.factorization p
  let C := ∏ p ∈ R, f p
  let D := fun r => ∏ p ∈ S r, f p
  let shift := fun p : ℕ => 1 + f p
  let E := ∏ q ∈ n.primeFactors.filter (fun q => Even (n.factorization q)), shift q
  let O := ∏ q ∈ n.primeFactors.filter (fun q => ¬ Even (n.factorization q)), shift q
  have hsplit : C = D 1 * D 3 :=
    OMA.R_Erdos1052_erdos_1052_R2_H1_R5.repeated_odd_mod4_factorization n
  have hd1 : D 1 ∣ C := hsplit ▸ dvd_mul_right _ _
  have hd3 : D 3 ∣ C := hsplit ▸ dvd_mul_left _ _
  have hc : C ∣ n := calc
    C ∣ ∏ p ∈ n.primeFactors, f p :=
      Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
    _ ∣ n := (OMA.R_Erdos1052_erdos_1052_R2.prod_primeFactors_pow_self hn.2.ne').dvd
  have hbal : E * O = 2 * n := (Finset.prod_filter_mul_prod_filter_not
    n.primeFactors (fun q => Even (n.factorization q)) shift).trans
      (OMA.R_Erdos1052_erdos_1052_R2_H1_R5.balance_eq hn)
  have htotal : C ∣ E * O := hbal ▸ dvd_mul_of_dvd_right hc 2
  have hcop : (D 3).Coprime E := by
    apply Nat.Coprime.prod_left
    intro p hp
    obtain ⟨hp, _, _, h3⟩ := Finset.mem_filter.mp hp
    apply Nat.Coprime.pow_left
    apply Nat.Coprime.prod_right
    intro q hq
    exact coprime_even_shift (Nat.prime_of_mem_primeFactors hp) h3 (Finset.mem_filter.mp hq).2
  have oddPos : 0 < O := Finset.prod_pos fun i _ => by dsimp [shift]; omega
  have evenPos : 0 < E := Finset.prod_pos fun i _ => by dsimp [shift]; omega
  have hodd : Nat.gcd C O ≤ B := hB n hn hs
  have heven : Nat.gcd (D 1) E ≤ A := hA n hn hs
  constructor
  · have hdiv := (Nat.dvd_gcd (dvd_refl (D 1)) (hd1.trans htotal)).trans
        (gcd_mul_dvd_mul_gcd (D 1) E O)
    have hle := Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_right _ evenPos)
      (Nat.gcd_pos_of_pos_right _ oddPos)) hdiv
    have hmono : Nat.gcd (D 1) O ∣ Nat.gcd C O :=
      Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans hd1) (Nat.gcd_dvd_right _ _)
    exact hle.trans (Nat.mul_le_mul heven
      ((Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ oddPos) hmono).trans hodd))
  · have hdiv : D 3 ∣ O := hcop.dvd_of_dvd_mul_left (hd3.trans htotal)
    exact (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ oddPos) (Nat.dvd_gcd hd3 hdiv)).trans hodd

end OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R3
