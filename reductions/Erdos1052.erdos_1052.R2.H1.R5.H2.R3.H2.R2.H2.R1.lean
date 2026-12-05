import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R3_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R3_H2_R2_H2_R1

open Finset

def H1 : Prop :=
  ∃ P : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    let C := ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
      p ^ n.factorization p
    let S := n.primeFactors.filter (fun q => ¬ Even (n.factorization q))
    ∀ p ∈ C.primeFactors, ∀ q ∈ S,
      p ∣ (1 + q ^ n.factorization q) / (1 + q) → p ≤ P

def H2 : Prop :=
  ∀ p : ℕ, ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    let C := ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
      p ^ n.factorization p
    let S := n.primeFactors.filter (fun q => ¬ Even (n.factorization q))
    ∀ e : ℕ, p.Prime → p ^ e ∣ C →
      p ^ e ∣ ∏ q ∈ S, ((1 + q ^ n.factorization q) / (1 + q)) → p ^ e ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R3_H2_R2.H2 := by
  classical
  rintro ⟨P, hP⟩ hB
  choose B bound using hB
  refine ⟨∏ p ∈ range (P + 1), (B p + 1), ?_⟩
  intro n hn hs
  let C := ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
    p ^ n.factorization p
  let S := n.primeFactors.filter (fun q => ¬ Even (n.factorization q))
  let f := fun q : ℕ => (1 + q ^ n.factorization q) / (1 + q)
  let T := ∏ q ∈ S, f q
  let d := Nat.gcd C T
  change d ≤ _
  have hC : 0 < C := Finset.prod_pos fun p hp =>
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _
  have hd : d ≠ 0 := (Nat.gcd_pos_of_pos_left T hC).ne'
  have sub : d.primeFactors ⊆ range (P + 1) := by
    intro p hp
    obtain ⟨pp, pd, _⟩ := Nat.mem_primeFactors.mp hp
    have pc := dvd_trans pd (Nat.gcd_dvd_left C T)
    have pt := dvd_trans pd (Nat.gcd_dvd_right C T)
    obtain ⟨q, hq, hdiv⟩ := (pp.prime.dvd_finsetProd_iff f).mp pt
    exact mem_range.mpr (Nat.lt_succ_of_le
      (hP n hn hs p (Nat.mem_primeFactors.mpr ⟨pp, pc, hC.ne'⟩) q hq hdiv))
  calc
    d = ∏ p ∈ d.primeFactors, p ^ d.factorization p := Nat.prod_primeFactors_pow_factorization hd
    _ ≤ ∏ p ∈ d.primeFactors, (B p + 1) := by
      apply Finset.prod_le_prod'
      intro p hp
      have hpow := Nat.ordProj_dvd d p
      exact (bound p n hn hs _ (Nat.prime_of_mem_primeFactors hp)
        (dvd_trans hpow (Nat.gcd_dvd_left C T))
        (dvd_trans hpow (Nat.gcd_dvd_right C T))).trans (Nat.le_succ _)
    _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le' sub (by intros; omega)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R3_H2_R2_H2_R1
