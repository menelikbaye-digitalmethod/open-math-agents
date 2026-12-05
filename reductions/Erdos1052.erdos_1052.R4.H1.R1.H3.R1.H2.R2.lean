import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R1

-- Reduction Erdos1052.erdos_1052.R4.H1.R1.H3.R1.H2.R2 of step Erdos1052.erdos_1052.R4.H1.R1.H3.R1.H2
-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R1_H2_R2

def H1 : Prop :=
  ∀ p q e : ℕ, p.Prime → p ∣ 1 + q ^ e → orderOf (q : ZMod p) ∣ 2 * e

def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ q ∈ n.primeFactors, q ≠ 2 → 2 ≤ n.factorization q →
    let e := n.factorization q
    let s := ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p
    let P := (Nat.gcd s (1 + q ^ e)).primeFactors
    ((2 * e).divisors.filter (fun d => ∃ p ∈ P, orderOf (q : ZMod p) = d)).card ≤ B

def H3 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ q ∈ n.primeFactors, q ≠ 2 → 2 ≤ n.factorization q →
    let e := n.factorization q
    let s := ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p
    let P := (Nat.gcd s (1 + q ^ e)).primeFactors
    ∀ d ∈ (2 * e).divisors,
      (P.filter (fun p => orderOf (q : ZMod p) = d)).card ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R1.H2 := by
  classical
  rintro horder ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨A * B, fun n hn q hq hodd he => ?_⟩
  let e := n.factorization q
  let s := ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p
  let P := (Nat.gcd s (1 + q ^ e)).primeFactors
  let f := fun p : ℕ => orderOf (q : ZMod p)
  let D := (2 * e).divisors.filter (fun d => ∃ p ∈ P, f p = d)
  change P.card ≤ A * B
  apply le_trans (b := (D.biUnion (fun d => P.filter (fun p => f p = d))).card)
  · apply Finset.card_le_card
    intro p hp
    obtain ⟨hprime, hdvd, _⟩ := Nat.mem_primeFactors.mp hp
    have hd := horder p q e hprime (hdvd.trans (Nat.gcd_dvd_right _ _))
    have hne : 2 * e ≠ 0 := by dsimp [e]; omega
    exact Finset.mem_biUnion.mpr ⟨f p, Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨hd, hne⟩, p, hp, rfl⟩, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
  · apply (Finset.card_biUnion_le_card_mul _ _ B ?_).trans
    · exact Nat.mul_le_mul_right B (hA n hn q hq hodd he)
    · intro d hd
      exact hB n hn q hq hodd he d (Finset.mem_filter.mp hd).1

end OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R1_H2_R2
