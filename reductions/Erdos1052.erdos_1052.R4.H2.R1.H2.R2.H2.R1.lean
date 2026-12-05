import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R2

-- Reduction Erdos1052.erdos_1052.R4.H2.R1.H2.R2.H2.R1 of step Erdos1052.erdos_1052.R4.H2.R1.H2.R2.H2
-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R2_H2_R1

/-- At a root of the denominator, the alternating quotient reduces to the exponent
modulo p, since all its terms reduce to one. -/
def H1 : Prop :=
  ∀ q e p : ℕ, Odd e → p.Prime → p ∣ 1 + q →
    p ∣ (1 + q ^ e) / (1 + q) → p ∣ e

/-- Count the denominator roots whose exponents are multiples of p. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ p : ℕ,
    p.Prime → p ≠ 2 → 2 ≤ n.factorization p →
    let S := n.primeFactors.filter
      (fun q => q ≠ 2 ∧ 3 ≤ n.factorization q ∧ Odd (n.factorization q))
    let F := S.filter (fun q => ((1 + q ^ n.factorization q) / (1 + q)).minFac = p)
    (F.filter (fun q => p ∣ 1 + q ∧ p ∣ n.factorization q)).card ≤ B

/-- Count the remaining roots, where the denominator is invertible modulo p. -/
def H3 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ p : ℕ,
    p.Prime → p ≠ 2 → 2 ≤ n.factorization p →
    let S := n.primeFactors.filter
      (fun q => q ≠ 2 ∧ 3 ≤ n.factorization q ∧ Odd (n.factorization q))
    let F := S.filter (fun q => ((1 + q ^ n.factorization q) / (1 + q)).minFac = p)
    (F.filter (fun q => ¬ p ∣ 1 + q)).card ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R2.H2 := by
  rintro hdiv ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨A + B, fun n hn p hp hp2 hre => ?_⟩
  let S := n.primeFactors.filter
      (fun q => q ≠ 2 ∧ 3 ≤ n.factorization q ∧ Odd (n.factorization q))
  let F := S.filter (fun q => ((1 + q ^ n.factorization q) / (1 + q)).minFac = p)
  change F.card ≤ A + B
  have hsub : F ⊆ (F.filter (fun q => p ∣ 1 + q ∧ p ∣ n.factorization q)) ∪
      (F.filter (fun q => ¬ p ∣ 1 + q)) := by
    intro q hq
    apply Finset.mem_union.mpr
    by_cases hd : p ∣ 1 + q
    · obtain ⟨hs, heq⟩ := Finset.mem_filter.mp hq
      obtain ⟨_, _, _, ho⟩ := Finset.mem_filter.mp hs
      have hquot := Nat.minFac_dvd ((1 + q ^ n.factorization q) / (1 + q))
      rw [heq] at hquot
      exact Or.inl (Finset.mem_filter.mpr ⟨hq, hd, hdiv q _ p ho hp hd hquot⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hq, hd⟩)
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (hA n hn p hp hp2 hre) (hB n hn p hp hp2 hre)))

end OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R2_H2_R1
