import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R1

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R1_H1_R1

/-- A finite set of odd primes meets the divisors of all the indicated local factors. -/
def H1 : Prop :=
  ∃ P : Finset ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ q ∈ n.primeFactors, q ≠ 2 → 3 ≤ n.factorization q → Odd (n.factorization q) →
      ∃ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ∣ q ^ n.factorization q + 1

/-- Each fixed odd prime has bounded valuation on unitary perfect numbers. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → ∃ b : ℕ, ∀ n : ℕ,
    Erdos1052.IsUnitaryPerfect n → n.factorization p ≤ b

/-- Each local factor divisible by an odd prime consumes one unit of its
valuation in the unitary divisor sum, which equals twice the number. -/
def H3 : Prop :=
  ∀ n p : ℕ, Erdos1052.IsUnitaryPerfect n → p.Prime → p ≠ 2 →
    (n.primeFactors.filter (fun q => p ∣ q ^ n.factorization q + 1)).card ≤
      n.factorization p

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R1.H1 := by
  classical
  rintro ⟨P, hP⟩ hb hcount
  let T := P.filter (fun p => p.Prime ∧ p ≠ 2)
  have bound (p : ℕ) : ∃ b : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      p ∈ T → n.factorization p ≤ b := by
    by_cases hp : p ∈ T
    · obtain ⟨_, hprime, hodd⟩ := Finset.mem_filter.mp hp
      obtain ⟨b, h⟩ := hb p hprime hodd
      exact ⟨b, fun n hn _ => h n hn⟩
    · exact ⟨0, fun _ _ h => (hp h).elim⟩
  choose b h using bound
  refine ⟨∑ p ∈ T, b p, fun n hn => ?_⟩
  let F := fun p : ℕ => n.primeFactors.filter (fun q => p ∣ q ^ n.factorization q + 1)
  apply le_trans (Finset.card_le_card (t := T.biUnion F) ?_)
  · apply le_trans (Finset.card_biUnion_le)
    apply Finset.sum_le_sum
    intro p hp
    obtain ⟨_, hprime, hodd⟩ := Finset.mem_filter.mp hp
    exact (hcount n p hn hprime hodd).trans (h p n hn hp)
  · intro q hq
    obtain ⟨hq, hne, he, ho⟩ := Finset.mem_filter.mp hq
    obtain ⟨p, hp, hprime, hodd, hd⟩ := hP n hn q hq hne he ho
    exact Finset.mem_biUnion.mpr
      ⟨p, Finset.mem_filter.mpr ⟨hp, hprime, hodd⟩, Finset.mem_filter.mpr ⟨hq, hd⟩⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R1_H1_R1
