import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R5

-- Reduction Erdos1052.erdos_1052.R2.H2.R3.H1.R5.H2.R1 of step Erdos1052.erdos_1052.R2.H2.R3.H1.R5.H2
-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R5_H2_R1

def H1 : Prop :=
  ∀ (s d : ℕ) (T : Finset ℕ), 0 < s →
    let f := ordCompl[2] s * ∏ p ∈ T, ordCompl[2] (1 + p)
    ∀ q ∈ (f / d.gcd f).primeFactors,
      q ∈ s.primeFactors ∨ ∃ p ∈ T, q ∣ 1 + p

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ T : Finset ℕ,
      let σ := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
      let D := c * ∏ p ∈ T, p
      let F := ordCompl[2] σ * ∏ p ∈ T, ordCompl[2] (1 + p)
      let X := D / D.gcd F
      let Y := F / D.gcd F
      let Q := Y.primeFactors
      let V := T ∪ Q
      let w := σ.factorization 2 + ∑ p ∈ V, (1 + p).factorization 2
      ¬ X.Prime →
      (∀ p ∈ X.primeFactors, p ∣ c ∨
        ∀ r : ℕ, r.Prime → r ≠ 2 → r*r ∣ 1+p → r ∣ c) →
      6 ≤ w → X = 2 ^ (w - 1) + 1 →
      (∀ p ∈ T, p = 3 ∨ ordCompl[2] (1 + p) ≠ 1) →
      (∀ q ∈ Q, 3 < q ∧ ordCompl[2] (1 + q) = 1) →
      Y = (∏ q ∈ Q, q) → Disjoint T Q →
      4 ≤ V.card → V ⊆ Finset.Icc 3 (X * σ) →
      (∀ p ∈ V, p.Prime ∧ ¬p ∣ (X - 1) * c) → (Q.filter fun q => q ∉ σ.primeFactors ∧ ∃ p ∈ T, q ∣ 1 + p).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R5.H2 := by
  intro cover bound c hc he
  obtain ⟨K, hK⟩ := bound c hc he
  let s := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
  refine ⟨s.primeFactors.card + K, ?_⟩
  intro T
  let d := c * ∏ p ∈ T, p
  let f := ordCompl[2] s * ∏ p ∈ T, ordCompl[2] (1 + p)
  let Q := (f / d.gcd f).primeFactors
  dsimp only
  intro hn hs hw hx ht hq hy hd hv hb hp
  let A := Q.filter fun q => q ∉ s.primeFactors ∧ ∃ p ∈ T, q ∣ 1 + p
  have ha : A.card ≤ K := hK T hn hs hw hx ht hq hy hd hv hb hp
  have hpos : 0 < s := Finset.prod_pos fun _ _ => by omega
  have sub : Q ⊆ s.primeFactors ∪ A := by
    intro q h
    by_cases hcore : q ∈ s.primeFactors
    · exact Finset.mem_union_left _ hcore
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨h, hcore, (cover s d T hpos q h).resolve_left hcore⟩)
  exact (Finset.card_le_card sub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left ha _))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R5_H2_R1
