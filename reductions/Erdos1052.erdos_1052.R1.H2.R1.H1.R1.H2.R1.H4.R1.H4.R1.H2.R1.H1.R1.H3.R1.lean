import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R1.H3.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R1.H3
-- Credit: @ChristFollower873461

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1

/-- Factor chains out of the repeated component exclude entire 2-adic classes. -/
def H1 : Prop := ∀ n z : ℕ, Erdos1052.IsUnitaryPerfect n → z.Prime →
    z ∈ ({11,17,19} : Finset ℕ) →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    padicValNat 2 n % 4 = 2 → n.factorization z % 32 = 0 →
    (if z = 11 then 64 else 256) ∣ n.factorization z

/-- Remaining high-exponent case for kernel 11. -/
def H2 : Prop := ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11) →
    64 ∣ n.factorization 11 → padicValNat 2 n % 4 = 2 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 → padicValNat 2 n ≤ B

/-- Remaining high-exponent case for kernel 17. -/
def H3 : Prop := ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    256 ∣ n.factorization 17 → padicValNat 2 n % 4 = 2 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 → padicValNat 2 n ≤ B

/-- Remaining high-exponent case for kernel 19. -/
def H4 : Prop := ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 19) →
    256 ∣ n.factorization 19 → padicValNat 2 n % 4 = 2 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 → padicValNat 2 n ≤ B


theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1.H3 := by
  rintro hcut ⟨B,h11⟩ ⟨C,h17⟩ ⟨D,h19⟩
  refine ⟨max B (max C D), ?_⟩
  intro n hn z hz hzmem hs he _ _ _ h20 h28 _ _ _ _ _ h4
  have h := hcut n z hn hz hzmem hs h4 he
  simp only [Finset.mem_insert, Finset.mem_singleton] at hzmem
  rcases hzmem with rfl | rfl | rfl
  · exact (h11 n hn hs (by simpa using h) h4 h20 (h28 (by decide))).trans (le_max_left _ _)
  · exact (h17 n hn hs (by simpa using h) h4 h20 (h28 (by decide))).trans
      ((le_max_left C D).trans (le_max_right _ _))
  · exact (h19 n hn hs (by simpa using h) h4 h20 (h28 (by decide))).trans
      ((le_max_right C D).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1
