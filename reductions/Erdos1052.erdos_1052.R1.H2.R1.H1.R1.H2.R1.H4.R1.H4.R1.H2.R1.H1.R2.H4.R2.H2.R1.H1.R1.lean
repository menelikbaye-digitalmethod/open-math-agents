import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R2_H2_R1

-- Credit: @jonathanbertholet

/-! Separate the finite prime-shift certificate forcing 271 from the two
remaining cases. The split uses 541, the smallest possible odd prime whose
successor can be divisible by 271. The mandatory support comes from PR #52682. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R2_H2_R1_H1_R1

/-- Rule out large candidates without 271. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    n.factorization 17 % 256 = 0 → padicValNat 2 n % 8 = 4 →
    ¬ 3 ∣ padicValNat 2 n →
    (∀ q ∈ ({3,7,11,13,31,43,61,67,103,127} : Finset ℕ), q ∣ n) →
    15493 ∣ n → ¬ 487 ∣ n →
    128 ≤ padicValNat 2 n → ¬ 271 ∣ n → False

/-- The smallest possible supplier of 271 occurs. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    n.factorization 17 % 256 = 0 → padicValNat 2 n % 8 = 4 →
    ¬ 3 ∣ padicValNat 2 n →
    (∀ q ∈ ({3,7,11,13,31,43,61,67,103,127} : Finset ℕ), q ∣ n) →
    15493 ∣ n → ¬ 487 ∣ n →
    271 ∣ n → 541 ∣ n → padicValNat 2 n ≤ A

/-- A supplier of 271 must be sought beyond 541. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    n.factorization 17 % 256 = 0 → padicValNat 2 n % 8 = 4 →
    ¬ 3 ∣ padicValNat 2 n →
    (∀ q ∈ ({3,7,11,13,31,43,61,67,103,127} : Finset ℕ), q ∣ n) →
    15493 ∣ n → ¬ 487 ∣ n →
    271 ∣ n → ¬ 541 ∣ n → padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R2_H2_R1.H1 := by
  intro h1 h2 h3
  obtain ⟨A2, h2⟩ := h2
  obtain ⟨A3, h3⟩ := h3
  refine ⟨max 127 (max A2 A3), ?_⟩
  intro n hn rep he ha h3n hcore h15493 h487
  by_cases hs : padicValNat 2 n ≤ 127
  · exact hs.trans (le_max_left _ _)
  have ha' : 128 ≤ padicValNat 2 n := by omega
  classical
  have h271 : 271 ∣ n := by
    by_contra hn271
    exact h1 n hn rep he ha h3n hcore h15493 h487 ha' hn271
  by_cases h541 : 541 ∣ n
  · exact (h2 n hn rep he ha h3n hcore h15493 h487 h271 h541).trans
      ((le_max_left A2 A3).trans (le_max_right _ _))
  · exact (h3 n hn rep he ha h3n hcore h15493 h487 h271 h541).trans
      ((le_max_right A2 A3).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R2_H2_R1_H1_R1
