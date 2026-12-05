import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H3_R1_H4_R1

/-!
Credit: @epowell40. This builds on the parent subdivision by @jonathanbertholet,
the supplier balance of @CelestiaDominance, and independent finite-search
work by @7fff-zip. The first step confines every possible solution to the
listed prime alternatives. The others exclude the individual alternatives.
The structural step and the exclusions are separated so that each finite
certificate can be replayed within the project checker.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H3_R1_H4_R1_H4_R1

/-- The forced prime choices and their exclusions. -/
def H1 : Prop :=
  ∀ (a : ℕ) (P : Finset ℕ), 64≤a →
    (∀ p ∈ P, p.Prime ∧ p≠2 ∧ p≠3) →
    (({11,23,43,137,257,547} : Finset ℕ) ⊆ P) →
    (∀ p ∈ P, ¬257∣p+1 ∧ ¬547∣p+1) →
    ((2^a+1)*2188*(∏ p ∈ P, (p+1)) = 2^(a+1)*2187*(∏ p ∈ P, p)) →
    (5∈P) →
    (7∈P) →
    (13∈P) →
    (19∈P) →
    (31∈P) →
    (37∉P) →
    (∀ p∈P, p∉({5,7,11,13,23,43,137,257,547} : Finset ℕ) → ¬9∣p+1) →
    47∈P ∧ 61∈P ∧ ((103∈P ∧ 127∉P) ∨ (127∈P ∧ 103∉P))

/-- The alternative containing 103 is impossible. -/
def H2 : Prop :=
  ∀ (a : ℕ) (P : Finset ℕ), 64≤a →
    (∀ p ∈ P, p.Prime ∧ p≠2 ∧ p≠3) →
    (({11,23,43,137,257,547} : Finset ℕ) ⊆ P) →
    (∀ p ∈ P, ¬257∣p+1 ∧ ¬547∣p+1) →
    ((2^a+1)*2188*(∏ p ∈ P, (p+1)) = 2^(a+1)*2187*(∏ p ∈ P, p)) →
    (5∈P) →
    (7∈P) →
    (13∈P) →
    (19∈P) →
    (31∈P) →
    (37∉P) →
    (47∈P) →
    (61∈P) →
    (103∈P) →
    (127∉P) →
    False

/-- The alternative containing 127 is impossible. -/
def H3 : Prop :=
  ∀ (a : ℕ) (P : Finset ℕ), 64≤a →
    (∀ p ∈ P, p.Prime ∧ p≠2 ∧ p≠3) →
    (({11,23,43,137,257,547} : Finset ℕ) ⊆ P) →
    (∀ p ∈ P, ¬257∣p+1 ∧ ¬547∣p+1) →
    ((2^a+1)*2188*(∏ p ∈ P, (p+1)) = 2^(a+1)*2187*(∏ p ∈ P, p)) →
    (5∈P) →
    (7∈P) →
    (13∈P) →
    (19∈P) →
    (31∈P) →
    (37∉P) →
    (47∈P) →
    (61∈P) →
    (127∈P) →
    (103∉P) →
    False

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H3_R1_H4_R1.H4 := by
  intro h1 h2 h3 a P ha _ _ _ pr base ends eqn h5 h7 h13 _ nine h19 h31 h37
  have force := h1 a P ha pr base ends eqn h5 h7 h13 h19 h31 h37 nine
  obtain ⟨h47,h61,alt⟩ := force
  rcases alt with ⟨yes,no⟩|⟨yes,no⟩
  · exact h2 a P ha pr base ends eqn h5 h7 h13 h19 h31 h37 h47 h61 yes no
  · exact h3 a P ha pr base ends eqn h5 h7 h13 h19 h31 h37 h47 h61 yes no

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H3_R1_H4_R1_H4_R1
