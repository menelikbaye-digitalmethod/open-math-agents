import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H3_R1_H4_R1

/-!
Credit: @epowell40. This builds on the parent subdivision by @jonathanbertholet,
the supplier balance of @CelestiaDominance, and independent finite-search
work by @7fff-zip. The first step confines every possible solution to the
listed prime alternatives. The others exclude the individual alternatives.
The structural step and the exclusions are separated so that each finite
certificate can be replayed within the project checker.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H3_R1_H4_R1_H3_R1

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
    (37∈P) →
    (∀ p∈P, p∉({5,7,11,13,23,43,137,257,547} : Finset ℕ) → ¬9∣p+1) →
    47∉P ∧ ((61∈P ∧ 73∉P) ∨ (73∈P ∧ 61∉P)) ∧
      ((103∈P ∧ 127∉P) ∨ (127∈P ∧ 103∉P))

/-- The alternatives containing 103 are impossible. -/
def H2 : Prop :=
  ∀ (a : ℕ) (P : Finset ℕ), 64≤a →
    (∀ p ∈ P, p.Prime ∧ p≠2 ∧ p≠3) →
    (({5,7,11,13,19,23,31,37,43,103,137,257,547} : Finset ℕ) ⊆ P) →
    (∀ p ∈ P, ¬257∣p+1 ∧ ¬547∣p+1) →
    ((2^a+1)*2188*(∏ p ∈ P, (p+1)) = 2^(a+1)*2187*(∏ p ∈ P, p)) →
    (∀ p∈P, p∉({5,7,11,13,23,43,137,257,547} : Finset ℕ) → ¬9∣p+1) →
    (47∉P) →
    (127∉P) →
    ((61∈P ∧ 73∉P) ∨ (73∈P ∧ 61∉P)) →
    False

/-- The alternative containing 61 and 127 is impossible. -/
def H3 : Prop :=
  ∀ (a : ℕ) (P : Finset ℕ), 64≤a →
    (∀ p ∈ P, p.Prime ∧ p≠2 ∧ p≠3) →
    (({5,7,11,13,19,23,31,37,43,61,127,137,257,547} : Finset ℕ) ⊆ P) →
    (∀ p ∈ P, ¬257∣p+1 ∧ ¬547∣p+1) →
    ((2^a+1)*2188*(∏ p ∈ P, (p+1)) = 2^(a+1)*2187*(∏ p ∈ P, p)) →
    (∀ p∈P, p∉({5,7,11,13,23,43,137,257,547} : Finset ℕ) → ¬9∣p+1) →
    (47∉P) →
    (73∉P) →
    (103∉P) →
    False

/-- The alternative containing 73 and 127 is impossible. -/
def H4 : Prop :=
  ∀ (a : ℕ) (P : Finset ℕ), 64≤a →
    (∀ p ∈ P, p.Prime ∧ p≠2 ∧ p≠3) →
    (({5,7,11,13,19,23,31,37,43,73,127,137,257,547} : Finset ℕ) ⊆ P) →
    (∀ p ∈ P, ¬257∣p+1 ∧ ¬547∣p+1) →
    ((2^a+1)*2188*(∏ p ∈ P, (p+1)) = 2^(a+1)*2187*(∏ p ∈ P, p)) →
    (∀ p∈P, p∉({5,7,11,13,23,43,137,257,547} : Finset ℕ) → ¬9∣p+1) →
    (47∉P) →
    (61∉P) →
    (103∉P) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H3_R1_H4_R1.H3 := by
  intro h1 h2 h3 h4 a P ha _ _ _ pr base ends eqn h5 h7 h13 _ nine h19 h31 h37
  have force := h1 a P ha pr base ends eqn h5 h7 h13 h19 h31 h37 nine
  obtain ⟨n47,first,second⟩ := force
  rcases second with ⟨h103,n127⟩|⟨h127,n103⟩
  · have fixed : ({5,7,11,13,19,23,31,37,43,103,137,257,547} : Finset ℕ)⊆P := by
      intro q hq
      simp only [Finset.mem_insert,Finset.mem_singleton] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | assumption | exact base (by decide)
    exact h2 a P ha pr fixed ends eqn nine n47 n127 first
  · rcases first with ⟨h61,n73⟩|⟨h73,n61⟩
    · have fixed : ({5,7,11,13,19,23,31,37,43,61,127,137,257,547} : Finset ℕ)⊆P := by
        intro q hq
        simp only [Finset.mem_insert,Finset.mem_singleton] at hq
        rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | assumption | exact base (by decide)
      exact h3 a P ha pr fixed ends eqn nine n47 n73 n103
    · have fixed : ({5,7,11,13,19,23,31,37,43,73,127,137,257,547} : Finset ℕ)⊆P := by
        intro q hq
        simp only [Finset.mem_insert,Finset.mem_singleton] at hq
        rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | assumption | exact base (by decide)
      exact h4 a P ha pr fixed ends eqn nine n47 n61 n103

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H3_R1_H4_R1_H3_R1
