import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1

/-!
The abstract six-factor product bound was isolated by @nocluetoday in #50413.
An independent bounded search forces 11 and 13. If 17 is absent, it also
forces 19, 31 and at least one of 37 or 43. The disjoint alternatives below
retain the original integer gap and the original divisibility hypothesis.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H1_R1

/-- Small prime factors forced by the forbidden narrow interval. -/
def H1 : Prop := ∀ P : Finset ℕ,
    (∀p∈P,p.Prime ∧ 3<p) →
    (({5,7,23,137,547} : Finset ℕ)⊆P) →
    (∃ a : ℕ, (∏p∈P,(p+1))∣2^a*3^6*∏p∈P.erase 547,p) →
    (2188*(∏p∈P,(p+1))<4374*∏p∈P,p) →
    (2^256*4374*(∏p∈P,p)≤(2^256+1)*2188*∏p∈P,(p+1)) →
    11∈P ∧ 13∈P ∧ (17∈P ∨ (19∈P ∧ 31∈P ∧ (37∈P ∨ 43∈P)))

/-- Exclude the case with 11, 13, 17. -/
def H2 : Prop := ∀ P : Finset ℕ,
    (∀p∈P,p.Prime ∧ 3<p) →
    (({5,7,11,13,17,23,137,547} : Finset ℕ)⊆P) →
    (∃ a : ℕ, (∏p∈P,(p+1))∣2^a*3^6*∏p∈P.erase 547,p) →
    (2188*(∏p∈P,(p+1))<4374*∏p∈P,p) →
    (2^256*4374*(∏p∈P,p)≤(2^256+1)*2188*∏p∈P,(p+1)) →
    False

/-- Exclude the case with 11, 13, 19, 31, 37. -/
def H3 : Prop := ∀ P : Finset ℕ,
    (∀p∈P,p.Prime ∧ 3<p) →
    (({5,7,11,13,19,23,31,37,137,547} : Finset ℕ)⊆P) →
    (∃ a : ℕ, (∏p∈P,(p+1))∣2^a*3^6*∏p∈P.erase 547,p) →
    (2188*(∏p∈P,(p+1))<4374*∏p∈P,p) →
    (2^256*4374*(∏p∈P,p)≤(2^256+1)*2188*∏p∈P,(p+1)) →
    (17∉P) →
    False

/-- Exclude the case with 11, 13, 19, 31, 43. -/
def H4 : Prop := ∀ P : Finset ℕ,
    (∀p∈P,p.Prime ∧ 3<p) →
    (({5,7,11,13,19,23,31,43,137,547} : Finset ℕ)⊆P) →
    (∃ a : ℕ, (∏p∈P,(p+1))∣2^a*3^6*∏p∈P.erase 547,p) →
    (2188*(∏p∈P,(p+1))<4374*∏p∈P,p) →
    (2^256*4374*(∏p∈P,p)≤(2^256+1)*2188*∏p∈P,(p+1)) →
    (17∉P) →
    (37∉P) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1.H1 := by
  intro structureStep h2 h3 h4 P pr base ledger strict
  by_contra! close
  obtain ⟨h11,h13,choice⟩ := structureStep P pr base ledger strict close
  by_cases h17 : 17∈P
  · have known : ({5,7,11,13,17,23,137,547} : Finset ℕ)⊆P := by
      intro q hq
      simp only [Finset.mem_insert,Finset.mem_singleton] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | assumption | exact base (by decide)
    exact h2 P pr known ledger strict close
  · obtain ⟨h19,h31,alt⟩ := choice.resolve_left h17
    by_cases h37 : 37∈P
    · have known : ({5,7,11,13,19,23,31,37,137,547} : Finset ℕ)⊆P := by
        intro q hq
        simp only [Finset.mem_insert,Finset.mem_singleton] at hq
        rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | assumption | exact base (by decide)
      exact h3 P pr known ledger strict close h17
    · have h43 := alt.resolve_left h37
      have known : ({5,7,11,13,19,23,31,43,137,547} : Finset ℕ)⊆P := by
        intro q hq
        simp only [Finset.mem_insert,Finset.mem_singleton] at hq
        rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | assumption | exact base (by decide)
      exact h4 P pr known ledger strict close h17 h37

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H1_R1
