import OMAReductions.R_mo_258842_R1

/-!
# Reduction mo-258842.R1.H2.R1: empty vs nonempty level systems

The parent asks that every well-founded generation system of subsets of
`ℕ → Bool` admits a universal measurable test set. That family splits into
empty level systems (H1) and nonempty level systems (H2).
-/

-- Credit: @josephabickel

namespace OMA.R_mo_258842_R1_H2_R1

open Set OMA.S_mo_258842

def H1 : Prop :=
  ∀ (rel : ℕ → ℕ → Prop) (level : ℕ → Set (Set (ℕ → Bool))),
    (∀ j, level j = ∅) →
    WellFounded rel →
    (∀ j s, s ∈ level j → s = ∅ ∨ (∃ i : ℕ, s = {z | z i = true}) ∨
      (∃ i t, rel i j ∧ t ∈ level i ∧ s = tᶜ) ∨
      (∃ idx : ℕ → ℕ, ∃ terms : ℕ → Set (ℕ → Bool),
        (∀ n, rel (idx n) j ∧ terms n ∈ level (idx n)) ∧ s = ⋃ n, terms n)) →
    ∃ test : Set ((ℕ → Bool) × (ℕ → Bool)), MeasurableSet test ∧
      ∀ j s, s ∈ level j → ∃ code : ℕ → Bool, s = {z | (code,z) ∈ test}

def H2 : Prop :=
  ∀ (rel : ℕ → ℕ → Prop) (level : ℕ → Set (Set (ℕ → Bool))),
    ¬ (∀ j, level j = ∅) →
    WellFounded rel →
    (∀ j s, s ∈ level j → s = ∅ ∨ (∃ i : ℕ, s = {z | z i = true}) ∨
      (∃ i t, rel i j ∧ t ∈ level i ∧ s = tᶜ) ∨
      (∃ idx : ℕ → ℕ, ∃ terms : ℕ → Set (ℕ → Bool),
        (∀ n, rel (idx n) j ∧ terms n ∈ level (idx n)) ∧ s = ⋃ n, terms n)) →
    ∃ test : Set ((ℕ → Bool) × (ℕ → Bool)), MeasurableSet test ∧
      ∀ j s, s ∈ level j → ∃ code : ℕ → Bool, s = {z | (code,z) ∈ test}

theorem main : H1 → H2 → OMA.R_mo_258842_R1.H2 := by
  intro hempty hnonempty rel level hwf hgen
  by_cases h : ∀ j, level j = ∅
  · exact hempty rel level h hwf hgen
  · exact hnonempty rel level h hwf hgen

end OMA.R_mo_258842_R1_H2_R1
