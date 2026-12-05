import OMAStatements.S_mo_277294
import Mathlib

namespace ChoiceCex

open Cardinal

/-- The natural numbers inside the reals. -/
def R : Set ℝ := Set.range (Nat.cast : ℕ → ℝ)

/-- The singletons of natural numbers. -/
def Sing : Set (Set ℝ) := Set.range fun n : ℕ => ({(n : ℝ)} : Set ℝ)

/-- The complements of singletons. -/
def Big : Set (Set ℝ) := Set.range fun a : ℝ => ({a}ᶜ : Set ℝ)

/-- The family. -/
def S : Set (Set ℝ) := insert R (Sing ∪ Big)

lemma aleph0_lt : ℵ₀ < #ℝ := by
  rw [Cardinal.mk_real]
  exact Cardinal.aleph0_lt_continuum

lemma mk_big_mem (a : ℝ) : #(({a}ᶜ : Set ℝ)) = #ℝ := by
  apply Cardinal.mk_compl_of_infinite
  rw [Cardinal.mk_singleton]
  exact lt_of_lt_of_le Cardinal.one_lt_aleph0 aleph0_lt.le

lemma countable_small : (insert R Sing).Countable :=
  (Set.countable_range _).insert R

lemma R_infinite : R.Infinite := Set.infinite_range_of_injective Nat.cast_injective

lemma mk_S : #S = #ℝ := by
  apply le_antisymm
  · have h1 : #S ≤ #(insert R Sing : Set (Set ℝ)) + #Big := by
      have : S = (insert R Sing) ∪ Big := by
        ext s
        simp [S, or_assoc]
      rw [this]
      exact Cardinal.mk_union_le _ _
    refine h1.trans (Cardinal.add_le_of_le (Cardinal.aleph0_le_mk ℝ) ?_ ?_)
    · exact (Cardinal.le_aleph0_iff_set_countable.mpr countable_small).trans aleph0_lt.le
    · exact Cardinal.mk_range_le
  · have hinj : Function.Injective fun a : ℝ => ({a}ᶜ : Set ℝ) := by
      intro a b h
      simpa using h
    calc #ℝ = #Big := (Cardinal.mk_range_eq _ hinj).symm
      _ ≤ #S := Cardinal.mk_le_mk_of_subset (by intro s hs; simp [S, hs])

lemma hall : ∀ T ⊆ S, #T ≤ #(⋃₀ T) := by
  intro T hT
  by_cases hb : ∃ a : ℝ, ({a}ᶜ : Set ℝ) ∈ T
  · obtain ⟨a, ha⟩ := hb
    calc #T ≤ #S := Cardinal.mk_le_mk_of_subset hT
      _ = #(({a}ᶜ : Set ℝ)) := by rw [mk_S, mk_big_mem]
      _ ≤ #(⋃₀ T) := Cardinal.mk_le_mk_of_subset (Set.subset_sUnion_of_mem ha)
  simp only [not_exists] at hb
  have hT' : T ⊆ insert R Sing := by
    intro s hs
    rcases hT hs with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · obtain ⟨a, rfl⟩ := h
      exact absurd hs (hb a)
  by_cases hR : R ∈ T
  · have : Countable R := (Set.countable_range _).to_subtype
    have : Infinite R := R_infinite.to_subtype
    calc #T ≤ ℵ₀ := Cardinal.le_aleph0_iff_set_countable.mpr (countable_small.mono hT')
      _ = #R := (Cardinal.mk_eq_aleph0 _).symm
      _ ≤ #(⋃₀ T) := Cardinal.mk_le_mk_of_subset (Set.subset_sUnion_of_mem hR)
  · have hT2 : T ⊆ Sing := by
      intro s hs
      rcases hT' hs with h | h
      · exact absurd (h ▸ hs) hR
      · exact h
    let φ : (⋃₀ T) → T := fun x => ⟨{x.1}, by
      obtain ⟨s, hs, hx⟩ := x.2
      obtain ⟨n, rfl⟩ := hT2 hs
      rw [Set.mem_singleton_iff.mp hx]
      exact hs⟩
    apply Cardinal.mk_le_of_surjective (f := φ)
    rintro ⟨s, hs⟩
    obtain ⟨n, rfl⟩ := hT2 hs
    exact ⟨⟨(n : ℝ), ⟨_, hs, rfl⟩⟩, rfl⟩

end ChoiceCex

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_277294.main) := by
  intro h
  have hne : ∀ s ∈ ChoiceCex.S, s.Nonempty := by
    intro s hs
    rcases hs with rfl | ⟨n, rfl⟩ | ⟨a, rfl⟩
    · exact ⟨0, 0, by simp⟩
    · exact ⟨n, rfl⟩
    · exact ⟨a + 1, by simp⟩
  have hsmall : Cardinal.mk {s ∈ ChoiceCex.S | Cardinal.mk s < Cardinal.mk ℝ}
      < Cardinal.mk ℝ := by
    refine lt_of_le_of_lt ?_ ChoiceCex.aleph0_lt
    apply Cardinal.le_aleph0_iff_set_countable.mpr
    apply ChoiceCex.countable_small.mono
    rintro s ⟨hs, hlt⟩
    rcases hs with rfl | h | ⟨a, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr h
    · rw [ChoiceCex.mk_big_mem] at hlt
      exact absurd hlt (lt_irrefl _)
  obtain ⟨f, hf, finj⟩ := h ℝ ChoiceCex.S hne ChoiceCex.mk_S ChoiceCex.hall hsmall
  have hRS : ChoiceCex.R ∈ ChoiceCex.S := Or.inl rfl
  obtain ⟨m, hm⟩ := hf ⟨ChoiceCex.R, hRS⟩
  have hmS : ({(m : ℝ)} : Set ℝ) ∈ ChoiceCex.S := Or.inr (Or.inl ⟨m, rfl⟩)
  have h2 := hf ⟨{(m : ℝ)}, hmS⟩
  have h3 : f ⟨{(m : ℝ)}, hmS⟩ = f ⟨ChoiceCex.R, hRS⟩ := by
    rw [Set.mem_singleton_iff.mp h2, hm]
  have h4 : ({(m : ℝ)} : Set ℝ) = ChoiceCex.R := congrArg Subtype.val (finj h3)
  have h5 : ((m + 1 : ℕ) : ℝ) ∈ ChoiceCex.R := ⟨m + 1, rfl⟩
  rw [← h4] at h5
  have := Set.mem_singleton_iff.mp h5
  norm_cast at this
  omega
