import OMAStatements.S_mo_13701
import Mathlib

namespace OMA.P13701

open OMA.S_mo_13701

theorem mono {α : Type} [DecidableEq α] (value : α → ℕ → ℤ) :
    ∀ (n q : ℕ) (s t : Finset α), t ⊆ s → CanWin value q s n → CanWin value q t n := by
  intro n
  induction n with
  | zero =>
    intro q s t hts h
    simp only [CanWin] at h ⊢
    subst h
    exact Finset.subset_empty.mp hts
  | succ n ih =>
    intro q s t hts h
    simp only [CanWin] at h ⊢
    rcases h with h | ⟨g, h1, h2⟩
    · subst h
      exact Or.inl (Finset.subset_empty.mp hts)
    · right
      exact ⟨g, ih _ _ _ (Finset.filter_subset_filter _ hts) h1,
        ih _ _ _ (Finset.filter_subset_filter _ hts) h2⟩

theorem adjust {α : Type} [DecidableEq α] (value : α → ℕ → ℤ) (n q : ℕ) (s : Finset α)
    (hs : s.Nonempty) (g : ℤ)
    (h1 : CanWin value (q + 1) (s.filter fun p => value p q < g) n)
    (h2 : CanWin value (q + 1) (s.filter fun p => g < value p q) n) :
    ∃ a ∈ s, CanWin value (q + 1) (s.filter fun p => value p q < value a q) n ∧
      CanWin value (q + 1) (s.filter fun p => value a q < value p q) n := by
  by_cases hex : ∃ a ∈ s, g ≤ value a q
  · have hT : (s.filter fun p => g ≤ value p q).Nonempty := by
      obtain ⟨a, ha, hga⟩ := hex
      exact ⟨a, Finset.mem_filter.mpr ⟨ha, hga⟩⟩
    obtain ⟨a, haT, hmin⟩ := Finset.exists_min_image _ (fun p => value p q) hT
    rw [Finset.mem_filter] at haT
    refine ⟨a, haT.1, mono value n (q + 1) _ _ ?_ h1, mono value n (q + 1) _ _ ?_ h2⟩
    · intro b hb
      rw [Finset.mem_filter] at hb ⊢
      refine ⟨hb.1, ?_⟩
      by_contra hc
      have := hmin b (Finset.mem_filter.mpr ⟨hb.1, le_of_not_gt hc⟩)
      omega
    · intro b hb
      rw [Finset.mem_filter] at hb ⊢
      exact ⟨hb.1, lt_of_le_of_lt haT.2 hb.2⟩
  · simp only [not_exists, not_and, not_le] at hex
    obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image s (fun p => value p q) hs
    refine ⟨a, ha, mono value n (q + 1) _ _ ?_ h1, mono value n (q + 1) _ _ ?_ h2⟩
    · intro b hb
      rw [Finset.mem_filter] at hb ⊢
      exact ⟨hb.1, hex b hb.1⟩
    · intro b hb
      rw [Finset.mem_filter] at hb ⊢
      have := hmax b hb.1
      omega

theorem iff {α : Type} [DecidableEq α] (value : α → ℕ → ℤ) :
    ∀ (n q : ℕ) (s : Finset α), searchWin value q s n = true ↔ CanWin value q s n := by
  intro n
  induction n with
  | zero =>
    intro q s
    simp [searchWin, CanWin]
  | succ n ih =>
    intro q s
    by_cases hs : s = ∅
    · simp [searchWin, CanWin, hs]
    · simp only [searchWin, CanWin, hs, if_false, false_or, List.any_eq_true,
        Finset.mem_sort, Finset.mem_image, Bool.and_eq_true, ih]
      constructor
      · rintro ⟨g, _, h⟩
        exact ⟨g, h⟩
      · rintro ⟨g, h1, h2⟩
        obtain ⟨a, ha, h⟩ := adjust value n q s (Finset.nonempty_iff_ne_empty.mpr hs) g h1 h2
        exact ⟨value a q, ⟨a, ha, rfl⟩, h⟩

theorem card {α : Type} [DecidableEq α] (value : α → ℕ → ℤ) :
    ∀ (n q : ℕ) (s : Finset α), s.card ≤ n → CanWin value q s n := by
  intro n
  induction n with
  | zero =>
    intro q s h
    simp only [CanWin]
    exact Finset.card_eq_zero.mp (by omega)
  | succ n ih =>
    intro q s h
    simp only [CanWin]
    by_cases hs : s = ∅
    · exact Or.inl hs
    · right
      obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hs
      have hc := Finset.card_erase_of_mem hp
      refine ⟨value p q, ih _ _ ?_, ih _ _ ?_⟩
      · have : (s.filter fun b => value b q < value p q) ⊆ s.erase p := by
          intro b hb
          rw [Finset.mem_filter] at hb
          refine Finset.mem_erase.mpr ⟨?_, hb.1⟩
          rintro rfl
          exact lt_irrefl _ hb.2
        have := Finset.card_le_card this
        omega
      · have : (s.filter fun b => value p q < value b q) ⊆ s.erase p := by
          intro b hb
          rw [Finset.mem_filter] at hb
          refine Finset.mem_erase.mpr ⟨?_, hb.1⟩
          rintro rfl
          exact lt_irrefl _ hb.2
        have := Finset.card_le_card this
        omega

end OMA.P13701

theorem OMA.solution : type_of% @OMA.S_mo_13701.main := by
  intro d q n s value
  exact ⟨OMA.P13701.iff value n q s,
    (OMA.P13701.iff value _ q s).2 (OMA.P13701.card value _ q s le_rfl)⟩
