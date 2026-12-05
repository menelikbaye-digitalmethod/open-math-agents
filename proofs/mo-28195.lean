import OMAStatements.S_mo_28195
import Mathlib

open OMA.S_mo_28195
private theorem completeWords (M L : ℕ) (w : Word M L) : w ∈ words M L := by
  induction L with
  | zero => simpa [words] using (Subsingleton.elim w Matrix.vecEmpty)
  | succ L ih =>
    apply List.mem_flatMap.mpr
    refine ⟨w 0, by simp, List.mem_map.mpr ⟨Fin.tail w, ih _, ?_⟩⟩
    exact Fin.cons_self_tail w

private theorem searchSpec {M L : ℕ} (p : ℕ) (xs : List (Word M L)) (u : Finset (Word M L)) :
    (search p xs u ⊆ u) ∧ good p (search p xs u) ∧
    ∀ t : Finset (Word M L), (∀ z ∈ t, z ∈ xs ∧ z ∈ u) → good p t → t.card ≤ (search p xs u).card := by
  induction xs generalizing u with
  | nil =>
    simp only [search]
    refine ⟨Finset.empty_subset _, by simp [good], ?_⟩
    intro t ht _
    have : t = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun z hz => by simpa using (ht z hz).1
    simp [this]
  | cons x xs ih =>
    let v := neighbors p x u
    let a := search p xs u
    let b := insert x (search p xs v)
    obtain ⟨hau, hga, hma⟩ := ih u
    obtain ⟨hbv, hgb, hmb⟩ := ih v
    have hv (z) (hz : z ∈ search p xs v) := Finset.mem_filter.mp (hbv hz)
    have skip (t : Finset (Word M L)) (ht : ∀ z ∈ t, z ∈ x :: xs ∧ z ∈ u) (hg : good p t) (hx : x ∉ t) : t.card ≤ a.card := by
      apply hma t _ hg
      intro z hz
      exact ⟨(List.mem_cons.mp (ht z hz).1).resolve_left (fun e => hx (e ▸ hz)), (ht z hz).2⟩
    by_cases ok : x ∈ u ∧ near p x x
    · have hbu : b ⊆ u := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact ok.1
        · exact (hv z hz).1
      have hgood : good p b := by
        intro z hz w hw
        rcases Finset.mem_insert.mp hz with rfl | hz <;> rcases Finset.mem_insert.mp hw with rfl | hw
        · exact ok.2
        · exact (hv w hw).2.2.1
        · exact (hv z hz).2.2.2
        · exact hgb z hz w hw
      have bound (t : Finset (Word M L)) (ht : ∀ z ∈ t, z ∈ x :: xs ∧ z ∈ u) (hg : good p t) : t.card ≤ max a.card b.card := by
        by_cases hx : x ∈ t
        · have he := hmb (t.erase x) (by
            intro z hz
            obtain ⟨hne, hzt⟩ := Finset.mem_erase.mp hz
            exact ⟨(List.mem_cons.mp (ht z hzt).1).resolve_left hne, Finset.mem_filter.mpr ⟨(ht z hzt).2, hne, hg x hx z hzt, hg z hzt x hx⟩⟩) (by
            intro z hz w hw
            exact hg z (Finset.mem_of_mem_erase hz) w (Finset.mem_of_mem_erase hw))
          have hn : x ∉ search p xs v := fun h => (hv x h).2.1 rfl
          apply le_max_of_le_right
          dsimp [b]
          rw [Finset.card_insert_of_notMem hn]
          have hh := Finset.card_erase_add_one hx
          omega
        · exact le_max_of_le_left (skip t ht hg hx)
      simp only [search, if_pos ok]
      by_cases hab : a.card ≤ b.card
      · rw [if_pos hab]; exact ⟨hbu,hgood,fun t ht hg => by simpa [max_eq_right hab] using bound t ht hg⟩
      · rw [if_neg hab]; exact ⟨hau,hga,fun t ht hg => by simpa [max_eq_left (le_of_not_ge hab)] using bound t ht hg⟩
    · simp only [search, if_neg ok]
      exact ⟨hau,hga,fun t ht hg => skip t ht hg (fun hx => ok ⟨(ht x hx).2,hg x hx x hx⟩)⟩

theorem OMA.solution : type_of% @OMA.S_mo_28195.main := by
  intro M L p _
  obtain ⟨_, hg, hm⟩ := searchSpec p (words M L) Finset.univ
  exact ⟨hg, fun t ht => hm t (fun z _ => ⟨completeWords M L z, Finset.mem_univ z⟩) ht⟩
