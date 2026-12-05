import OMAStatements.S_mo_447034
import Mathlib
open OMA.S_mo_447034
private lemma denseTop {B J : Type} [CompleteBooleanAlgebra B] (f : J → B) :
    (⨆ j, f j) = ⊤ ↔ ∀ p : B, p ≠ ⊥ → ∃ j, ¬ Disjoint p (f j) := by
  constructor
  · intro h p hp
    by_contra! hn
    have hd : Disjoint p (⨆ j, f j) := disjoint_iSup_iff.mpr hn
    simpa [h, hp] using hd
  · intro h
    by_contra hn
    have hh : (⨆ j, f j)ᶜ ≠ ⊥ := by simpa using hn
    obtain ⟨j,hj⟩ := h _ hh
    exact hj (disjoint_compl_left.mono_right (le_iSup f j))

theorem OMA.solution : type_of% @OMA.S_mo_447034.main := by
  classical
  intro B I K _ _ hi hk
  constructor
  · intro hb a ha p hp
    obtain ⟨Y,hY⟩ := (denseTop _).mp (hb a ha) p hp
    let t := ⨅ i, ⨆ k : Y.val, a i k
    refine ⟨p ⊓ t, ?_, inf_le_left, ?_⟩
    · exact fun h => hY (disjoint_iff.mpr h)
    · rw [← Y.property]
      apply Cardinal.mk_le_mk_of_subset
      rintro k ⟨i, hik⟩
      by_contra hn
      apply hik
      apply Disjoint.mono_left (inf_le_right.trans (iInf_le (fun j => ⨆ l : Y.val, a j l) i))
      rw [disjoint_comm]
      apply disjoint_iSup_iff.mpr
      intro l
      exact (ha i).2 (fun h => hn (h ▸ l.property))
  · intro hc a ha
    apply (denseTop _).mpr
    intro p hp
    obtain ⟨q,hq,hqp,hs⟩ := hc a ha p hp
    let S := {k : K | ∃ i, ¬ Disjoint q (a i k)}
    obtain ⟨T,hT⟩ := Cardinal.le_mk_iff_exists_set.mp hk
    have hcard : Cardinal.mk (S ∪ T : Set K) = Cardinal.mk I := by
      apply le_antisymm
      · exact (Cardinal.mk_union_le S T).trans ((add_le_add hs hT.le).trans (Cardinal.add_eq_self hi).le)
      · rw [← hT]; exact Cardinal.mk_le_mk_of_subset Set.subset_union_right
    refine ⟨⟨S ∪ T,hcard⟩, ?_⟩
    have hle : q ≤ ⨅ i, ⨆ l : (S ∪ T : Set K), a i l := by
      apply le_iInf
      intro i
      calc
        q = q ⊓ (⨆ k, a i k) := by rw [(ha i).1, inf_top_eq]
        _ = _ := inf_iSup_eq _ _
        _ ≤ _ := by
          apply iSup_le
          intro k
          by_cases h : Disjoint q (a i k)
          · rw [disjoint_iff.mp h]; exact bot_le
          · exact inf_le_right.trans (le_iSup (fun l : (S ∪ T : Set K) => a i l) ⟨k,Or.inl ⟨i,h⟩⟩)
    intro hd
    exact hq (le_antisymm (hd hqp hle) bot_le)
