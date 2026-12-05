import OMAStatements.S_mo_418197
import Mathlib
open OMA.S_mo_418197
private def T : TopologicalSpace ℕ where
  IsOpen s := s = ∅ ∨ 0 ∈ s
  isOpen_univ := Or.inr trivial
  isOpen_inter := by
    intro s t hs ht
    rcases hs with rfl | hs
    · simp
    rcases ht with rfl | ht
    · simp
    exact Or.inr ⟨hs, ht⟩
  isOpen_sUnion := by
    intro S h
    by_cases e : ⋃₀ S = ∅
    · exact Or.inl e
    right
    obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr e
    obtain ⟨s, hs, hxs⟩ := hx
    rcases h s hs with rfl | hz
    · exact False.elim hxs
    exact ⟨s, hs, hz⟩
private lemma point {s : Set ℕ} (h : T.IsOpen s) (hs : s.Nonempty) : 0 ∈ s := by
  rcases h with e | p
  · exact (hs.ne_empty e).elim
  · exact p

theorem OMA.solution : type_of% @OMA.S_mo_418197.main := by
  refine ⟨T, ?_, ?_⟩
  · intro I U hu hc A inst n f hf
    obtain ⟨i, hi⟩ := hc 0
    refine ⟨fun t => f (i :: t), ?_⟩
    intro l hl _
    have h := hf (i :: l) (by simp [hl]) ⟨0, fun j _ => point (hu j).1 (hu j).2⟩
    exact (sub_eq_zero.mp h).symm
  · refine ⟨fun i => {x | x = 0 ∨ x = i}, fun i => Or.inr (Or.inl rfl), fun x => ⟨x, Or.inr rfl⟩, ?_⟩
    intro J V hv hc hr n
    choose a ha using fun k : Fin n => hc (k.val+1)
    refine ⟨0, a, ?_, fun k => point (hv _) ⟨_, ha k⟩⟩
    intro k l e
    obtain ⟨i, hi⟩ := hr (a l)
    have hk := ha k
    rw [e] at hk
    have h1 : k.val+1 = 0 ∨ k.val+1 = i := hi hk
    have h2 : l.val+1 = 0 ∨ l.val+1 = i := hi (ha l)
    apply Fin.ext
    omega
