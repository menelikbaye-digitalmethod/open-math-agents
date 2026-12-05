import OMAStatements.S_mo_71022
import Mathlib

lemma ent_of_cuts (w : List ℕ)
    (h : ∀ k < w.length, 0 < k → ∃ a ∈ w.take k, a ∈ w.drop k) :
    OMA.S_mo_71022.Entangled w := by
  intro u v hu hv e hd
  subst e
  have h1 : 0 < u.length :=
    Nat.pos_of_ne_zero (fun h0 => hu (List.eq_nil_of_length_eq_zero h0))
  have h2 : 0 < v.length :=
    Nat.pos_of_ne_zero (fun h0 => hv (List.eq_nil_of_length_eq_zero h0))
  obtain ⟨a, ha, hb⟩ := h u.length (by rw [List.length_append]; omega) h1
  rw [List.take_left] at ha
  rw [List.drop_left] at hb
  exact hd ha hb

theorem OMA.solution : type_of% @OMA.S_mo_71022.main := by
  refine ⟨⟨⟨by decide, by decide, by decide, by decide⟩, ?_⟩,
    ⟨⟨by decide, by decide, by decide, by decide⟩, ?_⟩,
    ⟨⟨by decide, by decide, by decide, by decide⟩, ?_⟩,
    ⟨⟨by decide, by decide, by decide, by decide⟩, ?_⟩⟩
  · intro h
    refine h [1, 2, 2, 1, 2] [3, 3, 3, 3] (by decide) (by decide) rfl ?_
    intro a ha hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    omega
  · intro h
    refine h [1, 1] [2, 3, 2, 3, 3, 3, 2] (by decide) (by decide) rfl ?_
    intro a ha hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    omega
  · exact ent_of_cuts _ (by decide)
  · exact ent_of_cuts _ (by decide)
