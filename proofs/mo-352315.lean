import OMAStatements.S_mo_352315
import Mathlib
open OMA.S_mo_352315
private theorem reflR {d} (x : T d) : related x x := ⟨1, by simp [conjT]⟩
private theorem transR {d} {x y z : T d} (h : related x y) (k : related y z) : related x z := by
  obtain ⟨s,rfl⟩ := h
  obtain ⟨t,rfl⟩ := k
  exact ⟨t*s, by simp [conjT, mul_assoc]⟩
private theorem symR {d} {x y : T d} (h : related x y) : related y x := by
  obtain ⟨s,rfl⟩ := h
  exact ⟨s⁻¹, by simp [conjT, mul_assoc]⟩
private theorem spec {d} (l : List (T d)) : (∀ y ∈ selectR l, y ∈ l) ∧ (∀ x ∈ l, ∃! y, y ∈ selectR l ∧ related y x) := by
  induction l with
  | nil => simp [selectR]
  | cons a l ih =>
    simp only [selectR, List.mem_cons]
    split
    next h =>
      refine ⟨fun y hy => Or.inr (ih.1 y hy), ?_⟩
      intro x hx
      rcases hx with rfl | hx
      · obtain ⟨y,hy,hr⟩ := h
        obtain ⟨z,hz,hu⟩ := ih.2 y (ih.1 y hy)
        refine ⟨y, ⟨hy,hr⟩, fun w hw => ?_⟩
        exact (hu w ⟨hw.1,transR hw.2 (symR hr)⟩).trans (hu y ⟨hy,reflR y⟩).symm
      · exact ih.2 x hx
    next h =>
      simp only [Finset.mem_insert]
      refine ⟨fun y hy => hy.imp_right (ih.1 y), ?_⟩
      intro x hx
      rcases hx with rfl | hx
      · refine ⟨x, ⟨Or.inl rfl,reflR x⟩, fun w hw => ?_⟩
        exact hw.1.resolve_right (fun hm => h ⟨w,hm,hw.2⟩)
      · obtain ⟨y,hy,hu⟩ := ih.2 x hx
        refine ⟨y, ⟨Or.inr hy.1,hy.2⟩, fun w hw => ?_⟩
        rcases hw.1 with rfl | hm
        · exact False.elim (h ⟨y,hy.1,transR hy.2 (symR hw.2)⟩)
        · exact hu w ⟨hm,hw.2⟩
theorem OMA.solution : type_of% @OMA.S_mo_352315.main := by
  intro d g hd a b c ha hb hc hp hg
  have allmem (x : T d) : x ∈ enumT d := by rcases x with ⟨p,q,r⟩; simp [enumT]
  refine ⟨reps d a b c, ?_, ?_, rfl⟩
  · intro y hy
    simpa [allmem] using (spec _).1 y hy
  · intro x hx
    apply (spec _).2
    simpa [allmem] using hx
