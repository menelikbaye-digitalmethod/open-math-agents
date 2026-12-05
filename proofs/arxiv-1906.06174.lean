import OMAStatements.S_arxiv_1906_06174
import Mathlib

open OMA.S_arxiv_1906_06174

lemma x1_exch_exch (w : List Bool) : exch (exch w) = w := by
  simp [exch, List.map_reverse, List.map_map, Function.comp_def]

lemma x1_thue_cons (a : Bool) (w : List Bool) : thue (a :: w) = [a, !a] ++ thue w := by
  simp [thue]

lemma x1_thue_append (u v : List Bool) : thue (u ++ v) = thue u ++ thue v := by
  simp [thue]

lemma x1_thue_inj : ∀ (w v : List Bool), thue w = thue v → w = v := by
  intro w
  induction w with
  | nil =>
    intro v h
    cases v with
    | nil => rfl
    | cons b v => simp [thue] at h
  | cons a w ih =>
    intro v h
    cases v with
    | nil => simp [thue] at h
    | cons b v =>
      rw [x1_thue_cons, x1_thue_cons] at h
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      rw [h.1, ih v h.2.2]

lemma x1_iii (w : List Bool) : thue (mirror w) = exch (thue w) := by
  induction w with
  | nil => simp [thue, mirror, exch]
  | cons a w ih =>
    unfold mirror at ih ⊢
    rw [List.reverse_cons, x1_thue_append, ih]
    simp [thue, exch]

lemma x1_thue_not (w : List Bool) : (thue w).map not = thue (w.map not) := by
  induction w with
  | nil => simp [thue]
  | cons a w ih =>
    rw [List.map_cons, x1_thue_cons, x1_thue_cons, List.map_append, ih]
    simp

lemma x1_rev_thue (w : List Bool) : (thue w).reverse = thue (exch w) := by
  have h1 : (thue w).reverse = exch ((thue w).map not) := by
    simp [exch, List.map_map, Function.comp_def]
  rw [h1, x1_thue_not, ← x1_iii]
  simp [mirror, exch]

theorem OMA.solution : type_of% @OMA.S_arxiv_1906_06174.main := by
  refine ⟨?_, ?_, x1_iii, ?_, ?_⟩
  · intro w
    unfold IsPal mirror exch
    rw [List.reverse_reverse]
    constructor
    · intro h
      rw [← List.map_reverse, h]
    · intro h
      rw [← List.map_reverse] at h
      exact (List.map_injective_iff.2 (fun a b h => by simpa using h) h).symm
  · intro w
    unfold IsAntipal
    rw [x1_exch_exch]
    exact eq_comm
  · intro w
    unfold IsPal IsAntipal mirror
    rw [x1_rev_thue]
    exact ⟨x1_thue_inj _ _, fun h => by rw [h]⟩
  · intro w
    unfold IsPal IsAntipal
    rw [← x1_iii]
    exact ⟨x1_thue_inj _ _, fun h => by rw [h]⟩
