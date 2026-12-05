import OMAReductions.R_Erdos982_erdos_982_R1
import Mathlib

-- Credit: @Aydin-codes (uses Moser's cap lemma, L. Moser 1952, in the m = 6 branch)

/-! Erdős #982, root step R1.H2 (every even polygon with 2m >= 12 vertices): split off m = 6.

H1 is the n = 12 case in plain distance form (no SAT encoding): every strictly convex 12-gon has a vertex with at
least 6 distinct distances to the other vertices. H2 is the rest of R1.H2 (m >= 7), verbatim.
`main` turns a 12-gon whose comparison table satisfies `genA 12 5` into one with at most 5 distances at every
vertex (the class clauses), which H1 excludes. -/

open private E982C.genA E982C.asg E982C.classCls E982C.others E982C.vs E982C.pairsOf E982C.subsets E982C.Eq'
  E982C.cp E982C.Atom from OMAReductions.R_Erdos982_erdos_982_R1

open Std.Sat EuclideanGeometry


namespace OMA.R_Erdos982_erdos_982_R1_H2_R1
open E982C

private theorem subsets_of_sublist {α : Type} : ∀ {L S : List α} {k : ℕ}, S.Sublist L → S.length = k → S ∈ E982C.subsets k L
  | L, [], 0, _, _ => by cases L <;> simp [E982C.subsets]
  | [], _ :: _, _, h, _ => by cases h
  | x :: xs, S, k + 1, h, hl => by
    simp only [E982C.subsets, List.mem_append, List.mem_map]
    cases h with
    | cons _ h' => exact Or.inr (subsets_of_sublist h' hl)
    | cons_cons _ h' =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      exact Or.inl ⟨_, subsets_of_sublist h' hl, rfl⟩
  | _, _ :: _, 0, _, hl => by simp at hl

private theorem hK_of_genA {n K : ℕ} [NeZero n] {p : Fin n → ℝ²} (h : (E982C.genA n K).eval (E982C.asg p) = true) (v : Fin n) :
    {d : ℝ | ∃ j : Fin n, j ≠ v ∧ d = dist (p v) (p j)}.ncard < K + 1 := by
  classical
  by_contra hc
  push Not at hc
  set D := {d : ℝ | ∃ j : Fin n, j ≠ v ∧ d = dist (p v) (p j)} with hDdef
  have hDfin : D.Finite := (Set.finite_range (fun j : Fin n => dist (p v) (p j))).subset
    (by rintro d ⟨j, -, rfl⟩; exact ⟨j, rfl⟩)
  rw [Set.ncard_eq_toFinset_card D hDfin] at hc
  obtain ⟨G, hGF, hGc⟩ := Finset.exists_subset_card_eq hc
  have hw : ∀ d ∈ G, ∃ j : Fin n, j ≠ v ∧ d = dist (p v) (p j) := fun d hd => by
    have := hGF hd
    simpa [hDdef] using this
  let w : ℝ → Fin n := fun d => if hd : ∃ j : Fin n, j ≠ v ∧ d = dist (p v) (p j) then hd.choose else v
  have hw1 : ∀ d ∈ G, w d ≠ v ∧ d = dist (p v) (p (w d)) := fun d hd => by
    have e := hw d hd
    simp only [w, dif_pos e]
    exact e.choose_spec
  set W := G.image w with hW
  have hWc : W.card = K + 1 := by
    rw [hW, Finset.card_image_of_injOn, hGc]
    intro d1 h1 d2 h2 he
    rw [(hw1 d1 h1).2, (hw1 d2 h2).2]
    rw [he]
  let L := (E982C.others v).filter (fun j => decide (j ∈ W))
  have hLnd : L.Nodup := (vs_nodup.filter _).filter _
  have hLlen : L.length = K + 1 := by
    rw [← hWc, ← List.toFinset_card_of_nodup hLnd]
    congr 1
    ext j
    simp only [L, E982C.others, E982C.vs, List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, bne_iff_ne,
      decide_eq_true_eq, and_iff_right_iff_imp]
    intro hj
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hj
    exact (hw1 d hd).1
  have hmem : ((E982C.pairsOf L).map (fun (a, b) => (E982C.Eq' (E982C.cp v a) (E982C.cp v b), true)) : CNF.Clause (E982C.Atom n)) ∈ E982C.classCls n K := by
    simp only [E982C.classCls, List.mem_flatMap, List.mem_map]
    exact ⟨v, List.mem_finRange v, L, subsets_of_sublist (List.filter_sublist) hLlen, rfl⟩
  have hc' : CNF.Clause.eval (E982C.asg p) ((E982C.pairsOf L).map (fun (a, b) => (E982C.Eq' (E982C.cp v a) (E982C.cp v b), true))) = true := by
    unfold CNF.eval at h
    simp only [E982C.genA, Array.all_eq_true_iff_forall_mem, List.mem_toArray, List.mem_append] at h
    exact h _ (Or.inl (Or.inl (Or.inr hmem)))
  simp only [CNF.Clause.eval, List.any_map, List.any_eq_true] at hc'
  obtain ⟨⟨a, b⟩, hab, he⟩ := hc'
  obtain ⟨ha, hb, hne⟩ := mem_pairsOf hab
  simp only [Function.comp, asg_Eq', len_cp, beq_iff_eq, decide_eq_true_eq] at he
  have haW : a ∈ W := by simpa [L] using (List.mem_filter.mp ha).2
  have hbW : b ∈ W := by simpa [L] using (List.mem_filter.mp hb).2
  obtain ⟨d1, hd1, rfl⟩ := Finset.mem_image.mp haW
  obtain ⟨d2, hd2, rfl⟩ := Finset.mem_image.mp hbW
  apply hne hLnd
  rw [← (hw1 d1 hd1).2, ← (hw1 d2 hd2).2] at he
  rw [he]


/-- The case n = 12 of Erdős #982 for counterclockwise strictly convex polygons. -/
def H1 : Prop := ∀ p : Fin 12 → ℝ², Function.Injective p → IsCcwConvexPolygon p →
  ∃ v : Fin 12, 6 ≤ {d : ℝ | ∃ j : Fin 12, j ≠ v ∧ d = dist (p v) (p j)}.ncard

/-- The remaining cases m >= 7 of `OMA.R_Erdos982_erdos_982_R1.H2`, verbatim. -/
def H2 : Prop := ∀ m : ℕ, 7 ≤ m → ∀ [NeZero (2*m)] (p : Fin (2*m) → ℝ²),
  Function.Injective p → IsCcwConvexPolygon p → p 0 = 0 →
  (∀ v, ∃ r : ℝ, 2 < ((Finset.univ.erase v).filter (fun j => dist (p v) (p j) = r)).card) →
  (E982C.genA (2*m) (m-1)).eval (E982C.asg p) = false

theorem main : H1 → H2 → OMA.R_Erdos982_erdos_982_R1.H2 := by
  intro twelve rest m hm
  rcases (show m = 6 ∨ 7 ≤ m by omega) with rfl | h7
  · intro _ p hinj hccw _ _
    cases he : (E982C.genA (2*6) (6-1)).eval (E982C.asg p) with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨v, hv⟩ := twelve p hinj hccw
      have hk := hK_of_genA he v
      exact absurd hv (not_le.mpr hk)
  · exact rest m h7

end OMA.R_Erdos982_erdos_982_R1_H2_R1

