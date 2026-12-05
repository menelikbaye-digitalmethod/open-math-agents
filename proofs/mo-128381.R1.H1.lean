import OMAReductions.R_mo_128381_R1
import Mathlib

namespace OMA_mo_128381_R1_H1

open OMA.S_mo_128381 Classical

private lemma mem_S_Icc : ∀ p ∈ S, p ∈ Set.Icc ((0 : ℝ), (0 : ℝ)) (1, 1) := by
  intro p hp
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> simp [Set.mem_Icc]

private lemma d_ge_one_of_ne {x y : S} (hne : x ≠ y) : 1 ≤ d x.1 y.1 := by
  have hx := x.2
  have hy := y.2
  have hv : x.1 ≠ y.1 := fun h => hne (Subtype.ext h)
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with hx | hx | hx | hx <;> rcases hy with hy | hy | hy | hy <;>
    rw [hx, hy] at hv ⊢ <;> first | exact absurd rfl hv | (unfold d; norm_num)

private lemma card_S : Fintype.card S = 4 := by
  rw [Fintype.card_coe]
  unfold S
  rw [Finset.card_insert_of_notMem (by norm_num)]
  rw [Finset.card_insert_of_notMem (by norm_num)]
  rw [Finset.card_insert_of_notMem (by norm_num)]
  simp

private lemma len_ge_three {G : SimpleGraph S} (hG : G.IsTree) : 3 ≤ len S G := by
  have hsum : (∑ x : S, ∑ y : S, (if G.Adj x y then (1 : ℝ) else 0)) ≤
      ∑ x : S, ∑ y : S, (if G.Adj x y then d x.1 y.1 else 0) := by
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    split_ifs with hadj
    · exact d_ge_one_of_ne (G.ne_of_adj hadj)
    · exact le_rfl
  have hdeg : (∑ x : S, ∑ y : S, (if G.Adj x y then (1 : ℝ) else 0)) =
      (2 * G.edgeFinset.card : ℕ) := by
    have h1 : ∀ x : S, (∑ y : S, (if G.Adj x y then (1 : ℝ) else 0)) = (G.degree x : ℝ) := by
      intro x
      rw [← G.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset]
      simp [Finset.sum_boole, Finset.filter_mem_eq_inter]
    simp_rw [h1, ← Nat.cast_sum, SimpleGraph.sum_degrees_eq_twice_card_edges]
  have hedge : G.edgeFinset.card + 1 = Fintype.card S := hG.card_edgeFinset
  have hcard : G.edgeFinset.card = 3 := by rw [card_S] at hedge; omega
  rw [hcard] at hdeg
  unfold len
  push_cast at hdeg
  linarith

private noncomputable def treeG : SimpleGraph S where
  Adj x y :=
    (x.1 = (0, 0) ∧ y.1 = (0, 1)) ∨ (x.1 = (0, 1) ∧ y.1 = (0, 0)) ∨
    (x.1 = (0, 0) ∧ y.1 = (1, 0)) ∨ (x.1 = (1, 0) ∧ y.1 = (0, 0)) ∨
    (x.1 = (1, 0) ∧ y.1 = (1, 1)) ∨ (x.1 = (1, 1) ∧ y.1 = (1, 0))
  symm := ⟨by
    intro x y h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> tauto⟩
  loopless := ⟨by
    intro x h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rw [h1] at h2 <;> norm_num at h2⟩

private lemma treeG_connected : treeG.Connected := by
  let p00 : S := ⟨(0, 0), by simp [S]⟩
  let p01 : S := ⟨(0, 1), by simp [S]⟩
  let p10 : S := ⟨(1, 0), by simp [S]⟩
  let p11 : S := ⟨(1, 1), by simp [S]⟩
  have h00_01 : treeG.Adj p00 p01 := Or.inl ⟨rfl, rfl⟩
  have h00_10 : treeG.Adj p00 p10 := Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have h10_11 : treeG.Adj p10 p11 := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  have hreach00 : ∀ x : S, treeG.Reachable p00 x := by
    intro x
    have hx := x.2
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with h | h | h | h
    · have : x = p00 := Subtype.ext h; subst this; exact SimpleGraph.Reachable.refl _
    · have : x = p01 := Subtype.ext h; subst this; exact h00_01.reachable
    · have : x = p10 := Subtype.ext h; subst this; exact h00_10.reachable
    · have : x = p11 := Subtype.ext h; subst this; exact h00_10.reachable.trans h10_11.reachable
  haveI : Nonempty S := ⟨p00⟩
  exact ⟨fun x y => (hreach00 x).symm.trans (hreach00 y)⟩

private lemma treeG_edge_card_and_len : treeG.edgeFinset.card = 3 ∧ len S treeG = 3 := by
  let p00 : S := ⟨(0, 0), by simp [S]⟩
  let p01 : S := ⟨(0, 1), by simp [S]⟩
  let p10 : S := ⟨(1, 0), by simp [S]⟩
  let p11 : S := ⟨(1, 1), by simp [S]⟩
  have huniv : (Finset.univ : Finset S) = {p00, p01, p10, p11} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hx := x.2
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with h | h | h | h
    · left; exact Subtype.ext h
    · right; left; exact Subtype.ext h
    · right; right; left; exact Subtype.ext h
    · right; right; right; exact Subtype.ext h
  have hne01 : p00 ≠ p01 := fun h => by have := congrArg (fun p : S => p.1.2) h; norm_num [p00, p01] at this
  have hne02 : p00 ≠ p10 := fun h => by have := congrArg (fun p : S => p.1.1) h; norm_num [p00, p10] at this
  have hne03 : p00 ≠ p11 := fun h => by have := congrArg (fun p : S => p.1.1) h; norm_num [p00, p11] at this
  have hne12 : p01 ≠ p10 := fun h => by have := congrArg (fun p : S => p.1.1) h; norm_num [p01, p10] at this
  have hne13 : p01 ≠ p11 := fun h => by have := congrArg (fun p : S => p.1.1) h; norm_num [p01, p11] at this
  have hne23 : p10 ≠ p11 := fun h => by have := congrArg (fun p : S => p.1.2) h; norm_num [p10, p11] at this
  have hsum4N : ∀ g : S → ℕ, ∑ x : S, g x = g p00 + g p01 + g p10 + g p11 := by
    intro g
    rw [huniv, Finset.sum_insert (by simp [hne01, hne02, hne03]),
      Finset.sum_insert (by simp [hne12, hne13]), Finset.sum_insert (by simp [hne23]),
      Finset.sum_singleton]
    omega
  have hsum4R : ∀ g : S → ℝ, ∑ x : S, g x = g p00 + g p01 + g p10 + g p11 := by
    intro g
    rw [huniv, Finset.sum_insert (by simp [hne01, hne02, hne03]),
      Finset.sum_insert (by simp [hne12, hne13]), Finset.sum_insert (by simp [hne23]),
      Finset.sum_singleton]
    ring
  have hadj_iff : ∀ x y : S, treeG.Adj x y ↔
      (x = p00 ∧ y = p01) ∨ (x = p01 ∧ y = p00) ∨
      (x = p00 ∧ y = p10) ∨ (x = p10 ∧ y = p00) ∨
      (x = p10 ∧ y = p11) ∨ (x = p11 ∧ y = p10) := by
    intro x y
    simp only [treeG, Subtype.ext_iff, p00, p01, p10, p11]
  have hsum_deg : ∑ x : S, treeG.degree x = 6 := by
    have hdeg_eq : ∀ x : S, treeG.degree x = ∑ y : S, if treeG.Adj x y then 1 else 0 := by
      intro x
      rw [← treeG.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset]
      simp [Finset.sum_boole]
    have hval : ∀ x y : S, (if treeG.Adj x y then (1 : ℕ) else 0) =
        if (x = p00 ∧ y = p01) ∨ (x = p01 ∧ y = p00) ∨
           (x = p00 ∧ y = p10) ∨ (x = p10 ∧ y = p00) ∨
           (x = p10 ∧ y = p11) ∨ (x = p11 ∧ y = p10) then 1 else 0 := fun x y =>
      if_congr (hadj_iff x y) rfl rfl
    simp_rw [hdeg_eq, hval, hsum4N]
    simp [hne01, hne02, hne03, hne12, hne13, hne23, hne01.symm, hne02.symm, hne03.symm,
      hne12.symm, hne13.symm, hne23.symm]
  have hcard : treeG.edgeFinset.card = 3 := by
    have h := SimpleGraph.sum_degrees_eq_twice_card_edges treeG
    omega
  refine ⟨hcard, ?_⟩
  unfold len
  have hvalR : ∀ x y : S, (if treeG.Adj x y then d x.1 y.1 else 0) =
      if (x = p00 ∧ y = p01) ∨ (x = p01 ∧ y = p00) ∨
         (x = p00 ∧ y = p10) ∨ (x = p10 ∧ y = p00) ∨
         (x = p10 ∧ y = p11) ∨ (x = p11 ∧ y = p10) then d x.1 y.1 else 0 := fun x y =>
    if_congr (hadj_iff x y) rfl rfl
  simp_rw [hvalR, hsum4R]
  simp only [hne01, hne02, hne03, hne12, hne13, hne23, hne01.symm, hne02.symm, hne03.symm,
    hne12.symm, hne13.symm, hne23.symm, and_false, false_and, or_false, false_or, and_self,
    ↓reduceIte, or_true, true_or]
  norm_num [p00, p01, p10, p11, d]

private lemma treeG_isTree : treeG.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨treeG_connected, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hset : Fintype.card treeG.edgeSet = treeG.edgeFinset.card := (Set.toFinset_card _).symm
  rw [hset, treeG_edge_card_and_len.1, card_S]

end OMA_mo_128381_R1_H1

theorem OMA.solution : OMA.R_mo_128381_R1.H1 := by
  open OMA.S_mo_128381 OMA_mo_128381_R1_H1 in
  refine ⟨S, mem_S_Icc, ?_⟩
  symm
  unfold f
  apply le_antisymm
  · exact csInf_le ⟨3, fun w ⟨G, hG, hw⟩ => hw ▸ len_ge_three hG⟩
      ⟨treeG, treeG_isTree, treeG_edge_card_and_len.2.symm⟩
  · exact le_csInf ⟨3, treeG, treeG_isTree, treeG_edge_card_and_len.2.symm⟩
      fun w ⟨G, hG, hw⟩ => hw ▸ len_ge_three hG
