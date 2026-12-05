import OMAStatements.S_mo_226377
import Mathlib

open OMA.S_mo_226377 Finset

private lemma mass_nonneg {n : ℕ} (A : OMA.S_mo_226377.Tree n) (rank out : Order n) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ A.mass rank p out := by
  induction A with
  | leaf result =>
    simp only [OMA.S_mo_226377.Tree.mass]
    split_ifs <;> linarith
  | ask i j h yes no ihy ihn =>
    simp only [OMA.S_mo_226377.Tree.mass]
    split_ifs <;> nlinarith

private lemma sum_mass {n : ℕ} (A : OMA.S_mo_226377.Tree n) (rank : Order n) (p : ℝ) :
    ∑ out : Order n, A.mass rank p out = 1 := by
  induction A with
  | leaf result =>
    simp [OMA.S_mo_226377.Tree.mass]
  | ask i j h yes no ihy ihn =>
    simp only [OMA.S_mo_226377.Tree.mass]
    split_ifs
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ihy, ihn]
      ring
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ihy, ihn]
      ring

private lemma traverse_leaf {n : ℕ} (rank : Order n) (p : ℝ) (reward : Order n → ℝ)
    (out : Order n) :
    OMA.S_mo_226377.Tree.traverse rank p reward (.leaf out) = reward out := rfl

private lemma traverse_ask {n : ℕ} (rank : Order n) (p : ℝ) (reward : Order n → ℝ)
    (i j : Fin n) (h : i ≠ j) (yes no : OMA.S_mo_226377.Tree n) :
    OMA.S_mo_226377.Tree.traverse rank p reward (.ask i j h yes no) =
      if rank i < rank j then (1 - p) * yes.traverse rank p reward + p * no.traverse rank p reward
      else p * yes.traverse rank p reward + (1 - p) * no.traverse rank p reward := rfl

private lemma traverse_eq_sum_mass {n : ℕ} (A : OMA.S_mo_226377.Tree n) (rank : Order n) (p : ℝ)
    (reward : Order n → ℝ) :
    A.traverse rank p reward = ∑ out : Order n, A.mass rank p out * reward out := by
  induction A with
  | leaf result =>
    rw [traverse_leaf]
    simp [OMA.S_mo_226377.Tree.mass]
  | ask i j h yes no ihy ihn =>
    rw [traverse_ask]
    simp only [OMA.S_mo_226377.Tree.mass]
    split_ifs
    · rw [ihy, ihn, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun out _ => ?_
      ring
    · rw [ihy, ihn, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun out _ => ?_
      ring

private def treeA : OMA.S_mo_226377.Tree 2 :=
  .ask 0 1 (by decide) (.leaf 1) (.leaf (Equiv.swap 0 1))

private def treeB : OMA.S_mo_226377.Tree 2 :=
  let s := Equiv.swap (0 : Fin 2) 1
  .ask 0 1 (by decide)
    (.ask 0 1 (by decide) (.leaf 1) (.ask 0 1 (by decide) (.leaf 1) (.leaf s)))
    (.ask 0 1 (by decide) (.ask 0 1 (by decide) (.leaf 1) (.leaf s)) (.leaf s))

private lemma fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

private lemma order2_eq (r : Order 2) : r = 1 ∨ r = Equiv.swap 0 1 := by
  rcases fin2_cases (r 0) with h0 | h0
  · left
    ext i
    fin_cases i
    · exact congrArg Fin.val h0
    · rcases fin2_cases (r 1) with h1 | h1
      · exfalso
        have := r.injective (h1.trans h0.symm)
        exact absurd this (by decide)
      · exact congrArg Fin.val h1
  · right
    ext i
    fin_cases i
    · simpa using congrArg Fin.val h0
    · rcases fin2_cases (r 1) with h1 | h1
      · simpa using congrArg Fin.val h1
      · exfalso
        have := r.injective (h1.trans h0.symm)
        exact absurd this (by decide)

private lemma univ_order2 :
    (Finset.univ : Finset (Order 2)) = {1, Equiv.swap 0 1} := by
  ext r
  simp [order2_eq r]

private lemma swap01_ne_one : (Equiv.swap (0 : Fin 2) 1) ≠ 1 := by
  intro h
  have := Equiv.congr_fun h 0
  simp at this

private lemma card_order2 : Fintype.card (Order 2) = 2 := by
  simp [Fintype.card_perm]

private lemma overlap_id_id : overlap 1 (1 : Order 2) 1 = 1 := by decide
private lemma overlap_id_swap : overlap 1 (1 : Order 2) (Equiv.swap 0 1) = 0 := by decide
private lemma overlap_swap_id : overlap 1 (Equiv.swap 0 1) (1 : Order 2) = 0 := by decide
private lemma overlap_swap_swap :
    overlap 1 (Equiv.swap (0 : Fin 2) 1) (Equiv.swap (0 : Fin 2) 1) = 1 := by decide

theorem OMA.solution : type_of% @OMA.S_mo_226377.main := by
  constructor
  · intro n m _ A _ p hp0 hp1
    refine ⟨fun rank => ⟨fun out => mass_nonneg A rank out hp0 hp1, sum_mass A rank p⟩, ?_⟩
    unfold expected
    congr 1
    refine Finset.sum_congr rfl fun rank _ => ?_
    exact (traverse_eq_sum_mass A rank p (fun out => (overlap m rank out : ℝ))).symm
  · refine ⟨treeA, treeB, ?_, ?_, ?_⟩
    · intro rank i
      rcases order2_eq rank with rfl | rfl <;> fin_cases i <;> decide
    · intro rank i
      rcases order2_eq rank with rfl | rfl <;> fin_cases i <;> decide
    · intro p hp0 hp12
      have hlt1 : (1 : Order 2) 0 < (1 : Order 2) 1 := by decide
      have hlt2 : ¬ (Equiv.swap (0 : Fin 2) 1) 0 < (Equiv.swap (0 : Fin 2) 1) 1 := by decide
      have hA1 : treeA.traverse 1 p (fun out => (overlap 1 1 out : ℝ)) = 1 - p := by
        dsimp only [treeA]
        rw [traverse_ask, if_pos hlt1, traverse_leaf, traverse_leaf, overlap_id_id, overlap_id_swap]
        norm_num
      have hA2 : treeA.traverse (Equiv.swap 0 1) p (fun out => (overlap 1 (Equiv.swap 0 1) out : ℝ)) =
          1 - p := by
        dsimp only [treeA]
        rw [traverse_ask, if_neg hlt2, traverse_leaf, traverse_leaf, overlap_swap_id, overlap_swap_swap]
        norm_num
      have hEA : expected treeA 1 p = 1 - p := by
        have htr := fun rank => traverse_eq_sum_mass treeA rank p (fun out => (overlap 1 rank out : ℝ))
        unfold expected
        simp_rw [← htr]
        rw [univ_order2, Finset.sum_pair swap01_ne_one.symm, card_order2, hA1, hA2]
        ring
      have hB1 : treeB.traverse 1 p (fun out => (overlap 1 1 out : ℝ)) = 1 - 3 * p ^ 2 + 2 * p ^ 3 := by
        dsimp only [treeB]
        rw [traverse_ask, if_pos hlt1, traverse_ask, if_pos hlt1, traverse_ask, if_pos hlt1,
          traverse_ask, if_pos hlt1, traverse_ask, if_pos hlt1,
          traverse_leaf, traverse_leaf, overlap_id_id, overlap_id_swap]
        norm_num
        ring
      have hB2 : treeB.traverse (Equiv.swap 0 1) p (fun out => (overlap 1 (Equiv.swap 0 1) out : ℝ)) =
          1 - 3 * p ^ 2 + 2 * p ^ 3 := by
        dsimp only [treeB]
        rw [traverse_ask, if_neg hlt2, traverse_ask, if_neg hlt2, traverse_ask, if_neg hlt2,
          traverse_ask, if_neg hlt2, traverse_ask, if_neg hlt2,
          traverse_leaf, traverse_leaf, overlap_swap_id, overlap_swap_swap]
        norm_num
        ring
      have hEB : expected treeB 1 p = 1 - 3 * p ^ 2 + 2 * p ^ 3 := by
        have htr := fun rank => traverse_eq_sum_mass treeB rank p (fun out => (overlap 1 rank out : ℝ))
        unfold expected
        simp_rw [← htr]
        rw [univ_order2, Finset.sum_pair swap01_ne_one.symm, card_order2, hB1, hB2]
        ring
      refine ⟨hEA, hEB, ?_⟩
      rw [hEA, hEB]
      have hpos : 0 < p * (1 - p) * (1 - 2 * p) :=
        mul_pos (mul_pos hp0 (by linarith)) (by linarith)
      linarith
