import OMAStatements.S_mse_4937560
import Mathlib

namespace MSE4937560

open OMA.S_mse_4937560

def pentagon : Fin 5 → Point :=
  ![(6, 3), (2, 6), (-6, 6), (-6, -6), (6, -6)]

lemma pentagon_convex : IsStrictlyConvexPentagon pentagon := by
  intro i
  fin_cases i <;> norm_num [cross, vecSub, Fin.add_def, pentagon, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four]

lemma dist_eq (i j : Fin 5) (d : ℝ) (hd : 0 ≤ d)
    (hsq : ((pentagon i).1 - (pentagon j).1) ^ 2 +
      ((pentagon i).2 - (pentagon j).2) ^ 2 = d ^ 2) :
    euclidDist (pentagon i) (pentagon j) = d := by
  rw [euclidDist, hsq, Real.sqrt_sq hd]

lemma dist_symm (p q : Point) : euclidDist p q = euclidDist q p := by
  unfold euclidDist
  congr 1
  ring

lemma dist01 : euclidDist (pentagon 0) (pentagon 1) = 5 := by
  apply dist_eq <;> norm_num [pentagon, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four]

lemma dist12 : euclidDist (pentagon 1) (pentagon 2) = 8 := by
  apply dist_eq <;> norm_num [pentagon, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four]

lemma dist04 : euclidDist (pentagon 0) (pentagon 4) = 9 := by
  apply dist_eq <;> norm_num [pentagon, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four]

lemma dist23 : euclidDist (pentagon 2) (pentagon 3) = 12 := by
  apply dist_eq <;> norm_num [pentagon, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four]

lemma pentagon_nonregular : ¬ IsRegularPentagon pentagon := by
  intro h
  have hlen := h.1 0 1
  change euclidDist (pentagon 0) (pentagon 1) =
    euclidDist (pentagon 1) (pentagon 2) at hlen
  rw [dist01, dist12] at hlen
  norm_num at hlen

lemma dir0 : bisectorDir pentagon 0 = (-4 / 5, -2 / 5) := by
  change vecAdd (unitVec (pentagon 0) (pentagon 4))
    (unitVec (pentagon 0) (pentagon 1)) = _
  unfold unitVec
  rw [dist04, dist01]
  norm_num [vecAdd, smulPt, vecSub, pentagon, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four]

lemma dir1 : bisectorDir pentagon 1 = (-1 / 5, -3 / 5) := by
  change vecAdd (unitVec (pentagon 1) (pentagon 0))
    (unitVec (pentagon 1) (pentagon 2)) = _
  have dist10 := (dist_symm (pentagon 1) (pentagon 0)).trans dist01
  unfold unitVec
  rw [dist10, dist12]
  norm_num [vecAdd, smulPt, vecSub, pentagon, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four]

lemma dir2 : bisectorDir pentagon 2 = (1, -1) := by
  change vecAdd (unitVec (pentagon 2) (pentagon 1))
    (unitVec (pentagon 2) (pentagon 3)) = _
  have dist21 := (dist_symm (pentagon 2) (pentagon 1)).trans dist12
  unfold unitVec
  rw [dist21, dist23]
  norm_num [vecAdd, smulPt, vecSub, pentagon, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four]

lemma first_intersection {q : Point}
    (h0 : OnBisectorLine pentagon 0 q) (h1 : OnBisectorLine pentagon 1 q) :
    q = (0, 0) := by
  obtain ⟨s, hs⟩ := h0
  obtain ⟨t, ht⟩ := h1
  rw [dir0] at hs
  rw [dir1] at ht
  have hx := congrArg Prod.fst hs
  have hy := congrArg Prod.snd hs
  have hx' := congrArg Prod.fst ht
  have hy' := congrArg Prod.snd ht
  simp [pentagon, vecAdd, smulPt] at hx hy hx' hy'
  apply Prod.ext <;> dsimp <;> linarith

lemma second_intersection {q : Point}
    (h1 : OnBisectorLine pentagon 1 q) (h2 : OnBisectorLine pentagon 2 q) :
    q = (0, 0) := by
  obtain ⟨s, hs⟩ := h1
  obtain ⟨t, ht⟩ := h2
  rw [dir1] at hs
  rw [dir2] at ht
  have hx := congrArg Prod.fst hs
  have hy := congrArg Prod.snd hs
  have hx' := congrArg Prod.fst ht
  have hy' := congrArg Prod.snd ht
  simp [pentagon, vecAdd, smulPt] at hx hy hx' hy'
  apply Prod.ext <;> dsimp <;> linarith

end MSE4937560

open OMA.S_mse_4937560 MSE4937560 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mse_4937560.main) := by
  intro h
  obtain ⟨seq, L, hstart, hnext, hdistinct, hlimit⟩ :=
    h pentagon pentagon_convex pentagon_nonregular
  have hstep := hnext 0
  rw [hstart] at hstep
  have h3 := hstep 3
  have h4 := hstep 4
  have hz3 : seq 1 3 = (0, 0) := first_intersection h3.2.1 h3.2.2
  have hz4 : seq 1 4 = (0, 0) := second_intersection h4.2.1 h4.2.2
  exact hdistinct 1 3 (hz3.trans hz4.symm)
