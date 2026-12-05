import OMAStatements.S_mo_336056
import Mathlib
open OMA.S_mo_336056
open MvPolynomial (X C pderiv_pow pderiv_X)
noncomputable section
private def B (a i j : J) := e 0 i * e a j - e a i * e 0 j
set_option maxHeartbeats 8000000 in
private lemma Apart (i j k : J) : A i j k = half * ((e 2 j * X 2 - e 3 j * X 3) * 2 * e 0 i * e 0 k + (e 2 k * X 2 - e 3 k * X 3) * 2 * e 0 i * e 0 j - (e 2 i * X 2 - e 3 i * X 3) * 2 * e 0 j * e 0 k) := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp +decide [A,g,e,H,D,pderiv_pow,pderiv_X] <;> ring_nf <;> simp
private lemma hh : half * 2 = 1 := by
  unfold half
  rw [← map_ofNat (C : ℂ →+* P) 2, ← map_mul]; norm_num
private lemma Aval (i j k : J) : A i j k = (e 2 j * X 2 - e 3 j * X 3) * e 0 i * e 0 k + (e 2 k * X 2 - e 3 k * X 3) * e 0 i * e 0 j - (e 2 i * X 2 - e 3 i * X 3) * e 0 j * e 0 k := by
  rw [Apart]; linear_combination ((e 2 j * X 2 - e 3 j * X 3) * e 0 i * e 0 k + (e 2 k * X 2 - e 3 k * X 3) * e 0 i * e 0 j - (e 2 i * X 2 - e 3 i * X 3) * e 0 j * e 0 k) * hh
set_option maxHeartbeats 8000000 in
private lemma curv (i j k l : J) : R i j k l = -B 2 i j * B 2 k l + B 3 i j * B 3 k l := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp +decide [R,Fin.sum_univ_four,Aval,B,gi,e,D,pderiv_X] <;> ring
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem OMA.solution : type_of% @OMA.S_mo_336056.main := by
  constructor
  · intro j l
    fin_cases j <;> fin_cases l <;> simp +decide [ric,Fin.sum_univ_four,curv,B,e,gi]
  · simp +decide [W,Fin.sum_univ_four,curv,B,e,n,m,mb,half] <;> simp only [← map_neg,← map_mul,← map_add,← map_sub] <;> congr 1 <;> ring_nf <;> norm_num
