import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H2_R1_H3_R3
import Mathlib

/-! Differentiating a monomial does not raise its total degree. -/

open Finset Finsupp MvPolynomial

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H2_R1_H3_R3.H2 := by
  intro F
  classical
  have hsum : pderiv (1 : Fin 2) F =
      ∑ v ∈ F.support, pderiv 1 (monomial v (coeff v F)) := by
    conv_lhs => rw [F.as_sum]
    exact map_sum (pderiv (1 : Fin 2)) (fun v => monomial v (coeff v F)) F.support
  rw [hsum]
  refine totalDegree_finsetSum_le fun v hv => ?_
  rw [pderiv_monomial]
  calc
    (monomial (v - single 1 1) (coeff v F * v 1)).totalDegree
        ≤ (v - single (1 : Fin 2) 1).sum (fun _ e => e) :=
      totalDegree_monomial_le _ _
    _ ≤ v.sum (fun _ e => e) := by
      rw [sum_fintype _ (fun _ e => e) fun _ => rfl,
        sum_fintype _ (fun _ e => e) fun _ => rfl]
      exact Finset.sum_le_sum fun _ _ => Nat.sub_le _ _
    _ ≤ F.totalDegree := le_totalDegree hv
