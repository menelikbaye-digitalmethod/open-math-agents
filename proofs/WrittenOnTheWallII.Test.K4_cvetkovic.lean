import FormalConjectures.WrittenOnTheWallII.Test

/-! K4 inertia from its explicitly factored characteristic polynomial.
The determinant expansion follows the accepted proof.
-/

open Polynomial

theorem OMA.solution : type_of% @WrittenOnTheWallII.Test.K4_cvetkovic := by
  have h : ((SimpleGraph.completeGraph (Fin 4)).adjMatrix ℝ).charpoly =
      (({3, -1, -1, -1} : Multiset ℝ).map (X - C ·)).prod := by
    simp [Matrix.charpoly, Matrix.charmatrix, Matrix.det_succ_row_zero,
      Fin.sum_univ_succ, Fin.succAbove, map_ofNat]
    ring
  unfold SimpleGraph.cvetkovic
  rw [h, roots_multiset_prod_X_sub_C]
  norm_num [Multiset.countP_eq_card_filter, Multiset.filter_singleton]
