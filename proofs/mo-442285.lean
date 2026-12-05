import OMAStatements.S_mo_442285

/-!
# The Narayana refinement in MathOverflow 442285 fails

Source: Johann Cigler, https://mathoverflow.net/questions/442285.
This version keeps only what the disproof uses; the first solver keeps the credit.

The second conjunct of the statement predicts, at k = 2, n = m = 1 and q = 2,
the value (-1)^1 * 2^0 * (1 + 2) = -3 for a 2 x 2 Hankel determinant of
Narayana convolutions. That determinant equals -5.
-/

namespace OMA.S_mo_442285

theorem narayana_counterexample :
    hankel (fun t => narayanaConvolution 2 t 2) 2 1 = -5 := by
  rw [hankel, Matrix.det_fin_two]
  norm_num [Matrix.of_apply, narayanaConvolution, narayana, Finset.sum_range_succ, Nat.choose]

end OMA.S_mo_442285

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_442285.main) := by
  intro h
  have hc := (h 2 (by decide)).2.1 1 1 2 (by decide)
  rw [show 2 * 1 = 2 by decide, OMA.S_mo_442285.narayana_counterexample] at hc
  norm_num [OMA.S_mo_442285.qInt, Finset.sum_range_succ] at hc
