import OMAStatements.S_arxiv_2410_13168
import Mathlib

/-!
The degree identity is pure bookkeeping: every quantity involved (degree, order, first Betti
number, defect) is an explicit integer combination of the four cardinalities `|D|, |S|, |W|, |B|`,
so after unfolding the definitions both sides are the same polynomial in these cardinalities and
in `n, j`.
-/

open OMA.S_arxiv_2410_13168 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2410_13168.main := by
  intro W B D S _ _ _ _ Γ n j
  simp only [ConnectedPlainGraph.degree, ConnectedPlainGraph.order,
    ConnectedPlainGraph.firstBetti, ConnectedPlainGraph.defect]
  ring
