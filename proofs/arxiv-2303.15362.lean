import OMAStatements.S_arxiv_2303_15362

/-!
Use the matching x_i y_i and the edges x_1 y_2, x_1 x_3, x_1 x_4,
x_2 x_4, x_3 x_4. The x_1,x_3,x_4 triangle makes the graph nonbipartite.
In the second shift of the square, the predecessor colon at the vector
[2,0,1,1,1,2,2,1] contains x_3 and y_3 as its only variables.
The earlier vector [2,1,1,1,2,1,2,0] contributes the ratio y_4 x_2.
-/

open OMA.S_arxiv_2303_15362

private def xEdges (i j : Fin 4) : Bool :=
  decide ((min i j = 0 ∧ 2 ≤ max i j) ∨ (0 < min i j ∧ min i j < 3 ∧ max i j = 3))

private def xyEdges (i j : Fin 4) : Bool := decide (i = j ∨ (i = 0 ∧ j = 1))

set_option maxRecDepth 15000 in
set_option maxHeartbeats 1000000 in
private theorem graph_valid : validGraph xEdges xyEdges = true := by decide

set_option maxRecDepth 15000 in
set_option maxHeartbeats 1000000 in
private theorem shift_failure :
    lexQuotients 8 (shifts 8 2 (powers 8 (covers xEdges xyEdges) 2)) = false := by decide

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2303_15362.main) := by
  intro h
  have hs := (h 4 xEdges xyEdges (by decide) graph_valid 2 (by decide)).2 2
  rw [shift_failure] at hs
  cases hs
