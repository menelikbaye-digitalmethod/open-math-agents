import Mathlib

/-!
# Maximal entrywise 1-norm of a unitary matrix (case A = I, n = 2)

The question asks for the maximum of the entrywise 1-norm ‖U A‖_1 = sum_{i,j} |(U A)_{ij}| over
unitary U, and recalls that for A = I the maximizers are the (scaled) complex Hadamard matrices.
This file formalizes only the special case A = I, n = 2: over all 2 x 2 complex unitary matrices
U, the largest value of sum_{i,j} |U_{ij}| is 2 * sqrt 2 (attained by the Hadamard matrix
(1/sqrt 2) [[1, 1], [1, -1]]).

Source: https://mathoverflow.net/questions/359023
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_359023

theorem main : IsGreatest
    {x : ℝ | ∃ U ∈ Matrix.unitaryGroup (Fin 2) ℂ, x = ∑ i, ∑ j, ‖U i j‖}
    (2 * Real.sqrt 2) := by sorry

end OMA.S_mo_359023
