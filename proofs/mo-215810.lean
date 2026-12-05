import OMAStatements.S_mo_215810

-- Problem: mo-215810 (https://mathoverflow.net/questions/215810)
-- The average is a nonzero constant multiple of the sum, so both polynomials have the same roots
-- and hence the same largest real root: the inequality holds with equality. `simp` finds this
-- through `Polynomial.roots_smul_nonzero` once `maxRoot` is unfolded.

theorem OMA.solution : type_of% @OMA.S_mo_215810.main := by
  simp [OMA.S_mo_215810.maxRoot]
