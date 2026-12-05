import OMAStatements.S_mo_72250

theorem OMA.solution : type_of% @OMA.S_mo_72250.main := by
  intro m n r s v w
  have e : (fun i j => (if i = r then v j else 0) + (if i = s then w j else 0) :
      Matrix (Fin m) (Fin n) ℝ) =
      (Matrix.of fun (i : Fin m) (k : Fin 2) => if k = 0 then (if i = r then (1 : ℝ) else 0)
          else (if i = s then 1 else 0)) *
        (Matrix.of fun (k : Fin 2) (j : Fin n) => if k = 0 then v j else w j) := by
    ext i j
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [e]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)
