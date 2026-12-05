import OMAStatements.S_mo_503731

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_503731.main := by
  intro ι _ _ M N _ _ _ _ P _ _ b B
  dsimp only
  constructor
  · ext i j
    rw [Matrix.mul_diagonal]
    have h := B.two_mul_apply_root_root (i : ι) (j : ι)
    have hc : b.cartanMatrix.map (Int.castRingHom ℝ) i j = P.pairing i j :=
      b.algebraMap_cartanMatrixIn_apply ℤ i j
    rw [hc]
    let w : b.support → b.support → ℝ := fun a c =>
      if a = c then 0 else -2 * B.form (P.root a) (P.root c)
    let wd : b.support → ℝ := fun a => ∑ c, w a c
    change _ = diagonal wd i j - w i j +
      diagonal (fun (a : b.support) => 2 * B.form (P.root a) (P.root a) - wd a) i j
    by_cases hij : i = j
    · subst j
      simp [w]
    · simp [hij, w]
      linear_combination h.symm
  · intro G _ h
    ext i j
    by_cases hij : i = j
    · subst j
      simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix]
    · simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix, hij]
      split <;> simp_all
