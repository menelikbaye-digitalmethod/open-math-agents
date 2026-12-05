import OMAStatements.S_mo_331156

private def h (t : ℂ) : ℂ := t * (t - 1)
private def f : (Fin 2 → ℂ) ≃ (Fin 2 → ℂ) where
  toFun z := ![z 1, z 0 + h (z 1)]
  invFun z := ![z 1 - h (z 0), z 0]
  left_inv z := by ext i; fin_cases i <;> simp
  right_inv z := by ext i; fin_cases i <;> simp

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_331156.main) := by
  intro hall
  obtain ⟨g, -, -, hg⟩ := hall 2 f
    (differentiable_pi.2 fun i => by change Differentiable ℂ (fun z : Fin 2 → ℂ => ![z 1, z 0 + h (z 1)] i); fin_cases i <;> (dsimp [h]; fun_prop))
    (differentiable_pi.2 fun i => by change Differentiable ℂ (fun z : Fin 2 → ℂ => ![z 1 - h (z 0), z 0] i); fin_cases i <;> (dsimp [h]; fun_prop))
  let p : Fin 2 → ℂ := ![0, 1]
  let q : Fin 2 → ℂ := ![1, 0]
  have hpq : p ≠ q := fun e => by simpa [p, q] using congrFun e 0
  have fp : f p = q := by ext i; fin_cases i <;> norm_num [f, p, q, h]
  have fq : f q = p := by ext i; fin_cases i <;> norm_num [f, p, q, h]
  have hs (z) : g (g z) = f z := congrFun hg z
  have hc (z) : f (g z) = g (f z) := by rw [← hs, ← hs]
  have hz : f (f (g p)) = g p := by rw [hc, hc, fp, fq]
  have h0 : g p 0 + h (g p 1) = g p 0 := congrFun hz 0
  have hy : h (g p 1) = 0 := by linear_combination h0
  have h1 : g p 1 + h (g p 0 + h (g p 1)) = g p 1 := congrFun hz 1
  rw [hy, add_zero] at h1
  have hx : h (g p 0) = 0 := by linear_combination h1
  simp only [h, mul_eq_zero, sub_eq_zero] at hx hy
  have hnf : f (g p) ≠ g p := fun e => hpq (g.injective (by rwa [hc, fp] at e)).symm
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact hnf (by ext i; fin_cases i <;> norm_num [f, h, hx, hy])
  · have gp : g p = p := by ext i; fin_cases i <;> simp [p, hx, hy]
    exact hpq.symm (by simpa [gp, fp] using (hs p).symm)
  · have gp : g p = q := by ext i; fin_cases i <;> simp [q, hx, hy]
    have gq : g q = p := by rw [← fp, ← hc, gp, fq]
    exact hpq.symm (by simpa [gp, gq, fp] using (hs p).symm)
  · exact hnf (by ext i; fin_cases i <;> norm_num [f, h, hx, hy])
