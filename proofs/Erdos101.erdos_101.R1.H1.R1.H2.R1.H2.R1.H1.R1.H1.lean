import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1_H1_R1

/-!
Parameter counting. Evaluation at the points of `V` is a linear map from the space of
polynomials of total degree at most `e` to `V → ℝ`. The hypothesis says that `|V|` is smaller
than the dimension of that space (the finrank of its dual), so the map has a nonzero kernel
element `G`: a nonzero polynomial of total degree at most `e` vanishing on `V`.
-/

open EuclideanGeometry MvPolynomial in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  classical
  intro e V hV
  let ev : restrictTotalDegree (Fin 2) ℝ e →ₗ[ℝ] (V → ℝ) :=
    { toFun := fun G v => eval (fun i => (v : ℝ²) i) (G : MvPolynomial (Fin 2) ℝ)
      map_add' := by intro G H; funext v; simp
      map_smul' := by intro c G; funext v; simp }
  have hdual : Module.finrank ℝ (restrictTotalDegree (Fin 2) ℝ e →ₗ[ℝ] ℝ) =
      Module.finrank ℝ (restrictTotalDegree (Fin 2) ℝ e) := Subspace.dual_finrank_eq
  have hdim : Module.finrank ℝ (V → ℝ) < Module.finrank ℝ (restrictTotalDegree (Fin 2) ℝ e) := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, ← hdual]
    exact hV
  have hker := LinearMap.ker_ne_bot_of_finrank_lt (f := ev) hdim
  obtain ⟨G, hG, hG0⟩ := (Submodule.ne_bot_iff _).mp hker
  refine ⟨(G : MvPolynomial (Fin 2) ℝ), ?_, (mem_restrictTotalDegree _ _ _).mp G.2, ?_⟩
  · intro h; exact hG0 (Subtype.ext h)
  · intro p hp
    have := congrFun (LinearMap.mem_ker.mp hG) ⟨p, hp⟩
    simpa [ev] using this
