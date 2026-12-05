import OMAStatements.S_mo_486019

open OMA.S_mo_486019

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_486019.main) := by
  intro hmain
  have hdeg0 :
      (0 : MvPolynomial (Fin 2) ℝ).totalDegree <
        (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ).totalDegree := by
    simp
  have hsub :
      zeroSet (MvPolynomial.X (0 : Fin 2)) ⊆
        zeroSet (0 : MvPolynomial (Fin 2) ℝ) := by
    intro v _
    simp [zeroSet]
  rcases hmain (MvPolynomial.X (0 : Fin 2)) 0 hdeg0 hsub with ⟨h, hdeg, heq⟩
  have hdeg_zero : h.totalDegree = 0 := by
    have hlt : h.totalDegree < 1 := by simpa using hdeg
    omega
  have hC : h = MvPolynomial.C (h.coeff 0) :=
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg_zero
  have hv0 : (fun _ : Fin 2 => (0 : ℝ)) ∈ zeroSet (MvPolynomial.X (0 : Fin 2)) := by
    simp [zeroSet]
  rw [heq] at hv0
  have hc0 : h.coeff 0 = 0 := by
    have hv0_h : MvPolynomial.eval (fun _ : Fin 2 => (0 : ℝ)) h = 0 := hv0.2
    rw [hC, MvPolynomial.eval_C] at hv0_h
    exact hv0_h
  have hv1 : (fun _ : Fin 2 => (1 : ℝ)) ∈
      zeroSet (0 : MvPolynomial (Fin 2) ℝ) ∩ zeroSet h := by
    refine ⟨?_, ?_⟩
    · simp [zeroSet]
    · dsimp [zeroSet]
      rw [hC, hc0]
      simp
  rw [← heq] at hv1
  simp [zeroSet] at hv1
