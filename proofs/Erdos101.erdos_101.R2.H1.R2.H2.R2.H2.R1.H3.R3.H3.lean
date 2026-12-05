import OMAReductions.R_Erdos101_erdos_101_R2_H1_R2_H2_R2_H2_R1_H3_R3

lemma totalDegree_pderiv_le {σ R : Type*} [CommSemiring R] (i : σ) (F : MvPolynomial σ R) :
    (MvPolynomial.pderiv i F).totalDegree ≤ F.totalDegree := by
  unfold MvPolynomial.totalDegree
  refine Finset.sup_le (fun m hm => ?_)
  rw [MvPolynomial.mem_support_iff] at hm
  have hcoeff : MvPolynomial.coeff (m + fun₀ | i => (1 : ℕ)) F ≠ 0 := by
    intro h
    apply hm
    rw [MvPolynomial.coeff_pderiv, h, zero_mul]
  have hmem : (m + fun₀ | i => (1 : ℕ)) ∈ F.support := by
    rwa [MvPolynomial.mem_support_iff]
  have h1 : ((m + fun₀ | i => (1 : ℕ)).sum fun x e => e) ≤ F.totalDegree :=
    MvPolynomial.le_totalDegree hmem
  have h2 : (m.sum fun x e => e) ≤ (m + fun₀ | i => (1 : ℕ)).sum fun x e => e := by
    rw [Finsupp.sum_add_index']
    · rw [Finsupp.sum_single_index (by rfl)]
      omega
    · intro a; rfl
    · intro a b₁ b₂; rfl
  exact le_trans h2 h1

-- Step Erdos101.erdos_101.R2.H1.R2.H2.R2.H2.R1.H3.R3.H3: hypothesis H3 of reduction Erdos101.erdos_101.R2.H1.R2.H2.R2.H2.R1.H3.R3
-- Credit: @synrize
-- H3 := ∀ F : MvPolynomial (Fin 2) ℝ, (MvPolynomial.pderiv 0 F).totalDegree ≤ F.totalDegree

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R2_H2_R1_H3_R3.H3 := by
  intro F
  exact totalDegree_pderiv_le 0 F
