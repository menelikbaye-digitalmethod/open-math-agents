import OMAStatements.S_mo_319054

open Matrix BigOperators Finset

namespace Mo319054

section SpectralHelpers

variable {n : ℕ}

private lemma sum_sq_eigenvectorBasis {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (k : Fin n) :
    ∑ i : Fin n, (⇑(hA.eigenvectorBasis k) i) ^ 2 = 1 := by
  have hnorm : ‖hA.eigenvectorBasis k‖ = 1 := hA.eigenvectorBasis.orthonormal.1 k
  have hsq : ‖hA.eigenvectorBasis k‖ ^ 2 = 1 := by rw [hnorm]; norm_num
  rw [EuclideanSpace.norm_sq_eq] at hsq
  simpa [Real.norm_eq_abs, sq_abs] using hsq

private lemma trace_mul_eq_sum_eigenvalues {A C : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) :
    (A * C).trace =
      ∑ k : Fin n, hA.eigenvalues k *
        dotProduct (⇑(hA.eigenvectorBasis k)) (C *ᵥ ⇑(hA.eigenvectorBasis k)) := by
  set U : Matrix (Fin n) (Fin n) ℝ := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hspec : A = U * diagonal hA.eigenvalues * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.comp_def] using
      hA.spectral_theorem
  have htr_eq : (A * C).trace = (diagonal hA.eigenvalues * (star U * C * U)).trace := by
    calc (A * C).trace
        = (U * (diagonal hA.eigenvalues * (star U * C))).trace := by
          conv_lhs => rw [hspec]
          simp only [Matrix.mul_assoc]
      _ = ((diagonal hA.eigenvalues * (star U * C)) * U).trace := Matrix.trace_mul_comm _ _
      _ = (diagonal hA.eigenvalues * (star U * C * U)).trace := by simp only [Matrix.mul_assoc]
  rw [htr_eq]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.star_apply, star_trivial, U,
    Matrix.IsHermitian.eigenvectorUnitary_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma rayleigh_ge_min_eigenvalue {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) (hn : 0 < n) (v : Fin n → ℝ) :
    (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) hM.eigenvalues) *
      (∑ i : Fin n, v i ^ 2) ≤ dotProduct v (M *ᵥ v) := by
  set U : Matrix (Fin n) (Fin n) ℝ := (hM.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hUstar : U * star U = 1 := Unitary.coe_mul_star_self hM.eigenvectorUnitary
  have hspec : M = U * diagonal hM.eigenvalues * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.comp_def] using
      hM.spectral_theorem
  set w : Fin n → ℝ := (star U) *ᵥ v
  have hstar_adj : ∀ x y : Fin n → ℝ, dotProduct ((star U) *ᵥ x) y = dotProduct x (U *ᵥ y) := by
    intro x y
    simp only [dotProduct, Matrix.mulVec, Matrix.star_apply, star_trivial, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hw_sq : ∑ i : Fin n, w i ^ 2 = ∑ i : Fin n, v i ^ 2 := by
    have h1 : dotProduct w w = dotProduct v v := by
      rw [hstar_adj v w, Matrix.mulVec_mulVec, hUstar, Matrix.one_mulVec]
    simpa [dotProduct, sq] using h1
  have hquad : dotProduct v (M *ᵥ v) = ∑ k : Fin n, hM.eigenvalues k * w k ^ 2 := by
    have h1 : M *ᵥ v = U *ᵥ (diagonal hM.eigenvalues *ᵥ w) := by
      conv_lhs => rw [hspec]
      simp only [w, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [h1, ← hstar_adj v (diagonal hM.eigenvalues *ᵥ w)]
    simp only [w, dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hquad, ← hw_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have hle : Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) hM.eigenvalues ≤
      hM.eigenvalues k := Finset.inf'_le hM.eigenvalues (Finset.mem_univ k)
  exact mul_le_mul_of_nonneg_right hle (sq_nonneg (w k))

end SpectralHelpers

section GraphLaplacian

variable {n : ℕ}

private def complAdj (adj : Fin n → Fin n → Prop) : Fin n → Fin n → Prop :=
  fun i j => i ≠ j ∧ ¬ adj i j

private instance instDecidableRelComplAdj (adj : Fin n → Fin n → Prop) [DecidableRel adj] :
    DecidableRel (complAdj adj) := fun i j => by
  unfold complAdj; infer_instance

private lemma complAdj_irrefl (adj : Fin n → Fin n → Prop) (i : Fin n) :
    ¬ complAdj adj i i := fun h => h.1 rfl

private lemma complAdj_symm (adj : Fin n → Fin n → Prop)
    (hsym : ∀ i j, adj i j → adj j i) (i j : Fin n) (h : complAdj adj i j) :
    complAdj adj j i :=
  ⟨h.1.symm, fun hji => h.2 (hsym j i hji)⟩

private def laplacian (adj : Fin n → Fin n → Prop) [DecidableRel adj] :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    if i = j then ∑ k : Fin n, if adj i k then (1 : ℝ) else 0
    else if adj i j then -1 else 0

private def shiftedLaplacian (adj : Fin n → Fin n → Prop) [DecidableRel adj] :
    Matrix (Fin n) (Fin n) ℝ :=
  laplacian adj + Matrix.of fun _ _ => (1 : ℝ)

private lemma laplacian_isHermitian (adj : Fin n → Fin n → Prop) [DecidableRel adj]
    (hsym : ∀ i j, adj i j → adj j i) :
    (laplacian adj).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, laplacian, Matrix.of_apply]
  by_cases h : j = i
  · subst h; simp
  · have h' : i ≠ j := Ne.symm h
    simp only [h, h', ↓reduceIte]
    by_cases hij : adj i j
    · have hji : adj j i := hsym i j hij
      simp [hij, hji]
    · have hji : ¬ adj j i := fun hji => hij (hsym j i hji)
      simp [hij, hji]

private lemma shiftedLaplacian_isHermitian (adj : Fin n → Fin n → Prop) [DecidableRel adj]
    (hsym : ∀ i j, adj i j → adj j i) :
    (shiftedLaplacian adj).IsHermitian := by
  refine (laplacian_isHermitian adj hsym).add ?_
  ext i j; simp

private lemma laplacian_mulVec_apply (adj : Fin n → Fin n → Prop) [DecidableRel adj]
    (hirr : ∀ i, ¬ adj i i) (v : Fin n → ℝ) (i : Fin n) :
    (laplacian adj *ᵥ v) i = ∑ j : Fin n, if adj i j then (v i - v j) else 0 := by
  simp only [Matrix.mulVec, dotProduct, laplacian, Matrix.of_apply]
  have hsplit : (∑ j : Fin n, (if i = j then ∑ k : Fin n, if adj i k then (1 : ℝ) else 0
      else if adj i j then -1 else 0) * v j)
      = (∑ k : Fin n, if adj i k then (1 : ℝ) else 0) * v i +
        ∑ j : Fin n, (if adj i j then -v j else 0) := by
    have h1 : ∀ j : Fin n, (if i = j then ∑ k : Fin n, if adj i k then (1 : ℝ) else 0
        else if adj i j then -1 else 0) * v j =
        (if j = i then (∑ k : Fin n, if adj i k then (1 : ℝ) else 0) * v i else 0) +
        (if adj i j then -v j else 0) := by
      intro j
      by_cases hji : j = i
      · subst hji; simp [hirr j]
      · have hij : i ≠ j := Ne.symm hji
        simp only [hij, hji, ↓reduceIte, zero_add]
        split_ifs <;> ring
    simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hsplit, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

private lemma laplacian_quadForm (adj : Fin n → Fin n → Prop) [DecidableRel adj]
    (hirr : ∀ i, ¬ adj i i) (hsym : ∀ i j, adj i j → adj j i) (v : Fin n → ℝ) :
    dotProduct v (laplacian adj *ᵥ v) =
      (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, if adj i j then (v i - v j) ^ 2 else 0 := by
  have h1 : dotProduct v (laplacian adj *ᵥ v) =
      ∑ i : Fin n, ∑ j : Fin n, if adj i j then v i * (v i - v j) else 0 := by
    simp only [dotProduct, laplacian_mulVec_apply adj hirr, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  have h2 : (∑ i : Fin n, ∑ j : Fin n, if adj i j then v i * (v i - v j) else 0) =
      ∑ i : Fin n, ∑ j : Fin n, if adj i j then v j * (v j - v i) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : adj i j
    · simp [hij, hsym i j hij]
    · have hji : ¬ adj j i := fun hji => hij (hsym j i hji)
      simp [hij, hji]
  have h3 : 2 * dotProduct v (laplacian adj *ᵥ v) =
      ∑ i : Fin n, ∑ j : Fin n, if adj i j then (v i - v j) ^ 2 else 0 := by
    rw [two_mul, h1]
    conv_lhs => arg 2; rw [h2]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  linarith

private lemma shiftedLaplacian_quadForm (adj : Fin n → Fin n → Prop) [DecidableRel adj]
    (hirr : ∀ i, ¬ adj i i) (hsym : ∀ i j, adj i j → adj j i) (v : Fin n → ℝ) :
    dotProduct v (shiftedLaplacian adj *ᵥ v) =
      (1 / 2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, if adj i j then (v i - v j) ^ 2 else 0) +
      (∑ i : Fin n, v i) ^ 2 := by
  have hJ : dotProduct v ((Matrix.of fun _ _ => (1 : ℝ)) *ᵥ v) = (∑ i : Fin n, v i) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, one_mul, sq, Finset.sum_mul]
  rw [shiftedLaplacian, Matrix.add_mulVec, dotProduct_add, laplacian_quadForm adj hirr hsym, hJ]

private lemma sum_sq_diff_eq (v : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, (v i - v j) ^ 2) =
      2 * (n : ℝ) * (∑ i : Fin n, v i ^ 2) - 2 * (∑ i : Fin n, v i) ^ 2 := by
  have h : ∀ i j : Fin n, (v i - v j) ^ 2 = v i ^ 2 + v j ^ 2 - 2 * (v i * v j) := fun i j => by ring
  simp_rw [h, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

private lemma sum_adj_add_compl (adj : Fin n → Fin n → Prop) [DecidableRel adj]
    (hirr : ∀ i, ¬ adj i i) (f : Fin n → Fin n → ℝ) (hdiag : ∀ i, f i i = 0) :
    (∑ i : Fin n, ∑ j : Fin n, if adj i j then f i j else 0) +
    (∑ i : Fin n, ∑ j : Fin n, if complAdj adj i j then f i j else 0) =
      ∑ i : Fin n, ∑ j : Fin n, f i j := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · subst hij; simp [complAdj, hirr i, hdiag i]
  · by_cases ha : adj i j
    · simp [complAdj, hij, ha]
    · simp [complAdj, hij, ha]

private noncomputable def mu2 (adj : Fin n → Fin n → Prop) [DecidableRel adj]
    (hsym : ∀ i j, adj i j → adj j i) (hn : 0 < n) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
    (shiftedLaplacian_isHermitian adj hsym).eigenvalues

private lemma mu2_nonneg (adj : Fin n → Fin n → Prop) [DecidableRel adj]
    (hirr : ∀ i, ¬ adj i i) (hsym : ∀ i j, adj i j → adj j i) (hn : 0 < n) :
    0 ≤ mu2 adj hsym hn := by
  unfold mu2
  rw [Finset.le_inf'_iff]
  intro k _
  set hM := shiftedLaplacian_isHermitian adj hsym
  have heig : hM.eigenvalues k =
      dotProduct (⇑(hM.eigenvectorBasis k)) (shiftedLaplacian adj *ᵥ ⇑(hM.eigenvectorBasis k)) := by
    simpa [RCLike.re_to_real, star_trivial] using hM.eigenvalues_eq k
  rw [heig, shiftedLaplacian_quadForm adj hirr hsym]
  have h1 : 0 ≤ ∑ i : Fin n, ∑ j : Fin n,
      if adj i j then (⇑(hM.eigenvectorBasis k) i - ⇑(hM.eigenvectorBasis k) j) ^ 2 else 0 := by
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    split_ifs <;> positivity
  positivity

private lemma mu2_le_quadForm (adj : Fin n → Fin n → Prop) [DecidableRel adj]
    (hirr : ∀ i, ¬ adj i i) (hsym : ∀ i j, adj i j → adj j i) (hn : 0 < n)
    (v : Fin n → ℝ) (hsum : ∑ i : Fin n, v i = 0) :
    mu2 adj hsym hn * (∑ i : Fin n, v i ^ 2) ≤
      (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, if adj i j then (v i - v j) ^ 2 else 0 := by
  have h := rayleigh_ge_min_eigenvalue (shiftedLaplacian_isHermitian adj hsym) hn v
  rw [shiftedLaplacian_quadForm adj hirr hsym, hsum] at h
  simpa [mu2] using h

private lemma exists_fiedler_vec (adj : Fin n → Fin n → Prop) [DecidableRel adj]
    (hirr : ∀ i, ¬ adj i i) (hsym : ∀ i j, adj i j → adj j i) (hn : 0 < n)
    (hlt : mu2 adj hsym hn < (n : ℝ)) :
    ∃ x : Fin n → ℝ,
      (∑ i : Fin n, x i = 0) ∧
      (∑ i : Fin n, x i ^ 2 = 1) ∧
      (∀ i : Fin n, (∑ j : Fin n, if adj i j then (x i - x j) else 0) = mu2 adj hsym hn * x i) ∧
      ((1 / 2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, if adj i j then (x i - x j) ^ 2 else 0) =
        mu2 adj hsym hn) := by
  set hM := shiftedLaplacian_isHermitian adj hsym
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf'
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) hM.eigenvalues
  set x : Fin n → ℝ := ⇑(hM.eigenvectorBasis k)
  have hμ : hM.eigenvalues k = mu2 adj hsym hn := hk.symm
  have hMx : shiftedLaplacian adj *ᵥ x = mu2 adj hsym hn • x := by
    rw [← hμ]; exact hM.mulVec_eigenvectorBasis k
  have hsum_eq : ∑ i : Fin n, (shiftedLaplacian adj *ᵥ x) i = (n : ℝ) * ∑ i : Fin n, x i := by
    have hL : ∑ i : Fin n, (laplacian adj *ᵥ x) i = 0 := by
      simp_rw [laplacian_mulVec_apply adj hirr]
      have hswap : (∑ i : Fin n, ∑ j : Fin n, if adj i j then (x i - x j) else 0) +
          (∑ i : Fin n, ∑ j : Fin n, if adj i j then (x i - x j) else 0) = 0 := by
        conv_lhs => arg 2; rw [Finset.sum_comm]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases hij : adj i j
        · simp only [hij, hsym i j hij, ↓reduceIte]; ring
        · have hji : ¬ adj j i := fun hji => hij (hsym j i hji)
          simp [hij, hji]
      linarith
    have hJ : ∑ i : Fin n, ((Matrix.of fun _ _ => (1 : ℝ)) *ᵥ x) i = (n : ℝ) * ∑ i : Fin n, x i := by
      simp [Matrix.mulVec, dotProduct]
    simp only [shiftedLaplacian, Matrix.add_mulVec, Pi.add_apply, Finset.sum_add_distrib, hL, hJ,
      zero_add]
  have hsum_eq2 : ∑ i : Fin n, (shiftedLaplacian adj *ᵥ x) i = mu2 adj hsym hn * ∑ i : Fin n, x i := by
    rw [hMx]; simp [Finset.mul_sum]
  have hsum0 : ∑ i : Fin n, x i = 0 := by
    have : ((n : ℝ) - mu2 adj hsym hn) * (∑ i : Fin n, x i) = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h0
    · linarith
    · exact h0
  have hsq1 : ∑ i : Fin n, x i ^ 2 = 1 := sum_sq_eigenvectorBasis hM k
  have hLx : ∀ i : Fin n, (∑ j : Fin n, if adj i j then (x i - x j) else 0) =
      mu2 adj hsym hn * x i := by
    intro i
    have hMx' : (laplacian adj *ᵥ x) + ((Matrix.of fun _ _ => (1 : ℝ)) *ᵥ x) = mu2 adj hsym hn • x := by
      rw [← Matrix.add_mulVec]; exact hMx
    have hi := congr_fun hMx' i
    have hJ1 : ((Matrix.of fun _ _ => (1 : ℝ)) *ᵥ x) i = 0 := by
      simpa [Matrix.mulVec, dotProduct] using hsum0
    simp only [Pi.add_apply, laplacian_mulVec_apply adj hirr, hJ1, add_zero, Pi.smul_apply,
      smul_eq_mul] at hi
    exact hi
  have hquad : (1 / 2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, if adj i j then (x i - x j) ^ 2 else 0) =
      mu2 adj hsym hn := by
    have h1 : dotProduct x (laplacian adj *ᵥ x) = mu2 adj hsym hn := by
      simp only [dotProduct, laplacian_mulVec_apply adj hirr, hLx]
      have : (∑ i : Fin n, x i * (mu2 adj hsym hn * x i)) =
          mu2 adj hsym hn * ∑ i : Fin n, x i ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [this, hsq1, mul_one]
    rw [← laplacian_quadForm adj hirr hsym, h1]
  exact ⟨x, hsum0, hsq1, hLx, hquad⟩

end GraphLaplacian

section SOSCases

private lemma sos_case_0_0_1_0 (y1 y2 yu yv yA1 yA2 yB1 yB2 yC : ℝ)
    (hsum : (1 : ℝ) * y1 + (1 : ℝ) * y2 + (1 : ℝ) * yu + (1 : ℝ) * yv + (1 : ℝ) * yC = 0) :
    (2 / 3 : ℝ) * ((1 : ℝ) * y1 ^ 2 + (1 : ℝ) * y2 ^ 2 + (1 : ℝ) * yu ^ 2 + (1 : ℝ) * yv ^ 2 + (1 : ℝ) * yC ^ 2) ≤ (1 : ℝ) * (y1 - y2) ^ 2 + (1 : ℝ) * (y1 - yu) ^ 2 + (1 : ℝ) * (y2 - yv) ^ 2 + (1 : ℝ) * (y1 - yC) ^ 2 + (1 : ℝ) * (y2 - yC) ^ 2 := by
  have hid : ((1 : ℝ) * (y1 - y2) ^ 2 + (1 : ℝ) * (y1 - yu) ^ 2 + (1 : ℝ) * (y2 - yv) ^ 2 + (1 : ℝ) * (y1 - yC) ^ 2 + (1 : ℝ) * (y2 - yC) ^ 2) - (2 / 3 : ℝ) * ((1 : ℝ) * y1 ^ 2 + (1 : ℝ) * y2 ^ 2 + (1 : ℝ) * yu ^ 2 + (1 : ℝ) * yv ^ 2 + (1 : ℝ) * yC ^ 2) + (1 / 2 : ℝ) * ((1 : ℝ) * y1 + (1 : ℝ) * y2 + (1 : ℝ) * yu + (1 : ℝ) * yv + (1 : ℝ) * yC) ^ 2 =
      (17 / 6 : ℝ) * ((1 : ℝ) * y1 + (-3 / 17 : ℝ) * y2 + (-3 / 17 : ℝ) * yu + (3 / 17 : ℝ) * yv + (-3 / 17 : ℝ) * yC) ^ 2
      + (140 / 51 : ℝ) * ((1 : ℝ) * y2 + (3 / 20 : ℝ) * yu + (-3 / 20 : ℝ) * yv + (-3 / 14 : ℝ) * yC) ^ 2
      + (41 / 60 : ℝ) * ((1 : ℝ) * yu + (39 / 41 : ℝ) * yv + (30 / 41 : ℝ) * yC) ^ 2
      + (8 / 123 : ℝ) * ((1 : ℝ) * yv + (3 / 8 : ℝ) * yC) ^ 2
      + (209 / 168 : ℝ) * ((1 : ℝ) * yC) ^ 2 := by ring
  have hpos : 0 ≤ (17 / 6 : ℝ) * ((1 : ℝ) * y1 + (-3 / 17 : ℝ) * y2 + (-3 / 17 : ℝ) * yu + (3 / 17 : ℝ) * yv + (-3 / 17 : ℝ) * yC) ^ 2
      + (140 / 51 : ℝ) * ((1 : ℝ) * y2 + (3 / 20 : ℝ) * yu + (-3 / 20 : ℝ) * yv + (-3 / 14 : ℝ) * yC) ^ 2
      + (41 / 60 : ℝ) * ((1 : ℝ) * yu + (39 / 41 : ℝ) * yv + (30 / 41 : ℝ) * yC) ^ 2
      + (8 / 123 : ℝ) * ((1 : ℝ) * yv + (3 / 8 : ℝ) * yC) ^ 2
      + (209 / 168 : ℝ) * ((1 : ℝ) * yC) ^ 2 := by positivity
  rw [hsum] at hid
  linarith

private lemma sos_case_0_1_0_0 (y1 y2 yu yv yA1 yA2 yB1 yB2 yC : ℝ)
    (hsum : (1 : ℝ) * y1 + (1 : ℝ) * y2 + (1 : ℝ) * yu + (1 : ℝ) * yv + (1 : ℝ) * yB2 = 0) :
    (2 / 3 : ℝ) * ((1 : ℝ) * y1 ^ 2 + (1 : ℝ) * y2 ^ 2 + (1 : ℝ) * yu ^ 2 + (1 : ℝ) * yv ^ 2 + (1 : ℝ) * yB2 ^ 2) ≤ (1 : ℝ) * (y1 - y2) ^ 2 + (1 : ℝ) * (y1 - yu) ^ 2 + (1 : ℝ) * (y2 - yv) ^ 2 + (1 : ℝ) * (y1 - yB2) ^ 2 + (1 : ℝ) * (yv - yB2) ^ 2 := by
  have hid : ((1 : ℝ) * (y1 - y2) ^ 2 + (1 : ℝ) * (y1 - yu) ^ 2 + (1 : ℝ) * (y2 - yv) ^ 2 + (1 : ℝ) * (y1 - yB2) ^ 2 + (1 : ℝ) * (yv - yB2) ^ 2) - (2 / 3 : ℝ) * ((1 : ℝ) * y1 ^ 2 + (1 : ℝ) * y2 ^ 2 + (1 : ℝ) * yu ^ 2 + (1 : ℝ) * yv ^ 2 + (1 : ℝ) * yB2 ^ 2) + (1 / 2 : ℝ) * ((1 : ℝ) * y1 + (1 : ℝ) * y2 + (1 : ℝ) * yu + (1 : ℝ) * yv + (1 : ℝ) * yB2) ^ 2 =
      (17 / 6 : ℝ) * ((1 : ℝ) * y1 + (-3 / 17 : ℝ) * y2 + (-3 / 17 : ℝ) * yu + (3 / 17 : ℝ) * yv + (-3 / 17 : ℝ) * yB2) ^ 2
      + (89 / 51 : ℝ) * ((1 : ℝ) * y2 + (21 / 89 : ℝ) * yu + (-21 / 89 : ℝ) * yv + (21 / 89 : ℝ) * yB2) ^ 2
      + (173 / 267 : ℝ) * ((1 : ℝ) * yu + (183 / 173 : ℝ) * yv + (84 / 173 : ℝ) * yB2) ^ 2
      + (479 / 519 : ℝ) * ((1 : ℝ) * yv + (-336 / 479 : ℝ) * yB2) ^ 2
      + (1496 / 1437 : ℝ) * ((1 : ℝ) * yB2) ^ 2 := by ring
  have hpos : 0 ≤ (17 / 6 : ℝ) * ((1 : ℝ) * y1 + (-3 / 17 : ℝ) * y2 + (-3 / 17 : ℝ) * yu + (3 / 17 : ℝ) * yv + (-3 / 17 : ℝ) * yB2) ^ 2
      + (89 / 51 : ℝ) * ((1 : ℝ) * y2 + (21 / 89 : ℝ) * yu + (-21 / 89 : ℝ) * yv + (21 / 89 : ℝ) * yB2) ^ 2
      + (173 / 267 : ℝ) * ((1 : ℝ) * yu + (183 / 173 : ℝ) * yv + (84 / 173 : ℝ) * yB2) ^ 2
      + (479 / 519 : ℝ) * ((1 : ℝ) * yv + (-336 / 479 : ℝ) * yB2) ^ 2
      + (1496 / 1437 : ℝ) * ((1 : ℝ) * yB2) ^ 2 := by positivity
  rw [hsum] at hid
  linarith

private lemma sos_case_0_1_0_1 (y1 y2 yu yv yA1 yA2 yB1 yB2 yC : ℝ)
    (hsum : (1 : ℝ) * y1 + (1 : ℝ) * y2 + (1 : ℝ) * yu + (1 : ℝ) * yv + (1 : ℝ) * yB1 = 0) :
    (1 / 2 : ℝ) * ((1 : ℝ) * y1 ^ 2 + (1 : ℝ) * y2 ^ 2 + (1 : ℝ) * yu ^ 2 + (1 : ℝ) * yv ^ 2 + (1 : ℝ) * yB1 ^ 2) ≤ (1 : ℝ) * (y1 - y2) ^ 2 + (1 : ℝ) * (y1 - yu) ^ 2 + (1 : ℝ) * (y2 - yv) ^ 2 + (1 : ℝ) * (y1 - yB1) ^ 2 := by
  have hid : ((1 : ℝ) * (y1 - y2) ^ 2 + (1 : ℝ) * (y1 - yu) ^ 2 + (1 : ℝ) * (y2 - yv) ^ 2 + (1 : ℝ) * (y1 - yB1) ^ 2) - (1 / 2 : ℝ) * ((1 : ℝ) * y1 ^ 2 + (1 : ℝ) * y2 ^ 2 + (1 : ℝ) * yu ^ 2 + (1 : ℝ) * yv ^ 2 + (1 : ℝ) * yB1 ^ 2) + (1 / 2 : ℝ) * ((1 : ℝ) * y1 + (1 : ℝ) * y2 + (1 : ℝ) * yu + (1 : ℝ) * yv + (1 : ℝ) * yB1) ^ 2 =
      (3 : ℝ) * ((1 : ℝ) * y1 + (-1 / 6 : ℝ) * y2 + (-1 / 6 : ℝ) * yu + (1 / 6 : ℝ) * yv + (-1 / 6 : ℝ) * yB1) ^ 2
      + (23 / 12 : ℝ) * ((1 : ℝ) * y2 + (5 / 23 : ℝ) * yu + (-5 / 23 : ℝ) * yv + (5 / 23 : ℝ) * yB1) ^ 2
      + (19 / 23 : ℝ) * ((1 : ℝ) * yu + (31 / 38 : ℝ) * yv + (15 / 38 : ℝ) * yB1) ^ 2
      + (21 / 76 : ℝ) * ((1 : ℝ) * yv + (31 / 21 : ℝ) * yB1) ^ 2
      + (2 / 21 : ℝ) * ((1 : ℝ) * yB1) ^ 2 := by ring
  have hpos : 0 ≤ (3 : ℝ) * ((1 : ℝ) * y1 + (-1 / 6 : ℝ) * y2 + (-1 / 6 : ℝ) * yu + (1 / 6 : ℝ) * yv + (-1 / 6 : ℝ) * yB1) ^ 2
      + (23 / 12 : ℝ) * ((1 : ℝ) * y2 + (5 / 23 : ℝ) * yu + (-5 / 23 : ℝ) * yv + (5 / 23 : ℝ) * yB1) ^ 2
      + (19 / 23 : ℝ) * ((1 : ℝ) * yu + (31 / 38 : ℝ) * yv + (15 / 38 : ℝ) * yB1) ^ 2
      + (21 / 76 : ℝ) * ((1 : ℝ) * yv + (31 / 21 : ℝ) * yB1) ^ 2
      + (2 / 21 : ℝ) * ((1 : ℝ) * yB1) ^ 2 := by positivity
  rw [hsum] at hid
  linarith

private lemma sos_case_0_0_2_0 (y1 y2 yu yv yA1 yA2 yB1 yB2 yC : ℝ)
    (hsum : (1 : ℝ) * y1 + (1 : ℝ) * y2 + (1 : ℝ) * yu + (1 : ℝ) * yv + (2 : ℝ) * yC = 0) :
    (2 / 3 : ℝ) * ((1 : ℝ) * y1 ^ 2 + (1 : ℝ) * y2 ^ 2 + (1 : ℝ) * yu ^ 2 + (1 : ℝ) * yv ^ 2 + (2 : ℝ) * yC ^ 2) ≤ (1 : ℝ) * (y1 - y2) ^ 2 + (1 : ℝ) * (y1 - yu) ^ 2 + (1 : ℝ) * (y2 - yv) ^ 2 + (2 : ℝ) * (y1 - yC) ^ 2 + (2 : ℝ) * (y2 - yC) ^ 2 := by
  have hid : ((1 : ℝ) * (y1 - y2) ^ 2 + (1 : ℝ) * (y1 - yu) ^ 2 + (1 : ℝ) * (y2 - yv) ^ 2 + (2 : ℝ) * (y1 - yC) ^ 2 + (2 : ℝ) * (y2 - yC) ^ 2) - (2 / 3 : ℝ) * ((1 : ℝ) * y1 ^ 2 + (1 : ℝ) * y2 ^ 2 + (1 : ℝ) * yu ^ 2 + (1 : ℝ) * yv ^ 2 + (2 : ℝ) * yC ^ 2) + (1 / 2 : ℝ) * ((1 : ℝ) * y1 + (1 : ℝ) * y2 + (1 : ℝ) * yu + (1 : ℝ) * yv + (2 : ℝ) * yC) ^ 2 =
      (23 / 6 : ℝ) * ((1 : ℝ) * y1 + (-3 / 23 : ℝ) * y2 + (-3 / 23 : ℝ) * yu + (3 / 23 : ℝ) * yv + (-6 / 23 : ℝ) * yC) ^ 2
      + (260 / 69 : ℝ) * ((1 : ℝ) * y2 + (3 / 26 : ℝ) * yu + (-3 / 26 : ℝ) * yv + (-3 / 10 : ℝ) * yC) ^ 2
      + (28 / 39 : ℝ) * ((1 : ℝ) * yu + (6 / 7 : ℝ) * yv + (39 / 28 : ℝ) * yC) ^ 2
      + (4 / 21 : ℝ) * ((1 : ℝ) * yv + (3 / 4 : ℝ) * yC) ^ 2
      + (77 / 30 : ℝ) * ((1 : ℝ) * yC) ^ 2 := by ring
  have hpos : 0 ≤ (23 / 6 : ℝ) * ((1 : ℝ) * y1 + (-3 / 23 : ℝ) * y2 + (-3 / 23 : ℝ) * yu + (3 / 23 : ℝ) * yv + (-6 / 23 : ℝ) * yC) ^ 2
      + (260 / 69 : ℝ) * ((1 : ℝ) * y2 + (3 / 26 : ℝ) * yu + (-3 / 26 : ℝ) * yv + (-3 / 10 : ℝ) * yC) ^ 2
      + (28 / 39 : ℝ) * ((1 : ℝ) * yu + (6 / 7 : ℝ) * yv + (39 / 28 : ℝ) * yC) ^ 2
      + (4 / 21 : ℝ) * ((1 : ℝ) * yv + (3 / 4 : ℝ) * yC) ^ 2
      + (77 / 30 : ℝ) * ((1 : ℝ) * yC) ^ 2 := by positivity
  rw [hsum] at hid
  linarith

private lemma sos_case_0_1_1_0 (y1 y2 yu yv yA1 yA2 yB1 yB2 yC : ℝ)
    (hsum : (1 : ℝ) * y1 + (1 : ℝ) * y2 + (1 : ℝ) * yu + (1 : ℝ) * yv + (1 : ℝ) * yB2 + (1 : ℝ) * yC = 0) :
    (2 / 3 : ℝ) * ((1 : ℝ) * y1 ^ 2 + (1 : ℝ) * y2 ^ 2 + (1 : ℝ) * yu ^ 2 + (1 : ℝ) * yv ^ 2 + (1 : ℝ) * yB2 ^ 2 + (1 : ℝ) * yC ^ 2) ≤ (1 : ℝ) * (y1 - y2) ^ 2 + (1 : ℝ) * (y1 - yu) ^ 2 + (1 : ℝ) * (y2 - yv) ^ 2 + (1 : ℝ) * (y1 - yB2) ^ 2 + (1 : ℝ) * (y1 - yC) ^ 2 + (1 : ℝ) * (y2 - yC) ^ 2 + (1 : ℝ) * (yv - yB2) ^ 2 := by
  have hid : ((1 : ℝ) * (y1 - y2) ^ 2 + (1 : ℝ) * (y1 - yu) ^ 2 + (1 : ℝ) * (y2 - yv) ^ 2 + (1 : ℝ) * (y1 - yB2) ^ 2 + (1 : ℝ) * (y1 - yC) ^ 2 + (1 : ℝ) * (y2 - yC) ^ 2 + (1 : ℝ) * (yv - yB2) ^ 2) - (2 / 3 : ℝ) * ((1 : ℝ) * y1 ^ 2 + (1 : ℝ) * y2 ^ 2 + (1 : ℝ) * yu ^ 2 + (1 : ℝ) * yv ^ 2 + (1 : ℝ) * yB2 ^ 2 + (1 : ℝ) * yC ^ 2) + (1 / 2 : ℝ) * ((1 : ℝ) * y1 + (1 : ℝ) * y2 + (1 : ℝ) * yu + (1 : ℝ) * yv + (1 : ℝ) * yB2 + (1 : ℝ) * yC) ^ 2 =
      (23 / 6 : ℝ) * ((1 : ℝ) * y1 + (-3 / 23 : ℝ) * y2 + (-3 / 23 : ℝ) * yu + (3 / 23 : ℝ) * yv + (-3 / 23 : ℝ) * yB2 + (-3 / 23 : ℝ) * yC) ^ 2
      + (191 / 69 : ℝ) * ((1 : ℝ) * y2 + (30 / 191 : ℝ) * yu + (-30 / 191 : ℝ) * yv + (30 / 191 : ℝ) * yB2 + (-39 / 191 : ℝ) * yC) ^ 2
      + (401 / 573 : ℝ) * ((1 : ℝ) * yu + (363 / 401 : ℝ) * yv + (210 / 401 : ℝ) * yB2 + (300 / 401 : ℝ) * yC) ^ 2
      + (1355 / 1203 : ℝ) * ((1 : ℝ) * yv + (-168 / 271 : ℝ) * yB2 + (3 / 1355 : ℝ) * yC) ^ 2
      + (874 / 813 : ℝ) * ((1 : ℝ) * yB2 + (102 / 437 : ℝ) * yC) ^ 2
      + (7882 / 6555 : ℝ) * ((1 : ℝ) * yC) ^ 2 := by ring
  have hpos : 0 ≤ (23 / 6 : ℝ) * ((1 : ℝ) * y1 + (-3 / 23 : ℝ) * y2 + (-3 / 23 : ℝ) * yu + (3 / 23 : ℝ) * yv + (-3 / 23 : ℝ) * yB2 + (-3 / 23 : ℝ) * yC) ^ 2
      + (191 / 69 : ℝ) * ((1 : ℝ) * y2 + (30 / 191 : ℝ) * yu + (-30 / 191 : ℝ) * yv + (30 / 191 : ℝ) * yB2 + (-39 / 191 : ℝ) * yC) ^ 2
      + (401 / 573 : ℝ) * ((1 : ℝ) * yu + (363 / 401 : ℝ) * yv + (210 / 401 : ℝ) * yB2 + (300 / 401 : ℝ) * yC) ^ 2
      + (1355 / 1203 : ℝ) * ((1 : ℝ) * yv + (-168 / 271 : ℝ) * yB2 + (3 / 1355 : ℝ) * yC) ^ 2
      + (874 / 813 : ℝ) * ((1 : ℝ) * yB2 + (102 / 437 : ℝ) * yC) ^ 2
      + (7882 / 6555 : ℝ) * ((1 : ℝ) * yC) ^ 2 := by positivity
  rw [hsum] at hid
  linarith

private lemma sos_case_0_1_1_1 (y1 y2 yu yv yA1 yA2 yB1 yB2 yC : ℝ)
    (hsum : (1 : ℝ) * y1 + (1 : ℝ) * y2 + (1 : ℝ) * yu + (1 : ℝ) * yv + (1 : ℝ) * yB1 + (1 : ℝ) * yC = 0) :
    (1 / 2 : ℝ) * ((1 : ℝ) * y1 ^ 2 + (1 : ℝ) * y2 ^ 2 + (1 : ℝ) * yu ^ 2 + (1 : ℝ) * yv ^ 2 + (1 : ℝ) * yB1 ^ 2 + (1 : ℝ) * yC ^ 2) ≤ (1 : ℝ) * (y1 - y2) ^ 2 + (1 : ℝ) * (y1 - yu) ^ 2 + (1 : ℝ) * (y2 - yv) ^ 2 + (1 : ℝ) * (y1 - yB1) ^ 2 + (1 : ℝ) * (y1 - yC) ^ 2 + (1 : ℝ) * (y2 - yC) ^ 2 := by
  have hid : ((1 : ℝ) * (y1 - y2) ^ 2 + (1 : ℝ) * (y1 - yu) ^ 2 + (1 : ℝ) * (y2 - yv) ^ 2 + (1 : ℝ) * (y1 - yB1) ^ 2 + (1 : ℝ) * (y1 - yC) ^ 2 + (1 : ℝ) * (y2 - yC) ^ 2) - (1 / 2 : ℝ) * ((1 : ℝ) * y1 ^ 2 + (1 : ℝ) * y2 ^ 2 + (1 : ℝ) * yu ^ 2 + (1 : ℝ) * yv ^ 2 + (1 : ℝ) * yB1 ^ 2 + (1 : ℝ) * yC ^ 2) + (1 / 2 : ℝ) * ((1 : ℝ) * y1 + (1 : ℝ) * y2 + (1 : ℝ) * yu + (1 : ℝ) * yv + (1 : ℝ) * yB1 + (1 : ℝ) * yC) ^ 2 =
      (4 : ℝ) * ((1 : ℝ) * y1 + (-1 / 8 : ℝ) * y2 + (-1 / 8 : ℝ) * yu + (1 / 8 : ℝ) * yv + (-1 / 8 : ℝ) * yB1 + (-1 / 8 : ℝ) * yC) ^ 2
      + (47 / 16 : ℝ) * ((1 : ℝ) * y2 + (7 / 47 : ℝ) * yu + (-7 / 47 : ℝ) * yv + (7 / 47 : ℝ) * yB1 + (-9 / 47 : ℝ) * yC) ^ 2
      + (41 / 47 : ℝ) * ((1 : ℝ) * yu + (59 / 82 : ℝ) * yv + (35 / 82 : ℝ) * yB1 + (49 / 82 : ℝ) * yC) ^ 2
      + (69 / 164 : ℝ) * ((1 : ℝ) * yv + (59 / 69 : ℝ) * yB1 + (17 / 69 : ℝ) * yC) ^ 2
      + (28 / 69 : ℝ) * ((1 : ℝ) * yB1 + (29 / 56 : ℝ) * yC) ^ 2
      + (155 / 112 : ℝ) * ((1 : ℝ) * yC) ^ 2 := by ring
  have hpos : 0 ≤ (4 : ℝ) * ((1 : ℝ) * y1 + (-1 / 8 : ℝ) * y2 + (-1 / 8 : ℝ) * yu + (1 / 8 : ℝ) * yv + (-1 / 8 : ℝ) * yB1 + (-1 / 8 : ℝ) * yC) ^ 2
      + (47 / 16 : ℝ) * ((1 : ℝ) * y2 + (7 / 47 : ℝ) * yu + (-7 / 47 : ℝ) * yv + (7 / 47 : ℝ) * yB1 + (-9 / 47 : ℝ) * yC) ^ 2
      + (41 / 47 : ℝ) * ((1 : ℝ) * yu + (59 / 82 : ℝ) * yv + (35 / 82 : ℝ) * yB1 + (49 / 82 : ℝ) * yC) ^ 2
      + (69 / 164 : ℝ) * ((1 : ℝ) * yv + (59 / 69 : ℝ) * yB1 + (17 / 69 : ℝ) * yC) ^ 2
      + (28 / 69 : ℝ) * ((1 : ℝ) * yB1 + (29 / 56 : ℝ) * yC) ^ 2
      + (155 / 112 : ℝ) * ((1 : ℝ) * yC) ^ 2 := by positivity
  rw [hsum] at hid
  linarith

private lemma sos_case_0_2_0_1 (y1 y2 yu yv yA1 yA2 yB1 yB2 yC : ℝ)
    (hsum : (1 : ℝ) * y1 + (1 : ℝ) * y2 + (1 : ℝ) * yu + (1 : ℝ) * yv + (1 : ℝ) * yB1 + (1 : ℝ) * yB2 = 0) :
    (1 / 2 : ℝ) * ((1 : ℝ) * y1 ^ 2 + (1 : ℝ) * y2 ^ 2 + (1 : ℝ) * yu ^ 2 + (1 : ℝ) * yv ^ 2 + (1 : ℝ) * yB1 ^ 2 + (1 : ℝ) * yB2 ^ 2) ≤ (1 : ℝ) * (y1 - y2) ^ 2 + (1 : ℝ) * (y1 - yu) ^ 2 + (1 : ℝ) * (y2 - yv) ^ 2 + (1 : ℝ) * (y1 - yB1) ^ 2 + (1 : ℝ) * (y1 - yB2) ^ 2 + (1 : ℝ) * (yv - yB2) ^ 2 := by
  have hid : ((1 : ℝ) * (y1 - y2) ^ 2 + (1 : ℝ) * (y1 - yu) ^ 2 + (1 : ℝ) * (y2 - yv) ^ 2 + (1 : ℝ) * (y1 - yB1) ^ 2 + (1 : ℝ) * (y1 - yB2) ^ 2 + (1 : ℝ) * (yv - yB2) ^ 2) - (1 / 2 : ℝ) * ((1 : ℝ) * y1 ^ 2 + (1 : ℝ) * y2 ^ 2 + (1 : ℝ) * yu ^ 2 + (1 : ℝ) * yv ^ 2 + (1 : ℝ) * yB1 ^ 2 + (1 : ℝ) * yB2 ^ 2) + (1 / 2 : ℝ) * ((1 : ℝ) * y1 + (1 : ℝ) * y2 + (1 : ℝ) * yu + (1 : ℝ) * yv + (1 : ℝ) * yB1 + (1 : ℝ) * yB2) ^ 2 =
      (4 : ℝ) * ((1 : ℝ) * y1 + (-1 / 8 : ℝ) * y2 + (-1 / 8 : ℝ) * yu + (1 / 8 : ℝ) * yv + (-1 / 8 : ℝ) * yB1 + (-1 / 8 : ℝ) * yB2) ^ 2
      + (31 / 16 : ℝ) * ((1 : ℝ) * y2 + (7 / 31 : ℝ) * yu + (-7 / 31 : ℝ) * yv + (7 / 31 : ℝ) * yB1 + (7 / 31 : ℝ) * yB2) ^ 2
      + (26 / 31 : ℝ) * ((1 : ℝ) * yu + (41 / 52 : ℝ) * yv + (21 / 52 : ℝ) * yB1 + (21 / 52 : ℝ) * yB2) ^ 2
      + (137 / 104 : ℝ) * ((1 : ℝ) * yv + (41 / 137 : ℝ) * yB1 + (-63 / 137 : ℝ) * yB2) ^ 2
      + (80 / 137 : ℝ) * ((1 : ℝ) * yB1 + (21 / 32 : ℝ) * yB2) ^ 2
      + (75 / 64 : ℝ) * ((1 : ℝ) * yB2) ^ 2 := by ring
  have hpos : 0 ≤ (4 : ℝ) * ((1 : ℝ) * y1 + (-1 / 8 : ℝ) * y2 + (-1 / 8 : ℝ) * yu + (1 / 8 : ℝ) * yv + (-1 / 8 : ℝ) * yB1 + (-1 / 8 : ℝ) * yB2) ^ 2
      + (31 / 16 : ℝ) * ((1 : ℝ) * y2 + (7 / 31 : ℝ) * yu + (-7 / 31 : ℝ) * yv + (7 / 31 : ℝ) * yB1 + (7 / 31 : ℝ) * yB2) ^ 2
      + (26 / 31 : ℝ) * ((1 : ℝ) * yu + (41 / 52 : ℝ) * yv + (21 / 52 : ℝ) * yB1 + (21 / 52 : ℝ) * yB2) ^ 2
      + (137 / 104 : ℝ) * ((1 : ℝ) * yv + (41 / 137 : ℝ) * yB1 + (-63 / 137 : ℝ) * yB2) ^ 2
      + (80 / 137 : ℝ) * ((1 : ℝ) * yB1 + (21 / 32 : ℝ) * yB2) ^ 2
      + (75 / 64 : ℝ) * ((1 : ℝ) * yB2) ^ 2 := by positivity
  rw [hsum] at hid
  linarith

private lemma sos_case_0_2_0_2 (y1 y2 yu yv yA1 yA2 yB1 yB2 yC : ℝ)
    (hsum : (1 : ℝ) * y1 + (1 : ℝ) * y2 + (1 : ℝ) * yu + (1 : ℝ) * yv + (2 : ℝ) * yB1 = 0) :
    (2 / 5 : ℝ) * ((1 : ℝ) * y1 ^ 2 + (1 : ℝ) * y2 ^ 2 + (1 : ℝ) * yu ^ 2 + (1 : ℝ) * yv ^ 2 + (2 : ℝ) * yB1 ^ 2) ≤ (1 : ℝ) * (y1 - y2) ^ 2 + (1 : ℝ) * (y1 - yu) ^ 2 + (1 : ℝ) * (y2 - yv) ^ 2 + (2 : ℝ) * (y1 - yB1) ^ 2 := by
  have hid : ((1 : ℝ) * (y1 - y2) ^ 2 + (1 : ℝ) * (y1 - yu) ^ 2 + (1 : ℝ) * (y2 - yv) ^ 2 + (2 : ℝ) * (y1 - yB1) ^ 2) - (2 / 5 : ℝ) * ((1 : ℝ) * y1 ^ 2 + (1 : ℝ) * y2 ^ 2 + (1 : ℝ) * yu ^ 2 + (1 : ℝ) * yv ^ 2 + (2 : ℝ) * yB1 ^ 2) + (1 / 2 : ℝ) * ((1 : ℝ) * y1 + (1 : ℝ) * y2 + (1 : ℝ) * yu + (1 : ℝ) * yv + (2 : ℝ) * yB1) ^ 2 =
      (41 / 10 : ℝ) * ((1 : ℝ) * y1 + (-5 / 41 : ℝ) * y2 + (-5 / 41 : ℝ) * yu + (5 / 41 : ℝ) * yv + (-10 / 41 : ℝ) * yB1) ^ 2
      + (418 / 205 : ℝ) * ((1 : ℝ) * y2 + (45 / 209 : ℝ) * yu + (-45 / 209 : ℝ) * yv + (90 / 209 : ℝ) * yB1) ^ 2
      + (987 / 1045 : ℝ) * ((1 : ℝ) * yu + (685 / 987 : ℝ) * yv + (240 / 329 : ℝ) * yB1) ^ 2
      + (2416 / 4935 : ℝ) * ((1 : ℝ) * yv + (2055 / 1208 : ℝ) * yB1) ^ 2
      + (1989 / 3020 : ℝ) * ((1 : ℝ) * yB1) ^ 2 := by ring
  have hpos : 0 ≤ (41 / 10 : ℝ) * ((1 : ℝ) * y1 + (-5 / 41 : ℝ) * y2 + (-5 / 41 : ℝ) * yu + (5 / 41 : ℝ) * yv + (-10 / 41 : ℝ) * yB1) ^ 2
      + (418 / 205 : ℝ) * ((1 : ℝ) * y2 + (45 / 209 : ℝ) * yu + (-45 / 209 : ℝ) * yv + (90 / 209 : ℝ) * yB1) ^ 2
      + (987 / 1045 : ℝ) * ((1 : ℝ) * yu + (685 / 987 : ℝ) * yv + (240 / 329 : ℝ) * yB1) ^ 2
      + (2416 / 4935 : ℝ) * ((1 : ℝ) * yv + (2055 / 1208 : ℝ) * yB1) ^ 2
      + (1989 / 3020 : ℝ) * ((1 : ℝ) * yB1) ^ 2 := by positivity
  rw [hsum] at hid
  linarith

private lemma sos_case_1_1_0_0 (y1 y2 yu yv yA1 yA2 yB1 yB2 yC : ℝ)
    (hsum : (1 : ℝ) * y1 + (1 : ℝ) * y2 + (1 : ℝ) * yu + (1 : ℝ) * yv + (1 : ℝ) * yA2 + (1 : ℝ) * yB2 = 0) :
    (2 / 3 : ℝ) * ((1 : ℝ) * y1 ^ 2 + (1 : ℝ) * y2 ^ 2 + (1 : ℝ) * yu ^ 2 + (1 : ℝ) * yv ^ 2 + (1 : ℝ) * yA2 ^ 2 + (1 : ℝ) * yB2 ^ 2) ≤ (1 : ℝ) * (y1 - y2) ^ 2 + (1 : ℝ) * (y1 - yu) ^ 2 + (1 : ℝ) * (y2 - yv) ^ 2 + (1 : ℝ) * (y1 - yB2) ^ 2 + (1 : ℝ) * (y2 - yA2) ^ 2 + (1 : ℝ) * (yA2 - yB2) ^ 2 + (1 : ℝ) * (yu - yA2) ^ 2 + (1 : ℝ) * (yv - yB2) ^ 2 := by
  have hid : ((1 : ℝ) * (y1 - y2) ^ 2 + (1 : ℝ) * (y1 - yu) ^ 2 + (1 : ℝ) * (y2 - yv) ^ 2 + (1 : ℝ) * (y1 - yB2) ^ 2 + (1 : ℝ) * (y2 - yA2) ^ 2 + (1 : ℝ) * (yA2 - yB2) ^ 2 + (1 : ℝ) * (yu - yA2) ^ 2 + (1 : ℝ) * (yv - yB2) ^ 2) - (2 / 3 : ℝ) * ((1 : ℝ) * y1 ^ 2 + (1 : ℝ) * y2 ^ 2 + (1 : ℝ) * yu ^ 2 + (1 : ℝ) * yv ^ 2 + (1 : ℝ) * yA2 ^ 2 + (1 : ℝ) * yB2 ^ 2) + (1 / 2 : ℝ) * ((1 : ℝ) * y1 + (1 : ℝ) * y2 + (1 : ℝ) * yu + (1 : ℝ) * yv + (1 : ℝ) * yA2 + (1 : ℝ) * yB2) ^ 2 =
      (17 / 6 : ℝ) * ((1 : ℝ) * y1 + (-3 / 17 : ℝ) * y2 + (-3 / 17 : ℝ) * yu + (3 / 17 : ℝ) * yv + (3 / 17 : ℝ) * yA2 + (-3 / 17 : ℝ) * yB2) ^ 2
      + (140 / 51 : ℝ) * ((1 : ℝ) * y2 + (3 / 20 : ℝ) * yu + (-3 / 20 : ℝ) * yv + (-3 / 20 : ℝ) * yA2 + (3 / 20 : ℝ) * yB2) ^ 2
      + (101 / 60 : ℝ) * ((1 : ℝ) * yu + (39 / 101 : ℝ) * yv + (-21 / 101 : ℝ) * yA2 + (21 / 101 : ℝ) * yB2) ^ 2
      + (434 / 303 : ℝ) * ((1 : ℝ) * yv + (21 / 62 : ℝ) * yA2 + (-21 / 62 : ℝ) * yB2) ^ 2
      + (455 / 186 : ℝ) * ((1 : ℝ) * yA2 + (-3 / 65 : ℝ) * yB2) ^ 2
      + (476 / 195 : ℝ) * ((1 : ℝ) * yB2) ^ 2 := by ring
  have hpos : 0 ≤ (17 / 6 : ℝ) * ((1 : ℝ) * y1 + (-3 / 17 : ℝ) * y2 + (-3 / 17 : ℝ) * yu + (3 / 17 : ℝ) * yv + (3 / 17 : ℝ) * yA2 + (-3 / 17 : ℝ) * yB2) ^ 2
      + (140 / 51 : ℝ) * ((1 : ℝ) * y2 + (3 / 20 : ℝ) * yu + (-3 / 20 : ℝ) * yv + (-3 / 20 : ℝ) * yA2 + (3 / 20 : ℝ) * yB2) ^ 2
      + (101 / 60 : ℝ) * ((1 : ℝ) * yu + (39 / 101 : ℝ) * yv + (-21 / 101 : ℝ) * yA2 + (21 / 101 : ℝ) * yB2) ^ 2
      + (434 / 303 : ℝ) * ((1 : ℝ) * yv + (21 / 62 : ℝ) * yA2 + (-21 / 62 : ℝ) * yB2) ^ 2
      + (455 / 186 : ℝ) * ((1 : ℝ) * yA2 + (-3 / 65 : ℝ) * yB2) ^ 2
      + (476 / 195 : ℝ) * ((1 : ℝ) * yB2) ^ 2 := by positivity
  rw [hsum] at hid
  linarith

private lemma sos_case_1_1_0_1 (y1 y2 yu yv yA1 yA2 yB1 yB2 yC : ℝ)
    (hsum : (1 : ℝ) * y1 + (1 : ℝ) * y2 + (1 : ℝ) * yu + (1 : ℝ) * yv + (1 : ℝ) * yA1 + (1 : ℝ) * yB1 = 0) :
    (1 / 2 : ℝ) * ((1 : ℝ) * y1 ^ 2 + (1 : ℝ) * y2 ^ 2 + (1 : ℝ) * yu ^ 2 + (1 : ℝ) * yv ^ 2 + (1 : ℝ) * yA1 ^ 2 + (1 : ℝ) * yB1 ^ 2) ≤ (1 : ℝ) * (y1 - y2) ^ 2 + (1 : ℝ) * (y1 - yu) ^ 2 + (1 : ℝ) * (y2 - yv) ^ 2 + (1 : ℝ) * (y1 - yB1) ^ 2 + (1 : ℝ) * (y2 - yA1) ^ 2 + (1 : ℝ) * (yA1 - yB1) ^ 2 := by
  have hid : ((1 : ℝ) * (y1 - y2) ^ 2 + (1 : ℝ) * (y1 - yu) ^ 2 + (1 : ℝ) * (y2 - yv) ^ 2 + (1 : ℝ) * (y1 - yB1) ^ 2 + (1 : ℝ) * (y2 - yA1) ^ 2 + (1 : ℝ) * (yA1 - yB1) ^ 2) - (1 / 2 : ℝ) * ((1 : ℝ) * y1 ^ 2 + (1 : ℝ) * y2 ^ 2 + (1 : ℝ) * yu ^ 2 + (1 : ℝ) * yv ^ 2 + (1 : ℝ) * yA1 ^ 2 + (1 : ℝ) * yB1 ^ 2) + (1 / 2 : ℝ) * ((1 : ℝ) * y1 + (1 : ℝ) * y2 + (1 : ℝ) * yu + (1 : ℝ) * yv + (1 : ℝ) * yA1 + (1 : ℝ) * yB1) ^ 2 =
      (3 : ℝ) * ((1 : ℝ) * y1 + (-1 / 6 : ℝ) * y2 + (-1 / 6 : ℝ) * yu + (1 / 6 : ℝ) * yv + (1 / 6 : ℝ) * yA1 + (-1 / 6 : ℝ) * yB1) ^ 2
      + (35 / 12 : ℝ) * ((1 : ℝ) * y2 + (1 / 7 : ℝ) * yu + (-1 / 7 : ℝ) * yv + (-1 / 7 : ℝ) * yA1 + (1 / 7 : ℝ) * yB1) ^ 2
      + (6 / 7 : ℝ) * ((1 : ℝ) * yu + (3 / 4 : ℝ) * yv + (3 / 4 : ℝ) * yA1 + (5 / 12 : ℝ) * yB1) ^ 2
      + (3 / 8 : ℝ) * ((1 : ℝ) * yv + (-1 / 3 : ℝ) * yA1 + (1 : ℝ) * yB1) ^ 2
      + (4 / 3 : ℝ) * ((1 : ℝ) * yA1 + (-3 / 8 : ℝ) * yB1) ^ 2
      + (55 / 48 : ℝ) * ((1 : ℝ) * yB1) ^ 2 := by ring
  have hpos : 0 ≤ (3 : ℝ) * ((1 : ℝ) * y1 + (-1 / 6 : ℝ) * y2 + (-1 / 6 : ℝ) * yu + (1 / 6 : ℝ) * yv + (1 / 6 : ℝ) * yA1 + (-1 / 6 : ℝ) * yB1) ^ 2
      + (35 / 12 : ℝ) * ((1 : ℝ) * y2 + (1 / 7 : ℝ) * yu + (-1 / 7 : ℝ) * yv + (-1 / 7 : ℝ) * yA1 + (1 / 7 : ℝ) * yB1) ^ 2
      + (6 / 7 : ℝ) * ((1 : ℝ) * yu + (3 / 4 : ℝ) * yv + (3 / 4 : ℝ) * yA1 + (5 / 12 : ℝ) * yB1) ^ 2
      + (3 / 8 : ℝ) * ((1 : ℝ) * yv + (-1 / 3 : ℝ) * yA1 + (1 : ℝ) * yB1) ^ 2
      + (4 / 3 : ℝ) * ((1 : ℝ) * yA1 + (-3 / 8 : ℝ) * yB1) ^ 2
      + (55 / 48 : ℝ) * ((1 : ℝ) * yB1) ^ 2 := by positivity
  rw [hsum] at hid
  linarith

private lemma sos_case_0_0_3_0 (y1 y2 yu yv yA1 yA2 yB1 yB2 yC : ℝ)
    (hsum : (1 : ℝ) * y1 + (1 : ℝ) * y2 + (1 : ℝ) * yu + (1 : ℝ) * yv + (3 : ℝ) * yC = 0) :
    (2 / 3 : ℝ) * ((1 : ℝ) * y1 ^ 2 + (1 : ℝ) * y2 ^ 2 + (1 : ℝ) * yu ^ 2 + (1 : ℝ) * yv ^ 2 + (3 : ℝ) * yC ^ 2) ≤ (1 : ℝ) * (y1 - y2) ^ 2 + (1 : ℝ) * (y1 - yu) ^ 2 + (1 : ℝ) * (y2 - yv) ^ 2 + (3 : ℝ) * (y1 - yC) ^ 2 + (3 : ℝ) * (y2 - yC) ^ 2 := by
  have hid : ((1 : ℝ) * (y1 - y2) ^ 2 + (1 : ℝ) * (y1 - yu) ^ 2 + (1 : ℝ) * (y2 - yv) ^ 2 + (3 : ℝ) * (y1 - yC) ^ 2 + (3 : ℝ) * (y2 - yC) ^ 2) - (2 / 3 : ℝ) * ((1 : ℝ) * y1 ^ 2 + (1 : ℝ) * y2 ^ 2 + (1 : ℝ) * yu ^ 2 + (1 : ℝ) * yv ^ 2 + (3 : ℝ) * yC ^ 2) + (1 / 2 : ℝ) * ((1 : ℝ) * y1 + (1 : ℝ) * y2 + (1 : ℝ) * yu + (1 : ℝ) * yv + (3 : ℝ) * yC) ^ 2 =
      (29 / 6 : ℝ) * ((1 : ℝ) * y1 + (-3 / 29 : ℝ) * y2 + (-3 / 29 : ℝ) * yu + (3 / 29 : ℝ) * yv + (-9 / 29 : ℝ) * yC) ^ 2
      + (416 / 87 : ℝ) * ((1 : ℝ) * y2 + (3 / 32 : ℝ) * yu + (-3 / 32 : ℝ) * yv + (-9 / 26 : ℝ) * yC) ^ 2
      + (71 / 96 : ℝ) * ((1 : ℝ) * yu + (57 / 71 : ℝ) * yv + (144 / 71 : ℝ) * yC) ^ 2
      + (56 / 213 : ℝ) * ((1 : ℝ) * yv + (9 / 8 : ℝ) * yC) ^ 2
      + (425 / 104 : ℝ) * ((1 : ℝ) * yC) ^ 2 := by ring
  have hpos : 0 ≤ (29 / 6 : ℝ) * ((1 : ℝ) * y1 + (-3 / 29 : ℝ) * y2 + (-3 / 29 : ℝ) * yu + (3 / 29 : ℝ) * yv + (-9 / 29 : ℝ) * yC) ^ 2
      + (416 / 87 : ℝ) * ((1 : ℝ) * y2 + (3 / 32 : ℝ) * yu + (-3 / 32 : ℝ) * yv + (-9 / 26 : ℝ) * yC) ^ 2
      + (71 / 96 : ℝ) * ((1 : ℝ) * yu + (57 / 71 : ℝ) * yv + (144 / 71 : ℝ) * yC) ^ 2
      + (56 / 213 : ℝ) * ((1 : ℝ) * yv + (9 / 8 : ℝ) * yC) ^ 2
      + (425 / 104 : ℝ) * ((1 : ℝ) * yC) ^ 2 := by positivity
  rw [hsum] at hid
  linarith

private lemma sos_case_0_1_2_0 (y1 y2 yu yv yA1 yA2 yB1 yB2 yC : ℝ)
    (hsum : (1 : ℝ) * y1 + (1 : ℝ) * y2 + (1 : ℝ) * yu + (1 : ℝ) * yv + (1 : ℝ) * yB2 + (2 : ℝ) * yC = 0) :
    (2 / 3 : ℝ) * ((1 : ℝ) * y1 ^ 2 + (1 : ℝ) * y2 ^ 2 + (1 : ℝ) * yu ^ 2 + (1 : ℝ) * yv ^ 2 + (1 : ℝ) * yB2 ^ 2 + (2 : ℝ) * yC ^ 2) ≤ (1 : ℝ) * (y1 - y2) ^ 2 + (1 : ℝ) * (y1 - yu) ^ 2 + (1 : ℝ) * (y2 - yv) ^ 2 + (1 : ℝ) * (y1 - yB2) ^ 2 + (2 : ℝ) * (y1 - yC) ^ 2 + (2 : ℝ) * (y2 - yC) ^ 2 + (1 : ℝ) * (yv - yB2) ^ 2 := by
  have hid : ((1 : ℝ) * (y1 - y2) ^ 2 + (1 : ℝ) * (y1 - yu) ^ 2 + (1 : ℝ) * (y2 - yv) ^ 2 + (1 : ℝ) * (y1 - yB2) ^ 2 + (2 : ℝ) * (y1 - yC) ^ 2 + (2 : ℝ) * (y2 - yC) ^ 2 + (1 : ℝ) * (yv - yB2) ^ 2) - (2 / 3 : ℝ) * ((1 : ℝ) * y1 ^ 2 + (1 : ℝ) * y2 ^ 2 + (1 : ℝ) * yu ^ 2 + (1 : ℝ) * yv ^ 2 + (1 : ℝ) * yB2 ^ 2 + (2 : ℝ) * yC ^ 2) + (1 / 2 : ℝ) * ((1 : ℝ) * y1 + (1 : ℝ) * y2 + (1 : ℝ) * yu + (1 : ℝ) * yv + (1 : ℝ) * yB2 + (2 : ℝ) * yC) ^ 2 =
      (29 / 6 : ℝ) * ((1 : ℝ) * y1 + (-3 / 29 : ℝ) * y2 + (-3 / 29 : ℝ) * yu + (3 / 29 : ℝ) * yv + (-3 / 29 : ℝ) * yB2 + (-6 / 29 : ℝ) * yC) ^ 2
      + (329 / 87 : ℝ) * ((1 : ℝ) * y2 + (39 / 329 : ℝ) * yu + (-39 / 329 : ℝ) * yv + (39 / 329 : ℝ) * yB2 + (-96 / 329 : ℝ) * yC) ^ 2
      + (719 / 987 : ℝ) * ((1 : ℝ) * yu + (597 / 719 : ℝ) * yv + (390 / 719 : ℝ) * yB2 + (1014 / 719 : ℝ) * yC) ^ 2
      + (2645 / 2157 : ℝ) * ((1 : ℝ) * yv + (-312 / 529 : ℝ) * yB2 + (258 / 2645 : ℝ) * yC) ^ 2
      + (1726 / 1587 : ℝ) * ((1 : ℝ) * yB2 + (429 / 863 : ℝ) * yC) ^ 2
      + (31178 / 12945 : ℝ) * ((1 : ℝ) * yC) ^ 2 := by ring
  have hpos : 0 ≤ (29 / 6 : ℝ) * ((1 : ℝ) * y1 + (-3 / 29 : ℝ) * y2 + (-3 / 29 : ℝ) * yu + (3 / 29 : ℝ) * yv + (-3 / 29 : ℝ) * yB2 + (-6 / 29 : ℝ) * yC) ^ 2
      + (329 / 87 : ℝ) * ((1 : ℝ) * y2 + (39 / 329 : ℝ) * yu + (-39 / 329 : ℝ) * yv + (39 / 329 : ℝ) * yB2 + (-96 / 329 : ℝ) * yC) ^ 2
      + (719 / 987 : ℝ) * ((1 : ℝ) * yu + (597 / 719 : ℝ) * yv + (390 / 719 : ℝ) * yB2 + (1014 / 719 : ℝ) * yC) ^ 2
      + (2645 / 2157 : ℝ) * ((1 : ℝ) * yv + (-312 / 529 : ℝ) * yB2 + (258 / 2645 : ℝ) * yC) ^ 2
      + (1726 / 1587 : ℝ) * ((1 : ℝ) * yB2 + (429 / 863 : ℝ) * yC) ^ 2
      + (31178 / 12945 : ℝ) * ((1 : ℝ) * yC) ^ 2 := by positivity
  rw [hsum] at hid
  linarith

private lemma sos_case_0_1_2_1 (y1 y2 yu yv yA1 yA2 yB1 yB2 yC : ℝ)
    (hsum : (1 : ℝ) * y1 + (1 : ℝ) * y2 + (1 : ℝ) * yu + (1 : ℝ) * yv + (1 : ℝ) * yB1 + (2 : ℝ) * yC = 0) :
    (1 / 2 : ℝ) * ((1 : ℝ) * y1 ^ 2 + (1 : ℝ) * y2 ^ 2 + (1 : ℝ) * yu ^ 2 + (1 : ℝ) * yv ^ 2 + (1 : ℝ) * yB1 ^ 2 + (2 : ℝ) * yC ^ 2) ≤ (1 : ℝ) * (y1 - y2) ^ 2 + (1 : ℝ) * (y1 - yu) ^ 2 + (1 : ℝ) * (y2 - yv) ^ 2 + (1 : ℝ) * (y1 - yB1) ^ 2 + (2 : ℝ) * (y1 - yC) ^ 2 + (2 : ℝ) * (y2 - yC) ^ 2 := by
  have hid : ((1 : ℝ) * (y1 - y2) ^ 2 + (1 : ℝ) * (y1 - yu) ^ 2 + (1 : ℝ) * (y2 - yv) ^ 2 + (1 : ℝ) * (y1 - yB1) ^ 2 + (2 : ℝ) * (y1 - yC) ^ 2 + (2 : ℝ) * (y2 - yC) ^ 2) - (1 / 2 : ℝ) * ((1 : ℝ) * y1 ^ 2 + (1 : ℝ) * y2 ^ 2 + (1 : ℝ) * yu ^ 2 + (1 : ℝ) * yv ^ 2 + (1 : ℝ) * yB1 ^ 2 + (2 : ℝ) * yC ^ 2) + (1 / 2 : ℝ) * ((1 : ℝ) * y1 + (1 : ℝ) * y2 + (1 : ℝ) * yu + (1 : ℝ) * yv + (1 : ℝ) * yB1 + (2 : ℝ) * yC) ^ 2 =
      (5 : ℝ) * ((1 : ℝ) * y1 + (-1 / 10 : ℝ) * y2 + (-1 / 10 : ℝ) * yu + (1 / 10 : ℝ) * yv + (-1 / 10 : ℝ) * yB1 + (-1 / 5 : ℝ) * yC) ^ 2
      + (79 / 20 : ℝ) * ((1 : ℝ) * y2 + (9 / 79 : ℝ) * yu + (-9 / 79 : ℝ) * yv + (9 / 79 : ℝ) * yB1 + (-22 / 79 : ℝ) * yC) ^ 2
      + (71 / 79 : ℝ) * ((1 : ℝ) * yu + (95 / 142 : ℝ) * yv + (63 / 142 : ℝ) * yB1 + (81 / 71 : ℝ) * yC) ^ 2
      + (141 / 284 : ℝ) * ((1 : ℝ) * yv + (95 / 141 : ℝ) * yB1 + (82 / 141 : ℝ) * yC) ^ 2
      + (70 / 141 : ℝ) * ((1 : ℝ) * yB1 + (53 / 70 : ℝ) * yC) ^ 2
      + (201 / 70 : ℝ) * ((1 : ℝ) * yC) ^ 2 := by ring
  have hpos : 0 ≤ (5 : ℝ) * ((1 : ℝ) * y1 + (-1 / 10 : ℝ) * y2 + (-1 / 10 : ℝ) * yu + (1 / 10 : ℝ) * yv + (-1 / 10 : ℝ) * yB1 + (-1 / 5 : ℝ) * yC) ^ 2
      + (79 / 20 : ℝ) * ((1 : ℝ) * y2 + (9 / 79 : ℝ) * yu + (-9 / 79 : ℝ) * yv + (9 / 79 : ℝ) * yB1 + (-22 / 79 : ℝ) * yC) ^ 2
      + (71 / 79 : ℝ) * ((1 : ℝ) * yu + (95 / 142 : ℝ) * yv + (63 / 142 : ℝ) * yB1 + (81 / 71 : ℝ) * yC) ^ 2
      + (141 / 284 : ℝ) * ((1 : ℝ) * yv + (95 / 141 : ℝ) * yB1 + (82 / 141 : ℝ) * yC) ^ 2
      + (70 / 141 : ℝ) * ((1 : ℝ) * yB1 + (53 / 70 : ℝ) * yC) ^ 2
      + (201 / 70 : ℝ) * ((1 : ℝ) * yC) ^ 2 := by positivity
  rw [hsum] at hid
  linarith

private lemma sos_case_0_2_1_2 (y1 y2 yu yv yA1 yA2 yB1 yB2 yC : ℝ)
    (hsum : (1 : ℝ) * y1 + (1 : ℝ) * y2 + (1 : ℝ) * yu + (1 : ℝ) * yv + (2 : ℝ) * yB1 + (1 : ℝ) * yC = 0) :
    (2 / 5 : ℝ) * ((1 : ℝ) * y1 ^ 2 + (1 : ℝ) * y2 ^ 2 + (1 : ℝ) * yu ^ 2 + (1 : ℝ) * yv ^ 2 + (2 : ℝ) * yB1 ^ 2 + (1 : ℝ) * yC ^ 2) ≤ (1 : ℝ) * (y1 - y2) ^ 2 + (1 : ℝ) * (y1 - yu) ^ 2 + (1 : ℝ) * (y2 - yv) ^ 2 + (2 : ℝ) * (y1 - yB1) ^ 2 + (1 : ℝ) * (y1 - yC) ^ 2 + (1 : ℝ) * (y2 - yC) ^ 2 := by
  have hid : ((1 : ℝ) * (y1 - y2) ^ 2 + (1 : ℝ) * (y1 - yu) ^ 2 + (1 : ℝ) * (y2 - yv) ^ 2 + (2 : ℝ) * (y1 - yB1) ^ 2 + (1 : ℝ) * (y1 - yC) ^ 2 + (1 : ℝ) * (y2 - yC) ^ 2) - (2 / 5 : ℝ) * ((1 : ℝ) * y1 ^ 2 + (1 : ℝ) * y2 ^ 2 + (1 : ℝ) * yu ^ 2 + (1 : ℝ) * yv ^ 2 + (2 : ℝ) * yB1 ^ 2 + (1 : ℝ) * yC ^ 2) + (1 / 2 : ℝ) * ((1 : ℝ) * y1 + (1 : ℝ) * y2 + (1 : ℝ) * yu + (1 : ℝ) * yv + (2 : ℝ) * yB1 + (1 : ℝ) * yC) ^ 2 =
      (51 / 10 : ℝ) * ((1 : ℝ) * y1 + (-5 / 51 : ℝ) * y2 + (-5 / 51 : ℝ) * yu + (5 / 51 : ℝ) * yv + (-10 / 51 : ℝ) * yB1 + (-5 / 51 : ℝ) * yC) ^ 2
      + (778 / 255 : ℝ) * ((1 : ℝ) * y2 + (115 / 778 : ℝ) * yu + (-115 / 778 : ℝ) * yv + (115 / 389 : ℝ) * yB1 + (-70 / 389 : ℝ) * yC) ^ 2
      + (3829 / 3890 : ℝ) * ((1 : ℝ) * yu + (2395 / 3829 : ℝ) * yv + (2990 / 3829 : ℝ) * yB1 + (2070 / 3829 : ℝ) * yC) ^ 2
      + (11472 / 19145 : ℝ) * ((1 : ℝ) * yv + (2395 / 1912 : ℝ) * yB1 + (2585 / 11472 : ℝ) * yC) ^ 2
      + (5721 / 4780 : ℝ) * ((1 : ℝ) * yB1 + (4585 / 11442 : ℝ) * yC) ^ 2
      + (27497 / 19070 : ℝ) * ((1 : ℝ) * yC) ^ 2 := by ring
  have hpos : 0 ≤ (51 / 10 : ℝ) * ((1 : ℝ) * y1 + (-5 / 51 : ℝ) * y2 + (-5 / 51 : ℝ) * yu + (5 / 51 : ℝ) * yv + (-10 / 51 : ℝ) * yB1 + (-5 / 51 : ℝ) * yC) ^ 2
      + (778 / 255 : ℝ) * ((1 : ℝ) * y2 + (115 / 778 : ℝ) * yu + (-115 / 778 : ℝ) * yv + (115 / 389 : ℝ) * yB1 + (-70 / 389 : ℝ) * yC) ^ 2
      + (3829 / 3890 : ℝ) * ((1 : ℝ) * yu + (2395 / 3829 : ℝ) * yv + (2990 / 3829 : ℝ) * yB1 + (2070 / 3829 : ℝ) * yC) ^ 2
      + (11472 / 19145 : ℝ) * ((1 : ℝ) * yv + (2395 / 1912 : ℝ) * yB1 + (2585 / 11472 : ℝ) * yC) ^ 2
      + (5721 / 4780 : ℝ) * ((1 : ℝ) * yB1 + (4585 / 11442 : ℝ) * yC) ^ 2
      + (27497 / 19070 : ℝ) * ((1 : ℝ) * yC) ^ 2 := by positivity
  rw [hsum] at hid
  linarith

private lemma sos_case_1_1_1_0 (y1 y2 yu yv yA1 yA2 yB1 yB2 yC : ℝ)
    (hsum : (1 : ℝ) * y1 + (1 : ℝ) * y2 + (1 : ℝ) * yu + (1 : ℝ) * yv + (1 : ℝ) * yA2 + (1 : ℝ) * yB2 + (1 : ℝ) * yC = 0) :
    (2 / 3 : ℝ) * ((1 : ℝ) * y1 ^ 2 + (1 : ℝ) * y2 ^ 2 + (1 : ℝ) * yu ^ 2 + (1 : ℝ) * yv ^ 2 + (1 : ℝ) * yA2 ^ 2 + (1 : ℝ) * yB2 ^ 2 + (1 : ℝ) * yC ^ 2) ≤ (1 : ℝ) * (y1 - y2) ^ 2 + (1 : ℝ) * (y1 - yu) ^ 2 + (1 : ℝ) * (y2 - yv) ^ 2 + (1 : ℝ) * (y1 - yB2) ^ 2 + (1 : ℝ) * (y1 - yC) ^ 2 + (1 : ℝ) * (y2 - yA2) ^ 2 + (1 : ℝ) * (y2 - yC) ^ 2 + (1 : ℝ) * (yA2 - yB2) ^ 2 + (1 : ℝ) * (yu - yA2) ^ 2 + (1 : ℝ) * (yv - yB2) ^ 2 := by
  have hid : ((1 : ℝ) * (y1 - y2) ^ 2 + (1 : ℝ) * (y1 - yu) ^ 2 + (1 : ℝ) * (y2 - yv) ^ 2 + (1 : ℝ) * (y1 - yB2) ^ 2 + (1 : ℝ) * (y1 - yC) ^ 2 + (1 : ℝ) * (y2 - yA2) ^ 2 + (1 : ℝ) * (y2 - yC) ^ 2 + (1 : ℝ) * (yA2 - yB2) ^ 2 + (1 : ℝ) * (yu - yA2) ^ 2 + (1 : ℝ) * (yv - yB2) ^ 2) - (2 / 3 : ℝ) * ((1 : ℝ) * y1 ^ 2 + (1 : ℝ) * y2 ^ 2 + (1 : ℝ) * yu ^ 2 + (1 : ℝ) * yv ^ 2 + (1 : ℝ) * yA2 ^ 2 + (1 : ℝ) * yB2 ^ 2 + (1 : ℝ) * yC ^ 2) + (1 / 2 : ℝ) * ((1 : ℝ) * y1 + (1 : ℝ) * y2 + (1 : ℝ) * yu + (1 : ℝ) * yv + (1 : ℝ) * yA2 + (1 : ℝ) * yB2 + (1 : ℝ) * yC) ^ 2 =
      (23 / 6 : ℝ) * ((1 : ℝ) * y1 + (-3 / 23 : ℝ) * y2 + (-3 / 23 : ℝ) * yu + (3 / 23 : ℝ) * yv + (3 / 23 : ℝ) * yA2 + (-3 / 23 : ℝ) * yB2 + (-3 / 23 : ℝ) * yC) ^ 2
      + (260 / 69 : ℝ) * ((1 : ℝ) * y2 + (3 / 26 : ℝ) * yu + (-3 / 26 : ℝ) * yv + (-3 / 26 : ℝ) * yA2 + (3 / 26 : ℝ) * yB2 + (-3 / 20 : ℝ) * yC) ^ 2
      + (67 / 39 : ℝ) * ((1 : ℝ) * yu + (24 / 67 : ℝ) * yv + (-15 / 67 : ℝ) * yA2 + (15 / 67 : ℝ) * yB2 + (39 / 134 : ℝ) * yC) ^ 2
      + (301 / 201 : ℝ) * ((1 : ℝ) * yv + (15 / 43 : ℝ) * yA2 + (-15 / 43 : ℝ) * yB2 + (3 / 14 : ℝ) * yC) ^ 2
      + (316 / 129 : ℝ) * ((1 : ℝ) * yA2 + (-15 / 316 : ℝ) * yB2 + (129 / 632 : ℝ) * yC) ^ 2
      + (2317 / 948 : ℝ) * ((1 : ℝ) * yB2 + (3 / 14 : ℝ) * yC) ^ 2
      + (527 / 420 : ℝ) * ((1 : ℝ) * yC) ^ 2 := by ring
  have hpos : 0 ≤ (23 / 6 : ℝ) * ((1 : ℝ) * y1 + (-3 / 23 : ℝ) * y2 + (-3 / 23 : ℝ) * yu + (3 / 23 : ℝ) * yv + (3 / 23 : ℝ) * yA2 + (-3 / 23 : ℝ) * yB2 + (-3 / 23 : ℝ) * yC) ^ 2
      + (260 / 69 : ℝ) * ((1 : ℝ) * y2 + (3 / 26 : ℝ) * yu + (-3 / 26 : ℝ) * yv + (-3 / 26 : ℝ) * yA2 + (3 / 26 : ℝ) * yB2 + (-3 / 20 : ℝ) * yC) ^ 2
      + (67 / 39 : ℝ) * ((1 : ℝ) * yu + (24 / 67 : ℝ) * yv + (-15 / 67 : ℝ) * yA2 + (15 / 67 : ℝ) * yB2 + (39 / 134 : ℝ) * yC) ^ 2
      + (301 / 201 : ℝ) * ((1 : ℝ) * yv + (15 / 43 : ℝ) * yA2 + (-15 / 43 : ℝ) * yB2 + (3 / 14 : ℝ) * yC) ^ 2
      + (316 / 129 : ℝ) * ((1 : ℝ) * yA2 + (-15 / 316 : ℝ) * yB2 + (129 / 632 : ℝ) * yC) ^ 2
      + (2317 / 948 : ℝ) * ((1 : ℝ) * yB2 + (3 / 14 : ℝ) * yC) ^ 2
      + (527 / 420 : ℝ) * ((1 : ℝ) * yC) ^ 2 := by positivity
  rw [hsum] at hid
  linarith

private lemma sos_case_1_1_1_1 (y1 y2 yu yv yA1 yA2 yB1 yB2 yC : ℝ)
    (hsum : (1 : ℝ) * y1 + (1 : ℝ) * y2 + (1 : ℝ) * yu + (1 : ℝ) * yv + (1 : ℝ) * yA1 + (1 : ℝ) * yB1 + (1 : ℝ) * yC = 0) :
    (1 / 2 : ℝ) * ((1 : ℝ) * y1 ^ 2 + (1 : ℝ) * y2 ^ 2 + (1 : ℝ) * yu ^ 2 + (1 : ℝ) * yv ^ 2 + (1 : ℝ) * yA1 ^ 2 + (1 : ℝ) * yB1 ^ 2 + (1 : ℝ) * yC ^ 2) ≤ (1 : ℝ) * (y1 - y2) ^ 2 + (1 : ℝ) * (y1 - yu) ^ 2 + (1 : ℝ) * (y2 - yv) ^ 2 + (1 : ℝ) * (y1 - yB1) ^ 2 + (1 : ℝ) * (y1 - yC) ^ 2 + (1 : ℝ) * (y2 - yA1) ^ 2 + (1 : ℝ) * (y2 - yC) ^ 2 + (1 : ℝ) * (yA1 - yB1) ^ 2 := by
  have hid : ((1 : ℝ) * (y1 - y2) ^ 2 + (1 : ℝ) * (y1 - yu) ^ 2 + (1 : ℝ) * (y2 - yv) ^ 2 + (1 : ℝ) * (y1 - yB1) ^ 2 + (1 : ℝ) * (y1 - yC) ^ 2 + (1 : ℝ) * (y2 - yA1) ^ 2 + (1 : ℝ) * (y2 - yC) ^ 2 + (1 : ℝ) * (yA1 - yB1) ^ 2) - (1 / 2 : ℝ) * ((1 : ℝ) * y1 ^ 2 + (1 : ℝ) * y2 ^ 2 + (1 : ℝ) * yu ^ 2 + (1 : ℝ) * yv ^ 2 + (1 : ℝ) * yA1 ^ 2 + (1 : ℝ) * yB1 ^ 2 + (1 : ℝ) * yC ^ 2) + (1 / 2 : ℝ) * ((1 : ℝ) * y1 + (1 : ℝ) * y2 + (1 : ℝ) * yu + (1 : ℝ) * yv + (1 : ℝ) * yA1 + (1 : ℝ) * yB1 + (1 : ℝ) * yC) ^ 2 =
      (4 : ℝ) * ((1 : ℝ) * y1 + (-1 / 8 : ℝ) * y2 + (-1 / 8 : ℝ) * yu + (1 / 8 : ℝ) * yv + (1 / 8 : ℝ) * yA1 + (-1 / 8 : ℝ) * yB1 + (-1 / 8 : ℝ) * yC) ^ 2
      + (63 / 16 : ℝ) * ((1 : ℝ) * y2 + (1 / 9 : ℝ) * yu + (-1 / 9 : ℝ) * yv + (-1 / 9 : ℝ) * yA1 + (1 / 9 : ℝ) * yB1 + (-1 / 7 : ℝ) * yC) ^ 2
      + (8 / 9 : ℝ) * ((1 : ℝ) * yu + (11 / 16 : ℝ) * yv + (11 / 16 : ℝ) * yA1 + (7 / 16 : ℝ) * yB1 + (9 / 16 : ℝ) * yC) ^ 2
      + (15 / 32 : ℝ) * ((1 : ℝ) * yv + (-1 / 15 : ℝ) * yA1 + (11 / 15 : ℝ) * yB1 + (1 / 3 : ℝ) * yC) ^ 2
      + (22 / 15 : ℝ) * ((1 : ℝ) * yA1 + (-19 / 44 : ℝ) * yB1 + (5 / 44 : ℝ) * yC) ^ 2
      + (105 / 88 : ℝ) * ((1 : ℝ) * yB1 + (1 / 5 : ℝ) * yC) ^ 2
      + (51 / 35 : ℝ) * ((1 : ℝ) * yC) ^ 2 := by ring
  have hpos : 0 ≤ (4 : ℝ) * ((1 : ℝ) * y1 + (-1 / 8 : ℝ) * y2 + (-1 / 8 : ℝ) * yu + (1 / 8 : ℝ) * yv + (1 / 8 : ℝ) * yA1 + (-1 / 8 : ℝ) * yB1 + (-1 / 8 : ℝ) * yC) ^ 2
      + (63 / 16 : ℝ) * ((1 : ℝ) * y2 + (1 / 9 : ℝ) * yu + (-1 / 9 : ℝ) * yv + (-1 / 9 : ℝ) * yA1 + (1 / 9 : ℝ) * yB1 + (-1 / 7 : ℝ) * yC) ^ 2
      + (8 / 9 : ℝ) * ((1 : ℝ) * yu + (11 / 16 : ℝ) * yv + (11 / 16 : ℝ) * yA1 + (7 / 16 : ℝ) * yB1 + (9 / 16 : ℝ) * yC) ^ 2
      + (15 / 32 : ℝ) * ((1 : ℝ) * yv + (-1 / 15 : ℝ) * yA1 + (11 / 15 : ℝ) * yB1 + (1 / 3 : ℝ) * yC) ^ 2
      + (22 / 15 : ℝ) * ((1 : ℝ) * yA1 + (-19 / 44 : ℝ) * yB1 + (5 / 44 : ℝ) * yC) ^ 2
      + (105 / 88 : ℝ) * ((1 : ℝ) * yB1 + (1 / 5 : ℝ) * yC) ^ 2
      + (51 / 35 : ℝ) * ((1 : ℝ) * yC) ^ 2 := by positivity
  rw [hsum] at hid
  linarith

private lemma sos_case_1_2_0_2 (y1 y2 yu yv yA1 yA2 yB1 yB2 yC : ℝ)
    (hsum : (1 : ℝ) * y1 + (1 : ℝ) * y2 + (1 : ℝ) * yu + (1 : ℝ) * yv + (1 : ℝ) * yA1 + (2 : ℝ) * yB1 = 0) :
    (2 / 5 : ℝ) * ((1 : ℝ) * y1 ^ 2 + (1 : ℝ) * y2 ^ 2 + (1 : ℝ) * yu ^ 2 + (1 : ℝ) * yv ^ 2 + (1 : ℝ) * yA1 ^ 2 + (2 : ℝ) * yB1 ^ 2) ≤ (1 : ℝ) * (y1 - y2) ^ 2 + (1 : ℝ) * (y1 - yu) ^ 2 + (1 : ℝ) * (y2 - yv) ^ 2 + (2 : ℝ) * (y1 - yB1) ^ 2 + (1 : ℝ) * (y2 - yA1) ^ 2 + (2 : ℝ) * (yA1 - yB1) ^ 2 := by
  have hid : ((1 : ℝ) * (y1 - y2) ^ 2 + (1 : ℝ) * (y1 - yu) ^ 2 + (1 : ℝ) * (y2 - yv) ^ 2 + (2 : ℝ) * (y1 - yB1) ^ 2 + (1 : ℝ) * (y2 - yA1) ^ 2 + (2 : ℝ) * (yA1 - yB1) ^ 2) - (2 / 5 : ℝ) * ((1 : ℝ) * y1 ^ 2 + (1 : ℝ) * y2 ^ 2 + (1 : ℝ) * yu ^ 2 + (1 : ℝ) * yv ^ 2 + (1 : ℝ) * yA1 ^ 2 + (2 : ℝ) * yB1 ^ 2) + (1 / 2 : ℝ) * ((1 : ℝ) * y1 + (1 : ℝ) * y2 + (1 : ℝ) * yu + (1 : ℝ) * yv + (1 : ℝ) * yA1 + (2 : ℝ) * yB1) ^ 2 =
      (41 / 10 : ℝ) * ((1 : ℝ) * y1 + (-5 / 41 : ℝ) * y2 + (-5 / 41 : ℝ) * yu + (5 / 41 : ℝ) * yv + (5 / 41 : ℝ) * yA1 + (-10 / 41 : ℝ) * yB1) ^ 2
      + (623 / 205 : ℝ) * ((1 : ℝ) * y2 + (90 / 623 : ℝ) * yu + (-90 / 623 : ℝ) * yv + (-90 / 623 : ℝ) * yA1 + (180 / 623 : ℝ) * yB1) ^ 2
      + (3039 / 3115 : ℝ) * ((1 : ℝ) * yu + (1945 / 3039 : ℝ) * yv + (1945 / 3039 : ℝ) * yA1 + (780 / 1013 : ℝ) * yB1) ^ 2
      + (8752 / 15195 : ℝ) * ((1 : ℝ) * yv + (-365 / 8752 : ℝ) * yA1 + (5835 / 4376 : ℝ) * yB1) ^ 2
      + (112681 / 43760 : ℝ) * ((1 : ℝ) * yA1 + (-52510 / 112681 : ℝ) * yB1) ^ 2
      + (1431456 / 563405 : ℝ) * ((1 : ℝ) * yB1) ^ 2 := by ring
  have hpos : 0 ≤ (41 / 10 : ℝ) * ((1 : ℝ) * y1 + (-5 / 41 : ℝ) * y2 + (-5 / 41 : ℝ) * yu + (5 / 41 : ℝ) * yv + (5 / 41 : ℝ) * yA1 + (-10 / 41 : ℝ) * yB1) ^ 2
      + (623 / 205 : ℝ) * ((1 : ℝ) * y2 + (90 / 623 : ℝ) * yu + (-90 / 623 : ℝ) * yv + (-90 / 623 : ℝ) * yA1 + (180 / 623 : ℝ) * yB1) ^ 2
      + (3039 / 3115 : ℝ) * ((1 : ℝ) * yu + (1945 / 3039 : ℝ) * yv + (1945 / 3039 : ℝ) * yA1 + (780 / 1013 : ℝ) * yB1) ^ 2
      + (8752 / 15195 : ℝ) * ((1 : ℝ) * yv + (-365 / 8752 : ℝ) * yA1 + (5835 / 4376 : ℝ) * yB1) ^ 2
      + (112681 / 43760 : ℝ) * ((1 : ℝ) * yA1 + (-52510 / 112681 : ℝ) * yB1) ^ 2
      + (1431456 / 563405 : ℝ) * ((1 : ℝ) * yB1) ^ 2 := by positivity
  rw [hsum] at hid
  linarith

private lemma sos_case_0_0_4_0 (y1 y2 yu yv yA1 yA2 yB1 yB2 yC : ℝ)
    (hsum : (1 : ℝ) * y1 + (1 : ℝ) * y2 + (1 : ℝ) * yu + (1 : ℝ) * yv + (4 : ℝ) * yC = 0) :
    (2 / 3 : ℝ) * ((1 : ℝ) * y1 ^ 2 + (1 : ℝ) * y2 ^ 2 + (1 : ℝ) * yu ^ 2 + (1 : ℝ) * yv ^ 2 + (4 : ℝ) * yC ^ 2) ≤ (1 : ℝ) * (y1 - y2) ^ 2 + (1 : ℝ) * (y1 - yu) ^ 2 + (1 : ℝ) * (y2 - yv) ^ 2 + (4 : ℝ) * (y1 - yC) ^ 2 + (4 : ℝ) * (y2 - yC) ^ 2 := by
  have hid : ((1 : ℝ) * (y1 - y2) ^ 2 + (1 : ℝ) * (y1 - yu) ^ 2 + (1 : ℝ) * (y2 - yv) ^ 2 + (4 : ℝ) * (y1 - yC) ^ 2 + (4 : ℝ) * (y2 - yC) ^ 2) - (2 / 3 : ℝ) * ((1 : ℝ) * y1 ^ 2 + (1 : ℝ) * y2 ^ 2 + (1 : ℝ) * yu ^ 2 + (1 : ℝ) * yv ^ 2 + (4 : ℝ) * yC ^ 2) + (1 / 2 : ℝ) * ((1 : ℝ) * y1 + (1 : ℝ) * y2 + (1 : ℝ) * yu + (1 : ℝ) * yv + (4 : ℝ) * yC) ^ 2 =
      (35 / 6 : ℝ) * ((1 : ℝ) * y1 + (-3 / 35 : ℝ) * y2 + (-3 / 35 : ℝ) * yu + (3 / 35 : ℝ) * yv + (-12 / 35 : ℝ) * yC) ^ 2
      + (608 / 105 : ℝ) * ((1 : ℝ) * y2 + (3 / 38 : ℝ) * yu + (-3 / 38 : ℝ) * yv + (-3 / 8 : ℝ) * yC) ^ 2
      + (43 / 57 : ℝ) * ((1 : ℝ) * yu + (33 / 43 : ℝ) * yv + (114 / 43 : ℝ) * yC) ^ 2
      + (40 / 129 : ℝ) * ((1 : ℝ) * yv + (3 / 2 : ℝ) * yC) ^ 2
      + (35 / 6 : ℝ) * ((1 : ℝ) * yC) ^ 2 := by ring
  have hpos : 0 ≤ (35 / 6 : ℝ) * ((1 : ℝ) * y1 + (-3 / 35 : ℝ) * y2 + (-3 / 35 : ℝ) * yu + (3 / 35 : ℝ) * yv + (-12 / 35 : ℝ) * yC) ^ 2
      + (608 / 105 : ℝ) * ((1 : ℝ) * y2 + (3 / 38 : ℝ) * yu + (-3 / 38 : ℝ) * yv + (-3 / 8 : ℝ) * yC) ^ 2
      + (43 / 57 : ℝ) * ((1 : ℝ) * yu + (33 / 43 : ℝ) * yv + (114 / 43 : ℝ) * yC) ^ 2
      + (40 / 129 : ℝ) * ((1 : ℝ) * yv + (3 / 2 : ℝ) * yC) ^ 2
      + (35 / 6 : ℝ) * ((1 : ℝ) * yC) ^ 2 := by positivity
  rw [hsum] at hid
  linarith

private lemma sos_case_0_0_5_0 (y1 y2 yu yv yA1 yA2 yB1 yB2 yC : ℝ)
    (hsum : (1 : ℝ) * y1 + (1 : ℝ) * y2 + (1 : ℝ) * yu + (1 : ℝ) * yv + (5 : ℝ) * yC = 0) :
    (2 / 3 : ℝ) * ((1 : ℝ) * y1 ^ 2 + (1 : ℝ) * y2 ^ 2 + (1 : ℝ) * yu ^ 2 + (1 : ℝ) * yv ^ 2 + (5 : ℝ) * yC ^ 2) ≤ (1 : ℝ) * (y1 - y2) ^ 2 + (1 : ℝ) * (y1 - yu) ^ 2 + (1 : ℝ) * (y2 - yv) ^ 2 + (5 : ℝ) * (y1 - yC) ^ 2 + (5 : ℝ) * (y2 - yC) ^ 2 := by
  have hid : ((1 : ℝ) * (y1 - y2) ^ 2 + (1 : ℝ) * (y1 - yu) ^ 2 + (1 : ℝ) * (y2 - yv) ^ 2 + (5 : ℝ) * (y1 - yC) ^ 2 + (5 : ℝ) * (y2 - yC) ^ 2) - (2 / 3 : ℝ) * ((1 : ℝ) * y1 ^ 2 + (1 : ℝ) * y2 ^ 2 + (1 : ℝ) * yu ^ 2 + (1 : ℝ) * yv ^ 2 + (5 : ℝ) * yC ^ 2) + (1 / 2 : ℝ) * ((1 : ℝ) * y1 + (1 : ℝ) * y2 + (1 : ℝ) * yu + (1 : ℝ) * yv + (5 : ℝ) * yC) ^ 2 =
      (41 / 6 : ℝ) * ((1 : ℝ) * y1 + (-3 / 41 : ℝ) * y2 + (-3 / 41 : ℝ) * yu + (3 / 41 : ℝ) * yv + (-15 / 41 : ℝ) * yC) ^ 2
      + (836 / 123 : ℝ) * ((1 : ℝ) * y2 + (3 / 44 : ℝ) * yu + (-3 / 44 : ℝ) * yv + (-15 / 38 : ℝ) * yC) ^ 2
      + (101 / 132 : ℝ) * ((1 : ℝ) * yu + (75 / 101 : ℝ) * yv + (330 / 101 : ℝ) * yC) ^ 2
      + (104 / 303 : ℝ) * ((1 : ℝ) * yv + (15 / 8 : ℝ) * yC) ^ 2
      + (3565 / 456 : ℝ) * ((1 : ℝ) * yC) ^ 2 := by ring
  have hpos : 0 ≤ (41 / 6 : ℝ) * ((1 : ℝ) * y1 + (-3 / 41 : ℝ) * y2 + (-3 / 41 : ℝ) * yu + (3 / 41 : ℝ) * yv + (-15 / 41 : ℝ) * yC) ^ 2
      + (836 / 123 : ℝ) * ((1 : ℝ) * y2 + (3 / 44 : ℝ) * yu + (-3 / 44 : ℝ) * yv + (-15 / 38 : ℝ) * yC) ^ 2
      + (101 / 132 : ℝ) * ((1 : ℝ) * yu + (75 / 101 : ℝ) * yv + (330 / 101 : ℝ) * yC) ^ 2
      + (104 / 303 : ℝ) * ((1 : ℝ) * yv + (15 / 8 : ℝ) * yC) ^ 2
      + (3565 / 456 : ℝ) * ((1 : ℝ) * yC) ^ 2 := by positivity
  rw [hsum] at hid
  linarith


private lemma p4_quad_ge_half (y1 y2 yu yv : ℝ)
    (hsum : y1 + y2 + yu + yv = 0) :
    (1 / 2 : ℝ) * (y1 ^ 2 + y2 ^ 2 + yu ^ 2 + yv ^ 2) ≤
      (y1 - y2) ^ 2 + (y1 - yu) ^ 2 + (y2 - yv) ^ 2 := by
  have hid : ((y1 - y2) ^ 2 + (y1 - yu) ^ 2 + (y2 - yv) ^ 2) -
      (1 / 2 : ℝ) * (y1 ^ 2 + y2 ^ 2 + yu ^ 2 + yv ^ 2) +
      (1 / 4 : ℝ) * (y1 + y2 + yu + yv) ^ 2 =
      (7 / 4 : ℝ) * ((1 : ℝ) * y1 + (-3 / 7 : ℝ) * y2 + (-3 / 7 : ℝ) * yu + (1 / 7 : ℝ) * yv) ^ 2 +
      (10 / 7 : ℝ) * ((1 : ℝ) * y2 + (-1 / 20 : ℝ) * yu + (-9 / 20 : ℝ) * yv) ^ 2 +
      (17 / 40 : ℝ) * ((1 : ℝ) * yu + (13 / 17 : ℝ) * yv) ^ 2 +
      (3 / 17 : ℝ) * ((1 : ℝ) * yv) ^ 2 := by ring
  have hpos : 0 ≤ (7 / 4 : ℝ) * ((1 : ℝ) * y1 + (-3 / 7 : ℝ) * y2 + (-3 / 7 : ℝ) * yu + (1 / 7 : ℝ) * yv) ^ 2 +
      (10 / 7 : ℝ) * ((1 : ℝ) * y2 + (-1 / 20 : ℝ) * yu + (-9 / 20 : ℝ) * yv) ^ 2 +
      (17 / 40 : ℝ) * ((1 : ℝ) * yu + (13 / 17 : ℝ) * yv) ^ 2 +
      (3 / 17 : ℝ) * ((1 : ℝ) * yv) ^ 2 := by positivity
  rw [hsum] at hid
  linarith

end SOSCases

section EinollahzadehKarkhaneei

variable {n : ℕ}

private lemma sum_sq_mul_sq_ge (x y : Fin n → ℝ)
    (hx : ∑ i : Fin n, x i = 0) (hy : ∑ i : Fin n, y i = 0) :
    2 * (∑ i : Fin n, x i ^ 2) * (∑ i : Fin n, y i ^ 2) ≤
      ∑ i : Fin n, ∑ j : Fin n, (x i - x j) ^ 2 * (y i - y j) ^ 2 := by
  have hexp : ∀ i j : Fin n, (x i - x j) ^ 2 * (y i - y j) ^ 2 =
      (x i ^ 2 * y i ^ 2 + x j ^ 2 * y j ^ 2) +
      (x i ^ 2 * y j ^ 2 + x j ^ 2 * y i ^ 2) +
      4 * ((x i * y i) * (x j * y j)) -
      2 * ((x i ^ 2 * y i) * y j + (x j ^ 2 * y j) * y i +
           (x i * y i ^ 2) * x j + (x j * y j ^ 2) * x i) := fun i j => by ring
  have htot : (∑ i : Fin n, ∑ j : Fin n, (x i - x j) ^ 2 * (y i - y j) ^ 2) =
      2 * (n : ℝ) * (∑ i : Fin n, x i ^ 2 * y i ^ 2) +
      2 * (∑ i : Fin n, x i ^ 2) * (∑ i : Fin n, y i ^ 2) +
      4 * (∑ i : Fin n, x i * y i) ^ 2 := by
    have h1 : (∑ i : Fin n, ∑ j : Fin n, x j ^ 2 * y j ^ 2) =
        (n : ℝ) * ∑ j : Fin n, x j ^ 2 * y j ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul]
    have h2 : (∑ i : Fin n, ∑ j : Fin n, x i ^ 2 * y i ^ 2) =
        (n : ℝ) * ∑ i : Fin n, x i ^ 2 * y i ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
    have h3 : (∑ i : Fin n, ∑ j : Fin n, x j ^ 2 * y i ^ 2) =
        (∑ j : Fin n, x j ^ 2) * (∑ i : Fin n, y i ^ 2) := by
      rw [Finset.sum_comm]; simp [← Finset.mul_sum, ← Finset.sum_mul]
    have h3' : (∑ i : Fin n, ∑ j : Fin n, x i ^ 2 * y j ^ 2) =
        (∑ i : Fin n, x i ^ 2) * (∑ j : Fin n, y j ^ 2) := by
      simp [← Finset.mul_sum, ← Finset.sum_mul]
    have h4 : (∑ i : Fin n, ∑ j : Fin n, (x j ^ 2 * y j) * y i) = 0 := by
      rw [Finset.sum_comm]; simp [← Finset.mul_sum, hy]
    have h4' : (∑ i : Fin n, ∑ j : Fin n, (x i ^ 2 * y i) * y j) = 0 := by
      simp [← Finset.mul_sum, hy]
    have h5 : (∑ i : Fin n, ∑ j : Fin n, (x j * y j ^ 2) * x i) = 0 := by
      rw [Finset.sum_comm]; simp [← Finset.mul_sum, hx]
    have h5' : (∑ i : Fin n, ∑ j : Fin n, (x i * y i ^ 2) * x j) = 0 := by
      simp [← Finset.mul_sum, hx]
    have h6 : (∑ i : Fin n, ∑ j : Fin n, (x i * y i) * (x j * y j)) = (∑ i : Fin n, x i * y i) ^ 2 := by
      simp [← Finset.mul_sum, ← Finset.sum_mul, sq]
    have h4a : (∑ i : Fin n, ∑ j : Fin n, 2 * (x i ^ 2 * y i * y j + x j ^ 2 * y j * y i +
        x i * y i ^ 2 * x j + x j * y j ^ 2 * x i)) = 0 := by
      have hpull : (∑ i : Fin n, ∑ j : Fin n, 2 * (x i ^ 2 * y i * y j + x j ^ 2 * y j * y i +
          x i * y i ^ 2 * x j + x j * y j ^ 2 * x i)) =
          2 * ((∑ i : Fin n, ∑ j : Fin n, x i ^ 2 * y i * y j) +
               (∑ i : Fin n, ∑ j : Fin n, x j ^ 2 * y j * y i) +
               (∑ i : Fin n, ∑ j : Fin n, x i * y i ^ 2 * x j) +
               (∑ i : Fin n, ∑ j : Fin n, x j * y j ^ 2 * x i)) := by
        simp only [← Finset.mul_sum, Finset.sum_add_distrib]
      rw [hpull, h4, h4', h5, h5']; ring
    have h6a : (∑ i : Fin n, ∑ j : Fin n, 4 * (x i * y i * (x j * y j))) =
        4 * (∑ i : Fin n, x i * y i) ^ 2 := by
      have hpull : (∑ i : Fin n, ∑ j : Fin n, 4 * (x i * y i * (x j * y j))) =
          4 * (∑ i : Fin n, ∑ j : Fin n, x i * y i * (x j * y j)) := by
        simp only [← Finset.mul_sum]
      rw [hpull, h6]
    have htot' : (∑ i : Fin n, ∑ j : Fin n, (x i - x j) ^ 2 * (y i - y j) ^ 2) =
        (∑ i : Fin n, ∑ j : Fin n, x i ^ 2 * y i ^ 2) +
        (∑ i : Fin n, ∑ j : Fin n, x j ^ 2 * y j ^ 2) +
        ((∑ i : Fin n, ∑ j : Fin n, x i ^ 2 * y j ^ 2) +
         (∑ i : Fin n, ∑ j : Fin n, x j ^ 2 * y i ^ 2)) +
        (∑ i : Fin n, ∑ j : Fin n, 4 * (x i * y i * (x j * y j))) -
        (∑ i : Fin n, ∑ j : Fin n, 2 * (x i ^ 2 * y i * y j + x j ^ 2 * y j * y i +
          x i * y i ^ 2 * x j + x j * y j ^ 2 * x i)) := by
      simp only [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [htot', h1, h2, h3, h3', h6a, h4a]; ring
  rw [htot]
  have h1 : 0 ≤ 2 * (n : ℝ) * (∑ i : Fin n, x i ^ 2 * y i ^ 2) := by
    have : 0 ≤ ∑ i : Fin n, x i ^ 2 * y i ^ 2 :=
      Finset.sum_nonneg fun i _ => by positivity
    positivity
  have h2 : 0 ≤ 4 * (∑ i : Fin n, x i * y i) ^ 2 := by positivity
  linarith

private lemma exists_max_min_of_sum_zero_sq_one (hn : 0 < n) (x : Fin n → ℝ)
    (hx0 : ∑ i : Fin n, x i = 0) (hx1 : ∑ i : Fin n, x i ^ 2 = 1) :
    ∃ v1 v2 : Fin n, 0 < x v1 ∧ x v2 < 0 ∧
      (∀ i, x i ≤ x v1) ∧ (∀ i, x v2 ≤ x i) ∧
      (∀ i j, (x i - x j) ^ 2 ≤ (x v1 - x v2) ^ 2) := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩
  obtain ⟨v1, _, hv1⟩ := Finset.exists_max_image Finset.univ x hne
  obtain ⟨v2, _, hv2⟩ := Finset.exists_min_image Finset.univ x hne
  have hmax : ∀ i, x i ≤ x v1 := fun i => hv1 i (Finset.mem_univ i)
  have hmin : ∀ i, x v2 ≤ x i := fun i => hv2 i (Finset.mem_univ i)
  have hnz : ∃ i, x i ≠ 0 := by
    by_contra hall
    push_neg at hall
    have : ∑ i : Fin n, x i ^ 2 = 0 := Finset.sum_eq_zero fun i _ => by simp [hall i]
    linarith
  have hv1_pos : 0 < x v1 := by
    by_contra hle
    push_neg at hle
    have hzero : ∀ i, x i = 0 := by
      intro i
      by_contra hi
      have hlt : x i < 0 := lt_of_le_of_ne (le_trans (hmax i) hle) hi
      have hsum_neg : ∑ j : Fin n, x j < 0 := by
        simpa using Finset.sum_lt_sum (fun j _ => le_trans (hmax j) hle) ⟨i, Finset.mem_univ i, hlt⟩
      linarith
    obtain ⟨i, hi⟩ := hnz
    exact hi (hzero i)
  have hv2_neg : x v2 < 0 := by
    by_contra hge
    push_neg at hge
    have hzero : ∀ i, x i = 0 := by
      intro i
      by_contra hi
      have hgt : 0 < x i := lt_of_le_of_ne (le_trans hge (hmin i)) (Ne.symm hi)
      have hsum_pos : 0 < ∑ j : Fin n, x j := by
        simpa using Finset.sum_lt_sum (fun j _ => le_trans hge (hmin j)) ⟨i, Finset.mem_univ i, hgt⟩
      linarith
    obtain ⟨i, hi⟩ := hnz
    exact hi (hzero i)
  refine ⟨v1, v2, hv1_pos, hv2_neg, hmax, hmin, fun i j => ?_⟩
  have h1 : x i - x j ≤ x v1 - x v2 := by linarith [hmax i, hmin j]
  have h2 : -(x v1 - x v2) ≤ x i - x j := by linarith [hmin i, hmax j]
  nlinarith

private lemma fiedler_dist_gt_two (adj : Fin n → Fin n → Prop) [DecidableRel adj]
    (hsym : ∀ i j, adj i j → adj j i)
    (x : Fin n → ℝ) (μ : ℝ) (hμ : μ < 1)
    (hLx : ∀ i : Fin n, (∑ j : Fin n, if adj i j then (x i - x j) else 0) = μ * x i)
    (v1 v2 : Fin n) (hv1_pos : 0 < x v1) (hv2_neg : x v2 < 0)
    (hv1_max : ∀ i, x i ≤ x v1) (hv2_min : ∀ i, x v2 ≤ x i) :
    (¬ adj v1 v2) ∧ (∀ z : Fin n, ¬ (adj v1 z ∧ adj z v2)) := by
  have hnb1 : ∀ z, adj v1 z → 0 < x z := by
    intro z hz
    have hle : x v1 - x z ≤ ∑ j : Fin n, if adj v1 j then (x v1 - x j) else 0 := by
      calc x v1 - x z = if adj v1 z then (x v1 - x z) else 0 := by simp [hz]
        _ ≤ ∑ j : Fin n, if adj v1 j then (x v1 - x j) else 0 := by
            refine Finset.single_le_sum (f := fun j => if adj v1 j then (x v1 - x j) else 0)
              (fun j _ => ?_) (Finset.mem_univ z)
            split_ifs
            · linarith [hv1_max j]
            · exact le_rfl
    rw [hLx v1] at hle
    nlinarith
  have hnb2 : ∀ z, adj v2 z → x z < 0 := by
    intro z hz
    have hneg : -(x v2 - x z) ≤ ∑ j : Fin n, if adj v2 j then -(x v2 - x j) else 0 := by
      calc -(x v2 - x z) = if adj v2 z then -(x v2 - x z) else 0 := by simp [hz]
        _ ≤ ∑ j : Fin n, if adj v2 j then -(x v2 - x j) else 0 := by
            refine Finset.single_le_sum (f := fun j => if adj v2 j then -(x v2 - x j) else 0)
              (fun j _ => ?_) (Finset.mem_univ z)
            split_ifs
            · linarith [hv2_min j]
            · exact le_rfl
    have hsum_neg : (∑ j : Fin n, if adj v2 j then -(x v2 - x j) else 0) =
        -(∑ j : Fin n, if adj v2 j then (x v2 - x j) else 0) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    rw [hsum_neg, hLx v2] at hneg
    nlinarith
  refine ⟨fun h => ?_, fun z ⟨h1, h2⟩ => ?_⟩
  · linarith [hnb1 v2 h]
  · linarith [hnb1 z h1, hnb2 z (hsym z v2 h2)]

private lemma exists_len3_path (adj : Fin n → Fin n → Prop) [DecidableRel adj]
    (hirr : ∀ i, ¬ adj i i) (hsym : ∀ i j, adj i j → adj j i)
    (v1 v2 w1 w2 : Fin n) (hv12 : v1 ≠ v2) (hw12 : w1 ≠ w2)
    (hno1 : ¬ adj v1 v2) (hno2 : ∀ z, ¬ (adj v1 z ∧ adj z v2))
    (hcno1 : ¬ complAdj adj w1 w2) (hcno2 : ∀ z, ¬ (complAdj adj w1 z ∧ complAdj adj z w2)) :
    ∃ w u : Fin n, adj v1 w ∧ adj w u ∧ adj u v2 := by
  have hadj_w : adj w1 w2 := by
    by_contra h
    exact hcno1 ⟨hw12, h⟩
  have h1 : ¬ (complAdj adj w1 v1 ∧ complAdj adj v1 w2) := hcno2 v1
  have h2 : ¬ (complAdj adj w1 v2 ∧ complAdj adj v2 w2) := hcno2 v2
  have hv1_hit : w1 = v1 ∨ w2 = v1 ∨ adj v1 w1 ∨ adj v1 w2 := by
    by_contra hc
    push_neg at hc
    exact h1 ⟨⟨hc.1, fun h => hc.2.2.1 (hsym w1 v1 h)⟩, ⟨Ne.symm hc.2.1, hc.2.2.2⟩⟩
  have hv2_hit : w1 = v2 ∨ w2 = v2 ∨ adj v2 w1 ∨ adj v2 w2 := by
    by_contra hc
    push_neg at hc
    exact h2 ⟨⟨hc.1, fun h => hc.2.2.1 (hsym w1 v2 h)⟩, ⟨Ne.symm hc.2.1, hc.2.2.2⟩⟩
  rcases hv1_hit with rfl | rfl | h1w1 | h1w2
  · rcases hv2_hit with h | rfl | h2w1 | h2w2
    · exact (hv12 h).elim
    · exact (hno1 hadj_w).elim
    · exact (hno1 (hsym v2 w1 h2w1)).elim
    · exact (hno2 w2 ⟨hadj_w, hsym v2 w2 h2w2⟩).elim
  · rcases hv2_hit with rfl | h | h2w1 | h2w2
    · exact (hno1 (hsym _ _ hadj_w)).elim
    · exact (hv12 h).elim
    · exact (hno2 w1 ⟨hsym w1 w2 hadj_w, hsym v2 w1 h2w1⟩).elim
    · exact (hno1 (hsym v2 w2 h2w2)).elim
  · rcases hv2_hit with rfl | rfl | h2w1 | h2w2
    · exact (hno1 h1w1).elim
    · exact (hno2 w1 ⟨h1w1, hadj_w⟩).elim
    · exact (hno2 w1 ⟨h1w1, hsym v2 w1 h2w1⟩).elim
    · exact ⟨w1, w2, h1w1, hadj_w, hsym v2 w2 h2w2⟩
  · rcases hv2_hit with rfl | rfl | h2w1 | h2w2
    · exact (hno2 w2 ⟨h1w2, hsym w1 w2 hadj_w⟩).elim
    · exact (hno1 h1w2).elim
    · exact ⟨w2, w1, h1w2, hsym w1 w2 hadj_w, hsym v2 w1 h2w1⟩
    · exact (hno2 w2 ⟨h1w2, hsym v2 w2 h2w2⟩).elim

private def isDisjointLen3 (adj : Fin n → Fin n → Prop) (v1 v2 : Fin n)
    (M : Finset (Fin n × Fin n)) : Prop :=
  (∀ p ∈ M, adj v1 p.2 ∧ adj p.2 p.1 ∧ adj p.1 v2) ∧
  (∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2)

private lemma mu_lower_bound_paths_left (adj : Fin n → Fin n → Prop) [DecidableRel adj]
    (hirr : ∀ i, ¬ adj i i) (hsym : ∀ i j, adj i j → adj j i)
    (v1 v2 : Fin n) (hno1 : ¬ adj v1 v2) (hno2 : ∀ z, ¬ (adj v1 z ∧ adj z v2))
    (M : Finset (Fin n × Fin n)) (hM : isDisjointLen3 adj v1 v2 M)
    (u0 w0 : Fin n) (hp0 : (u0, w0) ∈ M)
    (A0 : Finset (Fin n)) (hA0_nb1 : ∀ z ∈ A0, adj v1 z)
    (hA0_nbu : ∀ z ∈ A0, adj z u0)
    (hA0_disj : ∀ z ∈ A0, ∀ p ∈ M, z ≠ p.2)
    (x : Fin n → ℝ) :
    (((M.card : ℝ) - 1) / 3 + ((A0.card : ℝ) + 1) / ((A0.card : ℝ) + 3)) * (x v1 - x v2) ^ 2 ≤
      (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, if adj i j then (x i - x j) ^ 2 else 0 := by
  have hS1S2_disj : ∀ p ∈ M, ∀ q ∈ M, p.1 ≠ q.2 := by
    intro p hp q hq heq
    exact hno2 p.1 ⟨heq ▸ (hM.1 q hq).1, (hM.1 p hp).2.2⟩
  have hA0_ne_v1 : ∀ z ∈ A0, z ≠ v1 := fun z hz h => hirr v1 (h ▸ hA0_nb1 z hz)
  have hA0_ne_v2 : ∀ z ∈ A0, z ≠ v2 := fun z hz h => hno1 (h ▸ hA0_nb1 z hz)
  have hA0_disj_S1 : ∀ z ∈ A0, ∀ p ∈ M, z ≠ p.1 := fun z hz p hp h =>
    hno2 z ⟨hA0_nb1 z hz, h ▸ (hM.1 p hp).2.2⟩
  have hw0_not_A0 : w0 ∉ A0 := fun h => hA0_disj w0 h (u0, w0) hp0 rfl
  have hv1_ne_S1 : ∀ p ∈ M, v1 ≠ p.1 := fun p hp h => hno1 (h ▸ (hM.1 p hp).2.2)
  have hv1_ne_S2 : ∀ p ∈ M, v1 ≠ p.2 := fun p hp h => hirr v1 (h ▸ (hM.1 p hp).1)
  have hv2_ne_S1 : ∀ p ∈ M, v2 ≠ p.1 := fun p hp h => hirr v2 (h ▸ (hM.1 p hp).2.2)
  have hv2_ne_S2 : ∀ p ∈ M, v2 ≠ p.2 := fun p hp h => hno1 (h ▸ (hM.1 p hp).1)
  set M' := M.erase (u0, w0)
  set Z := insert w0 A0
  have hZ_card : Z.card = A0.card + 1 := Finset.card_insert_of_notMem hw0_not_A0
  have hM'_card : (M'.card : ℝ) = (M.card : ℝ) - 1 := by
    have h1 : M'.card + 1 = M.card := Finset.card_erase_add_one hp0
    have : (M'.card : ℝ) + 1 = (M.card : ℝ) := by exact_mod_cast h1
    linarith
  set f : Fin n × Fin n → ℝ := fun e => (x e.1 - x e.2) ^ 2
  set E1 : Finset (Fin n × Fin n) :=
    M'.biUnion fun p => {(v1, p.2), (p.2, v1), (p.2, p.1), (p.1, p.2), (p.1, v2), (v2, p.1)}
  set E2 : Finset (Fin n × Fin n) :=
    Z.biUnion fun z => {(v1, z), (z, v1), (z, u0), (u0, z)}
  set E3 : Finset (Fin n × Fin n) := {(u0, v2), (v2, u0)}
  have hE1_adj : ∀ e ∈ E1, adj e.1 e.2 := by
    intro e he
    rcases Finset.mem_biUnion.mp he with ⟨p, hp, hpe⟩
    have hpM := Finset.mem_of_mem_erase hp
    have ⟨h1, h2, h3⟩ := hM.1 p hpM
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpe
    rcases hpe with rfl | rfl | rfl | rfl | rfl | rfl
    · exact h1
    · exact hsym _ _ h1
    · exact h2
    · exact hsym _ _ h2
    · exact h3
    · exact hsym _ _ h3
  have hE2_adj : ∀ e ∈ E2, adj e.1 e.2 := by
    intro e he
    rcases Finset.mem_biUnion.mp he with ⟨z, hz, hze⟩
    have hz1 : adj v1 z ∧ adj z u0 := by
      rcases Finset.mem_insert.mp hz with rfl | hzA
      · exact ⟨(hM.1 _ hp0).1, (hM.1 _ hp0).2.1⟩
      · exact ⟨hA0_nb1 z hzA, hA0_nbu z hzA⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hze
    rcases hze with rfl | rfl | rfl | rfl
    · exact hz1.1
    · exact hsym _ _ hz1.1
    · exact hz1.2
    · exact hsym _ _ hz1.2
  have hE3_adj : ∀ e ∈ E3, adj e.1 e.2 := by
    intro e he
    simp only [E3, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact (hM.1 _ hp0).2.2
    · exact hsym _ _ (hM.1 _ hp0).2.2
  have hZ_ne_M' : ∀ z ∈ Z, ∀ p ∈ M', z ≠ p.1 ∧ z ≠ p.2 := by
    intro z hz p hp
    have hpM := Finset.mem_of_mem_erase hp
    have hpne : p ≠ (u0, w0) := Finset.ne_of_mem_erase hp
    rcases Finset.mem_insert.mp hz with hz_eq | hzA
    · rw [hz_eq]; exact ⟨Ne.symm (hS1S2_disj p hpM (u0, w0) hp0), Ne.symm (hM.2 p hpM (u0, w0) hp0 hpne).2⟩
    · exact ⟨hA0_disj_S1 z hzA p hpM, hA0_disj z hzA p hpM⟩
  have hZ_ne_u0 : ∀ z ∈ Z, z ≠ u0 := by
    intro z hz
    rcases Finset.mem_insert.mp hz with hz_eq | hzA
    · rw [hz_eq]; exact Ne.symm (hS1S2_disj (u0, w0) hp0 (u0, w0) hp0)
    · exact hA0_disj_S1 z hzA (u0, w0) hp0
  have hZ_ne_v1v2 : ∀ z ∈ Z, z ≠ v1 ∧ z ≠ v2 := by
    intro z hz
    rcases Finset.mem_insert.mp hz with hz_eq | hzA
    · rw [hz_eq]; exact ⟨Ne.symm (hv1_ne_S2 _ hp0), Ne.symm (hv2_ne_S2 _ hp0)⟩
    · exact ⟨hA0_ne_v1 z hzA, hA0_ne_v2 z hzA⟩
  have hdisj12 : Disjoint E1 E2 := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    rcases Finset.mem_biUnion.mp he1 with ⟨p, hp, hpe⟩
    rcases Finset.mem_biUnion.mp he2 with ⟨z, hz, hze⟩
    have hpM := Finset.mem_of_mem_erase hp
    have hpne : p ≠ (u0, w0) := Finset.ne_of_mem_erase hp
    have hpu0 : p.1 ≠ u0 := (hM.2 p hpM (u0, w0) hp0 hpne).1
    have ⟨hz1, hz2⟩ := hZ_ne_M' z hz p hp
    have ⟨hzv1, hzv2⟩ := hZ_ne_v1v2 z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpe hze
    rcases hpe with h | h | h | h | h | h <;>
    rcases hze with h' | h' | h' | h' <;>
    (have heq' := h.symm.trans h'; simp only [Prod.mk.injEq] at heq'; obtain ⟨h1, h2⟩ := heq') <;>
    first
    | exact hz2 h2.symm
    | exact hz2 h1.symm
    | exact hz1 h2.symm
    | exact hz1 h1.symm
    | exact hzv1 h1.symm
    | exact hzv1 h2.symm
    | exact hzv2 h1.symm
    | exact hzv2 h2.symm
    | exact hpu0 h1
    | exact hpu0 h2
    | exact hv1_ne_S1 (u0, w0) hp0 h1
    | exact hv1_ne_S1 (u0, w0) hp0 h2
    | exact hv2_ne_S1 (u0, w0) hp0 h1
    | exact hv2_ne_S1 (u0, w0) hp0 h2
    | exact hv1_ne_S2 p hpM h1.symm
    | exact hv1_ne_S2 p hpM h2.symm
    | exact hv1_ne_S1 p hpM h1.symm
    | exact hv1_ne_S1 p hpM h2.symm
    | exact hS1S2_disj (u0, w0) hp0 p hpM h2.symm
    | exact hS1S2_disj (u0, w0) hp0 p hpM h1.symm
  have hdisj13 : Disjoint E1 E3 := by
    rw [Finset.disjoint_left]
    intro e he1 he3
    rcases Finset.mem_biUnion.mp he1 with ⟨p, hp, hpe⟩
    have hpM := Finset.mem_of_mem_erase hp
    have hpne : p ≠ (u0, w0) := Finset.ne_of_mem_erase hp
    have hpu0 : p.1 ≠ u0 := (hM.2 p hpM (u0, w0) hp0 hpne).1
    simp only [E3, Finset.mem_insert, Finset.mem_singleton] at hpe he3
    rcases hpe with h | h | h | h | h | h <;>
    rcases he3 with h' | h' <;>
    (have heq' := h.symm.trans h'; simp only [Prod.mk.injEq] at heq'; obtain ⟨h1, h2⟩ := heq') <;>
    first
    | exact hpu0 h1
    | exact hpu0 h2
    | exact hv1_ne_S1 (u0, w0) hp0 h1
    | exact hv1_ne_S1 (u0, w0) hp0 h2
    | exact hv2_ne_S2 p hpM h2.symm
    | exact hv2_ne_S2 p hpM h1.symm
    | exact hS1S2_disj (u0, w0) hp0 p hpM h1.symm
    | exact hS1S2_disj (u0, w0) hp0 p hpM h2.symm
    | exact hv2_ne_S1 (u0, w0) hp0 h1.symm
    | exact hv2_ne_S1 (u0, w0) hp0 h2.symm
    | exact hv2_ne_S1 (u0, w0) hp0 h1
    | exact hv2_ne_S1 (u0, w0) hp0 h2
    | exact hv2_ne_S1 p hpM h1.symm
    | exact hv2_ne_S1 p hpM h2.symm
    | exact hv2_ne_S1 p hpM h1
    | exact hv2_ne_S1 p hpM h2
  have hdisj23 : Disjoint E2 E3 := by
    rw [Finset.disjoint_left]
    intro e he2 he3
    rcases Finset.mem_biUnion.mp he2 with ⟨z, hz, hze⟩
    have ⟨hzv1, hzv2⟩ := hZ_ne_v1v2 z hz
    have hzu0 := hZ_ne_u0 z hz
    simp only [E3, Finset.mem_insert, Finset.mem_singleton] at hze he3
    rcases hze with h | h | h | h <;>
    rcases he3 with h' | h' <;>
    (have heq' := h.symm.trans h'; simp only [Prod.mk.injEq] at heq'; obtain ⟨h1, h2⟩ := heq') <;>
    first
    | exact hzv2 h2
    | exact hzv2 h1
    | exact hzu0 h1
    | exact hzu0 h2
    | exact hv1_ne_S1 (u0, w0) hp0 h1
    | exact hv1_ne_S1 (u0, w0) hp0 h2
    | exact hv2_ne_S1 (u0, w0) hp0 h1.symm
    | exact hv2_ne_S1 (u0, w0) hp0 h2.symm
  have htot_le : (∑ e ∈ E1, f e) + (∑ e ∈ E2, f e) + (∑ e ∈ E3, f e) ≤
      ∑ i : Fin n, ∑ j : Fin n, if adj i j then (x i - x j) ^ 2 else 0 := by
    have hprod : (∑ i : Fin n, ∑ j : Fin n, if adj i j then (x i - x j) ^ 2 else 0) =
        ∑ e ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun e => adj e.1 e.2), f e := by
      rw [Finset.sum_filter, ← Finset.univ_product_univ, Finset.sum_product]
    rw [hprod, ← Finset.sum_union hdisj12, ← Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdisj13, hdisj23⟩)]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun e _ _ => sq_nonneg _)
    intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at he ⊢
    rcases he with (h | h) | h
    · exact hE1_adj e h
    · exact hE2_adj e h
    · exact hE3_adj e h
  have hE1_ge : 2 * ((M.card : ℝ) - 1) / 3 * (x v1 - x v2) ^ 2 ≤ ∑ e ∈ E1, f e := by
    rw [Finset.sum_biUnion]
    · have hterm : ∀ p ∈ M', (2 / 3 : ℝ) * (x v1 - x v2) ^ 2 ≤
          ∑ e ∈ ({(v1, p.2), (p.2, v1), (p.2, p.1), (p.1, p.2), (p.1, v2), (v2, p.1)} :
            Finset (Fin n × Fin n)), f e := by
        intro p hp
        have hpM := Finset.mem_of_mem_erase hp
        have h12 : p.1 ≠ p.2 := hS1S2_disj p hpM p hpM
        have hne1 : v1 ≠ p.2 := hv1_ne_S2 p hpM
        have hne2 : v1 ≠ p.1 := hv1_ne_S1 p hpM
        have hne3 : v2 ≠ p.2 := hv2_ne_S2 p hpM
        have hne4 : v2 ≠ p.1 := hv2_ne_S1 p hpM
        have hsum6 : (∑ e ∈ ({(v1, p.2), (p.2, v1), (p.2, p.1), (p.1, p.2), (p.1, v2), (v2, p.1)} :
            Finset (Fin n × Fin n)), f e) =
            2 * ((x v1 - x p.2) ^ 2 + (x p.2 - x p.1) ^ 2 + (x p.1 - x v2) ^ 2) := by
          rw [Finset.sum_insert (by intro hm; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm; rcases hm with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ <;> first | exact hne1 h | exact hne2 h | exact h12 h.symm),
              Finset.sum_insert (by intro hm; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm; rcases hm with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ <;> first | exact hne2 h | exact h12 h.symm | exact hne3 h.symm),
              Finset.sum_insert (by intro hm; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm; rcases hm with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> first | exact h12 h.symm | exact hne3 h.symm),
              Finset.sum_insert (by intro hm; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm; rcases hm with ⟨_, h⟩ | ⟨h, _⟩ <;> first | exact hne3 h.symm | exact hne4 h.symm),
              Finset.sum_insert (by intro hm; simp only [Finset.mem_singleton, Prod.mk.injEq] at hm; exact hne4 hm.1.symm),
              Finset.sum_singleton]
          simp only [f]
          ring
        rw [hsum6]
        nlinarith [sq_nonneg ((x v1 - x p.2) - (x p.2 - x p.1)),
          sq_nonneg ((x p.2 - x p.1) - (x p.1 - x v2)),
          sq_nonneg ((x v1 - x p.2) - (x p.1 - x v2))]
      calc 2 * ((M.card : ℝ) - 1) / 3 * (x v1 - x v2) ^ 2
          = ∑ _p ∈ M', (2 / 3 : ℝ) * (x v1 - x v2) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul, hM'_card]; ring
        _ ≤ _ := Finset.sum_le_sum hterm
    · intro p hp q hq hpq
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro e hep heq
      have hpM := Finset.mem_of_mem_erase hp
      have hqM := Finset.mem_of_mem_erase hq
      have ⟨h1, h2⟩ := hM.2 p hpM q hqM hpq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hep heq
      rcases hep with h | h | h | h | h | h <;>
      rcases heq with h' | h' | h' | h' | h' | h' <;>
      (have heq' := h.symm.trans h'; simp only [Prod.mk.injEq] at heq'; obtain ⟨ha, hb⟩ := heq') <;>
      first
      | exact h1 ha | exact h1 hb | exact h2 ha | exact h2 hb
      | exact hv1_ne_S2 q hqM ha | exact hv1_ne_S2 q hqM hb
      | exact hv1_ne_S1 q hqM ha | exact hv1_ne_S1 q hqM hb
      | exact hv2_ne_S2 q hqM ha | exact hv2_ne_S2 q hqM hb
      | exact hv2_ne_S1 q hqM ha | exact hv2_ne_S1 q hqM hb
      | exact hv1_ne_S2 p hpM ha.symm | exact hv1_ne_S2 p hpM hb.symm
      | exact hv1_ne_S1 p hpM ha.symm | exact hv1_ne_S1 p hpM hb.symm
      | exact hv2_ne_S2 p hpM ha.symm | exact hv2_ne_S2 p hpM hb.symm
      | exact hv2_ne_S1 p hpM ha.symm | exact hv2_ne_S1 p hpM hb.symm
      | exact hS1S2_disj p hpM q hqM ha | exact hS1S2_disj p hpM q hqM hb
      | exact hS1S2_disj q hqM p hpM ha.symm | exact hS1S2_disj q hqM p hpM hb.symm
  have hE2_ge : ((A0.card : ℝ) + 1) * (x v1 - x u0) ^ 2 ≤ ∑ e ∈ E2, f e := by
    rw [Finset.sum_biUnion]
    · have hterm : ∀ z ∈ Z, (x v1 - x u0) ^ 2 ≤
          ∑ e ∈ ({(v1, z), (z, v1), (z, u0), (u0, z)} : Finset (Fin n × Fin n)), f e := by
        intro z hz
        have hzu := hZ_ne_u0 z hz
        have hzv1 := (hZ_ne_v1v2 z hz).1
        have hv1u : v1 ≠ u0 := hv1_ne_S1 (u0, w0) hp0
        have hsum4 : (∑ e ∈ ({(v1, z), (z, v1), (z, u0), (u0, z)} : Finset (Fin n × Fin n)), f e) =
            2 * ((x v1 - x z) ^ 2 + (x z - x u0) ^ 2) := by
          rw [Finset.sum_insert (by intro hm; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm; rcases hm with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> first | exact hzv1 h.symm | exact hv1u h),
              Finset.sum_insert (by intro hm; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm; rcases hm with ⟨_, h⟩ | ⟨h, _⟩ <;> first | exact hv1u h | exact hzu h),
              Finset.sum_insert (by intro hm; simp only [Finset.mem_singleton, Prod.mk.injEq] at hm; exact hzu hm.1),
              Finset.sum_singleton]
          simp only [f]
          ring
        rw [hsum4]
        nlinarith [sq_nonneg ((x v1 - x z) - (x z - x u0))]
      calc ((A0.card : ℝ) + 1) * (x v1 - x u0) ^ 2
          = ∑ _z ∈ Z, (x v1 - x u0) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul, hZ_card]; push_cast; ring
        _ ≤ _ := Finset.sum_le_sum hterm
    · intro z1 hz1 z2 hz2 hz12
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro e he1 he2
      have h1u := hZ_ne_u0 z1 hz1
      have h2u := hZ_ne_u0 z2 hz2
      have h1v := (hZ_ne_v1v2 z1 hz1).1
      have h2v := (hZ_ne_v1v2 z2 hz2).1
      have hv1u : v1 ≠ u0 := hv1_ne_S1 (u0, w0) hp0
      simp only [Finset.mem_insert, Finset.mem_singleton] at he1 he2
      rcases he1 with h | h | h | h <;>
      rcases he2 with h' | h' | h' | h' <;>
      (have heq' := h.symm.trans h'; simp only [Prod.mk.injEq] at heq'; obtain ⟨ha, hb⟩ := heq') <;>
      first
      | exact hz12 ha | exact hz12 hb
      | exact h1u ha | exact h1u hb | exact h2u ha.symm | exact h2u hb.symm
      | exact h1v ha | exact h1v hb | exact h2v ha.symm | exact h2v hb.symm
      | exact hv1u ha | exact hv1u hb | exact hv1u ha.symm | exact hv1u hb.symm
  have hE3_eq : ∑ e ∈ E3, f e = 2 * (x u0 - x v2) ^ 2 := by
    have hne : u0 ≠ v2 := Ne.symm (hv2_ne_S1 (u0, w0) hp0)
    rw [Finset.sum_insert (by simp [hne, hne.symm]), Finset.sum_singleton]
    simp only [f]; ring
  have hcomb : 2 * (((A0.card : ℝ) + 1) / ((A0.card : ℝ) + 3)) * (x v1 - x v2) ^ 2 ≤
      ((A0.card : ℝ) + 1) * (x v1 - x u0) ^ 2 + 2 * (x u0 - x v2) ^ 2 := by
    have hpos : (0 : ℝ) < (A0.card : ℝ) + 3 := by positivity
    rw [mul_div_assoc', div_mul_eq_mul_div, div_le_iff₀ hpos]
    have hsq : 0 ≤ (((A0.card : ℝ) + 1) * (x v1 - x u0) - 2 * (x u0 - x v2)) ^ 2 := sq_nonneg _
    nlinarith
  linarith

private lemma star_sum_le (T : Finset (Fin n)) (r : Fin n) (y : Fin n → ℝ) :
    ∑ i ∈ T, ∑ j ∈ T, (y i - y j) ^ 2 ≤ 2 * (T.card : ℝ) * ∑ i ∈ T, (y r - y i) ^ 2 := by
  have hexp : ∀ i j : Fin n, (y i - y j) ^ 2 =
      (y r - y i) ^ 2 + (y r - y j) ^ 2 - 2 * ((y r - y i) * (y r - y j)) := fun i j => by ring
  have h0 : ∑ i ∈ T, ∑ j ∈ T, (y i - y j) ^ 2 =
      ∑ i ∈ T, ∑ j ∈ T, ((y r - y i) ^ 2 + (y r - y j) ^ 2 - 2 * ((y r - y i) * (y r - y j))) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hexp i j
  rw [h0]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  have hsq : 0 ≤ (∑ i ∈ T, (y r - y i)) ^ 2 := sq_nonneg _
  nlinarith

private lemma variance_reduction_single (S : Finset (Fin n)) (y : Fin n → ℝ) (t : ℝ)
    (m : ℝ) (hm : (S.card : ℝ) * m = ∑ i ∈ S, y i) :
    ∑ i ∈ S, (y i - t) ^ 2 = (∑ i ∈ S, (y i - m) ^ 2) + (S.card : ℝ) * (m - t) ^ 2 := by
  have h : ∀ i, (y i - t) ^ 2 = (y i - m) ^ 2 + (m - t) ^ 2 + 2 * (m - t) * (y i - m) := fun i => by ring
  have h0 : ∑ i ∈ S, (y i - m) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hm]; ring
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, h0]
  ring

private lemma sq_add3_le (u v w : ℝ) :
    (u + v + w) ^ 2 ≤ 4 * u ^ 2 + 2 * v ^ 2 + 4 * w ^ 2 := by
  have h : (4 * u ^ 2 + 2 * v ^ 2 + 4 * w ^ 2) - (u + v + w) ^ 2 =
      (v - u - w) ^ 2 + 2 * (u - w) ^ 2 := by ring
  have hp : 0 ≤ (v - u - w) ^ 2 + 2 * (u - w) ^ 2 := by positivity
  linarith

private lemma variance_reduction_pair (S T : Finset (Fin n)) (y : Fin n → ℝ)
    (mS mT : ℝ) (hmS : (S.card : ℝ) * mS = ∑ i ∈ S, y i) (hmT : (T.card : ℝ) * mT = ∑ j ∈ T, y j) :
    (S.card : ℝ) * (T.card : ℝ) * (mS - mT) ^ 2 +
      (T.card : ℝ) * (∑ i ∈ S, (y i - mS) ^ 2) +
      (S.card : ℝ) * (∑ j ∈ T, (y j - mT) ^ 2) =
      ∑ i ∈ S, ∑ j ∈ T, (y i - y j) ^ 2 := by
  have h1 : ∀ i ∈ S, ∑ j ∈ T, (y i - y j) ^ 2 =
      (∑ j ∈ T, (y j - mT) ^ 2) + (T.card : ℝ) * (mT - y i) ^ 2 := fun i _ => by
    have := variance_reduction_single T y (y i) mT hmT
    have hsym : ∀ j, (y i - y j) ^ 2 = (y j - y i) ^ 2 := fun j => by ring
    simp_rw [hsym]; exact this
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.mul_sum]
  have h2 : ∑ i ∈ S, (mT - y i) ^ 2 = (∑ i ∈ S, (y i - mS) ^ 2) + (S.card : ℝ) * (mS - mT) ^ 2 := by
    have hsym : ∀ i, (mT - y i) ^ 2 = (y i - mT) ^ 2 := fun i => by ring
    simp_rw [hsym]
    exact variance_reduction_single S y mT mS hmS
  rw [h2]; ring

set_option maxHeartbeats 600000 in
private lemma mubar_general_bound (adj : Fin n → Fin n → Prop) [DecidableRel adj]
    (hirr : ∀ i, ¬ adj i i) (hsym : ∀ i j, adj i j → adj j i)
    (v1 v2 : Fin n) (S1 S2 A B C : Finset (Fin n))
    (hpart : ∀ i : Fin n, i = v1 ∨ i = v2 ∨ i ∈ S1 ∨ i ∈ S2 ∨ i ∈ A ∨ i ∈ B ∨ i ∈ C)
    (hv12 : v1 ≠ v2)
    (hv1_not : v1 ∉ S1 ∧ v1 ∉ S2 ∧ v1 ∉ A ∧ v1 ∉ B ∧ v1 ∉ C)
    (hv2_not : v2 ∉ S1 ∧ v2 ∉ S2 ∧ v2 ∉ A ∧ v2 ∉ B ∧ v2 ∉ C)
    (hd12 : Disjoint S1 S2) (hd1A : Disjoint S1 A) (hd1B : Disjoint S1 B) (hd1C : Disjoint S1 C)
    (hd2A : Disjoint S2 A) (hd2B : Disjoint S2 B) (hd2C : Disjoint S2 C)
    (hdAB : Disjoint A B) (hdAC : Disjoint A C) (hdBC : Disjoint B C)
    (h12_c : complAdj adj v1 v2)
    (h1B_c : ∀ j ∈ B, complAdj adj v1 j)
    (h1C_c : ∀ j ∈ C, complAdj adj v1 j)
    (h1S1_c : ∀ j ∈ S1, complAdj adj v1 j)
    (h2A_c : ∀ j ∈ A, complAdj adj v2 j)
    (h2C_c : ∀ j ∈ C, complAdj adj v2 j)
    (h2S2_c : ∀ j ∈ S2, complAdj adj v2 j)
    (hAB_c : ∀ i ∈ A, ∀ j ∈ B, complAdj adj i j)
    (l : ℕ)
    (hl1 : ∀ i ∈ S1, (A.filter (adj i)).card ≤ l)
    (hl2 : ∀ i ∈ S2, (B.filter (adj i)).card ≤ l)
    (K : ℝ)
    (hK1 : 1 ≤ K)
    (hK_v1v2 : (B.card + C.card + S1.card + 2 : ℝ) + (3 / 2 : ℝ) * (A.card + S2.card : ℝ) +
        2 * ((S1.card : ℝ) * (S2.card : ℝ) + (S1.card : ℝ) * (min A.card l : ℝ) +
             (S2.card : ℝ) * (min B.card l : ℝ)) ≤ K)
    (hK_v1B : (B.card + C.card + S1.card + 2 : ℝ) +
        (if min B.card l > 0 then 4 * (S2.card : ℝ) else 0) ≤ K)
    (hK_v1S1 : (B.card + C.card + S1.card + 2 : ℝ) +
        4 * ((S2.card : ℝ) + (min A.card l : ℝ)) ≤ K)
    (hK_v2A : (A.card + C.card + S2.card + 1 : ℝ) + 3 +
        (if min A.card l > 0 then 4 * (S1.card : ℝ) else 0) ≤ K)
    (hK_v2S2 : (A.card + C.card + S2.card + 1 : ℝ) + 3 +
        4 * ((S1.card : ℝ) + (min B.card l : ℝ)) ≤ K)
    (y : Fin n → ℝ) :
    ∑ i : Fin n, ∑ j : Fin n, (y i - y j) ^ 2 ≤
      K * ∑ i : Fin n, ∑ j : Fin n, if complAdj adj i j then (y i - y j) ^ 2 else 0 := by
  set adj' := complAdj adj
  have hsym' := complAdj_symm adj hsym
  set H1 : Finset (Fin n) := {v1, v2} ∪ B ∪ C ∪ S1
  set H2 : Finset (Fin n) := {v2} ∪ A ∪ C ∪ S2
  have hd_v12_B : Disjoint ({v1, v2} : Finset (Fin n)) B := by
    simp [Finset.disjoint_left, hv1_not.2.2.2.1, hv2_not.2.2.2.1]
  have hd_v12B_C : Disjoint ({v1, v2} ∪ B) C := by
    rw [Finset.disjoint_left]; intro x hx hxC
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with (rfl | rfl) | hxB
    · exact hv1_not.2.2.2.2 hxC
    · exact hv2_not.2.2.2.2 hxC
    · exact Finset.disjoint_left.mp hdBC hxB hxC
  have hd_v12BC_S1 : Disjoint ({v1, v2} ∪ B ∪ C) S1 := by
    rw [Finset.disjoint_left]; intro x hx hxS1
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with ((rfl | rfl) | hxB) | hxC
    · exact hv1_not.1 hxS1
    · exact hv2_not.1 hxS1
    · exact Finset.disjoint_left.mp hd1B hxS1 hxB
    · exact Finset.disjoint_left.mp hd1C hxS1 hxC
  have hd_v2_A : Disjoint ({v2} : Finset (Fin n)) A := by simp [hv2_not.2.2.1]
  have hd_v2A_C : Disjoint ({v2} ∪ A) C := by
    rw [Finset.disjoint_left]; intro x hx hxC
    simp only [Finset.mem_union, Finset.mem_singleton] at hx
    rcases hx with rfl | hxA
    · exact hv2_not.2.2.2.2 hxC
    · exact Finset.disjoint_left.mp hdAC hxA hxC
  have hd_v2AC_S2 : Disjoint ({v2} ∪ A ∪ C) S2 := by
    rw [Finset.disjoint_left]; intro x hx hxS2
    simp only [Finset.mem_union, Finset.mem_singleton] at hx
    rcases hx with (rfl | hxA) | hxC
    · exact hv2_not.2.1 hxS2
    · exact Finset.disjoint_left.mp hd2A hxS2 hxA
    · exact Finset.disjoint_left.mp hd2C hxS2 hxC
  have hH1_card : (H1.card : ℝ) = (B.card + C.card + S1.card + 2 : ℝ) := by
    have hc : H1.card = 2 + B.card + C.card + S1.card := by
      simp only [H1, Finset.card_union_of_disjoint hd_v12BC_S1, Finset.card_union_of_disjoint hd_v12B_C,
        Finset.card_union_of_disjoint hd_v12_B, Finset.card_pair hv12]
    rw [hc]; push_cast; ring
  have hH2_card : (H2.card : ℝ) = (A.card + C.card + S2.card + 1 : ℝ) := by
    have hc : H2.card = 1 + A.card + C.card + S2.card := by
      simp only [H2, Finset.card_union_of_disjoint hd_v2AC_S2, Finset.card_union_of_disjoint hd_v2A_C,
        Finset.card_union_of_disjoint hd_v2_A, Finset.card_singleton]
    rw [hc]; push_cast; ring
  have hsum_H1 : ∀ (g : Fin n → ℝ), ∑ i ∈ H1, g i =
      g v1 + g v2 + (∑ i ∈ B, g i) + (∑ i ∈ C, g i) + (∑ i ∈ S1, g i) := fun g => by
    simp only [H1, Finset.sum_union hd_v12BC_S1, Finset.sum_union hd_v12B_C,
      Finset.sum_union hd_v12_B, Finset.sum_pair hv12]
  have hsum_H2 : ∀ (g : Fin n → ℝ), ∑ i ∈ H2, g i =
      g v2 + (∑ i ∈ A, g i) + (∑ i ∈ C, g i) + (∑ i ∈ S2, g i) := fun g => by
    simp only [H2, Finset.sum_union hd_v2AC_S2, Finset.sum_union hd_v2A_C,
      Finset.sum_union hd_v2_A, Finset.sum_singleton]
  have hsum_univ : ∀ (g : Fin n → ℝ), ∑ i : Fin n, g i =
      g v1 + g v2 + (∑ i ∈ S1, g i) + (∑ i ∈ S2, g i) +
      (∑ i ∈ A, g i) + (∑ i ∈ B, g i) + (∑ i ∈ C, g i) := by
    intro g
    have huniv : (Finset.univ : Finset (Fin n)) = {v1, v2} ∪ S1 ∪ S2 ∪ A ∪ B ∪ C := by
      ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, true_iff]
      rcases hpart i with rfl | rfl | h | h | h | h | h <;> tauto
    have d0 : Disjoint ({v1, v2} : Finset (Fin n)) S1 := by
      simp [Finset.disjoint_left, hv1_not.1, hv2_not.1]
    have d1 : Disjoint ({v1, v2} ∪ S1) S2 := by
      rw [Finset.disjoint_left]; intro x hx hx2
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with (rfl | rfl) | hx1
      · exact hv1_not.2.1 hx2
      · exact hv2_not.2.1 hx2
      · exact Finset.disjoint_left.mp hd12 hx1 hx2
    have d2 : Disjoint ({v1, v2} ∪ S1 ∪ S2) A := by
      rw [Finset.disjoint_left]; intro x hx hxA
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with ((rfl | rfl) | hx1) | hx2
      · exact hv1_not.2.2.1 hxA
      · exact hv2_not.2.2.1 hxA
      · exact Finset.disjoint_left.mp hd1A hx1 hxA
      · exact Finset.disjoint_left.mp hd2A hx2 hxA
    have d3 : Disjoint ({v1, v2} ∪ S1 ∪ S2 ∪ A) B := by
      rw [Finset.disjoint_left]; intro x hx hxB
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with (((rfl | rfl) | hx1) | hx2) | hxA
      · exact hv1_not.2.2.2.1 hxB
      · exact hv2_not.2.2.2.1 hxB
      · exact Finset.disjoint_left.mp hd1B hx1 hxB
      · exact Finset.disjoint_left.mp hd2B hx2 hxB
      · exact Finset.disjoint_left.mp hdAB hxA hxB
    have d4 : Disjoint ({v1, v2} ∪ S1 ∪ S2 ∪ A ∪ B) C := by
      rw [Finset.disjoint_left]; intro x hx hxC
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with ((((rfl | rfl) | hx1) | hx2) | hxA) | hxB
      · exact hv1_not.2.2.2.2 hxC
      · exact hv2_not.2.2.2.2 hxC
      · exact Finset.disjoint_left.mp hd1C hx1 hxC
      · exact Finset.disjoint_left.mp hd2C hx2 hxC
      · exact Finset.disjoint_left.mp hdAC hxA hxC
      · exact Finset.disjoint_left.mp hdBC hxB hxC
    rw [huniv, Finset.sum_union d4, Finset.sum_union d3, Finset.sum_union d2,
      Finset.sum_union d1, Finset.sum_union d0, Finset.sum_pair hv12]
  have hsym_sq : ∀ (X Y : Finset (Fin n)),
      (∑ i ∈ X, ∑ j ∈ Y, (y i - y j) ^ 2) = ∑ j ∈ Y, ∑ i ∈ X, (y j - y i) ^ 2 := fun X Y => by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have hsym_pt : ∀ (r : Fin n) (X : Finset (Fin n)),
      (∑ i ∈ X, (y i - y r) ^ 2) = ∑ i ∈ X, (y r - y i) ^ 2 := fun r X =>
    Finset.sum_congr rfl fun i _ => by ring
  have hcover : ∑ i : Fin n, ∑ j : Fin n, (y i - y j) ^ 2 ≤
      (∑ i ∈ H1, ∑ j ∈ H1, (y i - y j) ^ 2) +
      (∑ i ∈ H2, ∑ j ∈ H2, (y i - y j) ^ 2) +
      2 * (∑ j ∈ A ∪ S2, (y v1 - y j) ^ 2) +
      2 * (∑ i ∈ S1, ∑ j ∈ S2, (y i - y j) ^ 2) +
      2 * (∑ i ∈ S1, ∑ j ∈ A, if adj i j then (y i - y j) ^ 2 else 0) +
      2 * (∑ i ∈ S2, ∑ j ∈ B, if adj i j then (y i - y j) ^ 2 else 0) +
      2 * (∑ i ∈ S1, ∑ j ∈ A, if adj' i j then (y i - y j) ^ 2 else 0) +
      2 * (∑ i ∈ S2, ∑ j ∈ B, if adj' i j then (y i - y j) ^ 2 else 0) +
      2 * (∑ i ∈ A, ∑ j ∈ B, (y i - y j) ^ 2) := by
    have hsplit_S1A : (∑ i ∈ S1, ∑ j ∈ A, (y i - y j) ^ 2) =
        (∑ i ∈ S1, ∑ j ∈ A, if adj i j then (y i - y j) ^ 2 else 0) +
        (∑ i ∈ S1, ∑ j ∈ A, if adj' i j then (y i - y j) ^ 2 else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hne : i ≠ j := fun h => Finset.disjoint_left.mp hd1A hi (h ▸ hj)
      by_cases ha : adj i j <;> simp [adj', complAdj, hne, ha]
    have hsplit_S2B : (∑ i ∈ S2, ∑ j ∈ B, (y i - y j) ^ 2) =
        (∑ i ∈ S2, ∑ j ∈ B, if adj i j then (y i - y j) ^ 2 else 0) +
        (∑ i ∈ S2, ∑ j ∈ B, if adj' i j then (y i - y j) ^ 2 else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hne : i ≠ j := fun h => Finset.disjoint_left.mp hd2B hi (h ▸ hj)
      by_cases ha : adj i j <;> simp [adj', complAdj, hne, ha]
    have hAS2 : ∑ j ∈ A ∪ S2, (y v1 - y j) ^ 2 =
        (∑ j ∈ A, (y v1 - y j) ^ 2) + (∑ j ∈ S2, (y v1 - y j) ^ 2) :=
      Finset.sum_union hd2A.symm
    rw [hsum_univ]; simp_rw [hsum_univ]
    rw [hsum_H1]; simp_rw [hsum_H1]
    rw [hsum_H2]; simp_rw [hsum_H2]
    simp only [Finset.sum_add_distrib]
    rw [hAS2, hsym_pt v1 A, hsym_pt v1 S2, hsym_sq S2 S1, hsym_sq A S1, hsym_sq B S2, hsym_sq B A]
    have hnn_v2C : 0 ≤ ∑ j ∈ C, (y v2 - y j) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hnn_Cv2 : 0 ≤ ∑ i ∈ C, (y i - y v2) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hnn_CC : 0 ≤ ∑ i ∈ C, ∑ j ∈ C, (y i - y j) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith [sq_nonneg (y v2 - y v2), hsplit_S1A, hsplit_S2B]
  -- Now bound each term on the RHS of hcover
  have b_H1 : ∑ i ∈ H1, ∑ j ∈ H1, (y i - y j) ^ 2 ≤
      2 * (B.card + C.card + S1.card + 2 : ℝ) *
        ((y v1 - y v2) ^ 2 + (∑ j ∈ B, (y v1 - y j) ^ 2) +
         (∑ j ∈ C, (y v1 - y j) ^ 2) + (∑ j ∈ S1, (y v1 - y j) ^ 2)) := by
    have h1 := star_sum_le H1 v1 y
    have h2 := hsum_H1 (fun i => (y v1 - y i) ^ 2)
    have hz : (y v1 - y v1) ^ 2 = 0 := by ring
    rw [hz, zero_add] at h2
    rw [hH1_card, h2] at h1
    exact h1
  have b_H2 : ∑ i ∈ H2, ∑ j ∈ H2, (y i - y j) ^ 2 ≤
      2 * (A.card + C.card + S2.card + 1 : ℝ) *
        ((∑ j ∈ A, (y v2 - y j) ^ 2) + (∑ j ∈ C, (y v2 - y j) ^ 2) +
         (∑ j ∈ S2, (y v2 - y j) ^ 2)) := by
    have h1 := star_sum_le H2 v2 y
    have h2 := hsum_H2 (fun i => (y v2 - y i) ^ 2)
    have hz : (y v2 - y v2) ^ 2 = 0 := by ring
    rw [hz, zero_add] at h2
    rw [hH2_card, h2] at h1
    exact h1
  have b_v1AS2 : ∑ j ∈ A ∪ S2, (y v1 - y j) ^ 2 ≤
      (3 / 2 : ℝ) * (A.card + S2.card : ℝ) * (y v1 - y v2) ^ 2 +
      3 * (∑ j ∈ A, (y v2 - y j) ^ 2) + 3 * (∑ j ∈ S2, (y v2 - y j) ^ 2) := by
    have hpt : ∀ j ∈ A ∪ S2, (y v1 - y j) ^ 2 ≤
        (3 / 2 : ℝ) * (y v1 - y v2) ^ 2 + 3 * (y v2 - y j) ^ 2 := fun j _ => by
      nlinarith [sq_nonneg ((y v1 - y v2) - 2 * (y v2 - y j))]
    calc ∑ j ∈ A ∪ S2, (y v1 - y j) ^ 2
        ≤ ∑ j ∈ A ∪ S2, ((3 / 2 : ℝ) * (y v1 - y v2) ^ 2 + 3 * (y v2 - y j) ^ 2) :=
          Finset.sum_le_sum hpt
      _ = ((A ∪ S2).card : ℝ) * ((3 / 2 : ℝ) * (y v1 - y v2) ^ 2) +
          3 * ∑ j ∈ A ∪ S2, (y v2 - y j) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      _ = (3 / 2 : ℝ) * (A.card + S2.card : ℝ) * (y v1 - y v2) ^ 2 +
          3 * (∑ j ∈ A, (y v2 - y j) ^ 2) + 3 * (∑ j ∈ S2, (y v2 - y j) ^ 2) := by
          rw [Finset.card_union_of_disjoint hd2A.symm, Finset.sum_union hd2A.symm]; push_cast; ring
  have b_S1S2 : ∑ i ∈ S1, ∑ j ∈ S2, (y i - y j) ^ 2 ≤
      4 * (S2.card : ℝ) * (∑ i ∈ S1, (y v1 - y i) ^ 2) +
      2 * (S1.card : ℝ) * (S2.card : ℝ) * (y v1 - y v2) ^ 2 +
      4 * (S1.card : ℝ) * (∑ j ∈ S2, (y v2 - y j) ^ 2) := by
    have hpt : ∀ i ∈ S1, ∀ j ∈ S2, (y i - y j) ^ 2 ≤
        4 * (y v1 - y i) ^ 2 + 2 * (y v1 - y v2) ^ 2 + 4 * (y v2 - y j) ^ 2 := fun i _ j _ => by
      have h := sq_add3_le (y i - y v1) (y v1 - y v2) (y v2 - y j)
      have heq1 : y i - y v1 + (y v1 - y v2) + (y v2 - y j) = y i - y j := by ring
      have heq2 : (y i - y v1) ^ 2 = (y v1 - y i) ^ 2 := by ring
      rw [heq1, heq2] at h; exact h
    calc ∑ i ∈ S1, ∑ j ∈ S2, (y i - y j) ^ 2
        ≤ ∑ i ∈ S1, ∑ j ∈ S2, (4 * (y v1 - y i) ^ 2 + 2 * (y v1 - y v2) ^ 2 + 4 * (y v2 - y j) ^ 2) :=
          Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hpt i hi j hj
      _ = _ := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
            ← Finset.mul_sum, ← Finset.sum_mul]
          ring
  have b_S1A : ∑ i ∈ S1, ∑ j ∈ A, (if adj i j then (y i - y j) ^ 2 else 0) ≤
      4 * (min A.card l : ℝ) * (∑ i ∈ S1, (y v1 - y i) ^ 2) +
      2 * (S1.card : ℝ) * (min A.card l : ℝ) * (y v1 - y v2) ^ 2 +
      4 * (if min A.card l > 0 then (S1.card : ℝ) else 0) * (∑ j ∈ A, (y v2 - y j) ^ 2) := by
    by_cases h0 : min A.card l = 0
    · have hzero : ∀ i ∈ S1, ∀ j ∈ A, ¬ adj i j := by
        intro i hi j hj hadj
        have hpos : 0 < (A.filter (adj i)).card :=
          Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, hadj⟩⟩
        have hle1 : (A.filter (adj i)).card ≤ A.card := Finset.card_filter_le A (adj i)
        have hle2 : (A.filter (adj i)).card ≤ l := hl1 i hi
        omega
      have hlhs : ∑ i ∈ S1, ∑ j ∈ A, (if adj i j then (y i - y j) ^ 2 else 0) = 0 :=
        Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => by simp [hzero i hi j hj]
      have h0' : min (A.card : ℝ) (l : ℝ) = 0 := by rw [← Nat.cast_min, h0]; norm_num
      rw [hlhs, h0', h0]; simp
    · have hpos : min A.card l > 0 := Nat.pos_of_ne_zero h0
      simp only [hpos, ↓reduceIte]
      have h1 : ∑ i ∈ S1, ∑ j ∈ A, (if adj i j then (y i - y j) ^ 2 else 0) ≤
          (∑ i ∈ S1, ((A.filter (adj i)).card : ℝ) * (4 * (y v1 - y i) ^ 2 + 2 * (y v1 - y v2) ^ 2)) +
          4 * (S1.card : ℝ) * (∑ j ∈ A, (y v2 - y j) ^ 2) := by
        calc ∑ i ∈ S1, ∑ j ∈ A, (if adj i j then (y i - y j) ^ 2 else 0)
            ≤ ∑ i ∈ S1, ∑ j ∈ A,
                ((if adj i j then (4 * (y v1 - y i) ^ 2 + 2 * (y v1 - y v2) ^ 2) else 0) +
                 4 * (y v2 - y j) ^ 2) := by
              refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
              split_ifs
              · have h := sq_add3_le (y i - y v1) (y v1 - y v2) (y v2 - y j)
                have heq1 : y i - y v1 + (y v1 - y v2) + (y v2 - y j) = y i - y j := by ring
                have heq2 : (y i - y v1) ^ 2 = (y v1 - y i) ^ 2 := by ring
                rw [heq1, heq2] at h; linarith
              · positivity
          _ = (∑ i ∈ S1, ∑ j ∈ A, if adj i j then (4 * (y v1 - y i) ^ 2 + 2 * (y v1 - y v2) ^ 2) else 0) +
              (∑ i ∈ S1, ∑ j ∈ A, 4 * (y v2 - y j) ^ 2) := by
              simp only [Finset.sum_add_distrib]
          _ = _ := by
              congr 1
              · refine Finset.sum_congr rfl fun i _ => ?_
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
              · rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]; ring
      have h2 : ∑ i ∈ S1, ((A.filter (adj i)).card : ℝ) * (4 * (y v1 - y i) ^ 2 + 2 * (y v1 - y v2) ^ 2) ≤
          ∑ i ∈ S1, (min A.card l : ℝ) * (4 * (y v1 - y i) ^ 2 + 2 * (y v1 - y v2) ^ 2) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hle : ((A.filter (adj i)).card : ℝ) ≤ (min A.card l : ℝ) := by
          exact_mod_cast le_min (Finset.card_filter_le A (adj i)) (hl1 i hi)
        exact mul_le_mul_of_nonneg_right hle (by positivity)
      have h3 : (∑ i ∈ S1, (min A.card l : ℝ) * (4 * (y v1 - y i) ^ 2 + 2 * (y v1 - y v2) ^ 2)) =
          4 * (min A.card l : ℝ) * (∑ i ∈ S1, (y v1 - y i) ^ 2) +
          2 * (S1.card : ℝ) * (min A.card l : ℝ) * (y v1 - y v2) ^ 2 := by
        simp only [mul_add, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
          ← Finset.mul_sum]
        ring
      linarith
  have b_S2B : ∑ i ∈ S2, ∑ j ∈ B, (if adj i j then (y i - y j) ^ 2 else 0) ≤
      4 * (min B.card l : ℝ) * (∑ i ∈ S2, (y v2 - y i) ^ 2) +
      2 * (S2.card : ℝ) * (min B.card l : ℝ) * (y v1 - y v2) ^ 2 +
      4 * (if min B.card l > 0 then (S2.card : ℝ) else 0) * (∑ j ∈ B, (y v1 - y j) ^ 2) := by
    by_cases h0 : min B.card l = 0
    · have hzero : ∀ i ∈ S2, ∀ j ∈ B, ¬ adj i j := by
        intro i hi j hj hadj
        have hpos : 0 < (B.filter (adj i)).card :=
          Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, hadj⟩⟩
        have hle1 : (B.filter (adj i)).card ≤ B.card := Finset.card_filter_le B (adj i)
        have hle2 : (B.filter (adj i)).card ≤ l := hl2 i hi
        omega
      have hlhs : ∑ i ∈ S2, ∑ j ∈ B, (if adj i j then (y i - y j) ^ 2 else 0) = 0 :=
        Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => by simp [hzero i hi j hj]
      have h0' : min (B.card : ℝ) (l : ℝ) = 0 := by rw [← Nat.cast_min, h0]; norm_num
      rw [hlhs, h0', h0]; simp
    · have hpos : min B.card l > 0 := Nat.pos_of_ne_zero h0
      simp only [hpos, ↓reduceIte]
      have h1 : ∑ i ∈ S2, ∑ j ∈ B, (if adj i j then (y i - y j) ^ 2 else 0) ≤
          (∑ i ∈ S2, ((B.filter (adj i)).card : ℝ) * (4 * (y v2 - y i) ^ 2 + 2 * (y v1 - y v2) ^ 2)) +
          4 * (S2.card : ℝ) * (∑ j ∈ B, (y v1 - y j) ^ 2) := by
        calc ∑ i ∈ S2, ∑ j ∈ B, (if adj i j then (y i - y j) ^ 2 else 0)
            ≤ ∑ i ∈ S2, ∑ j ∈ B,
                ((if adj i j then (4 * (y v2 - y i) ^ 2 + 2 * (y v1 - y v2) ^ 2) else 0) +
                 4 * (y v1 - y j) ^ 2) := by
              refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
              split_ifs
              · have h := sq_add3_le (y i - y v2) (y v2 - y v1) (y v1 - y j)
                have heq1 : y i - y v2 + (y v2 - y v1) + (y v1 - y j) = y i - y j := by ring
                have heq2 : (y i - y v2) ^ 2 = (y v2 - y i) ^ 2 := by ring
                have heq3 : (y v2 - y v1) ^ 2 = (y v1 - y v2) ^ 2 := by ring
                rw [heq1, heq2, heq3] at h; linarith
              · positivity
          _ = (∑ i ∈ S2, ∑ j ∈ B, if adj i j then (4 * (y v2 - y i) ^ 2 + 2 * (y v1 - y v2) ^ 2) else 0) +
              (∑ i ∈ S2, ∑ j ∈ B, 4 * (y v1 - y j) ^ 2) := by
              simp only [Finset.sum_add_distrib]
          _ = _ := by
              congr 1
              · refine Finset.sum_congr rfl fun i _ => ?_
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
              · rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]; ring
      have h2 : ∑ i ∈ S2, ((B.filter (adj i)).card : ℝ) * (4 * (y v2 - y i) ^ 2 + 2 * (y v1 - y v2) ^ 2) ≤
          ∑ i ∈ S2, (min B.card l : ℝ) * (4 * (y v2 - y i) ^ 2 + 2 * (y v1 - y v2) ^ 2) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hle : ((B.filter (adj i)).card : ℝ) ≤ (min B.card l : ℝ) := by
          exact_mod_cast le_min (Finset.card_filter_le B (adj i)) (hl2 i hi)
        exact mul_le_mul_of_nonneg_right hle (by positivity)
      have h3 : (∑ i ∈ S2, (min B.card l : ℝ) * (4 * (y v2 - y i) ^ 2 + 2 * (y v1 - y v2) ^ 2)) =
          4 * (min B.card l : ℝ) * (∑ i ∈ S2, (y v2 - y i) ^ 2) +
          2 * (S2.card : ℝ) * (min B.card l : ℝ) * (y v1 - y v2) ^ 2 := by
        simp only [mul_add, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
          ← Finset.mul_sum]
        ring
      linarith
  -- Now compare the sum of 10 disjoint edge groups in adj' with the total adj' sum
  have hdisj_edges :
      2 * (y v1 - y v2) ^ 2 +
      2 * (∑ j ∈ B, (y v1 - y j) ^ 2) +
      2 * (∑ j ∈ C, (y v1 - y j) ^ 2) +
      2 * (∑ j ∈ S1, (y v1 - y j) ^ 2) +
      2 * (∑ j ∈ A, (y v2 - y j) ^ 2) +
      2 * (∑ j ∈ C, (y v2 - y j) ^ 2) +
      2 * (∑ j ∈ S2, (y v2 - y j) ^ 2) +
      2 * (∑ i ∈ S1, ∑ j ∈ A, if adj' i j then (y i - y j) ^ 2 else 0) +
      2 * (∑ i ∈ S2, ∑ j ∈ B, if adj' i j then (y i - y j) ^ 2 else 0) +
      2 * (∑ i ∈ A, ∑ j ∈ B, (y i - y j) ^ 2) ≤
      ∑ i : Fin n, ∑ j : Fin n, if adj' i j then (y i - y j) ^ 2 else 0 := by
    let g : Fin n → Fin n → ℝ := fun i j => if adj' i j then (y i - y j) ^ 2 else 0
    have hgnn : ∀ i j, 0 ≤ g i j := fun i j => by simp only [g]; split_ifs <;> positivity
    have hgnn1 : ∀ (r : Fin n) (X : Finset (Fin n)), 0 ≤ ∑ j ∈ X, g r j :=
      fun r X => Finset.sum_nonneg fun j _ => hgnn r j
    have hgnn1' : ∀ (r : Fin n) (X : Finset (Fin n)), 0 ≤ ∑ i ∈ X, g i r :=
      fun r X => Finset.sum_nonneg fun i _ => hgnn i r
    have hgnn2 : ∀ (X Y : Finset (Fin n)), 0 ≤ ∑ i ∈ X, ∑ j ∈ Y, g i j :=
      fun X Y => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hgnn i j
    have hgsym : ∀ i j, g i j = g j i := fun i j => by
      simp only [g]
      by_cases h : adj' i j
      · rw [if_pos h, if_pos (hsym' _ _ h)]; ring
      · have h' : ¬ adj' j i := fun hji => h (hsym' _ _ hji)
        rw [if_neg h, if_neg h']
    have hgsym2 : ∀ (X Y : Finset (Fin n)), (∑ i ∈ X, ∑ j ∈ Y, g i j) = ∑ j ∈ Y, ∑ i ∈ X, g j i :=
      fun X Y => by rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => hgsym i j
    have heq_1 : ∀ (r : Fin n) (X : Finset (Fin n)), (∀ j ∈ X, adj' r j) →
        (∑ j ∈ X, g r j) = ∑ j ∈ X, (y r - y j) ^ 2 := fun r X h =>
      Finset.sum_congr rfl fun j hj => by simp [g, h j hj]
    have heq_1' : ∀ (r : Fin n) (X : Finset (Fin n)), (∀ j ∈ X, adj' r j) →
        (∑ i ∈ X, g i r) = ∑ j ∈ X, (y r - y j) ^ 2 := fun r X h =>
      Finset.sum_congr rfl fun j hj => by rw [hgsym j r]; simp [g, h j hj]
    have heq_AB : (∑ i ∈ A, ∑ j ∈ B, g i j) = ∑ i ∈ A, ∑ j ∈ B, (y i - y j) ^ 2 :=
      Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => by simp [g, hAB_c i hi j hj]
    have heq_BA : (∑ i ∈ B, ∑ j ∈ A, g i j) = ∑ i ∈ A, ∑ j ∈ B, (y i - y j) ^ 2 := by
      rw [hgsym2 B A, heq_AB]
    have heq_v12 : g v1 v2 = (y v1 - y v2) ^ 2 := by simp [g, h12_c]
    have heq_v21 : g v2 v1 = (y v1 - y v2) ^ 2 := by rw [hgsym v2 v1, heq_v12]
    change 2 * (y v1 - y v2) ^ 2 +
      2 * (∑ j ∈ B, (y v1 - y j) ^ 2) +
      2 * (∑ j ∈ C, (y v1 - y j) ^ 2) +
      2 * (∑ j ∈ S1, (y v1 - y j) ^ 2) +
      2 * (∑ j ∈ A, (y v2 - y j) ^ 2) +
      2 * (∑ j ∈ C, (y v2 - y j) ^ 2) +
      2 * (∑ j ∈ S2, (y v2 - y j) ^ 2) +
      2 * (∑ i ∈ S1, ∑ j ∈ A, g i j) +
      2 * (∑ i ∈ S2, ∑ j ∈ B, g i j) +
      2 * (∑ i ∈ A, ∑ j ∈ B, (y i - y j) ^ 2) ≤
      ∑ i : Fin n, ∑ j : Fin n, g i j
    rw [hsum_univ]; simp_rw [hsum_univ]
    simp only [Finset.sum_add_distrib]
    rw [heq_v12, heq_v21, heq_1 v1 B h1B_c, heq_1' v1 B h1B_c, heq_1 v1 C h1C_c, heq_1' v1 C h1C_c,
      heq_1 v1 S1 h1S1_c, heq_1' v1 S1 h1S1_c, heq_1 v2 A h2A_c, heq_1' v2 A h2A_c,
      heq_1 v2 C h2C_c, heq_1' v2 C h2C_c, heq_1 v2 S2 h2S2_c, heq_1' v2 S2 h2S2_c,
      heq_AB, heq_BA, hgsym2 A S1, hgsym2 B S2]
    linarith [hgnn v1 v1, hgnn v2 v2, hgnn1 v1 S2, hgnn1 v1 A, hgnn1 v2 S1, hgnn1 v2 B,
      hgnn1' v1 S2, hgnn1' v1 A, hgnn1' v2 S1, hgnn1' v2 B,
      hgnn2 S1 S1, hgnn2 S1 S2, hgnn2 S1 B, hgnn2 S1 C,
      hgnn2 S2 S1, hgnn2 S2 S2, hgnn2 S2 A, hgnn2 S2 C,
      hgnn2 A S2, hgnn2 A A, hgnn2 A C, hgnn2 B S1, hgnn2 B B, hgnn2 B C,
      hgnn2 C S1, hgnn2 C S2, hgnn2 C A, hgnn2 C B, hgnn2 C C]
  -- Combine all coefficient bounds
  have hK_v1C : (B.card + C.card + S1.card + 2 : ℝ) ≤ K := by
    have hnn : 0 ≤ (if min B.card l > 0 then 4 * (S2.card : ℝ) else 0) := by
      by_cases h : min B.card l > 0
      · rw [if_pos h]; exact mul_nonneg (by norm_num) (Nat.cast_nonneg _)
      · rw [if_neg h]
    linarith [hK_v1B, hnn]
  have hK_v2C : (A.card + C.card + S2.card + 1 : ℝ) ≤ K := by
    have hnn : 0 ≤ (if min A.card l > 0 then 4 * (S1.card : ℝ) else 0) := by
      by_cases h : min A.card l > 0
      · rw [if_pos h]; exact mul_nonneg (by norm_num) (Nat.cast_nonneg _)
      · rw [if_neg h]
    linarith [hK_v2A, hnn]
  have hK0 : 0 ≤ K := by linarith [hK1]
  have hn1 : 0 ≤ (y v1 - y v2) ^ 2 := sq_nonneg _
  have hn2 : 0 ≤ ∑ j ∈ B, (y v1 - y j) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hn3 : 0 ≤ ∑ j ∈ C, (y v1 - y j) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hn4 : 0 ≤ ∑ j ∈ S1, (y v1 - y j) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hn5 : 0 ≤ ∑ j ∈ A, (y v2 - y j) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hn6 : 0 ≤ ∑ j ∈ C, (y v2 - y j) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hn7 : 0 ≤ ∑ j ∈ S2, (y v2 - y j) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hn8 : 0 ≤ ∑ i ∈ S1, ∑ j ∈ A, if adj' i j then (y i - y j) ^ 2 else 0 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
  have hn9 : 0 ≤ ∑ i ∈ S2, ∑ j ∈ B, if adj' i j then (y i - y j) ^ 2 else 0 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
  have hn10 : 0 ≤ ∑ i ∈ A, ∑ j ∈ B, (y i - y j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have m1 := mul_le_mul_of_nonneg_right hK_v1v2 (show 0 ≤ 2 * (y v1 - y v2) ^ 2 by linarith)
  have m2 := mul_le_mul_of_nonneg_right hK_v1B (show 0 ≤ 2 * ∑ j ∈ B, (y v1 - y j) ^ 2 by linarith)
  have m3 := mul_le_mul_of_nonneg_right hK_v1C (show 0 ≤ 2 * ∑ j ∈ C, (y v1 - y j) ^ 2 by linarith)
  have m4 := mul_le_mul_of_nonneg_right hK_v1S1 (show 0 ≤ 2 * ∑ j ∈ S1, (y v1 - y j) ^ 2 by linarith)
  have m5 := mul_le_mul_of_nonneg_right hK_v2A (show 0 ≤ 2 * ∑ j ∈ A, (y v2 - y j) ^ 2 by linarith)
  have m6 := mul_le_mul_of_nonneg_right hK_v2C (show 0 ≤ 2 * ∑ j ∈ C, (y v2 - y j) ^ 2 by linarith)
  have m7 := mul_le_mul_of_nonneg_right hK_v2S2 (show 0 ≤ 2 * ∑ j ∈ S2, (y v2 - y j) ^ 2 by linarith)
  have m8 := mul_le_mul_of_nonneg_right hK1 (show 0 ≤ 2 * ∑ i ∈ S1, ∑ j ∈ A, if adj' i j then (y i - y j) ^ 2 else 0 by linarith)
  have m9 := mul_le_mul_of_nonneg_right hK1 (show 0 ≤ 2 * ∑ i ∈ S2, ∑ j ∈ B, if adj' i j then (y i - y j) ^ 2 else 0 by linarith)
  have m10 := mul_le_mul_of_nonneg_right hK1 (show 0 ≤ 2 * ∑ i ∈ A, ∑ j ∈ B, (y i - y j) ^ 2 by linarith)
  have md := mul_le_mul_of_nonneg_left hdisj_edges hK0
  have hring :
      2 * (B.card + C.card + S1.card + 2 : ℝ) *
        ((y v1 - y v2) ^ 2 + (∑ j ∈ B, (y v1 - y j) ^ 2) +
         (∑ j ∈ C, (y v1 - y j) ^ 2) + (∑ j ∈ S1, (y v1 - y j) ^ 2)) +
      2 * (A.card + C.card + S2.card + 1 : ℝ) *
        ((∑ j ∈ A, (y v2 - y j) ^ 2) + (∑ j ∈ C, (y v2 - y j) ^ 2) +
         (∑ j ∈ S2, (y v2 - y j) ^ 2)) +
      2 * ((3 / 2 : ℝ) * (A.card + S2.card : ℝ) * (y v1 - y v2) ^ 2 +
        3 * (∑ j ∈ A, (y v2 - y j) ^ 2) + 3 * (∑ j ∈ S2, (y v2 - y j) ^ 2)) +
      2 * (4 * (S2.card : ℝ) * (∑ i ∈ S1, (y v1 - y i) ^ 2) +
        2 * (S1.card : ℝ) * (S2.card : ℝ) * (y v1 - y v2) ^ 2 +
        4 * (S1.card : ℝ) * (∑ j ∈ S2, (y v2 - y j) ^ 2)) +
      2 * (4 * (min A.card l : ℝ) * (∑ i ∈ S1, (y v1 - y i) ^ 2) +
        2 * (S1.card : ℝ) * (min A.card l : ℝ) * (y v1 - y v2) ^ 2 +
        4 * (if min A.card l > 0 then (S1.card : ℝ) else 0) * (∑ j ∈ A, (y v2 - y j) ^ 2)) +
      2 * (4 * (min B.card l : ℝ) * (∑ i ∈ S2, (y v2 - y i) ^ 2) +
        2 * (S2.card : ℝ) * (min B.card l : ℝ) * (y v1 - y v2) ^ 2 +
        4 * (if min B.card l > 0 then (S2.card : ℝ) else 0) * (∑ j ∈ B, (y v1 - y j) ^ 2)) +
      2 * (∑ i ∈ S1, ∑ j ∈ A, if adj' i j then (y i - y j) ^ 2 else 0) +
      2 * (∑ i ∈ S2, ∑ j ∈ B, if adj' i j then (y i - y j) ^ 2 else 0) +
      2 * (∑ i ∈ A, ∑ j ∈ B, (y i - y j) ^ 2) =
      ((B.card + C.card + S1.card + 2 : ℝ) + (3 / 2 : ℝ) * (A.card + S2.card : ℝ) +
        2 * ((S1.card : ℝ) * (S2.card : ℝ) + (S1.card : ℝ) * (min A.card l : ℝ) +
             (S2.card : ℝ) * (min B.card l : ℝ))) * (2 * (y v1 - y v2) ^ 2) +
      ((B.card + C.card + S1.card + 2 : ℝ) +
        (if min B.card l > 0 then 4 * (S2.card : ℝ) else 0)) * (2 * ∑ j ∈ B, (y v1 - y j) ^ 2) +
      (B.card + C.card + S1.card + 2 : ℝ) * (2 * ∑ j ∈ C, (y v1 - y j) ^ 2) +
      ((B.card + C.card + S1.card + 2 : ℝ) +
        4 * ((S2.card : ℝ) + (min A.card l : ℝ))) * (2 * ∑ j ∈ S1, (y v1 - y j) ^ 2) +
      ((A.card + C.card + S2.card + 1 : ℝ) + 3 +
        (if min A.card l > 0 then 4 * (S1.card : ℝ) else 0)) * (2 * ∑ j ∈ A, (y v2 - y j) ^ 2) +
      (A.card + C.card + S2.card + 1 : ℝ) * (2 * ∑ j ∈ C, (y v2 - y j) ^ 2) +
      ((A.card + C.card + S2.card + 1 : ℝ) + 3 +
        4 * ((S1.card : ℝ) + (min B.card l : ℝ))) * (2 * ∑ j ∈ S2, (y v2 - y j) ^ 2) +
      1 * (2 * ∑ i ∈ S1, ∑ j ∈ A, if adj' i j then (y i - y j) ^ 2 else 0) +
      1 * (2 * ∑ i ∈ S2, ∑ j ∈ B, if adj' i j then (y i - y j) ^ 2 else 0) +
      1 * (2 * ∑ i ∈ A, ∑ j ∈ B, (y i - y j) ^ 2) := by
    have hif1 : 4 * (if min A.card l > 0 then (S1.card : ℝ) else 0) =
        (if min A.card l > 0 then 4 * (S1.card : ℝ) else 0) := by split_ifs <;> ring
    have hif2 : 4 * (if min B.card l > 0 then (S2.card : ℝ) else 0) =
        (if min B.card l > 0 then 4 * (S2.card : ℝ) else 0) := by split_ifs <;> ring
    rw [hif1, hif2]; ring
  have hmd_eq : K * (2 * (y v1 - y v2) ^ 2 +
      2 * (∑ j ∈ B, (y v1 - y j) ^ 2) +
      2 * (∑ j ∈ C, (y v1 - y j) ^ 2) +
      2 * (∑ j ∈ S1, (y v1 - y j) ^ 2) +
      2 * (∑ j ∈ A, (y v2 - y j) ^ 2) +
      2 * (∑ j ∈ C, (y v2 - y j) ^ 2) +
      2 * (∑ j ∈ S2, (y v2 - y j) ^ 2) +
      2 * (∑ i ∈ S1, ∑ j ∈ A, if adj' i j then (y i - y j) ^ 2 else 0) +
      2 * (∑ i ∈ S2, ∑ j ∈ B, if adj' i j then (y i - y j) ^ 2 else 0) +
      2 * (∑ i ∈ A, ∑ j ∈ B, (y i - y j) ^ 2)) =
      K * (2 * (y v1 - y v2) ^ 2) + K * (2 * ∑ j ∈ B, (y v1 - y j) ^ 2) +
      K * (2 * ∑ j ∈ C, (y v1 - y j) ^ 2) + K * (2 * ∑ j ∈ S1, (y v1 - y j) ^ 2) +
      K * (2 * ∑ j ∈ A, (y v2 - y j) ^ 2) + K * (2 * ∑ j ∈ C, (y v2 - y j) ^ 2) +
      K * (2 * ∑ j ∈ S2, (y v2 - y j) ^ 2) +
      K * (2 * ∑ i ∈ S1, ∑ j ∈ A, if adj' i j then (y i - y j) ^ 2 else 0) +
      K * (2 * ∑ i ∈ S2, ∑ j ∈ B, if adj' i j then (y i - y j) ^ 2 else 0) +
      K * (2 * ∑ i ∈ A, ∑ j ∈ B, (y i - y j) ^ 2) := by ring
  linarith [hcover, b_H1, b_H2, b_v1AS2, b_S1S2, b_S1A, b_S2B, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, md, hring, hmd_eq]

set_option maxHeartbeats 800000 in
private lemma mubar_s1_small_case (adj : Fin n → Fin n → Prop) [DecidableRel adj]
    (hsym : ∀ i j, adj i j → adj j i)
    (v1 v2 u v : Fin n) (A B C : Finset (Fin n))
    (hpart : ∀ i : Fin n, i = v1 ∨ i = v2 ∨ i = u ∨ i = v ∨ i ∈ A ∨ i ∈ B ∨ i ∈ C)
    (hv12 : v1 ≠ v2) (hv1u : v1 ≠ u) (hv1v : v1 ≠ v) (hv2u : v2 ≠ u) (hv2v : v2 ≠ v) (huv : u ≠ v)
    (hv1_not : v1 ∉ A ∧ v1 ∉ B ∧ v1 ∉ C)
    (hv2_not : v2 ∉ A ∧ v2 ∉ B ∧ v2 ∉ C)
    (hu_not : u ∉ A ∧ u ∉ B ∧ u ∉ C)
    (hv_not : v ∉ A ∧ v ∉ B ∧ v ∉ C)
    (hdAB : Disjoint A B) (hdAC : Disjoint A C) (hdBC : Disjoint B C)
    (h12_c : complAdj adj v1 v2) (h1u_c : complAdj adj v1 u) (h2v_c : complAdj adj v2 v)
    (h1B_c : ∀ j ∈ B, complAdj adj v1 j) (h1C_c : ∀ j ∈ C, complAdj adj v1 j)
    (h2A_c : ∀ j ∈ A, complAdj adj v2 j) (h2C_c : ∀ j ∈ C, complAdj adj v2 j)
    (hAB_c : ∀ i ∈ A, ∀ j ∈ B, complAdj adj i j)
    (l : ℕ)
    (hl1 : (A.filter (adj u)).card ≤ l)
    (hl2 : (B.filter (adj v)).card ≤ l)
    (hcase : (A.card, B.card, C.card, l) ∈
      ({(0, 0, 1, 0), (0, 1, 0, 0), (0, 1, 0, 1), (0, 0, 2, 0), (0, 1, 1, 0),
        (0, 1, 1, 1), (0, 2, 0, 1), (0, 2, 0, 2), (1, 1, 0, 0), (1, 1, 0, 1),
        (0, 0, 3, 0), (0, 1, 2, 0), (0, 1, 2, 1), (0, 2, 1, 2), (1, 1, 1, 0),
        (1, 1, 1, 1), (1, 2, 0, 2), (0, 0, 4, 0), (0, 0, 5, 0)} : Finset (ℕ × ℕ × ℕ × ℕ)))
    (y : Fin n → ℝ) (hy0 : ∑ i : Fin n, y i = 0) :
    (2 / ((l : ℝ) + 3)) * (∑ i : Fin n, y i ^ 2) ≤
      (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, if complAdj adj i j then (y i - y j) ^ 2 else 0 := by
  set adj' := complAdj adj
  have hsym' := complAdj_symm adj hsym
  -- Pad A_u = A.filter (adj u) up to A1 of size min A.card l, and B_v up to B1 of size min B.card l
  have hexA1 : ∃ A1 : Finset (Fin n), A.filter (adj u) ⊆ A1 ∧ A1 ⊆ A ∧ A1.card = min A.card l := by
    set Au := A.filter (adj u)
    have hsub : Au ⊆ A := Finset.filter_subset _ A
    have hle : Au.card ≤ min A.card l := le_min (Finset.card_le_card hsub) hl1
    have hdiff : min A.card l - Au.card ≤ (A \ Au).card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]; omega
    obtain ⟨E, hEsub, hEcard⟩ := Finset.exists_subset_card_eq hdiff
    refine ⟨Au ∪ E, Finset.subset_union_left, Finset.union_subset hsub (hEsub.trans Finset.sdiff_subset), ?_⟩
    have hdisj : Disjoint Au E := Disjoint.mono_right hEsub Finset.disjoint_sdiff
    rw [Finset.card_union_of_disjoint hdisj, hEcard]; omega
  have hexB1 : ∃ B1 : Finset (Fin n), B.filter (adj v) ⊆ B1 ∧ B1 ⊆ B ∧ B1.card = min B.card l := by
    set Bv := B.filter (adj v)
    have hsub : Bv ⊆ B := Finset.filter_subset _ B
    have hle : Bv.card ≤ min B.card l := le_min (Finset.card_le_card hsub) hl2
    have hdiff : min B.card l - Bv.card ≤ (B \ Bv).card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]; omega
    obtain ⟨E, hEsub, hEcard⟩ := Finset.exists_subset_card_eq hdiff
    refine ⟨Bv ∪ E, Finset.subset_union_left, Finset.union_subset hsub (hEsub.trans Finset.sdiff_subset), ?_⟩
    have hdisj : Disjoint Bv E := Disjoint.mono_right hEsub Finset.disjoint_sdiff
    rw [Finset.card_union_of_disjoint hdisj, hEcard]; omega
  obtain ⟨A1, hAu_sub, hA1_sub, hA1_card⟩ := hexA1
  obtain ⟨B1, hBv_sub, hB1_sub, hB1_card⟩ := hexB1
  set A2 := A \ A1
  set B2 := B \ B1
  have hA2_card : A2.card = A.card - min A.card l := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hA1_sub, hA1_card]
  have hB2_card : B2.card = B.card - min B.card l := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hB1_sub, hB1_card]
  have huA2_c : ∀ j ∈ A2, adj' u j := by
    intro j hj
    have hjA : j ∈ A := (Finset.mem_sdiff.mp hj).1
    have hj1 : j ∉ A1 := (Finset.mem_sdiff.mp hj).2
    have hne : u ≠ j := fun h => hu_not.1 (h ▸ hjA)
    have hna : ¬ adj u j := fun ha => hj1 (hAu_sub (Finset.mem_filter.mpr ⟨hjA, ha⟩))
    exact ⟨hne, hna⟩
  have hvB2_c : ∀ j ∈ B2, adj' v j := by
    intro j hj
    have hjB : j ∈ B := (Finset.mem_sdiff.mp hj).1
    have hj1 : j ∉ B1 := (Finset.mem_sdiff.mp hj).2
    have hne : v ≠ j := fun h => hv_not.2.1 (h ▸ hjB)
    have hna : ¬ adj v j := fun ha => hj1 (hBv_sub (Finset.mem_filter.mpr ⟨hjB, ha⟩))
    exact ⟨hne, hna⟩
  -- Define group means
  let mean (S : Finset (Fin n)) : ℝ := if S.card = 0 then 0 else (∑ i ∈ S, y i) / (S.card : ℝ)
  have hmean : ∀ S : Finset (Fin n), (S.card : ℝ) * mean S = ∑ i ∈ S, y i := by
    intro S; simp only [mean]
    split_ifs with h
    · simp [Finset.card_eq_zero.mp h]
    · have hne : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h
      field_simp [hne]
  set y1 := y v1; set y2 := y v2; set yu := y u; set yv := y v
  set yA1 := mean A1; set yA2 := mean A2; set yB1 := mean B1; set yB2 := mean B2; set yC := mean C
  set VA1 := ∑ i ∈ A1, (y i - yA1) ^ 2
  set VA2 := ∑ i ∈ A2, (y i - yA2) ^ 2
  set VB1 := ∑ i ∈ B1, (y i - yB1) ^ 2
  set VB2 := ∑ i ∈ B2, (y i - yB2) ^ 2
  set VC := ∑ i ∈ C, (y i - yC) ^ 2
  -- Partition Finset.univ into {v1}, {v2}, {u}, {v}, A1, A2, B1, B2, C
  have hdA12 : Disjoint A1 A2 := Finset.disjoint_sdiff
  have hdB12 : Disjoint B1 B2 := Finset.disjoint_sdiff
  have hAu_eq : A1 ∪ A2 = A := Finset.union_sdiff_of_subset hA1_sub
  have hBu_eq : B1 ∪ B2 = B := Finset.union_sdiff_of_subset hB1_sub
  have hsum_part : ∀ (g : Fin n → ℝ), ∑ i : Fin n, g i =
      g v1 + g v2 + g u + g v +
      (∑ i ∈ A1, g i) + (∑ i ∈ A2, g i) +
      (∑ i ∈ B1, g i) + (∑ i ∈ B2, g i) + (∑ i ∈ C, g i) := by
    intro g
    have huniv : (Finset.univ : Finset (Fin n)) =
        {v1, v2, u, v} ∪ A ∪ B ∪ C := by
      ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        true_iff]
      rcases hpart i with rfl | rfl | rfl | rfl | h | h | h <;> tauto
    have d1 : Disjoint ({v1, v2, u, v} : Finset (Fin n)) A := by
      simp [Finset.disjoint_left, hv1_not.1, hv2_not.1, hu_not.1, hv_not.1]
    have d2 : Disjoint ({v1, v2, u, v} ∪ A) B := by
      rw [Finset.disjoint_left]; intro x hx hxB
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with (rfl | rfl | rfl | rfl) | hxA
      · exact hv1_not.2.1 hxB
      · exact hv2_not.2.1 hxB
      · exact hu_not.2.1 hxB
      · exact hv_not.2.1 hxB
      · exact Finset.disjoint_left.mp hdAB hxA hxB
    have d3 : Disjoint ({v1, v2, u, v} ∪ A ∪ B) C := by
      rw [Finset.disjoint_left]; intro x hx hxC
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with ((rfl | rfl | rfl | rfl) | hxA) | hxB
      · exact hv1_not.2.2 hxC
      · exact hv2_not.2.2 hxC
      · exact hu_not.2.2 hxC
      · exact hv_not.2.2 hxC
      · exact Finset.disjoint_left.mp hdAC hxA hxC
      · exact Finset.disjoint_left.mp hdBC hxB hxC
    rw [huniv, Finset.sum_union d3, Finset.sum_union d2, Finset.sum_union d1]
    rw [← hAu_eq, Finset.sum_union hdA12, ← hBu_eq, Finset.sum_union hdB12]
    rw [Finset.sum_insert (by simp [hv12, hv1u, hv1v]),
      Finset.sum_insert (by simp [hv2u, hv2v]),
      Finset.sum_insert (by simp [huv]), Finset.sum_singleton]
    ring
  have hsum_y : y1 + y2 + yu + yv +
      (A1.card : ℝ) * yA1 + (A2.card : ℝ) * yA2 +
      (B1.card : ℝ) * yB1 + (B2.card : ℝ) * yB2 + (C.card : ℝ) * yC = 0 := by
    have := hsum_part y
    rw [hy0, ← hmean A1, ← hmean A2, ← hmean B1, ← hmean B2, ← hmean C] at this
    linarith
  have hsq_y : ∑ i : Fin n, y i ^ 2 =
      y1 ^ 2 + y2 ^ 2 + yu ^ 2 + yv ^ 2 +
      (A1.card : ℝ) * yA1 ^ 2 + (A2.card : ℝ) * yA2 ^ 2 +
      (B1.card : ℝ) * yB1 ^ 2 + (B2.card : ℝ) * yB2 ^ 2 + (C.card : ℝ) * yC ^ 2 +
      (VA1 + VA2 + VB1 + VB2 + VC) := by
    have h0 := hsum_part (fun i => y i ^ 2)
    have hs : ∀ S : Finset (Fin n), ∑ i ∈ S, y i ^ 2 =
        (∑ i ∈ S, (y i - mean S) ^ 2) + (S.card : ℝ) * (mean S) ^ 2 := fun S => by
      have := variance_reduction_single S y 0 (mean S) (hmean S)
      simpa using this
    rw [hs A1, hs A2, hs B1, hs B2, hs C] at h0
    linarith
  -- Lower bound the Laplacian quadratic form of adj' by the explicit edges of G3
  have hG3_le :
      (y1 - y2) ^ 2 + (y1 - yu) ^ 2 + (y2 - yv) ^ 2 +
      (∑ j ∈ B1, (y1 - y j) ^ 2) + (∑ j ∈ B2, (y1 - y j) ^ 2) + (∑ j ∈ C, (y1 - y j) ^ 2) +
      (∑ j ∈ A1, (y2 - y j) ^ 2) + (∑ j ∈ A2, (y2 - y j) ^ 2) + (∑ j ∈ C, (y2 - y j) ^ 2) +
      (∑ i ∈ A1, ∑ j ∈ B1, (y i - y j) ^ 2) + (∑ i ∈ A1, ∑ j ∈ B2, (y i - y j) ^ 2) +
      (∑ i ∈ A2, ∑ j ∈ B1, (y i - y j) ^ 2) + (∑ i ∈ A2, ∑ j ∈ B2, (y i - y j) ^ 2) +
      (∑ j ∈ A2, (yu - y j) ^ 2) + (∑ j ∈ B2, (yv - y j) ^ 2) ≤
      (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, if adj' i j then (y i - y j) ^ 2 else 0 := by
    let g : Fin n → Fin n → ℝ := fun i j => if adj' i j then (y i - y j) ^ 2 else 0
    have hgnn : ∀ i j, 0 ≤ g i j := fun i j => by simp only [g]; split_ifs <;> positivity
    have hgnn1 : ∀ (r : Fin n) (X : Finset (Fin n)), 0 ≤ ∑ j ∈ X, g r j :=
      fun r X => Finset.sum_nonneg fun j _ => hgnn r j
    have hgnn1' : ∀ (r : Fin n) (X : Finset (Fin n)), 0 ≤ ∑ i ∈ X, g i r :=
      fun r X => Finset.sum_nonneg fun i _ => hgnn i r
    have hgnn2 : ∀ (X Y : Finset (Fin n)), 0 ≤ ∑ i ∈ X, ∑ j ∈ Y, g i j :=
      fun X Y => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hgnn i j
    have hgsym : ∀ i j, g i j = g j i := fun i j => by
      simp only [g]
      by_cases h : adj' i j
      · rw [if_pos h, if_pos (hsym' _ _ h)]; ring
      · have h' : ¬ adj' j i := fun hji => h (hsym' _ _ hji)
        rw [if_neg h, if_neg h']
    have hgsym2 : ∀ (X Y : Finset (Fin n)), (∑ i ∈ X, ∑ j ∈ Y, g i j) = ∑ j ∈ Y, ∑ i ∈ X, g j i :=
      fun X Y => by rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => hgsym i j
    have heq_1 : ∀ (r : Fin n) (X : Finset (Fin n)), (∀ j ∈ X, adj' r j) →
        (∑ j ∈ X, g r j) = ∑ j ∈ X, (y r - y j) ^ 2 := fun r X h =>
      Finset.sum_congr rfl fun j hj => by simp [g, h j hj]
    have heq_1' : ∀ (r : Fin n) (X : Finset (Fin n)), (∀ j ∈ X, adj' r j) →
        (∑ i ∈ X, g i r) = ∑ j ∈ X, (y r - y j) ^ 2 := fun r X h =>
      Finset.sum_congr rfl fun j hj => by rw [hgsym j r]; simp [g, h j hj]
    have heq_2 : ∀ (X Y : Finset (Fin n)), (∀ i ∈ X, ∀ j ∈ Y, adj' i j) →
        (∑ i ∈ X, ∑ j ∈ Y, g i j) = ∑ i ∈ X, ∑ j ∈ Y, (y i - y j) ^ 2 := fun X Y h =>
      Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => by simp [g, h i hi j hj]
    have h1B1 : ∀ j ∈ B1, adj' v1 j := fun j hj => h1B_c j (hB1_sub hj)
    have h1B2 : ∀ j ∈ B2, adj' v1 j := fun j hj => h1B_c j (Finset.mem_sdiff.mp hj).1
    have h2A1 : ∀ j ∈ A1, adj' v2 j := fun j hj => h2A_c j (hA1_sub hj)
    have h2A2 : ∀ j ∈ A2, adj' v2 j := fun j hj => h2A_c j (Finset.mem_sdiff.mp hj).1
    have hA1B1 : ∀ i ∈ A1, ∀ j ∈ B1, adj' i j := fun i hi j hj => hAB_c i (hA1_sub hi) j (hB1_sub hj)
    have hA1B2 : ∀ i ∈ A1, ∀ j ∈ B2, adj' i j := fun i hi j hj => hAB_c i (hA1_sub hi) j (Finset.mem_sdiff.mp hj).1
    have hA2B1 : ∀ i ∈ A2, ∀ j ∈ B1, adj' i j := fun i hi j hj => hAB_c i (Finset.mem_sdiff.mp hi).1 j (hB1_sub hj)
    have hA2B2 : ∀ i ∈ A2, ∀ j ∈ B2, adj' i j := fun i hi j hj => hAB_c i (Finset.mem_sdiff.mp hi).1 j (Finset.mem_sdiff.mp hj).1
    have htot : 2 * ((y1 - y2) ^ 2 + (y1 - yu) ^ 2 + (y2 - yv) ^ 2 +
        (∑ j ∈ B1, (y1 - y j) ^ 2) + (∑ j ∈ B2, (y1 - y j) ^ 2) + (∑ j ∈ C, (y1 - y j) ^ 2) +
        (∑ j ∈ A1, (y2 - y j) ^ 2) + (∑ j ∈ A2, (y2 - y j) ^ 2) + (∑ j ∈ C, (y2 - y j) ^ 2) +
        (∑ i ∈ A1, ∑ j ∈ B1, (y i - y j) ^ 2) + (∑ i ∈ A1, ∑ j ∈ B2, (y i - y j) ^ 2) +
        (∑ i ∈ A2, ∑ j ∈ B1, (y i - y j) ^ 2) + (∑ i ∈ A2, ∑ j ∈ B2, (y i - y j) ^ 2) +
        (∑ j ∈ A2, (yu - y j) ^ 2) + (∑ j ∈ B2, (yv - y j) ^ 2)) ≤
        ∑ i : Fin n, ∑ j : Fin n, g i j := by
      rw [hsum_part]; simp_rw [hsum_part]
      simp only [Finset.sum_add_distrib]
      have hg12 : g v1 v2 = (y1 - y2) ^ 2 := by simp [g, h12_c, y1, y2]
      have hg21 : g v2 v1 = (y1 - y2) ^ 2 := by rw [hgsym, hg12]
      have hg1u : g v1 u = (y1 - yu) ^ 2 := by simp [g, h1u_c, y1, yu]
      have hgu1 : g u v1 = (y1 - yu) ^ 2 := by rw [hgsym, hg1u]
      have hg2v : g v2 v = (y2 - yv) ^ 2 := by simp [g, h2v_c, y2, yv]
      have hgv2 : g v v2 = (y2 - yv) ^ 2 := by rw [hgsym, hg2v]
      rw [hg12, hg21, hg1u, hgu1, hg2v, hgv2,
        heq_1 v1 B1 h1B1, heq_1' v1 B1 h1B1, heq_1 v1 B2 h1B2, heq_1' v1 B2 h1B2,
        heq_1 v1 C h1C_c, heq_1' v1 C h1C_c,
        heq_1 v2 A1 h2A1, heq_1' v2 A1 h2A1, heq_1 v2 A2 h2A2, heq_1' v2 A2 h2A2,
        heq_1 v2 C h2C_c, heq_1' v2 C h2C_c,
        heq_1 u A2 huA2_c, heq_1' u A2 huA2_c, heq_1 v B2 hvB2_c, heq_1' v B2 hvB2_c,
        heq_2 A1 B1 hA1B1, hgsym2 B1 A1, heq_2 A1 B1 hA1B1,
        heq_2 A1 B2 hA1B2, hgsym2 B2 A1, heq_2 A1 B2 hA1B2,
        heq_2 A2 B1 hA2B1, hgsym2 B1 A2, heq_2 A2 B1 hA2B1,
        heq_2 A2 B2 hA2B2, hgsym2 B2 A2, heq_2 A2 B2 hA2B2]
      linarith [hgnn v1 v1, hgnn v1 v, hgnn v2 v2, hgnn v2 u, hgnn u v2, hgnn u u, hgnn u v,
        hgnn v v1, hgnn v u, hgnn v v,
        hgnn1 v1 A1, hgnn1 v1 A2, hgnn1 v2 B1, hgnn1 v2 B2,
        hgnn1 u A1, hgnn1 u B1, hgnn1 u B2, hgnn1 u C,
        hgnn1 v A1, hgnn1 v A2, hgnn1 v B1, hgnn1 v C,
        hgnn1' v1 A1, hgnn1' v1 A2, hgnn1' v2 B1, hgnn1' v2 B2,
        hgnn1' u A1, hgnn1' u B1, hgnn1' u B2, hgnn1' u C,
        hgnn1' v A1, hgnn1' v A2, hgnn1' v B1, hgnn1' v C,
        hgnn2 A1 A1, hgnn2 A1 A2, hgnn2 A1 C,
        hgnn2 A2 A1, hgnn2 A2 A2, hgnn2 A2 C,
        hgnn2 B1 B1, hgnn2 B1 B2, hgnn2 B1 C,
        hgnn2 B2 B1, hgnn2 B2 B2, hgnn2 B2 C,
        hgnn2 C A1, hgnn2 C A2, hgnn2 C B1, hgnn2 C B2, hgnn2 C C]
    linarith
  -- Apply variance reduction to the LHS of hG3_le
  have hv_s : ∀ (S : Finset (Fin n)) (t : ℝ),
      ∑ j ∈ S, (t - y j) ^ 2 = (∑ j ∈ S, (y j - mean S) ^ 2) + (S.card : ℝ) * (t - mean S) ^ 2 :=
    fun S t => by
      have h1 := variance_reduction_single S y t (mean S) (hmean S)
      have h2 : ∀ j, (t - y j) ^ 2 = (y j - t) ^ 2 := fun j => by ring
      have h3 : (mean S - t) ^ 2 = (t - mean S) ^ 2 := by ring
      simp_rw [h2]; rw [h1, h3]
  have hvar_nn : 0 ≤ VA1 ∧ 0 ≤ VA2 ∧ 0 ≤ VB1 ∧ 0 ≤ VB2 ∧ 0 ≤ VC :=
    ⟨Finset.sum_nonneg fun _ _ => sq_nonneg _,
     Finset.sum_nonneg fun _ _ => sq_nonneg _,
     Finset.sum_nonneg fun _ _ => sq_nonneg _,
     Finset.sum_nonneg fun _ _ => sq_nonneg _,
     Finset.sum_nonneg fun _ _ => sq_nonneg _⟩
  rw [hv_s B1 y1, hv_s B2 y1, hv_s C y1, hv_s A1 y2, hv_s A2 y2, hv_s C y2,
    hv_s A2 yu, hv_s B2 yv,
    ← variance_reduction_pair A1 B1 y yA1 yB1 (hmean A1) (hmean B1),
    ← variance_reduction_pair A1 B2 y yA1 yB2 (hmean A1) (hmean B2),
    ← variance_reduction_pair A2 B1 y yA2 yB1 (hmean A2) (hmean B1),
    ← variance_reduction_pair A2 B2 y yA2 yB2 (hmean A2) (hmean B2)] at hG3_le
  -- Drop nonnegative variance terms: each has coeff >= 1 >= 2/(l+3)
  have halpha_le1 : (2 : ℝ) / ((l : ℝ) + 3) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have hdrop : (2 / ((l : ℝ) + 3)) * (VA1 + VA2 + VB1 + VB2 + VC) ≤
      VA1 + VA2 + VB1 + VB2 + VC := by nlinarith
  have hG3_fold :
      (y1 - y2) ^ 2 + (y1 - yu) ^ 2 + (y2 - yv) ^ 2 +
      (VB1 + (B1.card : ℝ) * (y1 - yB1) ^ 2) +
      (VB2 + (B2.card : ℝ) * (y1 - yB2) ^ 2) +
      (VC + (C.card : ℝ) * (y1 - yC) ^ 2) +
      (VA1 + (A1.card : ℝ) * (y2 - yA1) ^ 2) +
      (VA2 + (A2.card : ℝ) * (y2 - yA2) ^ 2) +
      (VC + (C.card : ℝ) * (y2 - yC) ^ 2) +
      ((A1.card : ℝ) * (B1.card : ℝ) * (yA1 - yB1) ^ 2 + (B1.card : ℝ) * VA1 + (A1.card : ℝ) * VB1) +
      ((A1.card : ℝ) * (B2.card : ℝ) * (yA1 - yB2) ^ 2 + (B2.card : ℝ) * VA1 + (A1.card : ℝ) * VB2) +
      ((A2.card : ℝ) * (B1.card : ℝ) * (yA2 - yB1) ^ 2 + (B1.card : ℝ) * VA2 + (A2.card : ℝ) * VB1) +
      ((A2.card : ℝ) * (B2.card : ℝ) * (yA2 - yB2) ^ 2 + (B2.card : ℝ) * VA2 + (A2.card : ℝ) * VB2) +
      (VA2 + (A2.card : ℝ) * (yu - yA2) ^ 2) +
      (VB2 + (B2.card : ℝ) * (yv - yB2) ^ 2) ≤
      (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, if adj' i j then (y i - y j) ^ 2 else 0 := hG3_le
  -- Now dispatch the 19 concrete cases!
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hcase
  rcases hcase with ⟨ha, hb, hc, hl⟩ | ⟨ha, hb, hc, hl⟩ | ⟨ha, hb, hc, hl⟩ | ⟨ha, hb, hc, hl⟩ |
    ⟨ha, hb, hc, hl⟩ | ⟨ha, hb, hc, hl⟩ | ⟨ha, hb, hc, hl⟩ | ⟨ha, hb, hc, hl⟩ |
    ⟨ha, hb, hc, hl⟩ | ⟨ha, hb, hc, hl⟩ | ⟨ha, hb, hc, hl⟩ | ⟨ha, hb, hc, hl⟩ |
    ⟨ha, hb, hc, hl⟩ | ⟨ha, hb, hc, hl⟩ | ⟨ha, hb, hc, hl⟩ | ⟨ha, hb, hc, hl⟩ |
    ⟨ha, hb, hc, hl⟩ | ⟨ha, hb, hc, hl⟩ | ⟨ha, hb, hc, hl⟩
  · -- (0, 0, 1, 0)
    have cA1 : A1.card = 0 := by omega
    have cA2 : A2.card = 0 := by omega
    have cB1 : B1.card = 0 := by omega
    have cB2 : B2.card = 0 := by omega
    simp only [cA1, cA2, cB1, cB2, hc] at hsum_y hsq_y hG3_fold
    rw [hl] at hdrop ⊢
    norm_num at hsum_y hsq_y hG3_fold hdrop ⊢
    have hsos := sos_case_0_0_1_0 y1 y2 yu yv yA1 yA2 yB1 yB2 yC (by linarith)
    linarith only [hsq_y, hG3_fold, hdrop, hsos, hvar_nn.1, hvar_nn.2.1, hvar_nn.2.2.1, hvar_nn.2.2.2.1, hvar_nn.2.2.2.2]
  · -- (0, 1, 0, 0)
    have cA1 : A1.card = 0 := by omega
    have cA2 : A2.card = 0 := by omega
    have cB1 : B1.card = 0 := by omega
    have cB2 : B2.card = 1 := by omega
    simp only [cA1, cA2, cB1, cB2, hc] at hsum_y hsq_y hG3_fold
    rw [hl] at hdrop ⊢
    norm_num at hsum_y hsq_y hG3_fold hdrop ⊢
    have hsos := sos_case_0_1_0_0 y1 y2 yu yv yA1 yA2 yB1 yB2 yC (by linarith)
    linarith only [hsq_y, hG3_fold, hdrop, hsos, hvar_nn.1, hvar_nn.2.1, hvar_nn.2.2.1, hvar_nn.2.2.2.1, hvar_nn.2.2.2.2]
  · -- (0, 1, 0, 1)
    have cA1 : A1.card = 0 := by omega
    have cA2 : A2.card = 0 := by omega
    have cB1 : B1.card = 1 := by omega
    have cB2 : B2.card = 0 := by omega
    simp only [cA1, cA2, cB1, cB2, hc] at hsum_y hsq_y hG3_fold
    rw [hl] at hdrop ⊢
    norm_num at hsum_y hsq_y hG3_fold hdrop ⊢
    have hsos := sos_case_0_1_0_1 y1 y2 yu yv yA1 yA2 yB1 yB2 yC (by linarith)
    linarith only [hsq_y, hG3_fold, hdrop, hsos, hvar_nn.1, hvar_nn.2.1, hvar_nn.2.2.1, hvar_nn.2.2.2.1, hvar_nn.2.2.2.2]
  · -- (0, 0, 2, 0)
    have cA1 : A1.card = 0 := by omega
    have cA2 : A2.card = 0 := by omega
    have cB1 : B1.card = 0 := by omega
    have cB2 : B2.card = 0 := by omega
    simp only [cA1, cA2, cB1, cB2, hc] at hsum_y hsq_y hG3_fold
    rw [hl] at hdrop ⊢
    norm_num at hsum_y hsq_y hG3_fold hdrop ⊢
    have hsos := sos_case_0_0_2_0 y1 y2 yu yv yA1 yA2 yB1 yB2 yC (by linarith)
    linarith only [hsq_y, hG3_fold, hdrop, hsos, hvar_nn.1, hvar_nn.2.1, hvar_nn.2.2.1, hvar_nn.2.2.2.1, hvar_nn.2.2.2.2]
  · -- (0, 1, 1, 0)
    have cA1 : A1.card = 0 := by omega
    have cA2 : A2.card = 0 := by omega
    have cB1 : B1.card = 0 := by omega
    have cB2 : B2.card = 1 := by omega
    simp only [cA1, cA2, cB1, cB2, hc] at hsum_y hsq_y hG3_fold
    rw [hl] at hdrop ⊢
    norm_num at hsum_y hsq_y hG3_fold hdrop ⊢
    have hsos := sos_case_0_1_1_0 y1 y2 yu yv yA1 yA2 yB1 yB2 yC (by linarith)
    linarith only [hsq_y, hG3_fold, hdrop, hsos, hvar_nn.1, hvar_nn.2.1, hvar_nn.2.2.1, hvar_nn.2.2.2.1, hvar_nn.2.2.2.2]
  · -- (0, 1, 1, 1)
    have cA1 : A1.card = 0 := by omega
    have cA2 : A2.card = 0 := by omega
    have cB1 : B1.card = 1 := by omega
    have cB2 : B2.card = 0 := by omega
    simp only [cA1, cA2, cB1, cB2, hc] at hsum_y hsq_y hG3_fold
    rw [hl] at hdrop ⊢
    norm_num at hsum_y hsq_y hG3_fold hdrop ⊢
    have hsos := sos_case_0_1_1_1 y1 y2 yu yv yA1 yA2 yB1 yB2 yC (by linarith)
    linarith only [hsq_y, hG3_fold, hdrop, hsos, hvar_nn.1, hvar_nn.2.1, hvar_nn.2.2.1, hvar_nn.2.2.2.1, hvar_nn.2.2.2.2]
  · -- (0, 2, 0, 1)
    have cA1 : A1.card = 0 := by omega
    have cA2 : A2.card = 0 := by omega
    have cB1 : B1.card = 1 := by omega
    have cB2 : B2.card = 1 := by omega
    simp only [cA1, cA2, cB1, cB2, hc] at hsum_y hsq_y hG3_fold
    rw [hl] at hdrop ⊢
    norm_num at hsum_y hsq_y hG3_fold hdrop ⊢
    have hsos := sos_case_0_2_0_1 y1 y2 yu yv yA1 yA2 yB1 yB2 yC (by linarith)
    linarith only [hsq_y, hG3_fold, hdrop, hsos, hvar_nn.1, hvar_nn.2.1, hvar_nn.2.2.1, hvar_nn.2.2.2.1, hvar_nn.2.2.2.2]
  · -- (0, 2, 0, 2)
    have cA1 : A1.card = 0 := by omega
    have cA2 : A2.card = 0 := by omega
    have cB1 : B1.card = 2 := by omega
    have cB2 : B2.card = 0 := by omega
    simp only [cA1, cA2, cB1, cB2, hc] at hsum_y hsq_y hG3_fold
    rw [hl] at hdrop ⊢
    norm_num at hsum_y hsq_y hG3_fold hdrop ⊢
    have hsos := sos_case_0_2_0_2 y1 y2 yu yv yA1 yA2 yB1 yB2 yC (by linarith)
    linarith only [hsq_y, hG3_fold, hdrop, hsos, hvar_nn.1, hvar_nn.2.1, hvar_nn.2.2.1, hvar_nn.2.2.2.1, hvar_nn.2.2.2.2]
  · -- (1, 1, 0, 0)
    have cA1 : A1.card = 0 := by omega
    have cA2 : A2.card = 1 := by omega
    have cB1 : B1.card = 0 := by omega
    have cB2 : B2.card = 1 := by omega
    simp only [cA1, cA2, cB1, cB2, hc] at hsum_y hsq_y hG3_fold
    rw [hl] at hdrop ⊢
    norm_num at hsum_y hsq_y hG3_fold hdrop ⊢
    have hsos := sos_case_1_1_0_0 y1 y2 yu yv yA1 yA2 yB1 yB2 yC (by linarith)
    linarith only [hsq_y, hG3_fold, hdrop, hsos, hvar_nn.1, hvar_nn.2.1, hvar_nn.2.2.1, hvar_nn.2.2.2.1, hvar_nn.2.2.2.2]
  · -- (1, 1, 0, 1)
    have cA1 : A1.card = 1 := by omega
    have cA2 : A2.card = 0 := by omega
    have cB1 : B1.card = 1 := by omega
    have cB2 : B2.card = 0 := by omega
    simp only [cA1, cA2, cB1, cB2, hc] at hsum_y hsq_y hG3_fold
    rw [hl] at hdrop ⊢
    norm_num at hsum_y hsq_y hG3_fold hdrop ⊢
    have hsos := sos_case_1_1_0_1 y1 y2 yu yv yA1 yA2 yB1 yB2 yC (by linarith)
    linarith only [hsq_y, hG3_fold, hdrop, hsos, hvar_nn.1, hvar_nn.2.1, hvar_nn.2.2.1, hvar_nn.2.2.2.1, hvar_nn.2.2.2.2]
  · -- (0, 0, 3, 0)
    have cA1 : A1.card = 0 := by omega
    have cA2 : A2.card = 0 := by omega
    have cB1 : B1.card = 0 := by omega
    have cB2 : B2.card = 0 := by omega
    simp only [cA1, cA2, cB1, cB2, hc] at hsum_y hsq_y hG3_fold
    rw [hl] at hdrop ⊢
    norm_num at hsum_y hsq_y hG3_fold hdrop ⊢
    have hsos := sos_case_0_0_3_0 y1 y2 yu yv yA1 yA2 yB1 yB2 yC (by linarith)
    linarith only [hsq_y, hG3_fold, hdrop, hsos, hvar_nn.1, hvar_nn.2.1, hvar_nn.2.2.1, hvar_nn.2.2.2.1, hvar_nn.2.2.2.2]
  · -- (0, 1, 2, 0)
    have cA1 : A1.card = 0 := by omega
    have cA2 : A2.card = 0 := by omega
    have cB1 : B1.card = 0 := by omega
    have cB2 : B2.card = 1 := by omega
    simp only [cA1, cA2, cB1, cB2, hc] at hsum_y hsq_y hG3_fold
    rw [hl] at hdrop ⊢
    norm_num at hsum_y hsq_y hG3_fold hdrop ⊢
    have hsos := sos_case_0_1_2_0 y1 y2 yu yv yA1 yA2 yB1 yB2 yC (by linarith)
    linarith only [hsq_y, hG3_fold, hdrop, hsos, hvar_nn.1, hvar_nn.2.1, hvar_nn.2.2.1, hvar_nn.2.2.2.1, hvar_nn.2.2.2.2]
  · -- (0, 1, 2, 1)
    have cA1 : A1.card = 0 := by omega
    have cA2 : A2.card = 0 := by omega
    have cB1 : B1.card = 1 := by omega
    have cB2 : B2.card = 0 := by omega
    simp only [cA1, cA2, cB1, cB2, hc] at hsum_y hsq_y hG3_fold
    rw [hl] at hdrop ⊢
    norm_num at hsum_y hsq_y hG3_fold hdrop ⊢
    have hsos := sos_case_0_1_2_1 y1 y2 yu yv yA1 yA2 yB1 yB2 yC (by linarith)
    linarith only [hsq_y, hG3_fold, hdrop, hsos, hvar_nn.1, hvar_nn.2.1, hvar_nn.2.2.1, hvar_nn.2.2.2.1, hvar_nn.2.2.2.2]
  · -- (0, 2, 1, 2)
    have cA1 : A1.card = 0 := by omega
    have cA2 : A2.card = 0 := by omega
    have cB1 : B1.card = 2 := by omega
    have cB2 : B2.card = 0 := by omega
    simp only [cA1, cA2, cB1, cB2, hc] at hsum_y hsq_y hG3_fold
    rw [hl] at hdrop ⊢
    norm_num at hsum_y hsq_y hG3_fold hdrop ⊢
    have hsos := sos_case_0_2_1_2 y1 y2 yu yv yA1 yA2 yB1 yB2 yC (by linarith)
    linarith only [hsq_y, hG3_fold, hdrop, hsos, hvar_nn.1, hvar_nn.2.1, hvar_nn.2.2.1, hvar_nn.2.2.2.1, hvar_nn.2.2.2.2]
  · -- (1, 1, 1, 0)
    have cA1 : A1.card = 0 := by omega
    have cA2 : A2.card = 1 := by omega
    have cB1 : B1.card = 0 := by omega
    have cB2 : B2.card = 1 := by omega
    simp only [cA1, cA2, cB1, cB2, hc] at hsum_y hsq_y hG3_fold
    rw [hl] at hdrop ⊢
    norm_num at hsum_y hsq_y hG3_fold hdrop ⊢
    have hsos := sos_case_1_1_1_0 y1 y2 yu yv yA1 yA2 yB1 yB2 yC (by linarith)
    linarith only [hsq_y, hG3_fold, hdrop, hsos, hvar_nn.1, hvar_nn.2.1, hvar_nn.2.2.1, hvar_nn.2.2.2.1, hvar_nn.2.2.2.2]
  · -- (1, 1, 1, 1)
    have cA1 : A1.card = 1 := by omega
    have cA2 : A2.card = 0 := by omega
    have cB1 : B1.card = 1 := by omega
    have cB2 : B2.card = 0 := by omega
    simp only [cA1, cA2, cB1, cB2, hc] at hsum_y hsq_y hG3_fold
    rw [hl] at hdrop ⊢
    norm_num at hsum_y hsq_y hG3_fold hdrop ⊢
    have hsos := sos_case_1_1_1_1 y1 y2 yu yv yA1 yA2 yB1 yB2 yC (by linarith)
    linarith only [hsq_y, hG3_fold, hdrop, hsos, hvar_nn.1, hvar_nn.2.1, hvar_nn.2.2.1, hvar_nn.2.2.2.1, hvar_nn.2.2.2.2]
  · -- (1, 2, 0, 2)
    have cA1 : A1.card = 1 := by omega
    have cA2 : A2.card = 0 := by omega
    have cB1 : B1.card = 2 := by omega
    have cB2 : B2.card = 0 := by omega
    simp only [cA1, cA2, cB1, cB2, hc] at hsum_y hsq_y hG3_fold
    rw [hl] at hdrop ⊢
    norm_num at hsum_y hsq_y hG3_fold hdrop ⊢
    have hsos := sos_case_1_2_0_2 y1 y2 yu yv yA1 yA2 yB1 yB2 yC (by linarith)
    linarith only [hsq_y, hG3_fold, hdrop, hsos, hvar_nn.1, hvar_nn.2.1, hvar_nn.2.2.1, hvar_nn.2.2.2.1, hvar_nn.2.2.2.2]
  · -- (0, 0, 4, 0)
    have cA1 : A1.card = 0 := by omega
    have cA2 : A2.card = 0 := by omega
    have cB1 : B1.card = 0 := by omega
    have cB2 : B2.card = 0 := by omega
    simp only [cA1, cA2, cB1, cB2, hc] at hsum_y hsq_y hG3_fold
    rw [hl] at hdrop ⊢
    norm_num at hsum_y hsq_y hG3_fold hdrop ⊢
    have hsos := sos_case_0_0_4_0 y1 y2 yu yv yA1 yA2 yB1 yB2 yC (by linarith)
    linarith only [hsq_y, hG3_fold, hdrop, hsos, hvar_nn.1, hvar_nn.2.1, hvar_nn.2.2.1, hvar_nn.2.2.2.1, hvar_nn.2.2.2.2]
  · -- (0, 0, 5, 0)
    have cA1 : A1.card = 0 := by omega
    have cA2 : A2.card = 0 := by omega
    have cB1 : B1.card = 0 := by omega
    have cB2 : B2.card = 0 := by omega
    simp only [cA1, cA2, cB1, cB2, hc] at hsum_y hsq_y hG3_fold
    rw [hl] at hdrop ⊢
    norm_num at hsum_y hsq_y hG3_fold hdrop ⊢
    have hsos := sos_case_0_0_5_0 y1 y2 yu yv yA1 yA2 yB1 yB2 yC (by linarith)
    linarith only [hsq_y, hG3_fold, hdrop, hsos, hvar_nn.1, hvar_nn.2.1, hvar_nn.2.2.1, hvar_nn.2.2.2.1, hvar_nn.2.2.2.2]

set_option maxHeartbeats 600000 in
private lemma arith_K_dichotomy (a b c s l : ℕ) (hab : a ≤ b) (hlb : l ≤ b)
    (hs : s = 1 ∨ s = 2) (hsl : s = 2 → l ≤ 2) :
    let n := a + b + c + 2 * s + 2
    let la := min a l
    let lb := min b l
    let K : ℝ := max (max
      (max ((b + c + s + 2 : ℝ) + (3 / 2 : ℝ) * (a + s : ℝ) +
          2 * ((s : ℝ) * (s : ℝ) + (s : ℝ) * (la : ℝ) + (s : ℝ) * (lb : ℝ)))
        ((b + c + s + 2 : ℝ) + (if lb > 0 then 4 * (s : ℝ) else 0)))
      (max ((b + c + s + 2 : ℝ) + 4 * ((s : ℝ) + (la : ℝ)))
        ((a + c + s + 1 : ℝ) + 3 + (if la > 0 then 4 * (s : ℝ) else 0))))
      ((a + c + s + 1 : ℝ) + 3 + 4 * ((s : ℝ) + (lb : ℝ)))
    1 ≤ ((s : ℝ) - 1) / 3 + ((l : ℝ) + 1) / ((l : ℝ) + 3) + (n : ℝ) / K ∨
    (s = 1 ∧ a = 0 ∧ b = 0 ∧ c = 0 ∧ l = 0) ∨
    (s = 1 ∧ (a, b, c, l) ∈
      ({(0, 0, 1, 0), (0, 1, 0, 0), (0, 1, 0, 1), (0, 0, 2, 0), (0, 1, 1, 0),
        (0, 1, 1, 1), (0, 2, 0, 1), (0, 2, 0, 2), (1, 1, 0, 0), (1, 1, 0, 1),
        (0, 0, 3, 0), (0, 1, 2, 0), (0, 1, 2, 1), (0, 2, 1, 2), (1, 1, 1, 0),
        (1, 1, 1, 1), (1, 2, 0, 2), (0, 0, 4, 0), (0, 0, 5, 0)} : Finset (ℕ × ℕ × ℕ × ℕ))) := by
  intro n la lb K
  have hKpos : 0 < K := by
    have : (0 : ℝ) < (a + c + s + 1 : ℝ) + 3 + 4 * ((s : ℝ) + (lb : ℝ)) := by positivity
    exact lt_of_lt_of_le this (le_max_right _ _)
  have hgoal_of_le : ∀ (num den : ℝ), 0 < den →
      ((s : ℝ) - 1) / 3 + ((l : ℝ) + 1) / ((l : ℝ) + 3) = 1 - num / den →
      num * K ≤ den * (n : ℝ) →
      1 ≤ ((s : ℝ) - 1) / 3 + ((l : ℝ) + 1) / ((l : ℝ) + 3) + (n : ℝ) / K := by
    intro num den hden heq hle
    rw [heq]
    have : num / den ≤ (n : ℝ) / K := by
      rw [div_le_div_iff₀ hden hKpos]; linarith
    linarith
  rcases hs with rfl | rfl
  · -- s = 1
    by_cases hn10 : a + b + c ≥ 6
    · left
      refine hgoal_of_le 2 ((l : ℝ) + 3) (by positivity) (by field_simp; ring) ?_
      have ha0 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
      have hb0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
      have hc0 : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
      have hl0 : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l
      have hla_a : (la : ℝ) ≤ (a : ℝ) := by exact_mod_cast Nat.min_le_left a l
      have hla_l : (la : ℝ) ≤ (l : ℝ) := by exact_mod_cast Nat.min_le_right a l
      have hlb_b : (lb : ℝ) ≤ (b : ℝ) := by exact_mod_cast Nat.min_le_left b l
      have hlb_l : (lb : ℝ) ≤ (l : ℝ) := by exact_mod_cast Nat.min_le_right b l
      have hab' : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
      have hn' : (n : ℝ) = (a : ℝ) + (b : ℝ) + (c : ℝ) + 4 := by
        simp only [n]; push_cast; ring
      have hn10' : (10 : ℝ) ≤ (n : ℝ) := by
        have : (6 : ℝ) ≤ (a : ℝ) + (b : ℝ) + (c : ℝ) := by exact_mod_cast hn10
        linarith
      simp only [K, Nat.cast_one, mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
      refine max_le (max_le (max_le ?_ ?_) (max_le ?_ ?_)) ?_
      · -- v1v2
        nlinarith
      · -- v1B
        split_ifs <;> nlinarith
      · -- v1S1
        nlinarith
      · -- v2A
        split_ifs <;> nlinarith
      · -- v2S2
        nlinarith
    · -- a + b + c <= 5: check via fast Nat/Bool decision procedure
      let isS19 : ℕ → ℕ → ℕ → ℕ → Bool := fun a b c l =>
        (a == 0 && b == 0 && c == 1 && l == 0) ||
        (a == 0 && b == 1 && c == 0 && l == 0) ||
        (a == 0 && b == 1 && c == 0 && l == 1) ||
        (a == 0 && b == 0 && c == 2 && l == 0) ||
        (a == 0 && b == 1 && c == 1 && l == 0) ||
        (a == 0 && b == 1 && c == 1 && l == 1) ||
        (a == 0 && b == 2 && c == 0 && l == 1) ||
        (a == 0 && b == 2 && c == 0 && l == 2) ||
        (a == 1 && b == 1 && c == 0 && l == 0) ||
        (a == 1 && b == 1 && c == 0 && l == 1) ||
        (a == 0 && b == 0 && c == 3 && l == 0) ||
        (a == 0 && b == 1 && c == 2 && l == 0) ||
        (a == 0 && b == 1 && c == 2 && l == 1) ||
        (a == 0 && b == 2 && c == 1 && l == 2) ||
        (a == 1 && b == 1 && c == 1 && l == 0) ||
        (a == 1 && b == 1 && c == 1 && l == 1) ||
        (a == 1 && b == 2 && c == 0 && l == 2) ||
        (a == 0 && b == 0 && c == 4 && l == 0) ||
        (a == 0 && b == 0 && c == 5 && l == 0)
      let okNat : ℕ → ℕ → ℕ → ℕ → Bool := fun a b c l =>
        let la := min a l
        let lb := min b l
        let rhs := (l + 3) * (a + b + c + 4)
        (2 * (b + c + 3) + 3 * (a + 1) + 4 * (1 + la + lb) ≤ rhs &&
         2 * (b + c + 3) + (if lb > 0 then 8 else 0) ≤ rhs &&
         2 * (b + c + 3) + 8 * (1 + la) ≤ rhs &&
         2 * (a + c + 2) + 6 + (if la > 0 then 8 else 0) ≤ rhs &&
         2 * (a + c + 2) + 6 + 8 * (1 + lb) ≤ rhs)
      have hall : ∀ (a' : Fin 3) (b' c' l' : Fin 6),
          (a'.val ≤ b'.val ∧ l'.val ≤ b'.val ∧ a'.val + b'.val + c'.val ≤ 5) →
          (okNat a'.val b'.val c'.val l'.val ||
           (a'.val == 0 && b'.val == 0 && c'.val == 0 && l'.val == 0) ||
           isS19 a'.val b'.val c'.val l'.val) = true := by decide
      have hthis := hall ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨c, by omega⟩ ⟨l, by omega⟩
        ⟨hab, hlb, show a + b + c ≤ 5 by omega⟩
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hthis
      rcases hthis with (hok | ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩) | hs19
      · left
        refine hgoal_of_le 2 ((l : ℝ) + 3) (by positivity) (by field_simp; ring) ?_
        simp only [okNat, Bool.and_eq_true, decide_eq_true_eq] at hok
        obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hok
        have hn' : (n : ℝ) = (a : ℝ) + (b : ℝ) + (c : ℝ) + 4 := by simp only [n]; push_cast; ring
        have h1' : (2 * (b + c + 3) + 3 * (a + 1) + 4 * (1 + la + lb) : ℝ) ≤ ((l : ℝ) + 3) * (n : ℝ) := by
          rw [hn']; exact_mod_cast h1
        have h2' : (2 * (b + c + 3) + (if lb > 0 then 8 else 0) : ℝ) ≤ ((l : ℝ) + 3) * (n : ℝ) := by
          rw [hn']; split_ifs at h2 ⊢ <;> exact_mod_cast h2
        have h3' : (2 * (b + c + 3) + 8 * (1 + la) : ℝ) ≤ ((l : ℝ) + 3) * (n : ℝ) := by
          rw [hn']; exact_mod_cast h3
        have h4' : (2 * (a + c + 2) + 6 + (if la > 0 then 8 else 0) : ℝ) ≤ ((l : ℝ) + 3) * (n : ℝ) := by
          rw [hn']; split_ifs at h4 ⊢ <;> exact_mod_cast h4
        have h5' : (2 * (a + c + 2) + 6 + 8 * (1 + lb) : ℝ) ≤ ((l : ℝ) + 3) * (n : ℝ) := by
          rw [hn']; exact_mod_cast h5
        simp only [K, Nat.cast_one, mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
        refine max_le (max_le (max_le ?_ ?_) (max_le ?_ ?_)) ?_
        · linarith
        · split_ifs at h2' ⊢ <;> linarith
        · linarith
        · split_ifs at h4' ⊢ <;> linarith
        · linarith
      · right; left; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      · right; right; refine ⟨rfl, ?_⟩
        simp only [isS19, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hs19
        repeat (rcases hs19 with hs19 | ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩; swap; · simp)
        rcases hs19 with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
        simp
  · -- s = 2, l <= 2
    left
    have hl2 : l ≤ 2 := hsl rfl
    have ha0 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
    have hb0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
    have hc0 : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
    have hab' : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
    have hn' : (n : ℝ) = (a : ℝ) + (b : ℝ) + (c : ℝ) + 6 := by
      simp only [n]; push_cast; ring
    rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2) with rfl | rfl | rfl
    · -- l = 0: num = 1, den = 3
      refine hgoal_of_le 1 3 (by norm_num) (by norm_num) ?_
      have hla0 : (la : ℝ) = 0 := by simp [la]
      have hlb0 : (lb : ℝ) = 0 := by simp [lb]
      simp only [K, hla0, hlb0, Nat.min_zero, Nat.cast_ofNat, gt_iff_lt, lt_self_iff_false, ↓reduceIte,
        mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1)]
      refine max_le (max_le (max_le ?_ ?_) (max_le ?_ ?_)) ?_ <;> (try split_ifs) <;> nlinarith
    · -- l = 1: num = 1, den = 6
      refine hgoal_of_le 1 6 (by norm_num) (by norm_num) ?_
      have hla1 : (la : ℝ) ≤ 1 := by exact_mod_cast Nat.min_le_right a 1
      have hlb1 : (lb : ℝ) ≤ 1 := by exact_mod_cast Nat.min_le_right b 1
      simp only [K, Nat.cast_ofNat, mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1)]
      refine max_le (max_le (max_le ?_ ?_) (max_le ?_ ?_)) ?_
      · nlinarith
      · split_ifs <;> nlinarith
      · nlinarith
      · split_ifs <;> nlinarith
      · nlinarith
    · -- l = 2: num = 1, den = 15
      refine hgoal_of_le 1 15 (by norm_num) (by norm_num) ?_
      have hla2 : (la : ℝ) ≤ 2 := by exact_mod_cast Nat.min_le_right a 2
      have hlb2 : (lb : ℝ) ≤ 2 := by exact_mod_cast Nat.min_le_right b 2
      simp only [K, Nat.cast_ofNat, mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1)]
      refine max_le (max_le (max_le ?_ ?_) (max_le ?_ ?_)) ?_
      · nlinarith
      · split_ifs <;> nlinarith
      · nlinarith
      · split_ifs <;> nlinarith
      · nlinarith

set_option maxHeartbeats 600000 in
private lemma mu2_add_compl_ge_one_wlog (adj : Fin n → Fin n → Prop) [DecidableRel adj]
    (hirr : ∀ i, ¬ adj i i) (hsym : ∀ i j, adj i j → adj j i) (hn : 2 ≤ n)
    (hμ_lt : mu2 adj hsym (by omega) < 1)
    (hμc_lt : mu2 (complAdj adj) (complAdj_symm adj hsym) (by omega) < 1)
    (x y : Fin n → ℝ)
    (hx0 : ∑ i : Fin n, x i = 0) (hx1 : ∑ i : Fin n, x i ^ 2 = 1)
    (hLx : ∀ i : Fin n, (∑ j : Fin n, if adj i j then (x i - x j) else 0) =
      mu2 adj hsym (by omega) * x i)
    (hxq : (1 / 2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, if adj i j then (x i - x j) ^ 2 else 0) =
      mu2 adj hsym (by omega))
    (hy0 : ∑ i : Fin n, y i = 0) (hy1 : ∑ i : Fin n, y i ^ 2 = 1)
    (hLy : ∀ i : Fin n, (∑ j : Fin n, if complAdj adj i j then (y i - y j) else 0) =
      mu2 (complAdj adj) (complAdj_symm adj hsym) (by omega) * y i)
    (hyq : (1 / 2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, if complAdj adj i j then (y i - y j) ^ 2 else 0) =
      mu2 (complAdj adj) (complAdj_symm adj hsym) (by omega))
    (v1 v2 w1 w2 : Fin n)
    (hv1_pos : 0 < x v1) (hv2_neg : x v2 < 0)
    (hv1_max : ∀ i, x i ≤ x v1) (hv2_min : ∀ i, x v2 ≤ x i)
    (hx_diam : ∀ i j, (x i - x j) ^ 2 ≤ (x v1 - x v2) ^ 2)
    (hw1_pos : 0 < y w1) (hw2_neg : y w2 < 0)
    (hw1_max : ∀ i, y i ≤ y w1) (hw2_min : ∀ i, y w2 ≤ y i)
    (hy_diam : ∀ i j, (y i - y j) ^ 2 ≤ (y w1 - y w2) ^ 2)
    (hdiam_ge : (y w1 - y w2) ^ 2 ≤ (x v1 - x v2) ^ 2) :
    1 ≤ mu2 adj hsym (by omega) + mu2 (complAdj adj) (complAdj_symm adj hsym) (by omega) := by
  set μ := mu2 adj hsym (by omega)
  set μc := mu2 (complAdj adj) (complAdj_symm adj hsym) (by omega)
  by_cases hdiam1 : (x v1 - x v2) ^ 2 ≤ 1
  · -- Step 1: (x v1 - x v2)^2 <= 1
    have hprod := sum_sq_mul_sq_ge x y hx0 hy0
    rw [hx1, hy1] at hprod
    have hle : ∑ i : Fin n, ∑ j : Fin n, (x i - x j) ^ 2 * (y i - y j) ^ 2 ≤
        ∑ i : Fin n, ∑ j : Fin n,
          ((if adj i j then (x i - x j) ^ 2 else 0) +
           (if complAdj adj i j then (y i - y j) ^ 2 else 0)) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      by_cases hij : i = j
      · subst hij; simp
      · by_cases ha : adj i j
        · simp only [ha, ↓reduceIte, complAdj, not_true_eq_false, and_false, add_zero]
          have hy1' : (y i - y j) ^ 2 ≤ 1 := le_trans (hy_diam i j) (le_trans hdiam_ge hdiam1)
          nlinarith [sq_nonneg (x i - x j)]
        · have hca : complAdj adj i j := ⟨hij, ha⟩
          simp only [ha, hca, ↓reduceIte, zero_add]
          have hx1' : (x i - x j) ^ 2 ≤ 1 := le_trans (hx_diam i j) hdiam1
          nlinarith [sq_nonneg (y i - y j)]
    simp only [Finset.sum_add_distrib] at hle
    norm_num at hprod
    change 1 ≤ μ + μc
    linarith [hprod, hle, hxq, hyq]
  · -- Step 2: (x v1 - x v2)^2 > 1
    push_neg at hdiam1
    have hv12 : v1 ≠ v2 := fun h => by subst h; linarith
    have hw12 : w1 ≠ w2 := fun h => by subst h; linarith
    obtain ⟨hno1, hno2⟩ := fiedler_dist_gt_two adj hsym x μ hμ_lt hLx v1 v2
      hv1_pos hv2_neg hv1_max hv2_min
    obtain ⟨hcno1, hcno2⟩ := fiedler_dist_gt_two (complAdj adj) (complAdj_symm adj hsym)
      y μc hμc_lt hLy w1 w2 hw1_pos hw2_neg hw1_max hw2_min
    obtain ⟨w_init, u_init, hw1, hwu, hu2⟩ := exists_len3_path adj hirr hsym v1 v2 w1 w2
      hv12 hw12 hno1 hno2 hcno1 hcno2
    -- Pick a maximal Finset M of vertex-disjoint length-3 paths
    classical
    set validMs : Finset (Finset (Fin n × Fin n)) :=
      Finset.univ.filter (fun M => isDisjointLen3 adj v1 v2 M)
    have hinit_mem : ({(u_init, w_init)} : Finset (Fin n × Fin n)) ∈ validMs := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun p hp => ?_, fun p hp q hq hpq => ?_⟩
      · simp only [Finset.mem_singleton] at hp; subst hp; exact ⟨hw1, hwu, hu2⟩
      · simp only [Finset.mem_singleton] at hp hq; exact (hpq (hp.trans hq.symm)).elim
    obtain ⟨M0, hM0_mem, hM0_max⟩ := Finset.exists_max_image validMs Finset.card ⟨_, hinit_mem⟩
    have hM0 : isDisjointLen3 adj v1 v2 M0 := (Finset.mem_filter.mp hM0_mem).2
    have hM0_pos : 1 ≤ M0.card := by
      have := hM0_max {(u_init, w_init)} hinit_mem
      simpa using this
    -- WLOG by swapping (v1, v2) if |N(v1)\S2| > |N(v2)\S1|, assume a <= b!
    suffices h_ab : ∀ (u1 u2 : Fin n) (xu : Fin n → ℝ) (M : Finset (Fin n × Fin n)),
        u1 ≠ u2 → ¬ adj u1 u2 → (∀ z, ¬ (adj u1 z ∧ adj z u2)) →
        (∑ i : Fin n, xu i = 0) → (∑ i : Fin n, xu i ^ 2 = 1) →
        (1 : ℝ) < (xu u1 - xu u2) ^ 2 →
        ((1 / 2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, if adj i j then (xu i - xu j) ^ 2 else 0) = μ) →
        isDisjointLen3 adj u1 u2 M → 1 ≤ M.card →
        (∀ M' : Finset (Fin n × Fin n), isDisjointLen3 adj u1 u2 M' → M'.card ≤ M.card) →
        (Finset.univ.filter (adj u1) \ M.image Prod.snd).card ≤
          (Finset.univ.filter (adj u2) \ M.image Prod.fst).card →
        1 ≤ μ + μc by
      by_cases hab : (Finset.univ.filter (adj v1) \ M0.image Prod.snd).card ≤
          (Finset.univ.filter (adj v2) \ M0.image Prod.fst).card
      · exact h_ab v1 v2 x M0 hv12 hno1 hno2 hx0 hx1 hdiam1 hxq hM0 hM0_pos
          (fun M' hM' => hM0_max M' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM'⟩)) hab
      · -- Swap v1 <-> v2, M0 -> M0.image Prod.swap
        set M0' := M0.image Prod.swap
        have hM0'_disj : isDisjointLen3 adj v2 v1 M0' := by
          refine ⟨fun p hp => ?_, fun p hp q hq hpq => ?_⟩
          · rcases Finset.mem_image.mp hp with ⟨r, hr, rfl⟩
            have ⟨h1, h2, h3⟩ := hM0.1 r hr
            exact ⟨hsym _ _ h3, hsym _ _ h2, hsym _ _ h1⟩
          · rcases Finset.mem_image.mp hp with ⟨r, hr, rfl⟩
            rcases Finset.mem_image.mp hq with ⟨t, ht, rfl⟩
            have hrt : r ≠ t := fun h => hpq (by rw [h])
            have ⟨h1, h2⟩ := hM0.2 r hr t ht hrt
            exact ⟨h2, h1⟩
        have hM0'_card : M0'.card = M0.card :=
          Finset.card_image_of_injective M0 Prod.swap_injective
        have hM0'_max : ∀ M', isDisjointLen3 adj v2 v1 M' → M'.card ≤ M0'.card := by
          intro M' hM'
          have hsw : isDisjointLen3 adj v1 v2 (M'.image Prod.swap) := by
            refine ⟨fun p hp => ?_, fun p hp q hq hpq => ?_⟩
            · rcases Finset.mem_image.mp hp with ⟨r, hr, rfl⟩
              have ⟨h1, h2, h3⟩ := hM'.1 r hr
              exact ⟨hsym _ _ h3, hsym _ _ h2, hsym _ _ h1⟩
            · rcases Finset.mem_image.mp hp with ⟨r, hr, rfl⟩
              rcases Finset.mem_image.mp hq with ⟨t, ht, rfl⟩
              have hrt : r ≠ t := fun h => hpq (by rw [h])
              have ⟨h1, h2⟩ := hM'.2 r hr t ht hrt
              exact ⟨h2, h1⟩
          rw [hM0'_card, ← Finset.card_image_of_injective M' Prod.swap_injective]
          exact hM0_max _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsw⟩)
        have him1 : M0'.image Prod.snd = M0.image Prod.fst := by
          ext z; simp [M0', Finset.mem_image]
        have him2 : M0'.image Prod.fst = M0.image Prod.snd := by
          ext z; simp [M0', Finset.mem_image]
        refine h_ab v2 v1 x M0' hv12.symm (fun h => hno1 (hsym _ _ h))
          (fun z ⟨h1, h2⟩ => hno2 z ⟨hsym _ _ h2, hsym _ _ h1⟩)
          hx0 hx1
          (by linarith [show (x v2 - x v1) ^ 2 = (x v1 - x v2) ^ 2 by ring])
          hxq hM0'_disj (by omega) hM0'_max (by rw [him1, him2]; omega)
    -- Now prove the main body with a <= b!
    intro u1 u2 xu M hu12 huno1 huno2 hxu0 hxu1 hxdiam hxq' hM hM_pos hM_max hab
    set S1 := M.image Prod.fst
    set S2 := M.image Prod.snd
    set A := Finset.univ.filter (adj u1) \ S2
    set B := Finset.univ.filter (adj u2) \ S1
    set C := Finset.univ \ ({u1, u2} ∪ S1 ∪ S2 ∪ A ∪ B)
    have hS1_card : S1.card = M.card := by
      refine Finset.card_image_of_injOn fun p hp q hq heq => ?_
      by_contra hne; exact (hM.2 p hp q hq hne).1 heq
    have hS2_card : S2.card = M.card := by
      refine Finset.card_image_of_injOn fun p hp q hq heq => ?_
      by_contra hne; exact (hM.2 p hp q hq hne).2 heq
    have hS1_nb2 : ∀ z ∈ S1, adj u2 z := fun z hz => by
      rcases Finset.mem_image.mp hz with ⟨p, hp, rfl⟩
      exact hsym _ _ (hM.1 p hp).2.2
    have hS2_nb1 : ∀ z ∈ S2, adj u1 z := fun z hz => by
      rcases Finset.mem_image.mp hz with ⟨p, hp, rfl⟩
      exact (hM.1 p hp).1
    have hd12 : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      exact huno2 z ⟨hS2_nb1 z hz2, hsym _ _ (hS1_nb2 z hz1)⟩
    have hd1A : Disjoint S1 A := by
      rw [Finset.disjoint_left]; intro z hz1 hzA
      exact huno2 z ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp hzA).1).2, hsym _ _ (hS1_nb2 z hz1)⟩
    have hd1B : Disjoint S1 B := Finset.disjoint_sdiff
    have hd2A : Disjoint S2 A := Finset.disjoint_sdiff
    have hd2B : Disjoint S2 B := by
      rw [Finset.disjoint_left]; intro z hz2 hzB
      exact huno2 z ⟨hS2_nb1 z hz2, hsym _ _ (Finset.mem_filter.mp (Finset.mem_sdiff.mp hzB).1).2⟩
    have hdAB : Disjoint A B := by
      rw [Finset.disjoint_left]; intro z hzA hzB
      exact huno2 z ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp hzA).1).2,
        hsym _ _ (Finset.mem_filter.mp (Finset.mem_sdiff.mp hzB).1).2⟩
    have hu1_not : u1 ∉ S1 ∧ u1 ∉ S2 ∧ u1 ∉ A ∧ u1 ∉ B ∧ u1 ∉ C := by
      refine ⟨fun h => huno1 (hsym _ _ (hS1_nb2 u1 h)), fun h => hirr u1 (hS2_nb1 u1 h),
        fun h => hirr u1 (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).2,
        fun h => huno1 (hsym _ _ (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).2),
        fun h => (Finset.mem_sdiff.mp h).2
          (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_insert_self u1 {u2})))))⟩
    have hu2_not : u2 ∉ S1 ∧ u2 ∉ S2 ∧ u2 ∉ A ∧ u2 ∉ B ∧ u2 ∉ C := by
      refine ⟨fun h => hirr u2 (hS1_nb2 u2 h), fun h => huno1 (hS2_nb1 u2 h),
        fun h => huno1 (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).2,
        fun h => hirr u2 (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).2,
        fun h => (Finset.mem_sdiff.mp h).2
          (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self u2))))))⟩
    have hd1C : Disjoint S1 C := by
      rw [Finset.disjoint_left]; intro z hz1 hzC
      exact (Finset.mem_sdiff.mp hzC).2
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hz1))))
    have hd2C : Disjoint S2 C := by
      rw [Finset.disjoint_left]; intro z hz2 hzC
      exact (Finset.mem_sdiff.mp hzC).2
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hz2)))
    have hdAC : Disjoint A C := by
      rw [Finset.disjoint_left]; intro z hzA hzC
      exact (Finset.mem_sdiff.mp hzC).2 (Finset.mem_union_left _ (Finset.mem_union_right _ hzA))
    have hdBC : Disjoint B C := by
      rw [Finset.disjoint_left]; intro z hzB hzC
      exact (Finset.mem_sdiff.mp hzC).2 (Finset.mem_union_right _ hzB)
    have hpart : ∀ i : Fin n, i = u1 ∨ i = u2 ∨ i ∈ S1 ∨ i ∈ S2 ∨ i ∈ A ∨ i ∈ B ∨ i ∈ C := by
      intro i
      by_cases h : i ∈ ({u1, u2} ∪ S1 ∪ S2 ∪ A ∪ B)
      · simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with ((((h | h) | h) | h) | h) | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩))))))
    have hn_eq : n = A.card + B.card + C.card + 2 * M.card + 2 := by
      have huniv : (Finset.univ : Finset (Fin n)) = {u1, u2} ∪ S1 ∪ S2 ∪ A ∪ B ∪ C := by
        ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton, true_iff]
        rcases hpart i with h | h | h | h | h | h | h
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
        · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
        · exact Or.inl (Or.inl (Or.inr h))
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      have hcard := congr_arg Finset.card huniv
      rw [Finset.card_univ, Fintype.card_fin] at hcard
      have d0 : Disjoint ({u1, u2} : Finset (Fin n)) S1 := by
        rw [Finset.disjoint_left]; intro x hx hx1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hu1_not.1 hx1
        · exact hu2_not.1 hx1
      have d1 : Disjoint ({u1, u2} ∪ S1) S2 := by
        rw [Finset.disjoint_left]; intro x hx hx2
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with (rfl | rfl) | hx1
        · exact hu1_not.2.1 hx2
        · exact hu2_not.2.1 hx2
        · exact Finset.disjoint_left.mp hd12 hx1 hx2
      have d2 : Disjoint ({u1, u2} ∪ S1 ∪ S2) A := by
        rw [Finset.disjoint_left]; intro x hx hxA
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with ((rfl | rfl) | hx1) | hx2
        · exact hu1_not.2.2.1 hxA
        · exact hu2_not.2.2.1 hxA
        · exact Finset.disjoint_left.mp hd1A hx1 hxA
        · exact Finset.disjoint_left.mp hd2A hx2 hxA
      have d3 : Disjoint ({u1, u2} ∪ S1 ∪ S2 ∪ A) B := by
        rw [Finset.disjoint_left]; intro x hx hxB
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with (((rfl | rfl) | hx1) | hx2) | hxA
        · exact hu1_not.2.2.2.1 hxB
        · exact hu2_not.2.2.2.1 hxB
        · exact Finset.disjoint_left.mp hd1B hx1 hxB
        · exact Finset.disjoint_left.mp hd2B hx2 hxB
        · exact Finset.disjoint_left.mp hdAB hxA hxB
      have d4 : Disjoint ({u1, u2} ∪ S1 ∪ S2 ∪ A ∪ B) C := Finset.disjoint_sdiff
      rw [Finset.card_union_of_disjoint d4, Finset.card_union_of_disjoint d3,
        Finset.card_union_of_disjoint d2, Finset.card_union_of_disjoint d1,
        Finset.card_union_of_disjoint d0, Finset.card_pair hu12, hS1_card, hS2_card] at hcard
      omega
    -- No edges in G between A and B by maximality of M!
    have hAB_c : ∀ i ∈ A, ∀ j ∈ B, complAdj adj i j := by
      intro i hi j hj
      have hne : i ≠ j := fun h => Finset.disjoint_left.mp hdAB hi (h ▸ hj)
      refine ⟨hne, fun hij => ?_⟩
      have hadd : isDisjointLen3 adj u1 u2 (insert (j, i) M) := by
        refine ⟨fun p hp => ?_, fun p hp q hq hpq => ?_⟩
        · rcases Finset.mem_insert.mp hp with rfl | hpM
          · exact ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2, hij,
              hsym _ _ (Finset.mem_filter.mp (Finset.mem_sdiff.mp hj).1).2⟩
          · exact hM.1 p hpM
        · rcases Finset.mem_insert.mp hp with rfl | hpM <;>
          rcases Finset.mem_insert.mp hq with rfl | hqM
          · exact (hpq rfl).elim
          · exact ⟨fun h => (Finset.mem_sdiff.mp hj).2 (Finset.mem_image.mpr ⟨q, hqM, h.symm⟩),
              fun h => (Finset.mem_sdiff.mp hi).2 (Finset.mem_image.mpr ⟨q, hqM, h.symm⟩)⟩
          · exact ⟨fun h => (Finset.mem_sdiff.mp hj).2 (Finset.mem_image.mpr ⟨p, hpM, h⟩),
              fun h => (Finset.mem_sdiff.mp hi).2 (Finset.mem_image.mpr ⟨p, hpM, h⟩)⟩
          · exact hM.2 p hpM q hqM hpq
      have hnotmem : (j, i) ∉ M := fun h =>
        (Finset.mem_sdiff.mp hi).2 (Finset.mem_image.mpr ⟨(j, i), h, rfl⟩)
      have hle := hM_max (insert (j, i) M) hadd
      rw [Finset.card_insert_of_notMem hnotmem] at hle
      omega
    -- Non-edges in G (edges in Gbar) from u1 and u2
    have h1B_c : ∀ j ∈ B, complAdj adj u1 j := fun j hj =>
      ⟨fun h => hu1_not.2.2.2.1 (h ▸ hj),
       fun h => huno2 j ⟨h, hsym _ _ (Finset.mem_filter.mp (Finset.mem_sdiff.mp hj).1).2⟩⟩
    have h1C_c : ∀ j ∈ C, complAdj adj u1 j := fun j hj =>
      ⟨fun h => hu1_not.2.2.2.2 (h ▸ hj), fun h => by
        by_cases hjS2 : j ∈ S2
        · exact Finset.disjoint_left.mp hd2C hjS2 hj
        · exact Finset.disjoint_left.mp hdAC (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩, hjS2⟩) hj⟩
    have h1S1_c : ∀ j ∈ S1, complAdj adj u1 j := fun j hj =>
      ⟨fun h => hu1_not.1 (h ▸ hj), fun h => huno2 j ⟨h, hsym _ _ (hS1_nb2 j hj)⟩⟩
    have h2A_c : ∀ j ∈ A, complAdj adj u2 j := fun j hj =>
      ⟨fun h => hu2_not.2.2.1 (h ▸ hj),
       fun h => huno2 j ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp hj).1).2, hsym _ _ h⟩⟩
    have h2C_c : ∀ j ∈ C, complAdj adj u2 j := fun j hj =>
      ⟨fun h => hu2_not.2.2.2.2 (h ▸ hj), fun h => by
        by_cases hjS1 : j ∈ S1
        · exact Finset.disjoint_left.mp hd1C hjS1 hj
        · exact Finset.disjoint_left.mp hdBC (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩, hjS1⟩) hj⟩
    have h2S2_c : ∀ j ∈ S2, complAdj adj u2 j := fun j hj =>
      ⟨fun h => hu2_not.2.1 (h ▸ hj), fun h => huno2 j ⟨hS2_nb1 j hj, hsym _ _ h⟩⟩
    -- Define l = max over S1 of |N_G(u) cap A| and S2 of |N_G(w) cap B|
    have hS1_ne : S1.Nonempty := Finset.card_pos.mp (by omega)
    have hS2_ne : S2.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨u0, hu0_mem, hu0_max⟩ := Finset.exists_max_image S1 (fun u => (A.filter (adj u)).card) hS1_ne
    obtain ⟨w0, hw0_mem, hw0_max⟩ := Finset.exists_max_image S2 (fun w => (B.filter (adj w)).card) hS2_ne
    set l1 := (A.filter (adj u0)).card
    set l2 := (B.filter (adj w0)).card
    set l := max l1 l2
    have hl1 : ∀ i ∈ S1, (A.filter (adj i)).card ≤ l := fun i hi => le_trans (hu0_max i hi) (le_max_left _ _)
    have hl2 : ∀ i ∈ S2, (B.filter (adj i)).card ≤ l := fun i hi => le_trans (hw0_max i hi) (le_max_right _ _)
    have hlb : l ≤ B.card := max_le (le_trans (Finset.card_filter_le A _) hab) (Finset.card_filter_le B _)
    -- Prove mu > (s - 1)/3 + (l + 1)/(l + 3)
    have hmu_lb : ((M.card : ℝ) - 1) / 3 + ((l : ℝ) + 1) / ((l : ℝ) + 3) < μ := by
      have hge : (((M.card : ℝ) - 1) / 3 + ((l : ℝ) + 1) / ((l : ℝ) + 3)) * (xu u1 - xu u2) ^ 2 ≤ μ := by
        rw [← hxq']
        by_cases h12 : l2 ≤ l1
        · have hl_eq : l = l1 := max_eq_left h12
          rcases Finset.mem_image.mp hu0_mem with ⟨⟨u0', w0'⟩, hp0, rfl⟩
          rw [hl_eq]
          refine mu_lower_bound_paths_left adj hirr hsym u1 u2 huno1 huno2 M hM u0' w0' hp0
            (A.filter (adj u0'))
            (fun z hz => (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).1).2)
            (fun z hz => hsym _ _ (Finset.mem_filter.mp hz).2)
            (fun z hz p hp heq => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).2
              (Finset.mem_image.mpr ⟨p, hp, heq.symm⟩))
            xu
        · have hl_eq : l = l2 := max_eq_right (le_of_not_ge h12)
          rcases Finset.mem_image.mp hw0_mem with ⟨⟨u0', w0'⟩, hp0, rfl⟩
          rw [hl_eq]
          set Msw := M.image Prod.swap
          have hMsw : isDisjointLen3 adj u2 u1 Msw := by
            refine ⟨fun p hp => ?_, fun p hp q hq hpq => ?_⟩
            · rcases Finset.mem_image.mp hp with ⟨r, hr, rfl⟩
              have ⟨h1, h2, h3⟩ := hM.1 r hr
              exact ⟨hsym _ _ h3, hsym _ _ h2, hsym _ _ h1⟩
            · rcases Finset.mem_image.mp hp with ⟨r, hr, rfl⟩
              rcases Finset.mem_image.mp hq with ⟨t, ht, rfl⟩
              have hrt : r ≠ t := fun h => hpq (by rw [h])
              have ⟨h1, h2⟩ := hM.2 r hr t ht hrt
              exact ⟨h2, h1⟩
          have hcard_sw : Msw.card = M.card := Finset.card_image_of_injective M Prod.swap_injective
          have h0 := mu_lower_bound_paths_left adj hirr hsym u2 u1 (fun h => huno1 (hsym _ _ h))
            (fun z ⟨h1, h2⟩ => huno2 z ⟨hsym _ _ h2, hsym _ _ h1⟩)
            Msw hMsw w0' u0' (Finset.mem_image.mpr ⟨(u0', w0'), hp0, rfl⟩)
            (B.filter (adj w0'))
            (fun z hz => (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).1).2)
            (fun z hz => hsym _ _ (Finset.mem_filter.mp hz).2)
            (fun z hz p hp heq => by
              rcases Finset.mem_image.mp hp with ⟨r, hr, rfl⟩
              exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).2
                (Finset.mem_image.mpr ⟨r, hr, heq.symm⟩))
            xu
          rw [hcard_sw, show (xu u2 - xu u1) ^ 2 = (xu u1 - xu u2) ^ 2 by ring] at h0
          exact h0
      have hpos_coeff : (0 : ℝ) < ((M.card : ℝ) - 1) / 3 + ((l : ℝ) + 1) / ((l : ℝ) + 3) := by
        have h1 : (0 : ℝ) ≤ ((M.card : ℝ) - 1) / 3 := by
          have : (1 : ℝ) ≤ (M.card : ℝ) := by exact_mod_cast hM_pos
          linarith
        have h2 : (0 : ℝ) < ((l : ℝ) + 1) / ((l : ℝ) + 3) := by positivity
        linarith
      nlinarith
    -- From hmu_lb and hμ_lt < 1, deduce M.card ∈ {1, 2} and (M.card = 2 -> l <= 2)
    have hs_12 : M.card = 1 ∨ M.card = 2 := by
      by_contra h
      have h3 : 3 ≤ M.card := by omega
      have h3' : (3 : ℝ) ≤ (M.card : ℝ) := by exact_mod_cast h3
      have hl' : (1 / 3 : ℝ) ≤ ((l : ℝ) + 1) / ((l : ℝ) + 3) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
      linarith
    have hsl : M.card = 2 → l ≤ 2 := by
      intro hs2
      by_contra h
      have hl3 : 3 ≤ l := by omega
      have hl3' : (3 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl3
      have hfrac : (2 / 3 : ℝ) ≤ ((l : ℝ) + 1) / ((l : ℝ) + 3) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
      rw [hs2] at hmu_lb; norm_num at hmu_lb
      linarith
    -- Apply arithmetic dichotomy!
    have hdich := arith_K_dichotomy A.card B.card C.card M.card l hab hlb hs_12 hsl
    rcases hdich with hgen | ⟨hs1, ha0, hb0, hc0, hl0⟩ | ⟨hs1, hsmall⟩
    · -- General case: apply mubar_general_bound!
      set la := min A.card l
      set lb := min B.card l
      set K : ℝ := max (max
        (max ((B.card + C.card + M.card + 2 : ℝ) + (3 / 2 : ℝ) * (A.card + M.card : ℝ) +
            2 * ((M.card : ℝ) * (M.card : ℝ) + (M.card : ℝ) * (la : ℝ) + (M.card : ℝ) * (lb : ℝ)))
          ((B.card + C.card + M.card + 2 : ℝ) + (if lb > 0 then 4 * (M.card : ℝ) else 0)))
        (max ((B.card + C.card + M.card + 2 : ℝ) + 4 * ((M.card : ℝ) + (la : ℝ)))
          ((A.card + C.card + M.card + 1 : ℝ) + 3 + (if la > 0 then 4 * (M.card : ℝ) else 0))))
        ((A.card + C.card + M.card + 1 : ℝ) + 3 + 4 * ((M.card : ℝ) + (lb : ℝ)))
      have hK_ge1 : 1 ≤ K := by
        have : (1 : ℝ) ≤ (A.card + C.card + M.card + 1 : ℝ) + 3 + 4 * ((M.card : ℝ) + (lb : ℝ)) := by
          have := Nat.cast_nonneg (α := ℝ) A.card
          have := Nat.cast_nonneg (α := ℝ) C.card
          have := Nat.cast_nonneg (α := ℝ) M.card
          have := Nat.cast_nonneg (α := ℝ) lb
          linarith
        exact le_trans this (le_max_right _ _)
      have hgb := mubar_general_bound adj hirr hsym u1 u2 S1 S2 A B C hpart hu12 hu1_not hu2_not
        hd12 hd1A hd1B hd1C hd2A hd2B hd2C hdAB hdAC hdBC ⟨hu12, huno1⟩
        h1B_c h1C_c h1S1_c h2A_c h2C_c h2S2_c hAB_c l hl1 hl2 K hK_ge1
        (by rw [hS1_card, hS2_card, ← Nat.cast_min, ← Nat.cast_min]; exact le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _))
        (by rw [hS1_card, hS2_card]; exact le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _))
        (by rw [hS1_card, hS2_card, ← Nat.cast_min]; exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _))
        (by rw [hS1_card, hS2_card]; exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _))
        (by rw [hS1_card, hS2_card, ← Nat.cast_min]; exact le_max_right _ _) y
      have hsum_y_sq : ∑ i : Fin n, ∑ j : Fin n, (y i - y j) ^ 2 = 2 * (n : ℝ) := by
        rw [sum_sq_diff_eq, hy0, hy1]; ring
      rw [hsum_y_sq] at hgb
      have hμc_lb : (n : ℝ) / K ≤ μc := by
        have hKpos : 0 < K := by linarith
        have hsum_yc : (∑ i : Fin n, ∑ j : Fin n, if complAdj adj i j then (y i - y j) ^ 2 else 0) = 2 * μc := by
          linarith [hyq]
        rw [hsum_yc] at hgb
        rw [div_le_iff₀ hKpos]
        linarith
      have hn_cast : ((A.card + B.card + C.card + 2 * M.card + 2 : ℕ) : ℝ) = (n : ℝ) := by
        exact_mod_cast hn_eq.symm
      rw [hn_cast] at hgen
      linarith
    · -- P4 case: s = 1, a = b = c = 0, n = 4
      obtain ⟨⟨u, v⟩, hM_eq⟩ := Finset.card_eq_one.mp hs1
      have hA0 : A = ∅ := Finset.card_eq_zero.mp ha0
      have hB0 : B = ∅ := Finset.card_eq_zero.mp hb0
      have hC0 : C = ∅ := Finset.card_eq_zero.mp hc0
      have hS1_eq : S1 = {u} := by simp [S1, hM_eq]
      have hS2_eq : S2 = {v} := by simp [S2, hM_eq]
      have hp0 : (u, v) ∈ M := by simp [hM_eq]
      have ⟨h1v, hvu, hu2⟩ := hM.1 (u, v) hp0
      have hpart4 : ∀ i : Fin n, i = u1 ∨ i = u2 ∨ i = u ∨ i = v := by
        intro i
        rcases hpart i with rfl | rfl | h | h | h | h | h
        · left; rfl
        · right; left; rfl
        · right; right; left; rw [hS1_eq] at h; exact Finset.mem_singleton.mp h
        · right; right; right; rw [hS2_eq] at h; exact Finset.mem_singleton.mp h
        · simp [hA0] at h
        · simp [hB0] at h
        · simp [hC0] at h
      have hu1u : u1 ≠ u := fun h => hu1_not.1 (by rw [hS1_eq]; simp [h])
      have hu1v : u1 ≠ v := fun h => hu1_not.2.1 (by rw [hS2_eq]; simp [h])
      have hu2u : u2 ≠ u := fun h => hu2_not.1 (by rw [hS1_eq]; simp [h])
      have hu2v : u2 ≠ v := fun h => hu2_not.2.1 (by rw [hS2_eq]; simp [h])
      have huv : u ≠ v := fun h => Finset.disjoint_left.mp hd12
        (by rw [hS1_eq]; exact Finset.mem_singleton_self u)
        (by rw [hS2_eq, h]; exact Finset.mem_singleton_self v)
      have hsum4 : ∀ (g : Fin n → ℝ), ∑ i : Fin n, g i = g u1 + g u2 + g u + g v := by
        intro g
        have huniv : (Finset.univ : Finset (Fin n)) = {u1, u2, u, v} := by
          ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
          exact hpart4 i
        rw [huniv, Finset.sum_insert (by simp [hu12, hu1u, hu1v]),
          Finset.sum_insert (by simp [hu2u, hu2v]),
          Finset.sum_insert (by simp [huv]), Finset.sum_singleton]
        ring
      -- Both G and Gbar contain P4! So mu >= 1/2 and muc >= 1/2!
      have hmu_half : (1 / 2 : ℝ) ≤ μ := by
        have hq := p4_quad_ge_half (xu v) (xu u) (xu u1) (xu u2) (by linarith [hsum4 xu])
        have hsq4 := hsum4 (fun i => xu i ^ 2)
        have hsum_ge : 2 * ((xu v - xu u) ^ 2 + (xu v - xu u1) ^ 2 + (xu u - xu u2) ^ 2) ≤
            ∑ i : Fin n, ∑ j : Fin n, if adj i j then (xu i - xu j) ^ 2 else 0 := by
          have h44 : ∀ (g : Fin n → Fin n → ℝ), ∑ i : Fin n, ∑ j : Fin n, g i j =
              (g u1 u1 + g u1 u2 + g u1 u + g u1 v) +
              (g u2 u1 + g u2 u2 + g u2 u + g u2 v) +
              (g u u1 + g u u2 + g u u + g u v) +
              (g v u1 + g v u2 + g v u + g v v) := fun g => by
            rw [hsum4]; simp_rw [hsum4]
          rw [h44]
          have hnn : ∀ i j, 0 ≤ if adj i j then (xu i - xu j) ^ 2 else 0 := fun i j => by
            split_ifs <;> positivity
          have e1 : adj u1 v := h1v
          have e2 : adj v u1 := hsym _ _ h1v
          have e3 : adj v u := hvu
          have e4 : adj u v := hsym _ _ hvu
          have e5 : adj u u2 := hu2
          have e6 : adj u2 u := hsym _ _ hu2
          simp only [e1, e2, e3, e4, e5, e6, ↓reduceIte]
          linarith [hnn u1 u1, hnn u1 u2, hnn u1 u, hnn u2 u1, hnn u2 u2, hnn u2 v,
            hnn u u1, hnn u u, hnn v u2, hnn v v,
            show (xu u1 - xu v) ^ 2 = (xu v - xu u1) ^ 2 by ring,
            show (xu u - xu v) ^ 2 = (xu v - xu u) ^ 2 by ring,
            show (xu u2 - xu u) ^ 2 = (xu u - xu u2) ^ 2 by ring]
        linarith
      have hmuc_half : (1 / 2 : ℝ) ≤ μc := by
        have hq := p4_quad_ge_half (y u1) (y u2) (y u) (y v) (by linarith [hsum4 y])
        have hsq4 := hsum4 (fun i => y i ^ 2)
        have hsum_ge : 2 * ((y u1 - y u2) ^ 2 + (y u1 - y u) ^ 2 + (y u2 - y v) ^ 2) ≤
            ∑ i : Fin n, ∑ j : Fin n, if complAdj adj i j then (y i - y j) ^ 2 else 0 := by
          have h44 : ∀ (g : Fin n → Fin n → ℝ), ∑ i : Fin n, ∑ j : Fin n, g i j =
              (g u1 u1 + g u1 u2 + g u1 u + g u1 v) +
              (g u2 u1 + g u2 u2 + g u2 u + g u2 v) +
              (g u u1 + g u u2 + g u u + g u v) +
              (g v u1 + g v u2 + g v u + g v v) := fun g => by
            rw [hsum4]; simp_rw [hsum4]
          rw [h44]
          have hnn : ∀ i j, 0 ≤ if complAdj adj i j then (y i - y j) ^ 2 else 0 := fun i j => by
            split_ifs <;> positivity
          have e1 : complAdj adj u1 u2 := ⟨hu12, huno1⟩
          have e2 : complAdj adj u2 u1 := complAdj_symm adj hsym _ _ e1
          have e3 : complAdj adj u1 u := h1S1_c u (by rw [hS1_eq]; simp)
          have e4 : complAdj adj u u1 := complAdj_symm adj hsym _ _ e3
          have e5 : complAdj adj u2 v := h2S2_c v (by rw [hS2_eq]; simp)
          have e6 : complAdj adj v u2 := complAdj_symm adj hsym _ _ e5
          simp only [e1, e2, e3, e4, e5, e6, ↓reduceIte]
          linarith [hnn u1 u1, hnn u1 v, hnn u2 u2, hnn u2 u, hnn u u2, hnn u u,
            hnn u v, hnn v u1, hnn v u, hnn v v,
            show (y u2 - y u1) ^ 2 = (y u1 - y u2) ^ 2 by ring,
            show (y u - y u1) ^ 2 = (y u1 - y u) ^ 2 by ring,
            show (y v - y u2) ^ 2 = (y u2 - y v) ^ 2 by ring]
        linarith
      linarith
    · -- 19 small cases with s = 1, 5 <= n <= 9
      obtain ⟨⟨u, v⟩, hM_eq⟩ := Finset.card_eq_one.mp hs1
      have hS1_eq : S1 = {u} := by simp [S1, hM_eq]
      have hS2_eq : S2 = {v} := by simp [S2, hM_eq]
      have hu1u : u1 ≠ u := fun h => hu1_not.1 (by rw [hS1_eq]; simp [h])
      have hu1v : u1 ≠ v := fun h => hu1_not.2.1 (by rw [hS2_eq]; simp [h])
      have hu2u : u2 ≠ u := fun h => hu2_not.1 (by rw [hS1_eq]; simp [h])
      have hu2v : u2 ≠ v := fun h => hu2_not.2.1 (by rw [hS2_eq]; simp [h])
      have huv : u ≠ v := fun h => Finset.disjoint_left.mp hd12
        (by rw [hS1_eq]; exact Finset.mem_singleton_self u)
        (by rw [hS2_eq, h]; exact Finset.mem_singleton_self v)
      have hsm := mubar_s1_small_case adj hsym u1 u2 u v A B C
        (fun i => by
          rcases hpart i with rfl | rfl | h | h | h | h | h
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · rw [hS1_eq, Finset.mem_singleton] at h; exact Or.inr (Or.inr (Or.inl h))
          · rw [hS2_eq, Finset.mem_singleton] at h; exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
        hu12 hu1u hu1v hu2u hu2v huv
        ⟨hu1_not.2.2.1, hu1_not.2.2.2.1, hu1_not.2.2.2.2⟩
        ⟨hu2_not.2.2.1, hu2_not.2.2.2.1, hu2_not.2.2.2.2⟩
        ⟨Finset.disjoint_left.mp hd1A (by rw [hS1_eq]; simp),
         Finset.disjoint_left.mp hd1B (by rw [hS1_eq]; simp),
         Finset.disjoint_left.mp hd1C (by rw [hS1_eq]; simp)⟩
        ⟨Finset.disjoint_left.mp hd2A (by rw [hS2_eq]; simp),
         Finset.disjoint_left.mp hd2B (by rw [hS2_eq]; simp),
         Finset.disjoint_left.mp hd2C (by rw [hS2_eq]; simp)⟩
        hdAB hdAC hdBC ⟨hu12, huno1⟩ (h1S1_c u (by rw [hS1_eq]; simp)) (h2S2_c v (by rw [hS2_eq]; simp))
        h1B_c h1C_c h2A_c h2C_c hAB_c l
        (hl1 u (by rw [hS1_eq]; simp)) (hl2 v (by rw [hS2_eq]; simp)) hsmall y hy0
      rw [hy1, mul_one, hyq] at hsm
      rw [hs1] at hmu_lb; norm_num at hmu_lb
      have hsum_frac : ((l : ℝ) + 1) / ((l : ℝ) + 3) + 2 / ((l : ℝ) + 3) = 1 := by
        field_simp; ring
      linarith

private lemma mu2_add_compl_ge_one (adj : Fin n → Fin n → Prop) [DecidableRel adj]
    (hirr : ∀ i, ¬ adj i i) (hsym : ∀ i j, adj i j → adj j i) (hn : 2 ≤ n) :
    1 ≤ mu2 adj hsym (by omega) + mu2 (complAdj adj) (complAdj_symm adj hsym) (by omega) := by
  have hμ_nn := mu2_nonneg adj hirr hsym (by omega)
  have hμc_nn := mu2_nonneg (complAdj adj) (complAdj_irrefl adj) (complAdj_symm adj hsym) (by omega)
  by_cases h1 : 1 ≤ mu2 adj hsym (by omega)
  · linarith
  by_cases h2 : 1 ≤ mu2 (complAdj adj) (complAdj_symm adj hsym) (by omega)
  · linarith
  push_neg at h1 h2
  have hn_lt : (1 : ℝ) < (n : ℝ) := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  obtain ⟨x, hx0, hx1, hLx, hxq⟩ := exists_fiedler_vec adj hirr hsym (by omega) (by linarith)
  obtain ⟨y, hy0, hy1, hLy, hyq⟩ := exists_fiedler_vec (complAdj adj) (complAdj_irrefl adj)
    (complAdj_symm adj hsym) (by omega) (by linarith)
  obtain ⟨v1, v2, hv1_pos, hv2_neg, hv1_max, hv2_min, hx_diam⟩ :=
    exists_max_min_of_sum_zero_sq_one (by omega) x hx0 hx1
  obtain ⟨w1, w2, hw1_pos, hw2_neg, hw1_max, hw2_min, hy_diam⟩ :=
    exists_max_min_of_sum_zero_sq_one (by omega) y hy0 hy1
  by_cases hd : (y w1 - y w2) ^ 2 ≤ (x v1 - x v2) ^ 2
  · exact mu2_add_compl_ge_one_wlog adj hirr hsym hn h1 h2 x y hx0 hx1 hLx hxq hy0 hy1 hLy hyq
      v1 v2 w1 w2 hv1_pos hv2_neg hv1_max hv2_min hx_diam hw1_pos hw2_neg hw1_max hw2_min hy_diam hd
  · -- Swap G and Gbar
    have hcc : complAdj (complAdj adj) = adj := by
      ext i j; simp only [complAdj]; constructor
      · rintro ⟨hne, hna⟩; by_contra h; exact hna ⟨hne, h⟩
      · intro h; exact ⟨fun heq => hirr i (heq ▸ h), fun hc => hc.2 h⟩
    have hμ_eq : mu2 (complAdj (complAdj adj)) (complAdj_symm (complAdj adj) (complAdj_symm adj hsym))
        (by omega) = mu2 adj hsym (by omega) := by
      simp only [hcc]
    have hres := mu2_add_compl_ge_one_wlog (complAdj adj) (complAdj_irrefl adj)
      (complAdj_symm adj hsym) hn h2 (by rw [hμ_eq]; exact h1)
      y x hy0 hy1 hLy hyq hx0 hx1
      (by
        intro i; rw [hμ_eq]
        convert hLx i using 1
        exact Finset.sum_congr rfl fun j _ => by simp [hcc])
      (by
        rw [hμ_eq]
        convert hxq using 1
        congr 1
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by simp [hcc])
      w1 w2 v1 v2 hw1_pos hw2_neg hw1_max hw2_min hy_diam hv1_pos hv2_neg hv1_max hv2_min hx_diam
      (le_of_not_ge hd)
    rw [hμ_eq] at hres
    linarith

end EinollahzadehKarkhaneei

section MainProof

private lemma main_proof : ∀ (n : ℕ) (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian),
    A.trace = 0 →
    (1 / ((n : ℝ) - 1)) * ∑ i, ∑ j, (if i = j then 0 else |A i j - (A i i + A j j) / 2|)
      ≤ ∑ i, |hA.eigenvalues i| := by
  intro n hn A hA htr
  have hA_sym : ∀ i j : Fin n, A i j = A j i := fun i j => by
    have := congr_fun (congr_fun hA j) i
    simpa [Matrix.conjTranspose_apply, star_trivial] using this
  let adj : Fin n → Fin n → Prop := fun i j => i ≠ j ∧ A i j - (A i i + A j j) / 2 < 0
  haveI : DecidableRel adj := fun i j => by unfold adj; infer_instance
  have hirr : ∀ i, ¬ adj i i := fun i h => h.1 rfl
  have hsym : ∀ i j, adj i j → adj j i := fun i j ⟨hne, hlt⟩ =>
    ⟨hne.symm, by rw [hA_sym j i]; linarith⟩
  let s : Fin n → Fin n → ℝ := fun i j =>
    if i = j then 0 else if adj i j then -1 else 1
  have hs_sym : ∀ i j, s i j = s j i := fun i j => by
    simp only [s]
    by_cases h : i = j
    · subst h; simp
    · have h' : j ≠ i := Ne.symm h
      simp only [h, h', ↓reduceIte]
      by_cases ha : adj i j
      · simp [ha, hsym i j ha]
      · have ha' : ¬ adj j i := fun hji => ha (hsym j i hji)
        simp [ha, ha']
  have habs_eq : ∀ i j, (if i = j then (0 : ℝ) else |A i j - (A i i + A j j) / 2|) =
      s i j * (A i j - (A i i + A j j) / 2) := fun i j => by
    simp only [s]
    by_cases h : i = j
    · subst h; simp
    · simp only [h, ↓reduceIte, adj, ne_eq, not_false_eq_true, true_and]
      split_ifs with hlt
      · rw [abs_of_neg hlt]; ring
      · push_neg at hlt; rw [abs_of_nonneg hlt]; ring
  let B : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
    if i = j then -(∑ k : Fin n, s i k) else s i j
  have htrAB : (A * B).trace =
      ∑ i : Fin n, ∑ j : Fin n, (if i = j then (0 : ℝ) else |A i j - (A i i + A j j) / 2|) := by
    simp_rw [habs_eq]
    have h1 : (A * B).trace = ∑ i : Fin n, ∑ j : Fin n, A i j * B j i := by
      simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    rw [h1]
    have h2 : (∑ i : Fin n, ∑ j : Fin n, A i j * B j i) =
        (∑ i : Fin n, ∑ j : Fin n, s i j * A i j) -
        (∑ i : Fin n, A i i * ∑ k : Fin n, s i k) := by
      have hsplit : ∀ i j : Fin n, A i j * B j i =
          s i j * A i j - (if i = j then A i i * ∑ k : Fin n, s i k else 0) := by
        intro i j
        simp only [B, Matrix.of_apply]
        by_cases h : i = j
        · subst h; simp [s]
        · have h' : j ≠ i := Ne.symm h
          simp only [h, h', ↓reduceIte, sub_zero]
          rw [hs_sym j i]; ring
      simp only [hsplit, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have h3 : (∑ i : Fin n, ∑ j : Fin n, s i j * (A i j - (A i i + A j j) / 2)) =
        (∑ i : Fin n, ∑ j : Fin n, s i j * A i j) -
        (∑ i : Fin n, A i i * ∑ k : Fin n, s i k) := by
      have hexp : ∀ i j : Fin n, s i j * (A i j - (A i i + A j j) / 2) =
          s i j * A i j - (1 / 2 : ℝ) * (s i j * A i i) - (1 / 2 : ℝ) * (s i j * A j j) :=
        fun i j => by ring
      simp_rw [hexp, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hsym_sum : (∑ i : Fin n, ∑ j : Fin n, s i j * A j j) =
          ∑ i : Fin n, ∑ j : Fin n, s i j * A i i := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hs_sym j i]
      rw [hsym_sum]
      have hfac : (∑ i : Fin n, ∑ j : Fin n, s i j * A i i) =
          ∑ i : Fin n, A i i * ∑ k : Fin n, s i k := by
        refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hfac]; ring
    rw [h2, h3]
  have hB_quad : ∀ v : Fin n → ℝ, dotProduct v (B *ᵥ v) =
      (1 / 2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, if adj i j then (v i - v j) ^ 2 else 0) -
      (1 / 2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, if complAdj adj i j then (v i - v j) ^ 2 else 0) := by
    intro v
    have h1 : dotProduct v (B *ᵥ v) =
        -(1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, s i j * (v i - v j) ^ 2 := by
      have hmul : ∀ i : Fin n, (B *ᵥ v) i = ∑ j : Fin n, s i j * (v j - v i) := by
        intro i
        simp only [Matrix.mulVec, dotProduct, B, Matrix.of_apply]
        have hsp : ∀ j : Fin n, (if i = j then -(∑ k : Fin n, s i k) else s i j) * v j =
            s i j * v j - (if j = i then (∑ k : Fin n, s i k) * v i else 0) := by
          intro j
          by_cases h : j = i
          · subst h; simp [s]
          · have h' : i ≠ j := Ne.symm h
            simp [h, h']
        simp_rw [hsp]
        rw [Finset.sum_sub_distrib, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte, Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hd : dotProduct v (B *ᵥ v) = ∑ i : Fin n, ∑ j : Fin n, s i j * v i * (v j - v i) := by
        simp only [dotProduct, hmul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      have hd2 : (∑ i : Fin n, ∑ j : Fin n, s i j * v i * (v j - v i)) =
          ∑ i : Fin n, ∑ j : Fin n, s i j * v j * (v i - v j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hs_sym j i]
      have h2d : 2 * dotProduct v (B *ᵥ v) = -∑ i : Fin n, ∑ j : Fin n, s i j * (v i - v j) ^ 2 := by
        rw [two_mul, hd]
        conv_lhs => arg 2; rw [hd2]
        rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      linarith
    rw [h1]
    have hs_split : ∀ i j : Fin n, s i j * (v i - v j) ^ 2 =
        (if complAdj adj i j then (v i - v j) ^ 2 else 0) -
        (if adj i j then (v i - v j) ^ 2 else 0) := by
      intro i j
      simp only [s, complAdj]
      by_cases h : i = j
      · subst h; simp [hirr i]
      · by_cases ha : adj i j
        · simp [h, ha]
        · simp [h, ha]
    simp_rw [hs_split, Finset.sum_sub_distrib]
    ring
  -- Now use mu2(G) + mu2(Gbar) >= 1 to pick shift c!
  set μ := mu2 adj hsym (by omega)
  set μc := mu2 (complAdj adj) (complAdj_symm adj hsym) (by omega)
  have hμ_nn : 0 ≤ μ := mu2_nonneg adj hirr hsym (by omega)
  have hμc_nn : 0 ≤ μc := mu2_nonneg (complAdj adj) (complAdj_irrefl adj) (complAdj_symm adj hsym) (by omega)
  have hsum_ge1 : 1 ≤ μ + μc := mu2_add_compl_ge_one adj hirr hsym hn
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set c : ℝ := max (-((n : ℝ) - 1)) (1 - 2 * μ)
  have hc_lo : -((n : ℝ) - 1) ≤ c := le_max_left _ _
  have hc_hi : c ≤ (n : ℝ) - 1 := max_le (by linarith) (by linarith)
  have hc_mu : 1 - 2 * μ ≤ c := le_max_right _ _
  have hc_muc : c ≤ 2 * μc - 1 := max_le (by linarith) (by linarith)
  -- For every unit vector w, |w^T (B + c I) w| <= n - 1
  have hbound : ∀ w : Fin n → ℝ, (∑ i : Fin n, w i ^ 2 = 1) →
      |dotProduct w ((B + c • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ w)| ≤ (n : ℝ) - 1 := by
    intro w hw1
    set α : ℝ := (∑ i : Fin n, w i) / (n : ℝ)
    set v : Fin n → ℝ := fun i => w i - α
    have hn_ne : (n : ℝ) ≠ 0 := by linarith
    have hv_sum : ∑ i : Fin n, v i = 0 := by
      simp only [v, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, α]
      field_simp [hn_ne]; ring
    have hv_sq : ∑ i : Fin n, v i ^ 2 + (n : ℝ) * α ^ 2 = 1 := by
      have h1 : ∑ i : Fin n, v i ^ 2 = (∑ i : Fin n, w i ^ 2) - (n : ℝ) * α ^ 2 := by
        have hexp : ∀ i, v i ^ 2 = w i ^ 2 - 2 * α * w i + α ^ 2 := fun i => by simp only [v]; ring
        simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hα : ∑ i : Fin n, w i = (n : ℝ) * α := by simp only [α]; field_simp [hn_ne]
        rw [hα]; ring
      linarith
    have hv_sq_nn : 0 ≤ ∑ i : Fin n, v i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hdiff_eq : ∀ i j, w i - w j = v i - v j := fun i j => by simp only [v]; ring
    have hBw : dotProduct w (B *ᵥ w) = dotProduct v (B *ᵥ v) := by
      rw [hB_quad w, hB_quad v]; simp_rw [hdiff_eq]
    have hIw : dotProduct w ((c • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ w) = c := by
      rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
      have : dotProduct w w = 1 := by simpa [dotProduct, sq] using hw1
      rw [this, mul_one]
    rw [Matrix.add_mulVec, dotProduct_add, hBw, hIw]
    have hL_ge : μ * (∑ i : Fin n, v i ^ 2) ≤
        (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, if adj i j then (v i - v j) ^ 2 else 0 :=
      mu2_le_quadForm adj hirr hsym (by omega) v hv_sum
    have hLc_ge : μc * (∑ i : Fin n, v i ^ 2) ≤
        (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, if complAdj adj i j then (v i - v j) ^ 2 else 0 :=
      mu2_le_quadForm (complAdj adj) (complAdj_irrefl adj) (complAdj_symm adj hsym)
        (by omega) v hv_sum
    have htot := sum_adj_add_compl adj hirr (fun i j => (v i - v j) ^ 2) (fun i => by ring)
    have htot_eq : ∑ i : Fin n, ∑ j : Fin n, (v i - v j) ^ 2 = 2 * (n : ℝ) * ∑ i : Fin n, v i ^ 2 := by
      rw [sum_sq_diff_eq, hv_sum]; ring
    have hBv := hB_quad v
    have hna2_nn : 0 ≤ (n : ℝ) * α ^ 2 := by positivity
    have h1 : (1 - 2 * μ) * (∑ i : Fin n, v i ^ 2) ≤ c * (∑ i : Fin n, v i ^ 2) :=
      mul_le_mul_of_nonneg_right hc_mu hv_sq_nn
    have h2 : c * (∑ i : Fin n, v i ^ 2) ≤ (2 * μc - 1) * (∑ i : Fin n, v i ^ 2) :=
      mul_le_mul_of_nonneg_right hc_muc hv_sq_nn
    have h3 : -((n : ℝ) - 1) * ((n : ℝ) * α ^ 2) ≤ c * ((n : ℝ) * α ^ 2) :=
      mul_le_mul_of_nonneg_right hc_lo hna2_nn
    have h4 : c * ((n : ℝ) * α ^ 2) ≤ ((n : ℝ) - 1) * ((n : ℝ) * α ^ 2) :=
      mul_le_mul_of_nonneg_right hc_hi hna2_nn
    have hc_split : c = c * (∑ i : Fin n, v i ^ 2) + c * ((n : ℝ) * α ^ 2) := by
      calc c = c * 1 := (mul_one c).symm
        _ = c * (∑ i : Fin n, v i ^ 2 + (n : ℝ) * α ^ 2) := by rw [hv_sq]
        _ = c * (∑ i : Fin n, v i ^ 2) + c * ((n : ℝ) * α ^ 2) := mul_add _ _ _
    have hn1_split : ((n : ℝ) - 1) = ((n : ℝ) - 1) * (∑ i : Fin n, v i ^ 2) + ((n : ℝ) - 1) * ((n : ℝ) * α ^ 2) := by
      calc ((n : ℝ) - 1) = ((n : ℝ) - 1) * 1 := (mul_one _).symm
        _ = ((n : ℝ) - 1) * (∑ i : Fin n, v i ^ 2 + (n : ℝ) * α ^ 2) := by rw [hv_sq]
        _ = _ := mul_add _ _ _
    rw [abs_le]
    constructor <;> linarith
  -- Now finish via spectral decomposition of A!
  set C : Matrix (Fin n) (Fin n) ℝ := B + c • (1 : Matrix (Fin n) (Fin n) ℝ)
  have htrAC : (A * C).trace = (A * B).trace := by
    simp only [C, Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.mul_one,
      Matrix.trace_smul, smul_eq_mul, htr, mul_zero, add_zero]
  have hle_sum : (A * B).trace ≤ ((n : ℝ) - 1) * ∑ k : Fin n, |hA.eigenvalues k| := by
    rw [← htrAC, trace_mul_eq_sum_eigenvalues hA, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hb := hbound (⇑(hA.eigenvectorBasis k)) (sum_sq_eigenvectorBasis hA k)
    have habs : hA.eigenvalues k * dotProduct (⇑(hA.eigenvectorBasis k)) (C *ᵥ ⇑(hA.eigenvectorBasis k)) ≤
        |hA.eigenvalues k| * |dotProduct (⇑(hA.eigenvectorBasis k)) (C *ᵥ ⇑(hA.eigenvectorBasis k))| := by
      rw [← abs_mul]; exact le_abs_self _
    have h2 : |hA.eigenvalues k| * |dotProduct (⇑(hA.eigenvectorBasis k)) (C *ᵥ ⇑(hA.eigenvectorBasis k))| ≤
        |hA.eigenvalues k| * ((n : ℝ) - 1) :=
      mul_le_mul_of_nonneg_left hb (abs_nonneg _)
    linarith
  rw [htrAB] at hle_sum
  have hpos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  calc (1 / ((n : ℝ) - 1)) * ∑ i, ∑ j, (if i = j then 0 else |A i j - (A i i + A j j) / 2|)
      = (∑ i, ∑ j, (if i = j then 0 else |A i j - (A i i + A j j) / 2|)) / ((n : ℝ) - 1) := by ring
    _ ≤ ∑ i, |hA.eigenvalues i| := by rw [div_le_iff₀ hpos]; linarith

end MainProof

end Mo319054

theorem OMA.solution : type_of% @OMA.S_mo_319054.main := Mo319054.main_proof
