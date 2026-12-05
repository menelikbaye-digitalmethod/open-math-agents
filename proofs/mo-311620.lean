import OMAStatements.S_mo_311620

namespace OMA.P_mo_311620

open Matrix

private lemma det_one_sub_eq_sum_minors {r : ℕ} (B : Matrix (Fin r) (Fin r) ℝ) :
    (1 - B).det = ∑ T : Finset (Fin r),
      (-1 : ℝ) ^ T.card *
        (B.submatrix (fun i : T => (i : Fin r)) (fun j : T => (j : Fin r))).det := by
  have h1 : (1 - B).det = B.charpoly.eval 1 := by
    simp [Matrix.eval_charpoly, Matrix.scalar_apply]
  rw [h1, Polynomial.eval_eq_sum_range, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  simp only [one_pow, mul_one]
  rw [← Finset.sum_range_reflect]
  have hfib : (∑ k ∈ Finset.range (r + 1),
      ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin r) => T.card = k),
        (-1 : ℝ) ^ T.card *
          (B.submatrix (fun i : T => (i : Fin r)) (fun j : T => (j : Fin r))).det) =
      ∑ T : Finset (Fin r), (-1 : ℝ) ^ T.card *
        (B.submatrix (fun i : T => (i : Fin r)) (fun j : T => (j : Fin r))).det := by
    refine Finset.sum_fiberwise_of_maps_to (t := Finset.range (r + 1)) ?_ _
    intro T _
    rw [Finset.mem_range, Nat.lt_succ_iff]
    simpa using Finset.card_le_univ T
  rw [← hfib]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range, Nat.lt_succ_iff] at hk
  have hsub : r + 1 - 1 - k = Fintype.card (Fin r) - k := by simp
  rw [hsub, Matrix.charpoly_coeff_eq_sum_minors B k (by simpa using hk), Finset.mul_sum]
  have hfilt : (Finset.univ.filter (fun T : Finset (Fin r) => T.card = k)) =
      Finset.powersetCard k Finset.univ := by
    ext T
    simp [Finset.mem_powersetCard]
  rw [hfilt]
  refine Finset.sum_congr rfl fun T hT => ?_
  rw [(Finset.mem_powersetCard.mp hT).2]

private lemma det_submatrix_transpose_diagonal_mul {n r : ℕ}
    (U : Matrix (Fin n) (Fin r) ℝ) (d : Fin n → ℝ) (T : Finset (Fin r)) :
    ((U.transpose * Matrix.diagonal d * U).submatrix
        (fun i : T => (i : Fin r)) (fun j : T => (j : Fin r))).det =
      ∑ J : Finset (Fin n), S_mo_311620.minorSq U J T * ∏ j ∈ J, d j := by
  let A : Matrix T (Fin n) ℝ := (U.submatrix id (fun j : T => (j : Fin r))).transpose
  let C_mat : Matrix (Fin n) T ℝ :=
    Matrix.diagonal d * U.submatrix id (fun j : T => (j : Fin r))
  have hmul_sub :
      (U.transpose * Matrix.diagonal d * U).submatrix
        (fun i : T => (i : Fin r)) (fun j : T => (j : Fin r)) = A * C_mat := by
    ext i j
    simp [A, C_mat, Matrix.mul_apply, Matrix.diagonal_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hmul_sub]
  let D := (Matrix.detRowAlternating : (T → ℝ) [⋀^T]→ₗ[ℝ] ℝ)
  have hdet_eq : (A * C_mat).det =
      D.toMultilinearMap (fun i : T => ∑ k : Fin n, A i k • C_mat k) := by
    change D (A * C_mat) = D (fun i : T => ∑ k : Fin n, A i k • C_mat k)
    congr 1
    ext i j
    simp [Matrix.mul_apply]
  rw [hdet_eq, MultilinearMap.map_sum D.toMultilinearMap (fun i k => A i k • C_mat k)]
  have hsmul : ∀ f : T → Fin n,
      D.toMultilinearMap (fun i : T => A i (f i) • C_mat (f i)) =
        (∏ i : T, A i (f i)) * D (fun i : T => C_mat (f i)) := fun f => by
    simpa [smul_eq_mul] using D.toMultilinearMap.map_smul_univ (fun i => A i (f i)) (fun i => C_mat (f i))
  simp_rw [hsmul]
  have hinj : (∑ f : T → Fin n, (∏ i : T, A i (f i)) * D (fun i : T => C_mat (f i))) =
      ∑ f ∈ Finset.univ.filter Function.Injective,
        (∏ i : T, A i (f i)) * D (fun i : T => C_mat (f i)) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun f _ hf => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    rw [Function.not_injective_iff] at hf
    obtain ⟨i₁, i₂, hfeq, hne⟩ := hf
    have hzero : D (fun i : T => C_mat (f i)) = 0 :=
      D.map_eq_zero_of_eq (fun i : T => C_mat (f i)) (by simp [hfeq]) hne
    simp [hzero]
  rw [hinj, ← Finset.sum_fiberwise (Finset.univ.filter Function.Injective) (fun f => Finset.univ.image f)]
  refine Finset.sum_congr rfl fun J _ => ?_
  by_cases hTJ : T.card = J.card
  · let e₀ := S_mo_311620.rowEquiv T J hTJ
    let M : Matrix T T ℝ := U.submatrix (fun i : T => (e₀ i : Fin n)) (fun j : T => (j : Fin r))
    have hbij : (∑ f ∈ (Finset.univ.filter Function.Injective).filter (fun f => Finset.univ.image f = J),
        (∏ i : T, A i (f i)) * D (fun i : T => C_mat (f i))) =
        ∑ σ : Equiv.Perm T,
          (∏ i : T, M (σ i) i) * ((Equiv.Perm.sign σ : ℝ) * D (fun i : T => C_mat (e₀ i))) := by
      refine Finset.sum_bij'
        (fun f hf =>
          have hmem : ∀ i : T, f i ∈ J := fun i => by
            simp only [Finset.mem_filter] at hf
            rw [← hf.2]
            exact Finset.mem_image_of_mem f (Finset.mem_univ i)
          have hfinj : Function.Injective f := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
          have hginj : Function.Injective (fun i : T => e₀.symm ⟨f i, hmem i⟩) := fun a b hab => by
            apply hfinj
            have h1 := congrArg (fun x => (e₀ x : Fin n)) hab
            simpa using h1
          Equiv.ofBijective (fun i : T => e₀.symm ⟨f i, hmem i⟩)
            (Finite.injective_iff_bijective.mp hginj))
        (fun σ _ i => (e₀ (σ i) : Fin n)) ?_ ?_ ?_ ?_ ?_
      · intro f hf
        simp
      · intro σ _
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, ?_⟩
        · intro a b hab
          apply σ.injective
          apply e₀.injective
          exact Subtype.ext hab
        · ext y
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨i, rfl⟩
            exact (e₀ (σ i)).2
          · intro hy
            refine ⟨σ.symm (e₀.symm ⟨y, hy⟩), ?_⟩
            simp
      · intro f hf
        ext i
        dsimp only
        simp
      · intro σ _
        ext i
        dsimp only
        simp
      · intro f hf
        dsimp only
        have hcomp : (fun i : T => C_mat (f i)) =
            (fun i : T => C_mat (e₀ i)) ∘
              (Equiv.ofBijective (fun i : T => e₀.symm ⟨f i, by
                simp only [Finset.mem_filter] at hf
                rw [← hf.2]
                exact Finset.mem_image_of_mem f (Finset.mem_univ i)⟩)
              (Finite.injective_iff_bijective.mp (fun a b hab => by
                apply (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
                have h1 := congrArg (fun x => (e₀ x : Fin n)) hab
                simpa using h1))) := by
          ext i j
          simp
        rw [hcomp, D.map_perm]
        simp [A, M, Units.smul_def, zsmul_eq_mul]
    rw [hbij]
    have hsum_perm : (∑ σ : Equiv.Perm T,
        (∏ i : T, M (σ i) i) * ((Equiv.Perm.sign σ : ℝ) * D (fun i : T => C_mat (e₀ i)))) =
        M.det * D (fun i : T => C_mat (e₀ i)) := by
      rw [Matrix.det_apply', Finset.sum_mul]
      refine Finset.sum_congr rfl fun σ _ => by ring
    rw [hsum_perm]
    have hC_det : D (fun i : T => C_mat (e₀ i)) = (∏ j ∈ J, d j) * M.det := by
      have hmat : Matrix.of (fun i : T => C_mat (e₀ i)) =
          Matrix.diagonal (fun i : T => d (e₀ i)) * M := by
        ext i j
        simp [C_mat, M, Matrix.mul_apply, Matrix.diagonal_apply]
      change (Matrix.of (fun i : T => C_mat (e₀ i))).det = _
      rw [hmat, Matrix.det_mul, Matrix.det_diagonal]
      congr 1
      refine Finset.prod_bij (fun i _ => (e₀ i : Fin n)) (fun i _ => (e₀ i).2)
        (fun _ _ _ _ h => e₀.injective (Subtype.ext h))
        (fun y hy => ⟨e₀.symm ⟨y, hy⟩, Finset.mem_univ _, by simp⟩)
        (fun _ _ => rfl)
    rw [hC_det]
    simp only [S_mo_311620.minorSq, dif_pos hTJ]
    change M.det * ((∏ j ∈ J, d j) * M.det) = M.det ^ 2 * ∏ j ∈ J, d j
    ring
  · have hemp : (Finset.univ.filter Function.Injective).filter (fun f : T → Fin n => Finset.univ.image f = J) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
      have hcard := congrArg Finset.card hf.2
      rw [Finset.card_image_of_injective Finset.univ hf.1, Finset.card_univ, Fintype.card_coe] at hcard
      exact hTJ hcard
    rw [hemp, Finset.sum_empty]
    simp [S_mo_311620.minorSq, hTJ]

end OMA.P_mo_311620

theorem OMA.solution : type_of% @OMA.S_mo_311620.main := by
  intro n r U eigenvalue t _
  rw [OMA.P_mo_311620.det_one_sub_eq_sum_minors]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [OMA.P_mo_311620.det_submatrix_transpose_diagonal_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [Finset.prod_inv_distrib, div_eq_mul_inv]
  ring
