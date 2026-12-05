import OMAStatements.S_mo_194000
import Mathlib

namespace OMA.P_mo_194000
open Matrix Module

variable {m n : ℕ}

lemma rank_range (A : Matrix (Fin m) (Fin n) ℤ) (hA : (A * A.transpose).det ≠ 0) :
    finrank ℤ (LinearMap.range A.mulVecLin) = m := by
  apply le_antisymm
  · calc finrank ℤ (LinearMap.range A.mulVecLin) ≤ finrank ℤ (Fin m → ℤ) :=
          Submodule.finrank_le _
      _ = m := by simp
  · have hli := Matrix.linearIndependent_cols_of_det_ne_zero hA
    let v : Fin m → LinearMap.range A.mulVecLin := fun j =>
      ⟨(A * A.transpose).col j, ⟨A j, by
        ext r; simp [Matrix.mulVec, Matrix.mul_apply, dotProduct, Matrix.col]⟩⟩
    have hv : LinearIndependent ℤ v := by
      apply LinearIndependent.of_comp (LinearMap.range A.mulVecLin).subtype
      exact hli
    simpa using hv.fintype_card_le_finrank

lemma index_eq (R : Submodule ℤ (Fin m → ℤ)) (c : Basis (Fin m) ℤ R) :
    (R.toAddSubgroup.index : ℤ) =
      |(Matrix.of fun r j => (c j : Fin m → ℤ) r).det| := by
  have h := Submodule.natAbs_det_basis_change (Pi.basisFun ℤ (Fin m)) R c
  have h2 : R.toAddSubgroup.index = Nat.card ((Fin m → ℤ) ⧸ R) := rfl
  rw [h2, ← h, Basis.det_apply]
  simp only [Int.natCast_natAbs]
  congr 2

lemma complete {ι : Type} [Fintype ι] (A : Matrix (Fin m) (Fin n) ℤ)
    (b : Basis ι ℤ (LinearMap.ker A.mulVecLin))
    (c : Basis (Fin m) ℤ (LinearMap.range A.mulVecLin))
    (s : Fin m → (Fin n → ℤ)) (hs : ∀ j, A *ᵥ s j = (c j : Fin m → ℤ)) :
    ∃ wb : Basis (ι ⊕ Fin m) ℤ (Fin n → ℤ),
      ∀ k, wb k = Sum.elim (fun i => (b i : Fin n → ℤ)) s k := by
  let w : ι ⊕ Fin m → (Fin n → ℤ) := Sum.elim (fun i => (b i : Fin n → ℤ)) s
  have hbli : LinearIndependent ℤ (fun i => (b i : Fin n → ℤ)) :=
    b.linearIndependent.map' (LinearMap.ker A.mulVecLin).subtype (Submodule.ker_subtype _)
  have hcli : LinearIndependent ℤ (fun j => (c j : Fin m → ℤ)) :=
    c.linearIndependent.map' (LinearMap.range A.mulVecLin).subtype (Submodule.ker_subtype _)
  have hli : LinearIndependent ℤ w := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fintype.sum_sum_type] at hg
    simp only [w, Sum.elim_inl, Sum.elim_inr] at hg
    have h1 : A *ᵥ (∑ i, g (Sum.inl i) • (b i : Fin n → ℤ)) = 0 := by
      rw [Matrix.mulVec_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Matrix.mulVec_smul]
      have := (b i).2
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at this
      rw [this, smul_zero]
    have h2 := congrArg (fun x => A *ᵥ x) hg
    simp only [Matrix.mulVec_add, h1, zero_add, Matrix.mulVec_zero, Matrix.mulVec_sum,
      Matrix.mulVec_smul, hs] at h2
    have hr := (Fintype.linearIndependent_iff.mp hcli) (fun j => g (Sum.inr j)) h2
    have h3 : ∑ i, g (Sum.inl i) • (b i : Fin n → ℤ) = 0 := by
      simpa [hr] using hg
    have hl := (Fintype.linearIndependent_iff.mp hbli) (fun i => g (Sum.inl i)) h3
    rintro (i | j)
    · exact hl i
    · exact hr j
  have hsp : ⊤ ≤ Submodule.span ℤ (Set.range w) := by
    intro x _
    rw [Submodule.mem_span_range_iff_exists_fun]
    let ax : LinearMap.range A.mulVecLin := ⟨A *ᵥ x, x, rfl⟩
    let r := c.repr ax
    let y := x - ∑ j, r j • s j
    have hy : y ∈ LinearMap.ker A.mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      have hc := congrArg Subtype.val (c.sum_repr ax)
      simp only [Submodule.coe_sum, Submodule.coe_smul] at hc
      simp only [y, Matrix.mulVec_sub, Matrix.mulVec_sum, Matrix.mulVec_smul, hs, r, hc, ax,
        sub_self]
    let yk : LinearMap.ker A.mulVecLin := ⟨y, hy⟩
    refine ⟨Sum.elim (b.repr yk) r, ?_⟩
    rw [Fintype.sum_sum_type]
    have hb := congrArg Subtype.val (b.sum_repr yk)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at hb
    simp only [w, Sum.elim_inl, Sum.elim_inr, hb, yk, y, sub_add_cancel]
  exact ⟨Basis.mk hli hsp, fun k => by simp [w]⟩

lemma key {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix (Fin m) (Fin n) ℤ) (hA : (A * A.transpose).det ≠ 0)
    (b : Basis ι ℤ (LinearMap.ker A.mulVecLin)) :
    (Matrix.of fun i j => (b i : Fin n → ℤ) ⬝ᵥ (b j : Fin n → ℤ)).det *
        ((LinearMap.range A.mulVecLin).toAddSubgroup.index : ℤ) ^ 2 = (A * A.transpose).det := by
  let R := LinearMap.range A.mulVecLin
  let c : Basis (Fin m) ℤ R := Module.finBasisOfFinrankEq ℤ R (rank_range A hA)
  have hex : ∀ j, ∃ x, A *ᵥ x = (c j : Fin m → ℤ) := by
    intro j
    obtain ⟨x, hx⟩ := (c j).2
    exact ⟨x, hx⟩
  choose s hs using hex
  obtain ⟨wb, hwb⟩ := complete A b c s hs
  let W : Matrix (Fin n) (ι ⊕ Fin m) ℤ := (Pi.basisFun ℤ (Fin n)).toMatrix wb
  let V : Matrix (ι ⊕ Fin m) (Fin n) ℤ := wb.toMatrix (Pi.basisFun ℤ (Fin n))
  have hWV : W * V = 1 := Basis.toMatrix_mul_toMatrix_flip _ _
  have hVW : V * W = 1 := Basis.toMatrix_mul_toMatrix_flip _ _
  have hW : ∀ r k, W r k = Sum.elim (fun i => (b i : Fin n → ℤ)) s k r := by
    intro r k
    simp [W, Basis.toMatrix_apply, hwb]
  have hcard : Fintype.card (ι ⊕ Fin m) = n := by
    have := Module.finrank_eq_card_basis wb
    simpa using this.symm
  let e : ι ⊕ Fin m ≃ Fin n := Fintype.equivFinOfCardEq hcard
  let M : Matrix (Fin n) (ι ⊕ Fin m) ℤ :=
    Matrix.of fun r k => Sum.elim (fun i => (b i : Fin n → ℤ) r) (fun j => A j r) k
  let G : Matrix ι ι ℤ := Matrix.of fun i j => (b i : Fin n → ℤ) ⬝ᵥ (b j : Fin n → ℤ)
  have hAb : ∀ j i, ∑ r, A j r * (b i : Fin n → ℤ) r = 0 := by
    intro j i
    have := (b i).2
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at this
    have h := congrFun this j
    simpa [Matrix.mulVec, dotProduct] using h
  have hMM : M.transpose * M = Matrix.fromBlocks G 0 0 (A * A.transpose) := by
    ext (i | j) (i' | j')
    · simp [Matrix.mul_apply, M, G, dotProduct]
    · simp only [Matrix.mul_apply, M, Matrix.transpose_apply, Matrix.of_apply, Sum.elim_inl,
        Sum.elim_inr, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      rw [← hAb j' i]
      exact Finset.sum_congr rfl fun r _ => mul_comm _ _
    · simp only [Matrix.mul_apply, M, Matrix.transpose_apply, Matrix.of_apply, Sum.elim_inl,
        Sum.elim_inr, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      exact hAb j i'
    · simp [Matrix.mul_apply, M]
  have hdetMM : (M.transpose * M).det = G.det * (A * A.transpose).det := by
    rw [hMM, Matrix.det_fromBlocks_zero₂₁]
  let M' := M.submatrix id e.symm
  let W' := W.submatrix id e.symm
  let V' := V.submatrix e.symm id
  have hW'V' : W' * V' = 1 := by
    simp only [W', V', Matrix.submatrix_mul_equiv, hWV, Matrix.submatrix_id_id]
  have hdW : W'.det ^ 2 = 1 := by
    apply Int.isUnit_sq
    have h : W'.det * V'.det = 1 := by rw [← Matrix.det_mul, hW'V', Matrix.det_one]
    exact ⟨⟨W'.det, V'.det, h, by rw [mul_comm]; exact h⟩, rfl⟩
  let N := V * M
  have hWN : W * N = M := by
    simp only [N]
    rw [← Matrix.mul_assoc, hWV, Matrix.one_mul]
  have hM' : M' = W' * N.submatrix e.symm e.symm := by
    simp only [M', W', Matrix.submatrix_mul_equiv, hWN]
  have hsq : (M.transpose * M).det = M'.det ^ 2 := by
    have h : M'.transpose * M' = (M.transpose * M).submatrix e.symm e.symm := by
      simp only [M', Matrix.transpose_submatrix]
      exact Matrix.submatrix_mul_equiv M.transpose M e.symm (Equiv.refl _) e.symm
    rw [← Matrix.det_submatrix_equiv_self e.symm, ← h, Matrix.det_mul, Matrix.det_transpose, sq]
  have hNinl : ∀ k i, N k (Sum.inl i) = (1 : Matrix (ι ⊕ Fin m) (ι ⊕ Fin m) ℤ) k (Sum.inl i) := by
    intro k i
    rw [← hVW]
    simp only [N, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hW]
    simp [M]
  let Y := Matrix.toBlocks₂₂ N
  have hdetN : N.det = Y.det := by
    have h11 : Matrix.toBlocks₁₁ N = 1 := by
      ext i i'
      simp only [Matrix.toBlocks₁₁, Matrix.of_apply, hNinl]
      by_cases h : i = i' <;> simp [h, Matrix.one_apply]
    have h21 : Matrix.toBlocks₂₁ N = 0 := by
      ext j i
      simp [Matrix.toBlocks₂₁, hNinl]
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks N, h11, h21]
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]
  let AC : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun r j => (c j : Fin m → ℤ) r
  have hAW1 : ∀ r i, (A * W) r (Sum.inl i) = 0 := by
    intro r i
    simp only [Matrix.mul_apply, hW, Sum.elim_inl]
    exact hAb r i
  have hAW2 : ∀ r j, (A * W) r (Sum.inr j) = AC r j := by
    intro r j
    simp only [Matrix.mul_apply, hW, Sum.elim_inr, AC, Matrix.of_apply, ← hs j]
    simp [Matrix.mulVec, dotProduct]
  have hAAY : A * A.transpose = AC * Y := by
    have h1 : A * M = (A * W) * N := by rw [Matrix.mul_assoc, hWN]
    ext r j'
    have h2 := congrFun (congrFun h1 r) (Sum.inr j')
    have h3 : (A * W * N) r (Sum.inr j') = ∑ j, AC r j * Y j j' := by
      rw [Matrix.mul_apply, Fintype.sum_sum_type]
      simp [hAW1, hAW2, Y, Matrix.toBlocks₂₂]
    rw [show (A * A.transpose) r j' = (A * M) r (Sum.inr j') by simp [Matrix.mul_apply, M], h2,
      h3, Matrix.mul_apply]
  have hidx := index_eq R c
  -- the algebra
  have hga : G.det * (A * A.transpose).det = (W'.det * Y.det) ^ 2 := by
    rw [← hdetMM, hsq, hM', Matrix.det_mul, Matrix.det_submatrix_equiv_self, hdetN]
  have hady : (A * A.transpose).det = AC.det * Y.det := by
    rw [hAAY, Matrix.det_mul]
  have hy : Y.det ≠ 0 := by
    intro h
    apply hA
    rw [hady, h, mul_zero]
  have hgd : G.det * AC.det = Y.det := by
    apply mul_right_cancel₀ hy
    have : (W'.det * Y.det) ^ 2 = Y.det ^ 2 := by rw [mul_pow, hdW, one_mul]
    linear_combination hga - G.det * hady + this
  rw [show ((LinearMap.range A.mulVecLin).toAddSubgroup.index : ℤ) = |AC.det| from hidx, sq_abs]
  linear_combination AC.det * hgd - hady

end OMA.P_mo_194000

theorem OMA.solution : type_of% @OMA.S_mo_194000.main := by
  intro m n _ A horth hgcd ι _ _ b
  have hdiag : A * A.transpose = Matrix.diagonal fun i => A i ⬝ᵥ A i := by
    ext i j
    rw [Matrix.mul_apply']
    by_cases h : i = j
    · subst h
      simp [Matrix.diagonal_apply_eq]
    · rw [Matrix.diagonal_apply_ne _ h]
      exact horth i j h
  have hA : (A * A.transpose).det ≠ 0 := by
    rw [hdiag, Matrix.det_diagonal]
    refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    intro h0
    rw [dotProduct_self_eq_zero] at h0
    have h1 := hgcd i
    have h2 : Finset.univ.gcd (A i) = 0 :=
      Finset.gcd_eq_zero_iff.mpr fun x _ => by rw [h0]; rfl
    rw [h2] at h1
    exact zero_ne_one h1
  have hk := OMA.P_mo_194000.key A hA b
  have hk' : ((Matrix.of fun i j => (b i : Fin n → ℤ) ⬝ᵥ (b j : Fin n → ℤ)).det : ℝ) *
      ((LinearMap.range A.mulVecLin).toAddSubgroup.index : ℝ) ^ 2 = ((A * A.transpose).det : ℝ) := by
    exact_mod_cast hk
  rw [← hk', Real.sqrt_mul' _ (by positivity), Real.sqrt_sq (by positivity)]
