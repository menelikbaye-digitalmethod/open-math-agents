import OMAStatements.S_mo_54695

open Matrix OMA.S_mo_54695

theorem OMA.solution : type_of% @OMA.S_mo_54695.main := by
  intro n p d _ _ _ X
  let A := centered X
  let C := A.transpose * A
  have hC : C.PosSemidef := by
    have ht : A.conjTranspose = A.transpose := by ext; simp
    simpa only [C, ht] using Matrix.posSemidef_conjTranspose_mul_self A
  let h := hC.isHermitian
  let e : Fin (Fintype.card (Fin p)) ≃ Fin p :=
    Fintype.equivOfCardEq (Fintype.card_fin _)
  let f : Fin p ≃o Fin (Fintype.card (Fin p)) := Fin.castOrderIso (Fintype.card_fin p).symm
  let b := h.eigenvectorBasis.reindex (f.toEquiv.trans e).symm
  let v := fun j : Fin p => h.eigenvalues₀ (f j)
  have hv (j : Fin p) : h.eigenvalues (e (f j)) = v j := by
    change h.eigenvalues₀ (e.symm (e (f j))) = _
    simp [v]
  have hb (j : Fin p) : b j = h.eigenvectorBasis (e (f j)) := by
    simp [b]
  have he (j : Fin p) : C *ᵥ ⇑(b j) = v j • ⇑(b j) := by
    rw [hb, ← hv]
    exact h.mulVec_eigenvectorBasis _
  refine ⟨b, v, h.eigenvalues₀_antitone.comp_monotone f.monotone, fun j => ?_, he, ?_⟩
  · rw [← hv]
    exact hC.eigenvalues_nonneg _
  · intro i j
    have ho := b.inner_eq_ite i j
    rw [EuclideanSpace.inner_eq_star_dotProduct] at ho
    simp only [star_trivial] at ho
    have heq : (A *ᵥ ⇑(b i)) ⬝ᵥ (A *ᵥ ⇑(b j)) = ⇑(b i) ⬝ᵥ (C *ᵥ ⇑(b j)) := by
      dsimp only [C]
      conv_rhs => rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [heq, he, dotProduct_smul]
    by_cases hij : i = j <;> simp [hij] at ho ⊢ <;> simp_all [dotProduct_comm]
