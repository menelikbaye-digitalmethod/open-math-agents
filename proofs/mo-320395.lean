import OMAStatements.S_mo_320395

/-
Proof idea. Pick `x0` with `σ x0 ≠ x0` and put `ε = x0 - σ x0`, so `σ ε = -ε`, and `S = ε • J`
with `J = [[0, 1], [-1, 0]]`; `S` is `σ`-Hermitian and nondegenerate. The map `(g, e) ↦ e⁻¹ g`
sends `(GL₂ × E^×)_{det = N}` into `U(S)` because `Bᵀ J B = det B • J` for `2 × 2` matrices and
`det g = e σ(e)`. Its kernel is the diagonal `F^×`. It is onto: for `A ∈ U(S)` the entries of `A`
satisfy `det A * σ a = a`, `σ (det A) * det A = 1`, elementary Hilbert 90 gives `e` with
`σ e = det A * e`, then `e A` has entries fixed by `σ`, hence in `F`, and `det (e A) = e σ(e)`.
The first isomorphism theorem finishes.
-/

namespace OMA.P_mo_320395

open OMA.S_mo_320395 Matrix

variable {F : Type*} {E : Type*} [Field F] [Field E] [Algebra F E]

/-- Facts about the nontrivial automorphism of a quadratic extension. -/
theorem gal_facts [Algebra.IsQuadraticExtension F E] (σ : Gal(E/F)) (hσ : σ ≠ 1) :
    (∀ x : E, σ (σ x) = x) ∧ (∀ x : E, σ x = x → ∃ z : F, algebraMap F E z = x) ∧
      ∃ x : E, σ x ≠ x := by
  have hle : Nat.card Gal(E/F) ≤ 2 := by
    have h := Algebra.IsQuadraticExtension.finrank_eq_two F E ▸ AlgEquiv.card_le (F := F) (K := E)
    rwa [← Nat.card_eq_fintype_card] at h
  have hnt : Nontrivial Gal(E/F) := ⟨⟨σ, 1, hσ⟩⟩
  have hge : 1 < Nat.card Gal(E/F) := Finite.one_lt_card
  have hcard : Nat.card Gal(E/F) = 2 := by omega
  have hall : ∀ f : Gal(E/F), f = 1 ∨ f = σ := by
    intro f
    by_cases hf : f = 1
    · exact Or.inl hf
    · right
      obtain ⟨y, _, hy⟩ := (Nat.card_eq_two_iff' (1 : Gal(E/F))).1 hcard
      rw [hy f hf, hy σ hσ]
  have hsq : σ * σ = 1 := by
    have := pow_card_eq_one' (x := σ)
    rwa [hcard, pow_two] at this
  have h2 : ∀ x : E, σ (σ x) = x := fun x => by
    have := congrArg (fun f : Gal(E/F) => f x) hsq
    simpa using this
  refine ⟨h2, ?_, ?_⟩
  · intro x hx
    have hG : IsGalois F E :=
      IsGalois.of_card_aut_eq_finrank F E
        (by rw [hcard, Algebra.IsQuadraticExtension.finrank_eq_two])
    have hmem : x ∈ (⊥ : IntermediateField F E) := by
      rw [IsGalois.mem_bot_iff_fixed]
      intro f
      rcases hall f with rfl | rfl
      · rfl
      · exact hx
    obtain ⟨z, hz⟩ := IntermediateField.mem_bot.1 hmem
    exact ⟨z, hz⟩
  · by_contra hcon
    apply hσ
    ext x
    by_contra hx
    exact hcon ⟨x, hx⟩

/-- Elementary Hilbert 90 for a quadratic extension. -/
theorem hilbert90 (σ : Gal(E/F)) (hσ2 : ∀ x : E, σ (σ x) = x) (x : E) (hx : σ x ≠ x)
    (δ : E) (hδ : σ δ * δ = 1) : ∃ e : E, e ≠ 0 ∧ σ e = δ * e := by
  have hδ0 : δ ≠ 0 := by
    rintro rfl
    simp at hδ
  have hσδ : σ δ = δ⁻¹ := eq_inv_of_mul_eq_one_left hδ
  have key : ∀ c : E, σ (c + δ⁻¹ * σ c) = δ * (c + δ⁻¹ * σ c) := by
    intro c
    rw [map_add, map_mul, map_inv₀, hσδ, inv_inv, hσ2]
    field_simp
    ring
  by_cases h1 : (1 : E) + δ⁻¹ * σ 1 = 0
  · refine ⟨x + δ⁻¹ * σ x, ?_, key x⟩
    intro h0
    have h1' : δ⁻¹ = -1 := by
      rw [map_one] at h1
      linear_combination h1
    rw [h1'] at h0
    apply hx
    linear_combination -h0
  · exact ⟨_, h1, key 1⟩

/-- `J = [[0, 1], [-1, 0]]`. -/
def JJ (R : Type*) [CommRing R] : Matrix (Fin 2) (Fin 2) R := !![0, 1; -1, 0]

/-- `Bᵀ J B = det B • J` for `2 × 2` matrices. -/
theorem tJ {R : Type*} [CommRing R] (B : Matrix (Fin 2) (Fin 2) R) :
    Bᵀ * JJ R * B = B.det • JJ R := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [JJ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two] <;> ring

/-- `(g, e) ↦ e⁻¹ g`, as a homomorphism `GL₂(F) × Eˣ → GL₂(E)`. -/
noncomputable def phi0 : GL (Fin 2) F × Eˣ →* GL (Fin 2) E :=
  MonoidHom.noncommCoprod (Matrix.GeneralLinearGroup.map (algebraMap F E))
    ((Matrix.GeneralLinearGroup.scalar (Fin 2)).comp (invMonoidHom : Eˣ →* Eˣ))
    (fun g e => Commute.symm (Matrix.GeneralLinearGroup.scalar_commute (e⁻¹)
      (Matrix.GeneralLinearGroup.map (algebraMap F E) g)))

theorem phi0_val (g : GL (Fin 2) F) (e : Eˣ) :
    ((phi0 (g, e) : GL (Fin 2) E) : Matrix (Fin 2) (Fin 2) E) =
      ((e⁻¹ : Eˣ) : E) • (g : Matrix (Fin 2) (Fin 2) F).map (algebraMap F E) := by
  rw [phi0, MonoidHom.noncommCoprod_apply, Units.val_mul]
  simp only [MonoidHom.comp_apply, invMonoidHom_apply, Matrix.GeneralLinearGroup.coe_scalar,
    Matrix.scalar_apply]
  rw [← Matrix.smul_eq_mul_diagonal]
  rfl

theorem conjTr_calc (σ : Gal(E/F)) (c ε : E) (B : Matrix (Fin 2) (Fin 2) E)
    (hB : ∀ i j, σ (B i j) = B i j) :
    conjTr σ (c • B) * (ε • JJ E) * (c • B) = (σ c * ε * c * B.det) • JJ E := by
  have h1 : conjTr σ (c • B) = σ c • Bᵀ := by
    ext i j
    simp [conjTr, hB]
  rw [h1]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [tJ, smul_smul]
  congr 1
  ring

theorem phi0_mem (σ : Gal(E/F)) (ε : E) (g : GL (Fin 2) F) (e : Eˣ)
    (h : algebraMap F E (g : Matrix (Fin 2) (Fin 2) F).det = (e : E) * σ (e : E)) :
    phi0 (g, e) ∈ hermUnitary σ (ε • JJ E) := by
  show conjTr σ ((phi0 (g, e) : GL (Fin 2) E) : Matrix (Fin 2) (Fin 2) E) * (ε • JJ E) *
    ((phi0 (g, e) : GL (Fin 2) E) : Matrix (Fin 2) (Fin 2) E) = ε • JJ E
  rw [phi0_val]
  rw [conjTr_calc σ _ ε _ (fun i j => by simp [AlgEquiv.commutes])]
  have hdet : ((g : Matrix (Fin 2) (Fin 2) F).map (algebraMap F E)).det =
      (e : E) * σ (e : E) := by
    rw [← h, RingHom.map_det]
    rfl
  rw [hdet]
  have he : (e : E) ≠ 0 := e.ne_zero
  have hse : σ (e : E) ≠ 0 := by simp [he]
  congr 1
  rw [Units.val_inv_eq_inv_val, map_inv₀]
  field_simp

theorem hermitian_S (σ : Gal(E/F)) (ε : E) (hε : σ ε = -ε) :
    IsSigmaHermitian σ (ε • JJ E) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [conjTr, JJ, hε]

theorem det_S (ε : E) (hε : ε ≠ 0) : (ε • JJ E).det ≠ 0 := by
  simp [JJ, Matrix.det_fin_two, hε]

/-- The homomorphism `(g, e) ↦ e⁻¹ g` from `(GL₂ × E^×)_{det = N}` to `U(ε J)`. -/
noncomputable def phi (σ : Gal(E/F)) (ε : E) :
    ↥(detEqNorm σ) →* ↥(hermUnitary σ (ε • JJ E)) :=
  ((phi0 (F := F) (E := E)).comp (detEqNorm σ).subtype).codRestrict
    (hermUnitary σ (ε • JJ E)) (fun x => phi0_mem σ ε x.1.1 x.1.2 x.2)

theorem phi_val (σ : Gal(E/F)) (ε : E) (x : ↥(detEqNorm σ)) :
    (((phi σ ε x : ↥(hermUnitary σ (ε • JJ E))) : GL (Fin 2) E) : Matrix (Fin 2) (Fin 2) E) =
      (((x : GL (Fin 2) F × Eˣ).2⁻¹ : Eˣ) : E) •
        ((x : GL (Fin 2) F × Eˣ).1 : Matrix (Fin 2) (Fin 2) F).map (algebraMap F E) := by
  exact phi0_val _ _

theorem phi0_diag (z : Fˣ) :
    phi0 ((Matrix.GeneralLinearGroup.scalar (Fin 2)) z,
      Units.map (algebraMap F E : F →* E) z) = 1 := by
  rw [phi0, MonoidHom.noncommCoprod_apply, Matrix.GeneralLinearGroup.map_scalar]
  simp only [MonoidHom.comp_apply, invMonoidHom_apply, ← map_mul, mul_inv_cancel, map_one]

theorem phi_ker (σ : Gal(E/F)) (ε : E) : (phi σ ε).ker = diagF σ := by
  ext x
  constructor
  · intro hx
    have h1 : phi0 (x : GL (Fin 2) F × Eˣ) = 1 := by
      have := congrArg (fun u : ↥(hermUnitary σ (ε • JJ E)) => (u : GL (Fin 2) E)) hx
      exact this
    have h2 := congrArg (fun u : GL (Fin 2) E => (u : Matrix (Fin 2) (Fin 2) E)) h1
    rw [show (x : GL (Fin 2) F × Eˣ) = ((x : GL (Fin 2) F × Eˣ).1, (x : GL (Fin 2) F × Eˣ).2) from
      rfl, phi0_val] at h2
    set g := (x : GL (Fin 2) F × Eˣ).1 with hg
    set e := (x : GL (Fin 2) F × Eˣ).2 with he
    have h3 : ∀ i j, algebraMap F E ((g : Matrix (Fin 2) (Fin 2) F) i j) =
        (e : E) * (1 : Matrix (Fin 2) (Fin 2) E) i j := by
      intro i j
      have := congrFun (congrFun h2 i) j
      simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Units.val_inv_eq_inv_val,
        Matrix.one_apply, Units.val_one] at this ⊢
      have he0 : (e : E) ≠ 0 := e.ne_zero
      split_ifs at this ⊢ <;> field_simp at this ⊢ <;> linear_combination this
    have hz : (g : Matrix (Fin 2) (Fin 2) F) 0 0 ≠ 0 := by
      intro h0
      have := h3 0 0
      rw [h0, map_zero] at this
      simp at this
      exact e.ne_zero this.symm
    have hz1 : algebraMap F E ((g : Matrix (Fin 2) (Fin 2) F) 0 0) = (e : E) := by
      have := h3 0 0
      simpa using this
    have h4 : ∀ i j, (g : Matrix (Fin 2) (Fin 2) F) i j =
        if i = j then (g : Matrix (Fin 2) (Fin 2) F) 0 0 else 0 := by
      intro i j
      apply (algebraMap F E).injective
      rw [h3 i j]
      by_cases hij : i = j
      · subst hij
        simp [hz1]
      · simp [hij]
    rw [diagF, Subgroup.mem_subgroupOf, MonoidHom.mem_range]
    refine ⟨Units.mk0 _ hz, Prod.ext ?_ ?_⟩
    · apply Units.ext
      ext i j
      simp [Matrix.scalar_apply, Matrix.diagonal_apply]
      exact (h4 i j).symm
    · apply Units.ext
      simp [hz1]
      rfl
  · intro hx
    rw [diagF, Subgroup.mem_subgroupOf, MonoidHom.mem_range] at hx
    obtain ⟨z, hz⟩ := hx
    rw [MonoidHom.mem_ker]
    apply Subtype.ext
    show phi0 (x : GL (Fin 2) F × Eˣ) = 1
    rw [← hz]
    exact phi0_diag z

theorem phi_surj [Algebra.IsQuadraticExtension F E] (σ : Gal(E/F)) (hσ : σ ≠ 1) (ε : E)
    (hε0 : ε ≠ 0) : Function.Surjective (phi σ ε) := by
  obtain ⟨hσ2, hfix, x0, hx0⟩ := gal_facts σ hσ
  rintro ⟨A, hA⟩
  set M : Matrix (Fin 2) (Fin 2) E := (A : Matrix (Fin 2) (Fin 2) E) with hM
  have hA' : conjTr σ M * (ε • JJ E) * M = ε • JJ E := hA
  have hA1 : conjTr σ M * JJ E * M = JJ E := by
    have h : ε • (conjTr σ M * JJ E * M) = ε • JJ E := by
      rw [← hA']
      simp only [Matrix.mul_smul, Matrix.smul_mul]
    exact smul_right_injective _ hε0 h
  have e00 := congrFun (congrFun hA1 0) 0
  have e01 := congrFun (congrFun hA1 0) 1
  have e10 := congrFun (congrFun hA1 1) 0
  have e11 := congrFun (congrFun hA1 1) 1
  simp [conjTr, JJ, Matrix.mul_apply, Fin.sum_univ_two] at e00 e01 e10 e11
  have E1 : σ (M 0 0) * M 1 0 - σ (M 1 0) * M 0 0 = 0 := by linear_combination e00
  have E2 : σ (M 0 0) * M 1 1 - σ (M 1 0) * M 0 1 = 1 := by linear_combination e01
  have E3 : σ (M 0 1) * M 1 0 - σ (M 1 1) * M 0 0 = -1 := by linear_combination e10
  have E4 : σ (M 0 1) * M 1 1 - σ (M 1 1) * M 0 1 = 0 := by linear_combination e11
  have hJdet : (JJ E).det = 1 := by simp [JJ, Matrix.det_fin_two]
  have hdet : σ M.det * M.det = 1 := by
    have h := congrArg Matrix.det hA1
    rw [Matrix.det_mul, Matrix.det_mul, hJdet] at h
    have hc : (conjTr σ M).det = σ M.det := by
      simp only [conjTr, Matrix.det_transpose]
      exact (RingHom.map_det (σ : E →+* E) M).symm
    rw [hc] at h
    linear_combination h
  obtain ⟨e, he0, hσe⟩ := hilbert90 σ hσ2 x0 hx0 M.det hdet
  have hδσ : ∀ i j, M.det * σ (M i j) = M i j := by
    rw [Matrix.det_fin_two]
    simp only [Fin.forall_fin_two]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · linear_combination (M 0 0) * E2 - (M 0 1) * E1
    · linear_combination (M 0 0) * E4 - (M 0 1) * E3
    · linear_combination (-(M 1 1)) * E1 + (M 1 0) * E2
    · linear_combination (-(M 1 1)) * E3 + (M 1 0) * E4
  have hfixed : ∀ i j, ∃ z : F, algebraMap F E z = e * M i j := by
    intro i j
    apply hfix
    rw [map_mul, hσe]
    calc M.det * e * σ (M i j) = e * (M.det * σ (M i j)) := by ring
      _ = e * M i j := by rw [hδσ]
  choose G hG using hfixed
  set Gm : Matrix (Fin 2) (Fin 2) F := Matrix.of G with hGm
  have hGmap : Gm.map (algebraMap F E) = e • M := by
    ext i j
    simp [hGm, hG]
  have hGdet : algebraMap F E Gm.det = e * σ e := by
    have h1 : algebraMap F E Gm.det = (Gm.map (algebraMap F E)).det := RingHom.map_det _ _
    rw [h1, hGmap, Matrix.det_smul, hσe]
    simp only [Fintype.card_fin]
    ring
  have he_ne : σ e ≠ 0 := by simpa using he0
  have hGne : Gm.det ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hGdet
    exact mul_ne_zero he0 he_ne hGdet.symm
  let g : GL (Fin 2) F := Matrix.GeneralLinearGroup.mkOfDetNeZero Gm hGne
  have hgval : (g : Matrix (Fin 2) (Fin 2) F) = Gm := rfl
  have hmem : ((g, Units.mk0 e he0) : GL (Fin 2) F × Eˣ) ∈ detEqNorm σ := by
    show algebraMap F E (g : Matrix (Fin 2) (Fin 2) F).det =
      ((Units.mk0 e he0 : Eˣ) : E) * σ ((Units.mk0 e he0 : Eˣ) : E)
    rw [hgval]
    exact hGdet
  refine ⟨⟨(g, Units.mk0 e he0), hmem⟩, ?_⟩
  apply Subtype.ext
  apply Units.ext
  rw [phi_val]
  show (((Units.mk0 e he0)⁻¹ : Eˣ) : E) • (g : Matrix (Fin 2) (Fin 2) F).map (algebraMap F E) = M
  rw [hgval, hGmap, Units.val_inv_eq_inv_val, Units.val_mk0, smul_smul, inv_mul_cancel₀ he0,
    one_smul]

/-- The isomorphism `(F^×)^diag \ (GL₂ × E^×)_{det = N} ≃ U(ε J)`. -/
theorem exists_iso [Algebra.IsQuadraticExtension F E] (σ : Gal(E/F)) (hσ : σ ≠ 1) :
    ∃ S : Matrix (Fin 2) (Fin 2) E, IsSigmaHermitian σ S ∧ S.det ≠ 0 ∧
      Nonempty (↥(detEqNorm σ) ⧸ diagF σ ≃* ↥(hermUnitary σ S)) := by
  obtain ⟨hσ2, hfix, x0, hx0⟩ := gal_facts σ hσ
  have hε0 : x0 - σ x0 ≠ 0 := sub_ne_zero.2 (Ne.symm hx0)
  have hε : σ (x0 - σ x0) = -(x0 - σ x0) := by rw [map_sub, hσ2]; ring
  refine ⟨(x0 - σ x0) • JJ E, hermitian_S σ _ hε, det_S _ hε0, ?_⟩
  exact ⟨(QuotientGroup.quotientMulEquivOfEq (phi_ker σ (x0 - σ x0)).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (phi σ (x0 - σ x0))
      (phi_surj σ hσ _ hε0))⟩

/-- Control on the statement: the whole diagonal `z ↦ (z • 1₂, z)` of `Fˣ` lies in
`(GL₂ × E^×)_{det = N}`, so `diagF σ` (defined through `subgroupOf`) is not silently smaller than
the diagonal copy of `F^×`. -/
theorem controls_diag_mem (σ : Gal(E/F)) (z : Fˣ) :
    ((Matrix.GeneralLinearGroup.scalar (Fin 2) z, Units.map (algebraMap F E : F →* E) z) :
      GL (Fin 2) F × Eˣ) ∈ detEqNorm σ := by
  show algebraMap F E ((Matrix.GeneralLinearGroup.scalar (Fin 2) z : GL (Fin 2) F) :
      Matrix (Fin 2) (Fin 2) F).det =
    ((Units.map (algebraMap F E : F →* E) z : Eˣ) : E) *
      σ ((Units.map (algebraMap F E : F →* E) z : Eˣ) : E)
  simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.det_diagonal,
    AlgEquiv.commutes, pow_two]

/-- Control: every element of the diagonal gives an element of `diagF σ`. -/
theorem controls_diagF_mem (σ : Gal(E/F)) (z : Fˣ) :
    (⟨_, controls_diag_mem σ z⟩ : ↥(detEqNorm σ)) ∈ diagF σ :=
  ⟨z, rfl⟩

end OMA.P_mo_320395

theorem OMA.solution : type_of% @OMA.S_mo_320395.main := by
  intro p _ F _ _ _ E _ _ _ σ hσ
  exact OMA.P_mo_320395.exists_iso σ hσ
