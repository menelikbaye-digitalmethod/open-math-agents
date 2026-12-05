import OMAStatements.S_mo_499362
import Mathlib

open Matrix

namespace MO499362

variable {n : ℕ}

private lemma det_mul_expand (P : Matrix (Fin n) (Fin n ⊕ Fin n) ℝ)
    (Q : Matrix (Fin n ⊕ Fin n) (Fin n) ℝ) :
    (P * Q).det = ∑ p : Fin n → Fin n ⊕ Fin n, (∏ i, Q (p i) i) * (P.submatrix id p).det := by
  simp only [det_apply', mul_apply, Finset.prod_univ_sum, Finset.mul_sum, Fintype.piFinset_univ,
    submatrix_apply, id]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.prod_mul_distrib]
  ring

private lemma exists_minor_ne_zero (P : Matrix (Fin n) (Fin n ⊕ Fin n) ℝ)
    (Q : Matrix (Fin n ⊕ Fin n) (Fin n) ℝ) (h : P * Q = 1) :
    ∃ τ : Fin n → Fin n ⊕ Fin n, (P.submatrix id τ).det ≠ 0 := by
  by_contra hcon
  simp only [not_exists, not_not] at hcon
  have key := det_mul_expand P Q
  rw [h, det_one] at key
  simp [hcon] at key

private def Nm (C D : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.of fun i c => Sum.elim (fun a => (C i a : ℝ)) (fun b => (D i b : ℝ)) c

private def Gm (C D : Matrix (Fin n) (Fin n) ℤ) (X : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.of fun i c => Sum.elim (fun a => (C.map (Int.cast : ℤ → ℝ)) i a)
    (fun b => (C.map (Int.cast : ℤ → ℝ) * X + D.map (Int.cast : ℤ → ℝ)) i b) c

private def kk (τ : Fin n → Fin n ⊕ Fin n) : ℕ :=
  (Finset.univ.filter (fun j => (τ j).isRight = true)).card

private def Mix (C D : Matrix (Fin n) (Fin n) ℤ) (X : Matrix (Fin n) (Fin n) ℝ)
    (τ : Fin n → Fin n ⊕ Fin n) (T : Finset (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if j ∈ T then Gm C D X i (τ j) else Nm C D i (τ j)

private lemma kk_update_lt (τ : Fin n → Fin n ⊕ Fin n) (j b a : Fin n)
    (hj : τ j = Sum.inr b) : kk (Function.update τ j (Sum.inl a)) < kk τ := by
  unfold kk
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨j, by simp [hj], by simp⟩
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    by_cases hxj : x = j
    · subst hxj; simp at hx
    · rwa [Function.update_of_ne hxj] at hx

private lemma det_updateCol_finsum (M : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) (s : Finset (Fin n))
    (c : Fin n → ℝ) (v : Fin n → Fin n → ℝ) :
    (M.updateCol j (∑ a ∈ s, c a • v a)).det = ∑ a ∈ s, c a * (M.updateCol j (v a)).det := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty,
      show (0 : Fin n → ℝ) = (0 : ℝ) • (0 : Fin n → ℝ) by simp, det_updateCol_smul, zero_mul]
  | insert a s has ihs =>
    rw [Finset.sum_insert has, det_updateCol_add, det_updateCol_smul, ihs, Finset.sum_insert has]

private lemma mix_det (C D : Matrix (Fin n) (Fin n) ℤ) (X : Matrix (Fin n) (Fin n) ℝ) (k0 : ℕ)
    (hmin : ∀ τ : Fin n → Fin n ⊕ Fin n, kk τ < k0 → ((Nm C D).submatrix id τ).det = 0)
    (T : Finset (Fin n)) : ∀ τ : Fin n → Fin n ⊕ Fin n, kk τ ≤ k0 →
      (Mix C D X τ T).det = ((Nm C D).submatrix id τ).det := by
  induction T using Finset.induction_on with
  | empty =>
    intro τ _
    congr 1
  | insert j T hjT ih =>
    intro τ hτ
    rcases hcase : τ j with a | b
    · have hmx : Mix C D X τ (insert j T) = Mix C D X τ T := by
        ext i j'
        by_cases h : j' = j
        · subst h; simp [Mix, hjT, hcase, Gm, Nm]
        · simp [Mix, h]
      rw [hmx]; exact ih τ hτ
    · have hupd : Mix C D X τ (insert j T) =
          (Mix C D X τ T).updateCol j
            ((fun i => (D i b : ℝ)) + ∑ a, X a b • (fun i => (C i a : ℝ))) := by
        ext i j'
        by_cases h : j' = j
        · subst h
          simp [Mix, hcase, Gm, Finset.sum_apply, mul_apply, add_comm, mul_comm]
        · simp [Mix, h]
      rw [hupd, det_updateCol_add]
      have h1 : (Mix C D X τ T).updateCol j (fun i => (D i b : ℝ)) = Mix C D X τ T := by
        ext i j'
        by_cases h : j' = j
        · subst h; simp [Mix, hjT, hcase, Nm]
        · simp [h]
      rw [h1, ih τ hτ, det_updateCol_finsum]
      have h2 : ∀ a, ((Mix C D X τ T).updateCol j (fun i => (C i a : ℝ))).det = 0 := by
        intro a
        have hlt := kk_update_lt τ j b a hcase
        have he : (Mix C D X τ T).updateCol j (fun i => (C i a : ℝ)) =
            Mix C D X (Function.update τ j (Sum.inl a)) T := by
          ext i j'
          by_cases h : j' = j
          · subst h; simp [Mix, hjT, Nm]
          · simp [Mix, h]
        rw [he, ih _ (by omega)]
        exact hmin _ (by omega)
      simp [h2]

private lemma Nm_det_int (C D : Matrix (Fin n) (Fin n) ℤ) (τ : Fin n → Fin n ⊕ Fin n) :
    ∃ z : ℤ, ((Nm C D).submatrix id τ).det = (z : ℝ) := by
  refine ⟨((Matrix.of fun i c => Sum.elim (fun a => C i a) (fun b => D i b) c :
      Matrix (Fin n) (Fin n ⊕ Fin n) ℤ).submatrix id τ).det, ?_⟩
  rw [show ((((Matrix.of fun i c => Sum.elim (fun a => C i a) (fun b => D i b) c :
      Matrix (Fin n) (Fin n ⊕ Fin n) ℤ).submatrix id τ).det : ℤ) : ℝ) =
      Int.castRingHom ℝ (((Matrix.of fun i c => Sum.elim (fun a => C i a) (fun b => D i b) c :
      Matrix (Fin n) (Fin n ⊕ Fin n) ℤ).submatrix id τ).det) from rfl, RingHom.map_det]
  congr 1
  ext i j
  rcases h : τ j with a | b <;> simp [Nm, h]

private lemma inj_of_det_ne (P : Matrix (Fin n) (Fin n ⊕ Fin n) ℝ) (τ : Fin n → Fin n ⊕ Fin n)
    (h : (P.submatrix id τ).det ≠ 0) : Function.Injective τ := by
  intro a b hab
  by_contra hne
  exact h (det_zero_of_column_eq hne (fun k => by simp [hab]))

private lemma gram_split (G : Matrix (Fin n) (Fin n ⊕ Fin n) ℝ) (τ : Fin n → Fin n ⊕ Fin n)
    (hτ : Function.Injective τ) :
    G * Gᵀ = (G.submatrix id τ) * (G.submatrix id τ)ᵀ +
      (Matrix.of fun i c => if c ∈ Set.range τ then 0 else G i c) *
      (Matrix.of fun i c => if c ∈ Set.range τ then 0 else G i c)ᵀ := by
  classical
  ext i j
  simp only [mul_apply, transpose_apply, Matrix.add_apply]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun c => c ∈ Set.range τ)]
  congr 1
  · rw [show Finset.univ.filter (fun c => c ∈ Set.range τ) = Finset.univ.map ⟨τ, hτ⟩ from ?_,
      Finset.sum_map]
    · rfl
    · ext c; simp
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hc : ∃ y, τ y = c <;> simp [Set.mem_range, hc]

private lemma one_le_det_one_add (P : Matrix (Fin n) (Fin n) ℝ) (hP : P.PosSemidef) :
    1 ≤ (1 + P).det := by
  have hspec := hP.1.spectral_theorem
  have h1 : (1 + P) = Unitary.conjStarAlgAut ℝ _ hP.1.eigenvectorUnitary
      (1 + diagonal (RCLike.ofReal ∘ hP.1.eigenvalues)) := by
    rw [map_add, map_one, ← hspec]
  rw [h1, Unitary.conjStarAlgAut_apply, det_mul, det_mul, mul_right_comm, ← det_mul,
    ← Unitary.coe_star, Unitary.coe_mul_star_self, det_one, one_mul, ← diagonal_one, diagonal_add, det_diagonal]
  calc (1 : ℝ) = ∏ _i : Fin n, (1 : ℝ) := by simp
    _ ≤ _ := Finset.prod_le_prod (fun _ _ => zero_le_one) (fun i _ => by
        simpa using hP.eigenvalues_nonneg i)

private lemma det_ge_sq (M R : Matrix (Fin n) (Fin n) ℝ) (hR : R.PosSemidef) :
    M.det ^ 2 ≤ (M * Mᵀ + R).det := by
  by_cases hM : M.det = 0
  · rw [hM]
    have h1 : (M * Mᵀ).PosSemidef := by
      simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose M
    have := (h1.add hR).det_nonneg
    simpa using this
  · have hU : IsUnit M.det := isUnit_iff_ne_zero.mpr hM
    have hP : (M⁻¹ * R * M⁻¹ᵀ).PosSemidef := by
      simpa [conjTranspose_eq_transpose_of_trivial] using hR.mul_mul_conjTranspose_same M⁻¹
    have h1 : M * M⁻¹ = 1 := mul_nonsing_inv M hU
    have h2 : M⁻¹ᵀ * Mᵀ = 1 := by rw [← transpose_mul, h1, transpose_one]
    have h3 : M * (M⁻¹ * R * M⁻¹ᵀ) * Mᵀ = R := by
      calc M * (M⁻¹ * R * M⁻¹ᵀ) * Mᵀ = (M * M⁻¹) * R * (M⁻¹ᵀ * Mᵀ) := by
            simp only [Matrix.mul_assoc]
        _ = R := by rw [h1, h2, Matrix.one_mul, Matrix.mul_one]
    have heq : M * Mᵀ + R = M * (1 + M⁻¹ * R * M⁻¹ᵀ) * Mᵀ := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, h3]
    rw [heq, det_mul, det_mul, det_transpose]
    have := one_le_det_one_add _ hP
    have h0 : 0 ≤ M.det ^ 2 := sq_nonneg _
    nlinarith

private lemma Gm_gram (C D : Matrix (Fin n) (Fin n) ℤ) (X : Matrix (Fin n) (Fin n) ℝ) :
    Gm C D X * (Gm C D X)ᵀ =
      (C.map (Int.cast : ℤ → ℝ) * X + D.map (Int.cast : ℤ → ℝ)) *
        (C.map (Int.cast : ℤ → ℝ) * X + D.map (Int.cast : ℤ → ℝ))ᵀ +
      C.map (Int.cast : ℤ → ℝ) * (C.map (Int.cast : ℤ → ℝ))ᵀ := by
  ext i j
  simp only [mul_apply, transpose_apply, Fintype.sum_sum_type, Gm, of_apply, Sum.elim_inl,
    Sum.elim_inr, Matrix.add_apply]
  ring

private lemma core (A B C D : Matrix (Fin n) (Fin n) ℤ) (hAD : D * Aᵀ - C * Bᵀ = 1)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    1 ≤ ((C.map (Int.cast : ℤ → ℝ) * X + D.map (Int.cast : ℤ → ℝ)) *
        (C.map (Int.cast : ℤ → ℝ) * X + D.map (Int.cast : ℤ → ℝ))ᵀ +
      C.map (Int.cast : ℤ → ℝ) * (C.map (Int.cast : ℤ → ℝ))ᵀ).det := by
  classical
  -- a right inverse of `Nm C D`
  have hNQ : Nm C D * (Matrix.of fun c j => Sum.elim (fun a => -(B j a : ℝ))
      (fun b => (A j b : ℝ)) c : Matrix (Fin n ⊕ Fin n) (Fin n) ℝ) = 1 := by
    ext i j
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℤ => ((M i j : ℤ) : ℝ)) hAD
    simp only [Matrix.sub_apply, mul_apply, transpose_apply, Int.cast_sub, Int.cast_sum,
      Int.cast_mul] at h
    rw [show ((1 : Matrix (Fin n) (Fin n) ℤ) i j : ℝ) = (1 : Matrix (Fin n) (Fin n) ℝ) i j by
      simp [one_apply]] at h
    rw [← h]
    simp only [mul_apply, Fintype.sum_sum_type, Nm, of_apply, Sum.elim_inl, Sum.elim_inr]
    simp only [mul_neg, Finset.sum_neg_distrib]
    ring
  obtain ⟨τ1, hτ1⟩ := exists_minor_ne_zero _ _ hNQ
  obtain ⟨τ0, hτ0mem, hτ0min⟩ := Finset.exists_min_image
    (Finset.univ.filter (fun τ : Fin n → Fin n ⊕ Fin n => ((Nm C D).submatrix id τ).det ≠ 0))
    kk ⟨τ1, by simp [hτ1]⟩
  have hτ0 : ((Nm C D).submatrix id τ0).det ≠ 0 := by simpa using hτ0mem
  have hmin : ∀ τ : Fin n → Fin n ⊕ Fin n, kk τ < kk τ0 → ((Nm C D).submatrix id τ).det = 0 := by
    intro τ hlt
    by_contra hne
    have := hτ0min τ (by simp [hne])
    omega
  have hG : ((Gm C D X).submatrix id τ0).det = ((Nm C D).submatrix id τ0).det := by
    rw [← mix_det C D X (kk τ0) hmin Finset.univ τ0 le_rfl]
    congr 1
    ext i j
    simp [Mix]
  obtain ⟨z, hz⟩ := Nm_det_int C D τ0
  have hz0 : z ≠ 0 := by
    rintro rfl
    exact hτ0 (by simp [hz])
  have hz1 : (1 : ℝ) ≤ (z : ℝ) ^ 2 := by
    have : (1 : ℤ) ≤ z ^ 2 := by
      have := Int.one_le_abs hz0
      nlinarith [sq_abs z]
    exact_mod_cast this
  have hinj : Function.Injective τ0 := inj_of_det_ne _ τ0 hτ0
  rw [← Gm_gram, gram_split (Gm C D X) τ0 hinj]
  have hR := posSemidef_self_mul_conjTranspose
    (Matrix.of fun i c => if c ∈ Set.range τ0 then 0 else Gm C D X i c)
  rw [conjTranspose_eq_transpose_of_trivial] at hR
  have := det_ge_sq ((Gm C D X).submatrix id τ0) _ hR
  rw [hG, hz] at this
  linarith

private lemma symp_rel (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℤ)
    (hM : M ∈ symplecticGroup (Fin n) ℤ) :
    M.toBlocks₂₂ * M.toBlocks₁₁ᵀ - M.toBlocks₂₁ * M.toBlocks₁₂ᵀ = 1 ∧
    M.toBlocks₂₂ * M.toBlocks₂₁ᵀ - M.toBlocks₂₁ * M.toBlocks₂₂ᵀ = 0 := by
  rw [SymplecticGroup.mem_iff] at hM
  rw [← fromBlocks_toBlocks M, J, fromBlocks_transpose, fromBlocks_multiply,
    fromBlocks_multiply] at hM
  have h21 := congrArg toBlocks₂₁ hM
  have h22 := congrArg toBlocks₂₂ hM
  simp only [toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, Matrix.mul_zero, Matrix.mul_one,
    Matrix.mul_neg, zero_add, add_zero, Matrix.neg_mul] at h21 h22
  exact ⟨by simpa [sub_eq_add_neg] using h21, by simpa [sub_eq_add_neg] using h22⟩

private lemma norm_det_sq (C D : Matrix (Fin n) (Fin n) ℤ) (hCD : D * Cᵀ - C * Dᵀ = 0)
    (X : Matrix (Fin n) (Fin n) ℝ) (hX : X.IsSymm) :
    ‖((C.map (Int.cast : ℤ → ℂ)) * (X.map Complex.ofReal +
        Complex.I • (1 : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal) +
        D.map (Int.cast : ℤ → ℂ)).det‖ ^ 2 =
    ((C.map (Int.cast : ℤ → ℝ) * X + D.map (Int.cast : ℤ → ℝ)) *
        (C.map (Int.cast : ℤ → ℝ) * X + D.map (Int.cast : ℤ → ℝ))ᵀ +
      C.map (Int.cast : ℤ → ℝ) * (C.map (Int.cast : ℤ → ℝ))ᵀ).det := by
  set Cr := C.map (Int.cast : ℤ → ℝ) with hCr
  set Dr := D.map (Int.cast : ℤ → ℝ) with hDr
  set P := Cr * X + Dr with hP
  set φ : Matrix (Fin n) (Fin n) ℝ →+* Matrix (Fin n) (Fin n) ℂ :=
    Complex.ofRealHom.mapMatrix with hφ
  have hφapp : ∀ A : Matrix (Fin n) (Fin n) ℝ, φ A = A.map Complex.ofReal := fun A => rfl
  have hCc : C.map (Int.cast : ℤ → ℂ) = φ Cr := by ext i j; simp [hφapp, Cr]
  have hDc : D.map (Int.cast : ℤ → ℂ) = φ Dr := by ext i j; simp [hφapp, Dr]
  have hφT : ∀ A : Matrix (Fin n) (Fin n) ℝ, (φ A)ᴴ = φ Aᵀ := by
    intro A; ext i j; simp [hφapp, conjTranspose_apply]
  have hCDr : Cr * Drᵀ = Dr * Crᵀ := by
    ext i j
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℤ => ((M i j : ℤ) : ℝ)) hCD
    simp only [Matrix.sub_apply, mul_apply, transpose_apply, Int.cast_sub, Int.cast_sum,
      Int.cast_mul, Matrix.zero_apply, Int.cast_zero] at h
    simp only [Cr, Dr, mul_apply, transpose_apply, Matrix.map_apply]
    linarith
  have hCP : Cr * Pᵀ = P * Crᵀ := by
    rw [hP, transpose_add, transpose_mul, hX.eq, Matrix.mul_add, Matrix.add_mul, hCDr,
      Matrix.mul_assoc]
  have hW : C.map (Int.cast : ℤ → ℂ) * (X.map Complex.ofReal +
        Complex.I • (1 : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal) +
        D.map (Int.cast : ℤ → ℂ) = φ P + Complex.I • φ Cr := by
    rw [hCc, hDc, ← hφapp X, ← hφapp 1, map_one, Matrix.mul_add, Matrix.mul_smul,
      Matrix.mul_one, hP, map_add, map_mul]
    abel
  have hWW : (φ P + Complex.I • φ Cr) * (φ P + Complex.I • φ Cr)ᴴ =
      φ (P * Pᵀ + Cr * Crᵀ) := by
    rw [conjTranspose_add, conjTranspose_smul, hφT, hφT]
    have hI : star Complex.I = -Complex.I := by simp
    rw [hI]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      ← map_mul, map_add, hCP]
    simp only [smul_add, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul, neg_smul]
    abel
  rw [hW]
  have hdet : (φ P + Complex.I • φ Cr).det * star (φ P + Complex.I • φ Cr).det =
      (((P * Pᵀ + Cr * Crᵀ).det : ℝ) : ℂ) := by
    rw [← det_conjTranspose, ← det_mul, hWW]
    exact (RingHom.map_det Complex.ofRealHom _).symm
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq] at hdet
  exact_mod_cast hdet

private lemma one_le_of_one_le_sq {x : ℝ} (hx : 0 ≤ x) (h : 1 ≤ x ^ 2) : 1 ≤ x := by
  nlinarith

end MO499362

open MO499362 in
theorem OMA.solution : type_of% @OMA.S_mo_499362.main := by
  intro n _
  refine ⟨1, PosDef.one, ?_⟩
  intro X hX hbox
  have hZim : (X.map Complex.ofReal +
      Complex.I • (1 : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal).map Complex.im = 1 := by
    ext i j
    by_cases h : i = j <;> simp [one_apply, h]
  have hZre : ∀ i j, ((X.map Complex.ofReal +
      Complex.I • (1 : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal) i j).re = X i j := by
    intro i j
    by_cases h : i = j <;> simp [one_apply, h]
  simp only [OMA.S_mo_499362.SiegelFundamentalDomain, OMA.S_mo_499362.SiegelUpperHalfSpace,
    Set.mem_ofPred_eq]
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · show (_ : Matrix (Fin n) (Fin n) ℂ)ᵀ = _
    rw [transpose_add, transpose_smul, ← transpose_map, ← transpose_map, hX.eq, transpose_one]
  · rw [hZim]; exact PosDef.one
  · intro i j; rw [hZre]; exact hbox i j
  · rw [hZim]
    refine ⟨PosDef.one, ?_, ?_⟩
    · intro k g hg
      obtain ⟨i0, -, hi0⟩ : ∃ i ∈ Finset.univ.filter (fun i : Fin n => k ≤ i), g i ≠ 0 := by
        by_contra hcon
        have h0 : (Finset.univ.filter (fun i : Fin n => k ≤ i)).gcd g = 0 :=
          Finset.gcd_eq_zero_iff.mpr (fun x hx => by
            by_contra hne
            exact hcon ⟨x, hx, hne⟩)
        rw [h0] at hg
        exact zero_ne_one hg
      have hsum : ∑ i, ∑ j, (g i : ℝ) * (1 : Matrix (Fin n) (Fin n) ℝ) i j * (g j : ℝ) =
          ∑ i, (g i : ℝ) * g i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [one_apply]
      rw [hsum, one_apply_eq]
      have h1 : (1 : ℝ) ≤ (g i0 : ℝ) * g i0 := by
        have : (1 : ℤ) ≤ g i0 * g i0 := by
          have := Int.one_le_abs hi0
          nlinarith [abs_mul_abs_self (g i0)]
        exact_mod_cast this
      calc (1 : ℝ) ≤ (g i0 : ℝ) * g i0 := h1
        _ ≤ ∑ i, (g i : ℝ) * g i :=
          Finset.single_le_sum (f := fun i => (g i : ℝ) * g i)
            (fun i _ => mul_self_nonneg _) (Finset.mem_univ i0)
    · intro k l hkl
      have hne : k ≠ l := fun h => by subst h; omega
      rw [one_apply_ne hne]
  · intro M hM
    obtain ⟨h1, h2⟩ := symp_rel M hM
    have hsq := norm_det_sq M.toBlocks₂₁ M.toBlocks₂₂ h2 X hX
    have hcore := core M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂ h1 X
    rw [← hsq] at hcore
    exact one_le_of_one_le_sq (norm_nonneg _) hcore
