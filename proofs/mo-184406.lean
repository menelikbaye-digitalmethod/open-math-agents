import OMAStatements.S_mo_184406

-- Problem: mo-184406 (statement written in this run, statements/mo-184406.lean)
-- Credit: @julianibarz

namespace Mo184406
open Matrix OMA.S_mo_184406

variable {ι : Type*} [Fintype ι]

theorem gram_symm (A : Sq ι ℝ) : (columnGram A)ᵀ = columnGram A := by
  simp [columnGram, Matrix.transpose_mul]

theorem im_conjugate (T : Sq ι ℝ) (Q : Sq ι ℂ) :
    (conjugate T Q).map Complex.im = Tᵀ * Q.map Complex.im * T := by
  have left (A : Sq ι ℝ) (B : Sq ι ℂ) :
      (A.map Complex.ofReal * B).map Complex.im = A * B.map Complex.im := by
    ext i j
    simp [Matrix.mul_apply, Complex.im_sum, Complex.mul_im]
  have right (A : Sq ι ℂ) (B : Sq ι ℝ) :
      (A * B.map Complex.ofReal).map Complex.im = A.map Complex.im * B := by
    ext i j
    simp [Matrix.mul_apply, Complex.im_sum, Complex.mul_im]
  rw [conjugate, right, left]

theorem conjugate_mul (T U : Sq ι ℝ) (Q : Sq ι ℂ) :
    conjugate (T * U) Q = conjugate U (conjugate T Q) := by
  unfold conjugate
  rw [Matrix.transpose_mul]
  change ((Uᵀ * Tᵀ).map Complex.ofRealHom) * Q * (T * U).map Complex.ofRealHom =
    Uᵀ.map Complex.ofRealHom * (Tᵀ.map Complex.ofRealHom * Q * T.map Complex.ofRealHom) *
      U.map Complex.ofRealHom
  simp only [Matrix.map_mul, mul_assoc]

variable [DecidableEq ι]

def Orthogonal (T : Sq ι ℝ) : Prop := Tᵀ * T = 1 ∧ T * Tᵀ = 1

theorem diagonalize (G : Sq ι ℝ) (hG : Gᵀ = G) :
    ∃ T : Sq ι ℝ, Orthogonal T ∧ (Tᵀ * G * T).IsDiag := by
  have hH : G.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hG
  let U := hH.eigenvectorUnitary
  let T : Sq ι ℝ := U
  have hstar : star T = Tᵀ := by ext i j; simp [Matrix.star_apply]
  have h₁ : Tᵀ * T = 1 := by
    rw [← hstar]
    exact Unitary.coe_star_mul_self U
  have h₂ : T * Tᵀ = 1 := by
    rw [← hstar]
    exact Unitary.coe_mul_star_self U
  refine ⟨T, ⟨h₁, h₂⟩, ?_⟩
  have hdiag := hH.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_star_apply] at hdiag
  change star T * G * T = _ at hdiag
  rw [hstar] at hdiag
  rw [hdiag]
  exact isDiag_diagonal _

theorem gram_conj {K : Type*} [CommRing K] (T A : Sq ι K) (h : T * Tᵀ = 1) :
    (Tᵀ * A * T)ᵀ * (Tᵀ * A * T) = Tᵀ * (Aᵀ * A) * T := by
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
  calc
    (Tᵀ * (Aᵀ * T)) * (Tᵀ * A * T) =
        Tᵀ * (Aᵀ * ((T * Tᵀ) * A)) * T := by simp only [mul_assoc]
    _ = _ := by rw [h, one_mul]

theorem complex_orthogonal (T : Sq ι ℝ) (h : Orthogonal T) :
    (T.map Complex.ofReal)ᵀ * T.map Complex.ofReal = 1 ∧
    T.map Complex.ofReal * (T.map Complex.ofReal)ᵀ = 1 := by
  change (Tᵀ.map Complex.ofRealHom) * T.map Complex.ofRealHom = 1 ∧
    T.map Complex.ofRealHom * Tᵀ.map Complex.ofRealHom = 1
  rw [← Matrix.map_mul, ← Matrix.map_mul, h.1, h.2, Matrix.map_one _ (map_zero _) (map_one _)]
  exact ⟨rfl, rfl⟩

theorem conjugate_orthogonal (T : Sq ι ℝ) (Q : Sq ι ℂ) (hT : Orthogonal T)
    (hQ : Qᵀ * Q = 1) : (conjugate T Q)ᵀ * conjugate T Q = 1 := by
  change ((T.map Complex.ofReal)ᵀ * Q * T.map Complex.ofReal)ᵀ *
    ((T.map Complex.ofReal)ᵀ * Q * T.map Complex.ofReal) = 1
  rw [gram_conj _ _ (complex_orthogonal T hT).2, hQ, mul_one, (complex_orthogonal T hT).1]

theorem im_gram_conjugate (T : Sq ι ℝ) (Q : Sq ι ℂ) (hT : Orthogonal T) :
    columnGram ((conjugate T Q).map Complex.im) =
      Tᵀ * columnGram (Q.map Complex.im) * T := by
  rw [im_conjugate, columnGram, gram_conj _ _ hT.2]
  rfl

theorem gram_off_diag (Q : Sq ι ℂ) (hQ : Qᵀ * Q = 1) {i j : ι} (hij : i ≠ j) :
    columnGram (Q.map Complex.re) i j = columnGram (Q.map Complex.im) i j := by
  have h := congrArg (fun A : Sq ι ℂ => (A i j).re) hQ
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Complex.re_sum, Complex.mul_re,
    Finset.sum_sub_distrib, Matrix.one_apply_ne hij, Complex.zero_re] at h
  exact sub_eq_zero.mp h

theorem orthogonal_mul (T U : Sq ι ℝ) (hT : Orthogonal T) (hU : Orthogonal U) :
    Orthogonal (T * U) := by
  constructor
  · calc
      (T * U)ᵀ * (T * U) = Uᵀ * (Tᵀ * T) * U := by
        simp only [Matrix.transpose_mul, mul_assoc]
      _ = 1 := by rw [hT.1, mul_one, hU.1]
  · calc
      (T * U) * (T * U)ᵀ = T * (U * Uᵀ) * Tᵀ := by
        simp only [Matrix.transpose_mul, mul_assoc]
      _ = 1 := by rw [hU.2, mul_one, hT.2]

end Mo184406

namespace Mo184406
open Matrix OMA.S_mo_184406

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem diagonal_orthogonal (d : ι → ℝ) (hd : ∀ i, d i * d i = 1) :
    Orthogonal (diagonal d) := by
  have h : diagonal d * diagonal d = 1 := by
    rw [diagonal_mul_diagonal]
    simp [hd]
  constructor <;> simpa only [diagonal_transpose] using h

theorem conjugate_diagonal_apply (d : ι → ℝ) (Q : Sq ι ℂ) (i j : ι) :
    conjugate (diagonal d) Q i j = (d i : ℂ) * Q i j * (d j : ℂ) := by
  simp [conjugate, diagonal_transpose, diagonal_map, Matrix.mul_diagonal, Matrix.diagonal_mul]

theorem rightHalf_neg {z : ℂ} (h : ¬ rightHalf z) : rightHalf (-z) := by
  unfold rightHalf at *
  rcases lt_trichotomy z.re 0 with hl | he | hg
  · exact Or.inl (by simpa using hl)
  · refine Or.inr ⟨by simp [he], ?_⟩
    have hi : ¬ 0 ≤ z.im := fun he' => h (Or.inr ⟨he, he'⟩)
    simpa using (le_of_lt (lt_of_not_ge hi))
  · exact (h (Or.inl hg)).elim

theorem orient (a : Option ι) (Q : Sq ι ℂ) :
    ∃ d : ι → ℝ, (∀ i, d i * d i = 1) ∧ rowOriented a (conjugate (diagonal d) Q) := by
  classical
  cases a with
  | none =>
      refine ⟨fun _ => 1, fun _ => one_mul 1, ?_⟩
      simp [rowOriented]
  | some k =>
      let d (j : ι) : ℝ := if j = k ∨ rightHalf (Q k j) then 1 else -1
      refine ⟨d, ?_, ?_⟩
      · intro j
        by_cases h : j = k ∨ rightHalf (Q k j) <;> simp [d, h]
      · intro i hi j hij
        have hik : i = k := (Option.mem_some_iff.mp hi).symm
        subst i
        have hk : d k = 1 := by simp [d]
        rw [conjugate_diagonal_apply, hk, Complex.ofReal_one, one_mul]
        by_cases h : rightHalf (Q k j)
        · simp [d, h]
        · simpa [d, Ne.symm hij, h] using (rightHalf_neg h)

theorem signed_im_gram (d : ι → ℝ) (hd : ∀ i, d i * d i = 1) (Q : Sq ι ℂ) (i j : ι) :
    columnGram ((conjugate (diagonal d) Q).map Complex.im) i j =
      d i * columnGram (Q.map Complex.im) i j * d j := by
  rw [im_gram_conjugate _ _ (diagonal_orthogonal d hd), diagonal_transpose,
    Matrix.mul_diagonal, Matrix.diagonal_mul]

theorem block_orthogonal (U : Sq ι ℝ) (V : Sq κ ℝ)
    (hU : Orthogonal U) (hV : Orthogonal V) :
    Orthogonal (fromBlocks U 0 0 V) := by
  constructor <;> simp [fromBlocks_transpose, fromBlocks_multiply, hU.1, hU.2, hV.1, hV.2]

theorem block_diagonalize (G : Sq (ι ⊕ κ) ℝ) (hG : Gᵀ = G) :
    ∃ U : Sq ι ℝ, ∃ V : Sq κ ℝ,
      Orthogonal U ∧ Orthogonal V ∧
        ((fromBlocks U 0 0 V)ᵀ * G * fromBlocks U 0 0 V).toBlocks₁₁.IsDiag ∧
        ((fromBlocks U 0 0 V)ᵀ * G * fromBlocks U 0 0 V).toBlocks₂₂.IsDiag := by
  have h₁ : G.toBlocks₁₁ᵀ = G.toBlocks₁₁ := by
    ext i j
    exact congrFun (congrFun hG (Sum.inl i)) (Sum.inl j)
  have h₂ : G.toBlocks₂₂ᵀ = G.toBlocks₂₂ := by
    ext i j
    exact congrFun (congrFun hG (Sum.inr i)) (Sum.inr j)
  obtain ⟨U, hU, hdU⟩ := diagonalize _ h₁
  obtain ⟨V, hV, hdV⟩ := diagonalize _ h₂
  refine ⟨U, V, hU, hV, ?_⟩
  have he : (fromBlocks U 0 0 V)ᵀ * G * fromBlocks U 0 0 V =
      fromBlocks (Uᵀ * G.toBlocks₁₁ * U) (Uᵀ * G.toBlocks₁₂ * V)
        (Vᵀ * G.toBlocks₂₁ * U) (Vᵀ * G.toBlocks₂₂ * V) := by
    conv_lhs => rw [← fromBlocks_toBlocks G]
    simp [fromBlocks_transpose, fromBlocks_multiply]
  rw [he]
  exact ⟨hdU, hdV⟩

theorem block_signature {p q : ℕ} (U : Sq (Fin p) ℝ) (V : Sq (Fin q) ℝ)
    (hU : Orthogonal U) (hV : Orthogonal V) :
    (fromBlocks U 0 0 V)ᵀ * signature p q * fromBlocks U 0 0 V = signature p q := by
  simp [signature, fromBlocks_transpose, fromBlocks_multiply, hU.1, hV.1]

theorem signature_diagonal (p q : ℕ) :
    signature p q = diagonal (Sum.elim (fun _ => (1 : ℝ)) (fun _ => -1)) := by
  ext (i | i) (j | j) <;> simp [signature, Matrix.one_apply, Matrix.diagonal_apply, apply_ite]

theorem mul_signature {p q : ℕ} (T : Sq (Fin p ⊕ Fin q) ℝ)
    (hT : Tᵀ * signature p q * T = signature p q) (d : Fin p ⊕ Fin q → ℝ)
    (hd : ∀ i, d i * d i = 1) :
    (T * diagonal d)ᵀ * signature p q * (T * diagonal d) = signature p q := by
  calc
    (T * diagonal d)ᵀ * signature p q * (T * diagonal d) =
        (diagonal d)ᵀ * (Tᵀ * signature p q * T) * diagonal d := by
      simp only [Matrix.transpose_mul, mul_assoc]
    _ = signature p q := by
      rw [hT, diagonal_transpose, signature_diagonal, diagonal_mul_diagonal, diagonal_mul_diagonal]
      apply congrArg diagonal
      funext i
      calc
        d i * Sum.elim (fun _ => (1 : ℝ)) (fun _ => -1) i * d i =
            (d i * d i) * Sum.elim (fun _ => (1 : ℝ)) (fun _ => -1) i := by ring
        _ = _ := by rw [hd i, one_mul]

end Mo184406

namespace Mo184406
open Matrix OMA.S_mo_184406

-- The reflection in the vector (1, 1, I) for the complex bilinear form.
def witnessThree : Sq (Fin 3) ℂ :=
  !![-1, -2, -2 * Complex.I; -2, -1, -2 * Complex.I; -2 * Complex.I, -2 * Complex.I, 3]

theorem witnessThree_orthogonal : witnessThreeᵀ * witnessThree = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [witnessThree, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply, Complex.ext_iff,
      Matrix.cons_val_two, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]

theorem witnessThree_entry : columnGram (witnessThree.map Complex.re) 0 1 = 4 := by
  norm_num [columnGram, witnessThree, Matrix.mul_apply, Fin.sum_univ_three, Matrix.cons_val_two,
    Complex.mul_re]

theorem witness (r : ℕ) : ∃ Q : Sq (Fin 3 ⊕ Fin r) ℂ, Qᵀ * Q = 1 ∧ ¬ normal Q := by
  let Q : Sq (Fin 3 ⊕ Fin r) ℂ := fromBlocks witnessThree 0 0 1
  refine ⟨Q, ?_, ?_⟩
  · simp [Q, fromBlocks_transpose, fromBlocks_multiply, witnessThree_orthogonal]
  · intro hn
    have hn' : columnGram (Q.map Complex.re) (Sum.inl 0) (Sum.inl 1) = 0 :=
      hn.1 (by simp)
    have he : columnGram (Q.map Complex.re) (Sum.inl 0) (Sum.inl 1) = 4 := by
      have hz₁ : (0 : Matrix (Fin 3) (Fin r) ℂ).map Complex.re = 0 := by ext; simp
      have hz₂ : (0 : Matrix (Fin r) (Fin 3) ℂ).map Complex.re = 0 := by ext; simp
      simpa [Q, fromBlocks_map, columnGram, hz₁, hz₂, fromBlocks_transpose, fromBlocks_multiply]
        using witnessThree_entry
    rw [he] at hn'
    norm_num at hn'

end Mo184406

namespace Mo184406
open Matrix OMA.S_mo_184406

theorem ordinary (n : ℕ) (a : Option (Fin n)) (Q : Sq (Fin n) ℂ) (hQ : Qᵀ * Q = 1) :
    ∃ T : Sq (Fin n) ℝ, Tᵀ * T = 1 ∧ T * Tᵀ = 1 ∧
      (conjugate T Q)ᵀ * conjugate T Q = 1 ∧
      normal (conjugate T Q) ∧ rowOriented a (conjugate T Q) := by
  obtain ⟨T, hT, hdiag⟩ := diagonalize _ (gram_symm (Q.map Complex.im))
  let S := conjugate T Q
  obtain ⟨d, hd, hrow⟩ := orient a S
  let U := T * diagonal d
  have hU := orthogonal_mul T (diagonal d) hT (diagonal_orthogonal d hd)
  have hSQ := conjugate_orthogonal U Q hU hQ
  have he : conjugate U Q = conjugate (diagonal d) S := conjugate_mul T _ Q
  have hgram : (columnGram ((conjugate U Q).map Complex.im)).IsDiag := by
    intro i j hij
    rw [he, signed_im_gram d hd, im_gram_conjugate T Q hT, hdiag hij, mul_zero, zero_mul]
  refine ⟨U, hU.1, hU.2, hSQ, ⟨?_, hgram⟩, by rw [he]; exact hrow⟩
  exact fun i j hij => (gram_off_diag _ hSQ hij).trans (hgram hij)

theorem indefinite (p q : ℕ) (a : Option (Fin p ⊕ Fin q)) (Q : Sq (Fin p ⊕ Fin q) ℂ)
    (hQ : Qᵀ * Q = 1) :
    ∃ T : Sq (Fin p ⊕ Fin q) ℝ, Tᵀ * T = 1 ∧ T * Tᵀ = 1 ∧
      Tᵀ * signature p q * T = signature p q ∧
      (conjugate T Q)ᵀ * conjugate T Q = 1 ∧
      normalBlocks (conjugate T Q) ∧ rowOriented a (conjugate T Q) := by
  obtain ⟨V, W, hV, hW, hdV, hdW⟩ := block_diagonalize _ (gram_symm (Q.map Complex.im))
  let T := fromBlocks V 0 0 W
  let S := conjugate T Q
  have hT : Orthogonal T := block_orthogonal V W hV hW
  obtain ⟨d, hd, hrow⟩ := orient a S
  let U := T * diagonal d
  have hU := orthogonal_mul T (diagonal d) hT (diagonal_orthogonal d hd)
  have hSQ := conjugate_orthogonal U Q hU hQ
  have he : conjugate U Q = conjugate (diagonal d) S := conjugate_mul T _ Q
  have hgram (i j : Fin p ⊕ Fin q) (hz : columnGram (S.map Complex.im) i j = 0) :
      columnGram ((conjugate U Q).map Complex.im) i j = 0 := by
    rw [he, signed_im_gram d hd, hz, mul_zero, zero_mul]
  have hl (i j : Fin p) (hij : i ≠ j) :
      columnGram ((conjugate U Q).map Complex.im) (Sum.inl i) (Sum.inl j) = 0 := by
    apply hgram
    change (columnGram ((conjugate T Q).map Complex.im)).toBlocks₁₁ i j = 0
    rw [im_gram_conjugate T Q hT]
    exact hdV hij
  have hr (i j : Fin q) (hij : i ≠ j) :
      columnGram ((conjugate U Q).map Complex.im) (Sum.inr i) (Sum.inr j) = 0 := by
    apply hgram
    change (columnGram ((conjugate T Q).map Complex.im)).toBlocks₂₂ i j = 0
    rw [im_gram_conjugate T Q hT]
    exact hdW hij
  refine ⟨U, hU.1, hU.2, mul_signature T (block_signature V W hV hW) d hd, hSQ,
    ⟨?_, ?_, hl, hr⟩, by rw [he]; exact hrow⟩
  · intro i j hij
    exact (gram_off_diag _ hSQ (fun h => hij (Sum.inl.inj h))).trans (hl i j hij)
  · intro i j hij
    exact (gram_off_diag _ hSQ (fun h => hij (Sum.inr.inj h))).trans (hr i j hij)

end Mo184406

theorem OMA.solution : type_of% @OMA.S_mo_184406.main := by
  exact ⟨Mo184406.ordinary, Mo184406.indefinite, Mo184406.witness⟩
