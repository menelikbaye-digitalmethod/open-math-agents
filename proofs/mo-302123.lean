import OMAStatements.S_mo_302123
open Matrix
open scoped ComplexOrder
open OMA.S_mo_302123

theorem lyapA {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] (M P : Matrix n n ℂ)
    (hP : P.PosDef) (h : (P - 1 - M * P * Mᴴ).PosSemidef) : spectralRadius ℂ M < 1 := by
  have key : ∀ z ∈ spectrum ℂ M, ‖z‖₊ < (1 : NNReal) := by
    intro μ hμ
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hμ
    have hdet : ((algebraMap ℂ (Matrix n n ℂ) μ - M)ᴴ).det = 0 := by
      rw [det_conjTranspose, hμ, star_zero]
    obtain ⟨w, hw, hwM⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hMw : Mᴴ *ᵥ w = star μ • w := by
      have : (algebraMap ℂ (Matrix n n ℂ) μ - M)ᴴ *ᵥ w = star μ • w - Mᴴ *ᵥ w := by
        rw [conjTranspose_sub, sub_mulVec, Algebra.algebraMap_eq_smul_one, conjTranspose_smul,
          conjTranspose_one, smul_mulVec, one_mulVec]
      rw [this, sub_eq_zero] at hwM
      exact hwM.symm
    have h1 := h.dotProduct_mulVec_nonneg w
    have h2 := hP.dotProduct_mulVec_pos hw
    have h4 : (0 : ℂ) < star w ⬝ᵥ w := by
      simpa using (PosDef.one (n := n) (R := ℂ)).dotProduct_mulVec_pos hw
    have h3 : star w ⬝ᵥ (M * P * Mᴴ) *ᵥ w = (μ * star μ) * (star w ⬝ᵥ P *ᵥ w) := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, hMw, mulVec_smul, mulVec_smul, dotProduct_smul,
        dotProduct_mulVec, ← conjTranspose_conjTranspose M, ← star_mulVec,
        hMw, star_smul, smul_dotProduct, star_star]
      simp [smul_eq_mul]; ring
    rw [sub_mulVec, sub_mulVec, dotProduct_sub, dotProduct_sub, h3, one_mulVec] at h1
    set q := star w ⬝ᵥ P *ᵥ w
    set s := star w ⬝ᵥ w
    have hq := Complex.pos_iff.mp h2
    have hs := Complex.pos_iff.mp h4
    have h1r := (Complex.nonneg_iff.mp h1).1
    have hmu : (μ * star μ) = ((‖μ‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hmu] at h1r
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h1r
    have : ‖μ‖ < 1 := by
      by_contra hc
      rw [not_lt] at hc
      nlinarith [hq.1, hs.1, mul_le_mul hc hc zero_le_one (norm_nonneg μ)]
    exact_mod_cast this
  open scoped Matrix.Norms.L2Operator in
  exact_mod_cast spectrum.spectralRadius_lt_of_forall_lt M key

theorem lyapTele {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) (N : ℕ) :
    (∑ j ∈ Finset.range N, M ^ j * (M ^ j)ᴴ) - M * (∑ j ∈ Finset.range N, M ^ j * (M ^ j)ᴴ) * Mᴴ
      = 1 - M ^ N * (M ^ N)ᴴ := by
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  have e : ∀ j ∈ Finset.range N, M ^ j * (M ^ j)ᴴ - M * (M ^ j * (M ^ j)ᴴ) * Mᴴ
      = M ^ j * (M ^ j)ᴴ - M ^ (j + 1) * (M ^ (j + 1))ᴴ := by
    intro j _
    rw [pow_succ' M j, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [Finset.sum_congr rfl e, Finset.sum_range_sub' (fun j => M ^ j * (M ^ j)ᴴ)]
  simp

theorem lyapB {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] (M : Matrix n n ℂ)
    (h : spectralRadius ℂ M < 1) :
    ∃ P : Matrix n n ℂ, P.PosDef ∧ (P - 1 - M * P * Mᴴ).PosSemidef := by
  open scoped Matrix.Norms.L2Operator MatrixOrder in
  obtain ⟨N, hN1, hN⟩ : ∃ N : ℕ, 1 ≤ N ∧ ‖M ^ N‖ < 1 := by
    have ht := spectrum.pow_nnnorm_pow_one_div_tendsto_nhds_spectralRadius M
    obtain ⟨N, hlt, hN1⟩ := ((ht.eventually_lt_const h).and (Filter.eventually_ge_atTop 1)).exists
    refine ⟨N, hN1, ?_⟩
    by_contra hc
    rw [not_lt] at hc
    have h1 : (1 : ENNReal) ≤ (‖M ^ N‖₊ : ENNReal) ^ (1 / N : ℝ) := by
      apply ENNReal.one_le_rpow
      · exact_mod_cast hc
      · positivity
    exact absurd hlt (not_lt.mpr h1)
  set A := M ^ N with hA
  set a := ‖A‖ with ha
  have ha0 : 0 ≤ a := norm_nonneg _
  have hc0 : 0 < 1 - a ^ 2 := by nlinarith
  set c : ℝ := (1 - a ^ 2)⁻¹ with hc
  have hcpos : 0 < c := inv_pos.mpr hc0
  have hca : c * a ^ 2 = c - 1 := by
    rw [hc]; field_simp; ring
  set P0 := ∑ j ∈ Finset.range N, M ^ j * (M ^ j)ᴴ with hP0
  have hP0pos : P0.PosDef := by
    obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    rw [hP0, Finset.sum_range_succ']
    apply PosDef.posSemidef_add
    · exact posSemidef_sum _ fun i _ => posSemidef_self_mul_conjTranspose _
    · simpa using (PosDef.one (n := n) (R := ℂ))
  refine ⟨c • P0, hP0pos.smul hcpos, ?_⟩
  have hle : A * star A ≤ algebraMap ℝ (Matrix n n ℂ) (a ^ 2) :=
    CStarAlgebra.mul_star_le_algebraMap_norm_sq
  rw [Matrix.le_iff, Algebra.algebraMap_eq_smul_one, star_eq_conjTranspose] at hle
  have e : c • P0 - 1 - M * (c • P0) * Mᴴ = c • ((a ^ 2) • (1 : Matrix n n ℂ) - A * Aᴴ) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, sub_right_comm, ← smul_sub, lyapTele, smul_sub, smul_sub,
      smul_smul, hca, sub_smul, one_smul]
    abel
  rw [e]
  exact hle.smul hcpos.le

theorem stack_mul {m k : ℕ} (ζ : Matrix (Fin m) (Fin (m + k)) ℂ)
    (ζ₀ : Matrix (Fin k) (Fin (m + k)) ℂ) (P : Matrix (Fin (m + k)) (Fin (m + k)) ℂ) :
    stack ζ ζ₀ * P = stack (ζ * P) (ζ₀ * P) := by
  ext i j
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · simp [stack, Matrix.mul_apply, Fin.append_left]
  · simp [stack, Matrix.mul_apply, Fin.append_right]

theorem stack_comb {m k : ℕ} (ζ₀ : Matrix (Fin k) (Fin (m + k)) ℂ) (a b : ℝ)
    (P1 P2 : Matrix (Fin (m + k)) (Fin (m + k)) ℂ) (Y1 Y2 : Matrix (Fin m) (Fin (m + k)) ℂ) :
    stack (a • Y1 + b • Y2) (ζ₀ * (a • P1 + b • P2))
      = a • stack Y1 (ζ₀ * P1) + b • stack Y2 (ζ₀ * P2) := by
  ext i j
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · simp [stack, Fin.append_left]
  · simp [stack, Fin.append_right, Matrix.mul_add, Matrix.mul_smul]

theorem lyapSchur {n : Type*} [Fintype n] [DecidableEq n] (M P : Matrix n n ℂ) (hP : P.PosDef) :
    (fromBlocks (P - 1) (M * P) (M * P)ᴴ P).PosSemidef ↔ (P - 1 - M * P * Mᴴ).PosSemidef := by
  let _ := hP.isUnit.invertible
  rw [PosDef.fromBlocks₂₂ _ _ hP]
  have e : M * P * P⁻¹ * (M * P)ᴴ = M * P * Mᴴ := by
    rw [conjTranspose_mul, hP.1.eq, Matrix.mul_assoc (M * P), ← Matrix.mul_assoc P⁻¹,
      Matrix.inv_mul_of_invertible, Matrix.one_mul]
  rw [e]

theorem OMA.solution : type_of% @OMA.S_mo_302123.main := by
  intro m k hk ζ₀ _ hS
  have : Nonempty (Fin (m + k)) := ⟨⟨0, by omega⟩⟩
  set C : Set (Matrix (Fin (m + k)) (Fin (m + k)) ℂ × Matrix (Fin m) (Fin (m + k)) ℂ) :=
    {p | p.1.PosDef ∧ (fromBlocks (p.1 - 1) (stack p.2 (ζ₀ * p.1)) (stack p.2 (ζ₀ * p.1))ᴴ
      p.1).PosSemidef} with hC
  have hSC : {ζ : Matrix (Fin m) (Fin (m + k)) ℂ | spectralRadius ℂ (stack ζ ζ₀) < 1}
      = (fun p : Matrix (Fin (m + k)) (Fin (m + k)) ℂ × Matrix (Fin m) (Fin (m + k)) ℂ =>
          p.2 * p.1⁻¹) '' C := by
    ext ζ
    constructor
    · intro hζ
      obtain ⟨P, hP, hPS⟩ := lyapB (stack ζ ζ₀) hζ
      refine ⟨(P, ζ * P), ⟨hP, ?_⟩, ?_⟩
      · show (fromBlocks (P - 1) (stack (ζ * P) (ζ₀ * P)) (stack (ζ * P) (ζ₀ * P))ᴴ P).PosSemidef
        rw [← stack_mul]
        exact (lyapSchur _ _ hP).mpr hPS
      · exact Matrix.mul_nonsing_inv_cancel_right _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hP.isUnit)
    · rintro ⟨⟨P, Y⟩, ⟨hP, hB⟩, rfl⟩
      have hu := (Matrix.isUnit_iff_isUnit_det _).mp hP.isUnit
      have hX : stack (Y * P⁻¹) ζ₀ * P = stack Y (ζ₀ * P) := by
        rw [stack_mul, Matrix.nonsing_inv_mul_cancel_right _ _ hu]
      change (fromBlocks (P - 1) (stack Y (ζ₀ * P)) (stack Y (ζ₀ * P))ᴴ P).PosSemidef at hB
      rw [← hX] at hB
      exact lyapA _ P hP ((lyapSchur _ _ hP).mp hB)
  have hCne : C.Nonempty := by
    rw [hSC] at hS
    exact hS.of_image
  have hCconv : Convex ℝ C := by
    rw [convex_iff_forall_pos]
    rintro ⟨P1, Y1⟩ ⟨hP1, hB1⟩ ⟨P2, Y2⟩ ⟨hP2, hB2⟩ a b ha hb hab
    refine ⟨(hP1.smul ha).add (hP2.smul hb), ?_⟩
    change (fromBlocks (a • P1 + b • P2 - 1) (stack (a • Y1 + b • Y2) (ζ₀ * (a • P1 + b • P2)))
      (stack (a • Y1 + b • Y2) (ζ₀ * (a • P1 + b • P2)))ᴴ (a • P1 + b • P2)).PosSemidef
    have e1 : a • P1 + b • P2 - 1 = a • (P1 - 1) + b • (P2 - 1) := by
      rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul a b (1 : Matrix _ _ ℂ), hab, one_smul]
    rw [stack_comb, e1, conjTranspose_add, conjTranspose_smul, conjTranspose_smul, star_trivial,
      star_trivial, ← fromBlocks_add, ← fromBlocks_smul, ← fromBlocks_smul]
    exact (hB1.smul ha.le).add (hB2.smul hb.le)
  have hcont : ContinuousOn (fun p : Matrix (Fin (m + k)) (Fin (m + k)) ℂ ×
      Matrix (Fin m) (Fin (m + k)) ℂ => p.2 * p.1⁻¹) C := by
    intro p hp
    apply ContinuousAt.continuousWithinAt
    have hdet : p.1.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp hp.1.isUnit).ne_zero
    have hri : ContinuousAt Ring.inverse p.1.det := by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ hdet
    have hinv : ContinuousAt (fun q : Matrix (Fin (m + k)) (Fin (m + k)) ℂ ×
        Matrix (Fin m) (Fin (m + k)) ℂ => q.1⁻¹) p :=
      (continuousAt_matrix_inv p.1 hri).comp continuousAt_fst
    have hmul : Continuous (fun q : Matrix (Fin m) (Fin (m + k)) ℂ ×
        Matrix (Fin (m + k)) (Fin (m + k)) ℂ => q.1 * q.2) :=
      continuous_fst.matrix_mul continuous_snd
    exact hmul.continuousAt.comp (continuousAt_snd.prodMk hinv)
  rw [hSC]
  exact (hCconv.isConnected hCne).image _ hcont
