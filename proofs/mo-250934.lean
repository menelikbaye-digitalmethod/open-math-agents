import OMAStatements.S_mo_250934

open Matrix Polynomial
open scoped Matrix

namespace OMA_mo_250934

/-! ### Part 0: Basic Partition, Weight, and Matrix Helpers -/

private lemma blockWt_pos {N m : ℕ} {π : Fin N → Fin m} (hπ : Function.Surjective π)
    {w : Fin N → ℝ} (hw : ∀ v, 0 < w v) (i : Fin m) :
    0 < OMA.S_mo_250934.blockWt π w i := by
  obtain ⟨v₀, hv₀⟩ := hπ i
  unfold OMA.S_mo_250934.blockWt
  exact Finset.sum_pos' (fun v _ => (hw v).le)
    ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, hv₀⟩, hw v₀⟩

private lemma charMat_transpose_mul_diag_mul_charMat {N m : ℕ} (π : Fin N → Fin m)
    (w : Fin N → ℝ) :
    (OMA.S_mo_250934.charMat π)ᵀ * Matrix.diagonal w * OMA.S_mo_250934.charMat π =
      Matrix.diagonal (OMA.S_mo_250934.blockWt π w) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
    OMA.S_mo_250934.charMat, Matrix.of_apply, OMA.S_mo_250934.blockWt]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : π v = i <;> simp [hv]
  · rw [if_neg hij]
    refine Finset.sum_eq_zero fun v _ => ?_
    by_cases hv : π v = i
    · simp [hv, hij]
    · simp [hv]

private lemma P_W_transpose_mul_P_W {N m : ℕ} {π : Fin N → Fin m} (hπ : Function.Surjective π)
    {w : Fin N → ℝ} (hw : ∀ v, 0 < w v) :
    (OMA.S_mo_250934.P_W π w)ᵀ * OMA.S_mo_250934.P_W π w = 1 := by
  unfold OMA.S_mo_250934.P_W
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose,
    Matrix.diagonal_transpose, ← Matrix.mul_assoc]
  have hW : Matrix.diagonal (fun v => Real.sqrt (w v)) *
      Matrix.diagonal (fun v => Real.sqrt (w v)) = Matrix.diagonal w := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    ext v
    exact Real.mul_self_sqrt (hw v).le
  calc
    _ = Matrix.diagonal (fun i => (Real.sqrt (OMA.S_mo_250934.blockWt π w i))⁻¹) *
            ((OMA.S_mo_250934.charMat π)ᵀ *
              (Matrix.diagonal (fun v => Real.sqrt (w v)) *
                Matrix.diagonal (fun v => Real.sqrt (w v))) *
              OMA.S_mo_250934.charMat π) *
            Matrix.diagonal (fun i => (Real.sqrt (OMA.S_mo_250934.blockWt π w i))⁻¹) := by
          simp only [Matrix.mul_assoc]
    _ = Matrix.diagonal (fun i => (Real.sqrt (OMA.S_mo_250934.blockWt π w i))⁻¹) *
          Matrix.diagonal (OMA.S_mo_250934.blockWt π w) *
          Matrix.diagonal (fun i => (Real.sqrt (OMA.S_mo_250934.blockWt π w i))⁻¹) := by
          rw [hW, charMat_transpose_mul_diag_mul_charMat]
    _ = 1 := by
          rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
          ext i j
          by_cases hij : i = j
          · subst hij
            have hpos := blockWt_pos hπ hw i
            have hsq : Real.sqrt (OMA.S_mo_250934.blockWt π w i) ≠ 0 :=
              Real.sqrt_ne_zero'.mpr hpos
            simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
            calc
              (Real.sqrt (OMA.S_mo_250934.blockWt π w i))⁻¹ * OMA.S_mo_250934.blockWt π w i *
                  (Real.sqrt (OMA.S_mo_250934.blockWt π w i))⁻¹
                  = (Real.sqrt (OMA.S_mo_250934.blockWt π w i))⁻¹ *
                      (Real.sqrt (OMA.S_mo_250934.blockWt π w i) *
                        Real.sqrt (OMA.S_mo_250934.blockWt π w i)) *
                      (Real.sqrt (OMA.S_mo_250934.blockWt π w i))⁻¹ := by
                    rw [Real.mul_self_sqrt hpos.le]
              _ = 1 := by field_simp [hsq]
          · simp [hij]

private lemma symQuotMat_eq_conj_quotMat {N m : ℕ} {π : Fin N → Fin m}
    (hπ : Function.Surjective π) {w : Fin N → ℝ} (hw : ∀ v, 0 < w v)
    (M : Matrix (Fin N) (Fin N) ℝ) :
    OMA.S_mo_250934.symQuotMat π w M =
      Matrix.diagonal (fun i => Real.sqrt (OMA.S_mo_250934.blockWt π w i)) *
        OMA.S_mo_250934.quotMat π w M *
        Matrix.diagonal (fun i => (Real.sqrt (OMA.S_mo_250934.blockWt π w i))⁻¹) := by
  unfold OMA.S_mo_250934.symQuotMat OMA.S_mo_250934.P_W OMA.S_mo_250934.quotMat
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose,
    Matrix.diagonal_transpose, ← Matrix.mul_assoc]
  have hW1 : Matrix.diagonal (fun v => Real.sqrt (w v)) *
      Matrix.diagonal (fun v => Real.sqrt (w v)) = Matrix.diagonal w := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; ext v; exact Real.mul_self_sqrt (hw v).le
  have hW2 : Matrix.diagonal (fun v => (Real.sqrt (w v))⁻¹) *
      Matrix.diagonal (fun v => Real.sqrt (w v)) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext v u
    by_cases hvu : v = u
    · subst hvu; simp [inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (hw v))]
    · simp [hvu]
  have hD : Matrix.diagonal (fun i => Real.sqrt (OMA.S_mo_250934.blockWt π w i)) *
      Matrix.diagonal (fun i => (OMA.S_mo_250934.blockWt π w i)⁻¹) =
      Matrix.diagonal (fun i => (Real.sqrt (OMA.S_mo_250934.blockWt π w i))⁻¹) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    have hpos := blockWt_pos hπ hw i
    have hsq : Real.sqrt (OMA.S_mo_250934.blockWt π w i) ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
    calc
      Real.sqrt (OMA.S_mo_250934.blockWt π w i) * (OMA.S_mo_250934.blockWt π w i)⁻¹
          = Real.sqrt (OMA.S_mo_250934.blockWt π w i) *
              (Real.sqrt (OMA.S_mo_250934.blockWt π w i) *
                Real.sqrt (OMA.S_mo_250934.blockWt π w i))⁻¹ := by
            rw [Real.mul_self_sqrt hpos.le]
      _ = (Real.sqrt (OMA.S_mo_250934.blockWt π w i))⁻¹ := by field_simp [hsq]
  calc
    _ = Matrix.diagonal (fun i => (Real.sqrt (OMA.S_mo_250934.blockWt π w i))⁻¹) *
            (OMA.S_mo_250934.charMat π)ᵀ *
            (Matrix.diagonal (fun v => Real.sqrt (w v)) *
              Matrix.diagonal (fun v => Real.sqrt (w v))) * M *
            (Matrix.diagonal (fun v => (Real.sqrt (w v))⁻¹) *
              Matrix.diagonal (fun v => Real.sqrt (w v))) *
            OMA.S_mo_250934.charMat π *
            Matrix.diagonal (fun i => (Real.sqrt (OMA.S_mo_250934.blockWt π w i))⁻¹) := by
          simp only [Matrix.mul_assoc]
    _ = Matrix.diagonal (fun i => (Real.sqrt (OMA.S_mo_250934.blockWt π w i))⁻¹) *
          (OMA.S_mo_250934.charMat π)ᵀ * Matrix.diagonal w * M * OMA.S_mo_250934.charMat π *
          Matrix.diagonal (fun i => (Real.sqrt (OMA.S_mo_250934.blockWt π w i))⁻¹) := by
          rw [hW1, hW2, Matrix.mul_one]
    _ = Matrix.diagonal (fun i => Real.sqrt (OMA.S_mo_250934.blockWt π w i)) *
          (Matrix.diagonal (fun i => (OMA.S_mo_250934.blockWt π w i)⁻¹) *
            (OMA.S_mo_250934.charMat π)ᵀ * Matrix.diagonal w * M * OMA.S_mo_250934.charMat π) *
          Matrix.diagonal (fun i => (Real.sqrt (OMA.S_mo_250934.blockWt π w i))⁻¹) := by
          rw [← hD]; simp only [Matrix.mul_assoc]

private lemma charpoly_conj_of_inv {n : ℕ} {A P Q : Matrix (Fin n) (Fin n) ℝ}
    (hQP : Q * P = 1) : (P * A * Q).charpoly = A.charpoly := by
  calc
    (P * A * Q).charpoly = (Q * (P * A)).charpoly := Matrix.charpoly_mul_comm (P * A) Q
    _ = ((Q * P) * A).charpoly := by rw [Matrix.mul_assoc]
    _ = A.charpoly := by rw [hQP, Matrix.one_mul]

private lemma eval₂_charpoly_eq_det {n : ℕ} {K : Type*} [Field K] (f : ℝ →+* K)
    (M : Matrix (Fin n) (Fin n) ℝ) (lam : K) :
    Polynomial.eval₂ f lam M.charpoly =
      (lam • (1 : Matrix (Fin n) (Fin n) K) - M.map f).det := by
  unfold Matrix.charpoly
  change (Polynomial.eval₂RingHom f lam) M.charmatrix.det = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.charmatrix_apply,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    Polynomial.coe_eval₂RingHom]
  by_cases hij : i = j
  · subst hij; simp [Matrix.diagonal_apply_eq]
  · simp [hij, Matrix.diagonal_apply_ne]

/-! ### Part 1: Directed Equitable Spectral Inclusion -/

private lemma charMat_mulVec_injective {N m : ℕ} {π : Fin N → Fin m}
    (hπ : Function.Surjective π) :
    Function.Injective (OMA.S_mo_250934.charMat π).mulVec := by
  intro x y hxy
  ext i
  obtain ⟨v, hv⟩ := hπ i
  have h1 := congrFun hxy v
  simp only [Matrix.mulVec, dotProduct, OMA.S_mo_250934.charMat, Matrix.of_apply, hv] at h1
  simpa using h1

private lemma part1_equitable (N m : ℕ) (π : Fin N → Fin m) (hπ : Function.Surjective π)
    (M : Matrix (Fin N) (Fin N) ℝ) (Q : Matrix (Fin m) (Fin m) ℝ)
    (heq : M * OMA.S_mo_250934.charMat π = OMA.S_mo_250934.charMat π * Q) :
    Q = OMA.S_mo_250934.quotMat π (fun _ => 1) M ∧
    Q.charpoly ∣ M.charpoly ∧
    (∀ lam : ℝ, (Q - lam • (1 : Matrix (Fin m) (Fin m) ℝ)).det = 0 →
      (M - lam • (1 : Matrix (Fin N) (Fin N) ℝ)).det = 0) ∧
    (∀ lam : ℂ,
      (Q.map Complex.ofReal - lam • (1 : Matrix (Fin m) (Fin m) ℂ)).det = 0 →
      (M.map Complex.ofReal - lam • (1 : Matrix (Fin N) (Fin N) ℂ)).det = 0) ∧
    (∀ (lam : ℝ) (x : Fin m → ℝ), x ≠ 0 → Q *ᵥ x = lam • x →
      OMA.S_mo_250934.charMat π *ᵥ x ≠ 0 ∧
      M *ᵥ (OMA.S_mo_250934.charMat π *ᵥ x) = lam • (OMA.S_mo_250934.charMat π *ᵥ x)) := by
  let S := OMA.S_mo_250934.charMat π
  have hQ_eq : Q = OMA.S_mo_250934.quotMat π (fun _ => 1) M := by
    unfold OMA.S_mo_250934.quotMat
    have h1 : (Sᵀ * Matrix.diagonal (fun _ : Fin N => (1 : ℝ)) * M * S) =
        Matrix.diagonal (OMA.S_mo_250934.blockWt π (fun _ => 1)) * Q := by
      calc
        Sᵀ * Matrix.diagonal (fun _ : Fin N => (1 : ℝ)) * M * S
            = Sᵀ * Matrix.diagonal (fun _ : Fin N => (1 : ℝ)) * (M * S) := by
              simp only [Matrix.mul_assoc]
        _ = Sᵀ * Matrix.diagonal (fun _ : Fin N => (1 : ℝ)) * (S * Q) := by rw [heq]
        _ = (Sᵀ * Matrix.diagonal (fun _ : Fin N => (1 : ℝ)) * S) * Q := by
              simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (OMA.S_mo_250934.blockWt π (fun _ => 1)) * Q := by
              rw [charMat_transpose_mul_diag_mul_charMat]
    calc
      Q = 1 * Q := (Matrix.one_mul Q).symm
      _ = (Matrix.diagonal (fun i => (OMA.S_mo_250934.blockWt π (fun _ => 1) i)⁻¹) *
            Matrix.diagonal (OMA.S_mo_250934.blockWt π (fun _ => 1))) * Q := by
            congr 1
            rw [Matrix.diagonal_mul_diagonal]
            ext i j
            by_cases hij : i = j
            · subst hij
              have hpos := blockWt_pos hπ (fun _ => zero_lt_one) i
              simp [inv_mul_cancel₀ hpos.ne']
            · simp [hij]
      _ = Matrix.diagonal (fun i => (OMA.S_mo_250934.blockWt π (fun _ => 1) i)⁻¹) *
            (Matrix.diagonal (OMA.S_mo_250934.blockWt π (fun _ => 1)) * Q) := Matrix.mul_assoc _ _ _
      _ = Matrix.diagonal (fun i => (OMA.S_mo_250934.blockWt π (fun _ => 1) i)⁻¹) *
            (Sᵀ * Matrix.diagonal (fun _ : Fin N => (1 : ℝ)) * M * S) := by rw [← h1]
      _ = Matrix.diagonal (fun i => (OMA.S_mo_250934.blockWt π (fun _ => 1) i)⁻¹) *
            Sᵀ * Matrix.diagonal (fun _ : Fin N => (1 : ℝ)) * M * S := by
            simp only [Matrix.mul_assoc]
  have hdvd : Q.charpoly ∣ M.charpoly := by
    let W_sub : Submodule ℝ (Fin N → ℝ) := LinearMap.range (Matrix.toLin' S)
    obtain ⟨W_comp, hcompl⟩ := Submodule.exists_isCompl W_sub
    let k : ℕ := Module.finrank ℝ W_comp
    let b₂ : Module.Basis (Fin k) ℝ W_comp := Module.finBasis ℝ W_comp
    have hS_inj : Function.Injective (Matrix.toLin' S) := charMat_mulVec_injective hπ
    have hrank_sub : Module.finrank ℝ W_sub = m := by
      have h1 := LinearMap.finrank_range_of_inj hS_inj
      simpa [W_sub] using h1
    have hcard : m + k = N := by
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq W_sub W_comp
      rw [hcompl.sup_eq_top, hcompl.inf_eq_bot, finrank_top, finrank_bot, add_zero,
        hrank_sub] at hsum
      simpa [k] using hsum.symm
    let e : Fin m ⊕ Fin k ≃ Fin N :=
      Fintype.equivOfCardEq (by simp [Fintype.card_sum, hcard])
    let S₂ : Matrix (Fin N) (Fin k) ℝ := Matrix.of fun v j => (b₂ j : Fin N → ℝ) v
    let T_blk : Matrix (Fin N) (Fin m ⊕ Fin k) ℝ :=
      Matrix.of fun v s => Sum.elim (fun i => S v i) (fun j => S₂ v j) s
    let T : Matrix (Fin N) (Fin N) ℝ := T_blk.submatrix id e.symm
    have hT_blk_mulVec : ∀ z : Fin m ⊕ Fin k → ℝ,
        T_blk *ᵥ z = S *ᵥ (z ∘ Sum.inl) + S₂ *ᵥ (z ∘ Sum.inr) := by
      intro z
      ext v
      simp [T_blk, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    have hS₂_mem : ∀ y : Fin k → ℝ, S₂ *ᵥ y ∈ W_comp := by
      intro y
      have heq_sum : S₂ *ᵥ y = ∑ j : Fin k, y j • (b₂ j : Fin N → ℝ) := by
        ext v
        simp [S₂, Matrix.mulVec, dotProduct, mul_comm]
      rw [heq_sum]
      exact Submodule.sum_mem W_comp fun j _ => W_comp.smul_mem (y j) (b₂ j).2
    have hT_blk_inj : Function.Injective T_blk.mulVec := by
      intro z₁ z₂ hz
      have hdiff : T_blk *ᵥ (z₁ - z₂) = 0 := by rw [Matrix.mulVec_sub, hz, sub_self]
      rw [hT_blk_mulVec] at hdiff
      have hmem1 : S *ᵥ ((z₁ - z₂) ∘ Sum.inl) ∈ W_sub := ⟨(z₁ - z₂) ∘ Sum.inl, rfl⟩
      have hmem2 : S₂ *ᵥ ((z₁ - z₂) ∘ Sum.inr) ∈ W_comp := hS₂_mem _
      have hneg : S *ᵥ ((z₁ - z₂) ∘ Sum.inl) = -(S₂ *ᵥ ((z₁ - z₂) ∘ Sum.inr)) :=
        eq_neg_of_add_eq_zero_left hdiff
      have hin : S *ᵥ ((z₁ - z₂) ∘ Sum.inl) ∈ W_sub ⊓ W_comp :=
        ⟨hmem1, hneg ▸ W_comp.neg_mem hmem2⟩
      rw [hcompl.inf_eq_bot, Submodule.mem_bot] at hin
      have hin2 : S₂ *ᵥ ((z₁ - z₂) ∘ Sum.inr) = 0 := by rw [hin, zero_add] at hdiff; exact hdiff
      have hl : (z₁ - z₂) ∘ Sum.inl = 0 := by
        apply charMat_mulVec_injective hπ
        simpa [Matrix.mulVec_zero] using hin
      have hr : (z₁ - z₂) ∘ Sum.inr = 0 := by
        have hlin : ∑ j : Fin k, ((z₁ - z₂) (Sum.inr j)) • b₂ j = 0 := by
          apply Subtype.ext
          have hcoe : (↑(∑ j : Fin k, ((z₁ - z₂) (Sum.inr j)) • b₂ j) : Fin N → ℝ) =
              S₂ *ᵥ ((z₁ - z₂) ∘ Sum.inr) := by
            ext v
            simp [S₂, Matrix.mulVec, dotProduct, mul_comm]
          rw [hcoe, hin2]
          rfl
        have hzero := (Fintype.linearIndependent_iff.mp b₂.linearIndependent) _ hlin
        ext j
        exact hzero j
      ext s
      cases s with
      | inl i =>
        have := congrFun hl i
        exact sub_eq_zero.mp this
      | inr j =>
        have := congrFun hr j
        exact sub_eq_zero.mp this
    have hT_inj : Function.Injective (Matrix.toLin' T) := by
      intro x₁ x₂ hx
      have hmul : ∀ x : Fin N → ℝ, T *ᵥ x = T_blk *ᵥ (x ∘ e) := by
        intro x
        ext v
        simp only [T, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
        exact (Equiv.sum_comp e (fun a => T_blk v (e.symm a) * x a)).symm.trans (by simp)
      have hx' : T_blk *ᵥ (x₁ ∘ e) = T_blk *ᵥ (x₂ ∘ e) := by
        simpa [Matrix.toLin'_apply, hmul] using hx
      have hcomp := hT_blk_inj hx'
      ext v
      have := congrFun hcomp (e.symm v)
      simpa using this
    have hT_bij : Function.Bijective (Matrix.toLin' T) :=
      ⟨hT_inj, LinearMap.injective_iff_surjective.mp hT_inj⟩
    let T_equiv : (Fin N → ℝ) ≃ₗ[ℝ] (Fin N → ℝ) := LinearEquiv.ofBijective (Matrix.toLin' T) hT_bij
    let Tinv : Matrix (Fin N) (Fin N) ℝ := LinearMap.toMatrix' T_equiv.symm.toLinearMap
    have hTinvT : Tinv * T = 1 := by
      apply Matrix.toLin'.injective
      rw [Matrix.toLin'_mul, Matrix.toLin'_one]
      apply LinearMap.ext
      intro x
      simp only [LinearMap.comp_apply, LinearMap.id_apply, Tinv, Matrix.toLin'_toMatrix']
      exact T_equiv.symm_apply_apply x
    have hTTinv : T * Tinv = 1 := by
      apply Matrix.toLin'.injective
      rw [Matrix.toLin'_mul, Matrix.toLin'_one]
      apply LinearMap.ext
      intro x
      simp only [LinearMap.comp_apply, LinearMap.id_apply, Tinv, Matrix.toLin'_toMatrix']
      exact T_equiv.apply_symm_apply x
    let M_blk : Matrix (Fin m ⊕ Fin k) (Fin m ⊕ Fin k) ℝ := (Tinv * M * T).submatrix e e
    have hchar_eq : M_blk.charpoly = M.charpoly := by
      calc
        M_blk.charpoly = (Tinv * M * T).charpoly := Matrix.charpoly_reindex e.symm (Tinv * M * T)
        _ = M.charpoly := charpoly_conj_of_inv hTTinv
    have hM_blk_left : ∀ (s : Fin m ⊕ Fin k) (j : Fin m),
        M_blk s (Sum.inl j) = Sum.elim (fun i => Q i j) (fun _ => (0 : ℝ)) s := by
      intro s j
      have hTe : T *ᵥ Pi.single (e (Sum.inl j)) 1 = S *ᵥ Pi.single j 1 := by
        ext v
        simp [T, T_blk, Matrix.mulVec, dotProduct, Pi.single_apply]
      have hrhs_vec : T *ᵥ (fun a => Sum.elim (fun i => Q i j) (fun _ => (0 : ℝ)) (e.symm a)) =
          S *ᵥ (Q *ᵥ Pi.single j 1) := by
        ext v
        simp only [T, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
        rw [← Equiv.sum_comp e]
        simp [T_blk, Fintype.sum_sum_type, Pi.single_apply]
      have hM_col : (Tinv * M * T) *ᵥ Pi.single (e (Sum.inl j)) 1 =
          fun a => Sum.elim (fun i => Q i j) (fun _ => (0 : ℝ)) (e.symm a) := by
        calc
          (Tinv * M * T) *ᵥ Pi.single (e (Sum.inl j)) 1
              = Tinv *ᵥ (M *ᵥ (T *ᵥ Pi.single (e (Sum.inl j)) 1)) := by
                rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
          _ = Tinv *ᵥ (M *ᵥ (S *ᵥ Pi.single j 1)) := by rw [hTe]
          _ = Tinv *ᵥ ((M * S) *ᵥ Pi.single j 1) := by rw [Matrix.mulVec_mulVec _ M S]
          _ = Tinv *ᵥ ((S * Q) *ᵥ Pi.single j 1) := by rw [heq]
          _ = Tinv *ᵥ (S *ᵥ (Q *ᵥ Pi.single j 1)) := by rw [← Matrix.mulVec_mulVec _ S Q]
          _ = Tinv *ᵥ (T *ᵥ (fun a => Sum.elim (fun i => Q i j) (fun _ => (0 : ℝ)) (e.symm a))) := by
                rw [← hrhs_vec]
          _ = (Tinv * T) *ᵥ (fun a => Sum.elim (fun i => Q i j) (fun _ => (0 : ℝ)) (e.symm a)) := by
                rw [Matrix.mulVec_mulVec]
          _ = fun a => Sum.elim (fun i => Q i j) (fun _ => (0 : ℝ)) (e.symm a) := by
                rw [hTinvT, Matrix.one_mulVec]
      have heval := congrFun hM_col (e s)
      simpa [M_blk, Matrix.mulVec, dotProduct, Pi.single_apply] using heval
    have hM_blk_eq : M_blk = Matrix.fromBlocks Q M_blk.toBlocks₁₂ 0 M_blk.toBlocks₂₂ := by
      ext s t
      cases s with
      | inl i =>
        cases t with
        | inl j => simpa using hM_blk_left (Sum.inl i) j
        | inr j => rfl
      | inr i =>
        cases t with
        | inl j => simpa using hM_blk_left (Sum.inr i) j
        | inr j => rfl
    rw [← hchar_eq, hM_blk_eq, Matrix.charpoly_fromBlocks_zero₂₁]
    exact dvd_mul_right Q.charpoly M_blk.toBlocks₂₂.charpoly
  have heig_real : ∀ lam : ℝ, (Q - lam • (1 : Matrix (Fin m) (Fin m) ℝ)).det = 0 →
      (M - lam • (1 : Matrix (Fin N) (Fin N) ℝ)).det = 0 := by
    intro lam hdetQ
    obtain ⟨R, hR⟩ := hdvd
    have hQ0 : Polynomial.eval₂ (RingHom.id ℝ) lam Q.charpoly = 0 := by
      rw [eval₂_charpoly_eq_det]
      have hneg : lam • (1 : Matrix (Fin m) (Fin m) ℝ) - Q.map (RingHom.id ℝ) =
          -(Q - lam • 1) := by ext i j; simp
      rw [hneg, Matrix.det_neg, hdetQ, mul_zero]
    have hM0 : Polynomial.eval₂ (RingHom.id ℝ) lam M.charpoly = 0 := by
      rw [hR, Polynomial.eval₂_mul, hQ0, zero_mul]
    rw [eval₂_charpoly_eq_det] at hM0
    have hneg : M - lam • (1 : Matrix (Fin N) (Fin N) ℝ) =
        -(lam • (1 : Matrix (Fin N) (Fin N) ℝ) - M.map (RingHom.id ℝ)) := by ext i j; simp
    rw [hneg, Matrix.det_neg, hM0, mul_zero]
  have heig_complex : ∀ lam : ℂ,
      (Q.map Complex.ofReal - lam • (1 : Matrix (Fin m) (Fin m) ℂ)).det = 0 →
      (M.map Complex.ofReal - lam • (1 : Matrix (Fin N) (Fin N) ℂ)).det = 0 := by
    intro lam hdetQ
    obtain ⟨R, hR⟩ := hdvd
    have hQ0 : Polynomial.eval₂ Complex.ofRealHom lam Q.charpoly = 0 := by
      rw [eval₂_charpoly_eq_det]
      have hneg : lam • (1 : Matrix (Fin m) (Fin m) ℂ) - Q.map Complex.ofRealHom =
          -(Q.map Complex.ofReal - lam • 1) := by ext i j; simp
      rw [hneg, Matrix.det_neg, hdetQ, mul_zero]
    have hM0 : Polynomial.eval₂ Complex.ofRealHom lam M.charpoly = 0 := by
      rw [hR, Polynomial.eval₂_mul, hQ0, zero_mul]
    rw [eval₂_charpoly_eq_det] at hM0
    have hneg : M.map Complex.ofReal - lam • (1 : Matrix (Fin N) (Fin N) ℂ) =
        -(lam • (1 : Matrix (Fin N) (Fin N) ℂ) - M.map Complex.ofRealHom) := by ext i j; simp
    rw [hneg, Matrix.det_neg, hM0, mul_zero]
  have hlifting : ∀ (lam : ℝ) (x : Fin m → ℝ), x ≠ 0 → Q *ᵥ x = lam • x →
      S *ᵥ x ≠ 0 ∧ M *ᵥ (S *ᵥ x) = lam • (S *ᵥ x) := by
    intro lam x hx hQx
    refine ⟨?_, ?_⟩
    · intro h0
      exact hx (charMat_mulVec_injective hπ (by simpa [Matrix.mulVec_zero] using h0))
    · calc
        M *ᵥ (S *ᵥ x) = (M * S) *ᵥ x := Matrix.mulVec_mulVec x M S
        _ = (S * Q) *ᵥ x := by rw [heq]
        _ = S *ᵥ (Q *ᵥ x) := (Matrix.mulVec_mulVec x S Q).symm
        _ = S *ᵥ (lam • x) := by rw [hQx]
        _ = lam • (S *ᵥ x) := Matrix.mulVec_smul S lam x
  exact ⟨hQ_eq, hdvd, heig_real, heig_complex, hlifting⟩

/-! ### Part 2: Reversible / Symmetrizable Directed Graph Interlacing -/

private lemma real_spectral_orth {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsHermitian) :
    let U : Matrix (Fin n) (Fin n) ℝ := hH.eigenvectorUnitary
    U * Uᵀ = 1 ∧ Uᵀ * U = 1 ∧ H = U * Matrix.diagonal hH.eigenvalues * Uᵀ := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2)
  · simpa [Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2)
  · have hs := hH.spectral_theorem
    simpa [Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose] using hs

private lemma dotProduct_mulVec_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (u : Fin m → ℝ) (v : Fin n → ℝ) :
    u ⬝ᵥ (A *ᵥ v) = (Aᵀ *ᵥ u) ⬝ᵥ v := by
  rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

private lemma linearIndependent_of_orthonormal_dot {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → (Fin n → ℝ)) (horth : ∀ i j, v i ⬝ᵥ v j = if i = j then 1 else 0) :
    LinearIndependent ℝ v := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h1 : (∑ j : ι, c j • v j) ⬝ᵥ v i = 0 := by rw [hc, zero_dotProduct]
  rw [sum_dotProduct] at h1
  simp_rw [smul_dotProduct, smul_eq_mul, horth] at h1
  simpa using h1

private lemma haemer_interlacing {N m : ℕ} {H : Matrix (Fin N) (Fin N) ℝ}
    (hH : H.IsHermitian) {P : Matrix (Fin N) (Fin m) ℝ} (hP : Pᵀ * P = 1)
    (hB : (Pᵀ * H * P).IsHermitian) (k : Fin m) (hk₁ : k.1 < N) (hk₂ : N - m + k.1 < N) :
    OMA.S_mo_250934.sortedEigenvalues hH ⟨k.1, hk₁⟩ ≤ OMA.S_mo_250934.sortedEigenvalues hB k ∧
    OMA.S_mo_250934.sortedEigenvalues hB k ≤
      OMA.S_mo_250934.sortedEigenvalues hH ⟨N - m + k.1, hk₂⟩ := by
  let B := Pᵀ * H * P
  let U : Matrix (Fin N) (Fin N) ℝ := hH.eigenvectorUnitary
  let V : Matrix (Fin m) (Fin m) ℝ := hB.eigenvectorUnitary
  obtain ⟨_, hU2, hH_eq⟩ := real_spectral_orth hH
  obtain ⟨_, hV2, hB_eq⟩ := real_spectral_orth hB
  let σH := Tuple.sort hH.eigenvalues
  let σB := Tuple.sort hB.eigenvalues
  let lam := OMA.S_mo_250934.sortedEigenvalues hH
  let mu := OMA.S_mo_250934.sortedEigenvalues hB
  have hlam_mono : Monotone lam := Tuple.monotone_sort hH.eigenvalues
  have hmu_mono : Monotone mu := Tuple.monotone_sort hB.eigenvalues
  let v : Fin N → (Fin N → ℝ) := fun r => U *ᵥ Pi.single (σH r) 1
  let u : Fin m → (Fin m → ℝ) := fun j => V *ᵥ Pi.single (σB j) 1
  let wvec : Fin m → (Fin N → ℝ) := fun j => P *ᵥ u j
  have hv_orth : ∀ r s : Fin N, v r ⬝ᵥ v s = if r = s then 1 else 0 := by
    intro r s
    dsimp only [v]
    rw [dotProduct_mulVec_transpose, Matrix.mulVec_mulVec, hU2, Matrix.one_mulVec]
    simp only [dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    by_cases hrs : r = s
    · subst hrs; simp
    · have hne : σH s ≠ σH r := fun h => hrs (σH.injective h).symm
      simp [hrs, hne]
  have hu_orth : ∀ i j : Fin m, u i ⬝ᵥ u j = if i = j then 1 else 0 := by
    intro i j
    dsimp only [u]
    rw [dotProduct_mulVec_transpose, Matrix.mulVec_mulVec, hV2, Matrix.one_mulVec]
    simp only [dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : σB j ≠ σB i := fun h => hij (σB.injective h).symm
      simp [hij, hne]
  have hw_orth : ∀ i j : Fin m, wvec i ⬝ᵥ wvec j = if i = j then 1 else 0 := by
    intro i j
    dsimp only [wvec]
    rw [dotProduct_mulVec_transpose, Matrix.mulVec_mulVec, hP, Matrix.one_mulVec]
    exact hu_orth i j
  have hHv : ∀ r : Fin N, H *ᵥ v r = lam r • v r := by
    intro r
    dsimp only [v, lam, OMA.S_mo_250934.sortedEigenvalues, Function.comp_apply]
    have hH_mul : H *ᵥ (U *ᵥ Pi.single (σH r) 1) =
        (U * Matrix.diagonal hH.eigenvalues * Uᵀ) *ᵥ (U *ᵥ Pi.single (σH r) 1) :=
      congrArg (fun X => X *ᵥ (U *ᵥ Pi.single (σH r) 1)) hH_eq
    calc
      H *ᵥ (U *ᵥ Pi.single (σH r) 1)
          = (U * Matrix.diagonal hH.eigenvalues * (Uᵀ * U)) *ᵥ Pi.single (σH r) 1 := by
            rw [hH_mul, Matrix.mulVec_mulVec]; simp only [Matrix.mul_assoc]
      _ = U *ᵥ (Matrix.diagonal hH.eigenvalues *ᵥ Pi.single (σH r) 1) := by
            rw [hU2, Matrix.mul_one, ← Matrix.mulVec_mulVec]
      _ = U *ᵥ (hH.eigenvalues (σH r) • Pi.single (σH r) 1) := by
            congr 1; ext a
            by_cases ha : a = σH r <;> simp [ha, Matrix.mulVec_diagonal]
      _ = hH.eigenvalues (σH r) • (U *ᵥ Pi.single (σH r) 1) := Matrix.mulVec_smul U _ _
  have hBu : ∀ j : Fin m, B *ᵥ u j = mu j • u j := by
    intro j
    dsimp only [u, mu, OMA.S_mo_250934.sortedEigenvalues, Function.comp_apply]
    have hB_mul : B *ᵥ (V *ᵥ Pi.single (σB j) 1) =
        (V * Matrix.diagonal hB.eigenvalues * Vᵀ) *ᵥ (V *ᵥ Pi.single (σB j) 1) :=
      congrArg (fun X => X *ᵥ (V *ᵥ Pi.single (σB j) 1)) hB_eq
    calc
      B *ᵥ (V *ᵥ Pi.single (σB j) 1)
          = (V * Matrix.diagonal hB.eigenvalues * (Vᵀ * V)) *ᵥ Pi.single (σB j) 1 := by
            rw [hB_mul, Matrix.mulVec_mulVec]; simp only [Matrix.mul_assoc]
      _ = V *ᵥ (Matrix.diagonal hB.eigenvalues *ᵥ Pi.single (σB j) 1) := by
            rw [hV2, Matrix.mul_one, ← Matrix.mulVec_mulVec]
      _ = V *ᵥ (hB.eigenvalues (σB j) • Pi.single (σB j) 1) := by
            congr 1; ext a
            by_cases ha : a = σB j <;> simp [ha, Matrix.mulVec_diagonal]
      _ = hB.eigenvalues (σB j) • (V *ᵥ Pi.single (σB j) 1) := Matrix.mulVec_smul V _ _
  have hray_v : ∀ (S₂ : Finset (Fin N)) (a : Fin N → ℝ),
      let x := ∑ r ∈ S₂, a r • v r
      x ⬝ᵥ x = ∑ r ∈ S₂, (a r) ^ 2 ∧ x ⬝ᵥ (H *ᵥ x) = ∑ r ∈ S₂, lam r * (a r) ^ 2 := by
    intro S₂ a
    dsimp only
    constructor
    · rw [sum_dotProduct]
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [smul_dotProduct, dotProduct_sum, smul_eq_mul]
      simp_rw [dotProduct_smul, smul_eq_mul, hv_orth]
      simp [hr, pow_two]
    · have hHx : H *ᵥ (∑ r ∈ S₂, a r • v r) = ∑ r ∈ S₂, (a r * lam r) • v r := by
        rw [Matrix.mulVec_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Matrix.mulVec_smul, hHv r, smul_smul]
      rw [hHx, sum_dotProduct]
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [smul_dotProduct, dotProduct_sum, smul_eq_mul]
      simp_rw [dotProduct_smul, smul_eq_mul, hv_orth]
      simp [hr, pow_two]
      ring
  have hray_w : ∀ (S₁ : Finset (Fin m)) (c : Fin m → ℝ),
      let x := ∑ j ∈ S₁, c j • wvec j
      x ⬝ᵥ x = ∑ j ∈ S₁, (c j) ^ 2 ∧ x ⬝ᵥ (H *ᵥ x) = ∑ j ∈ S₁, mu j * (c j) ^ 2 := by
    intro S₁ c
    dsimp only
    let y : Fin m → ℝ := ∑ j ∈ S₁, c j • u j
    have hx_eq : ∑ j ∈ S₁, c j • wvec j = P *ᵥ y := by
      dsimp only [y, wvec]
      rw [Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun j _ => (Matrix.mulVec_smul P (c j) (u j)).symm
    have hxy_norm : (P *ᵥ y) ⬝ᵥ (P *ᵥ y) = y ⬝ᵥ y := by
      rw [dotProduct_mulVec_transpose, Matrix.mulVec_mulVec, hP, Matrix.one_mulVec]
    have hxy_H : (P *ᵥ y) ⬝ᵥ (H *ᵥ (P *ᵥ y)) = y ⬝ᵥ (B *ᵥ y) := by
      calc
        (P *ᵥ y) ⬝ᵥ (H *ᵥ (P *ᵥ y)) = (H *ᵥ (P *ᵥ y)) ⬝ᵥ (P *ᵥ y) := dotProduct_comm _ _
        _ = (Pᵀ *ᵥ (H *ᵥ (P *ᵥ y))) ⬝ᵥ y := dotProduct_mulVec_transpose P _ _
        _ = (B *ᵥ y) ⬝ᵥ y := by
              rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        _ = y ⬝ᵥ (B *ᵥ y) := dotProduct_comm _ _
    rw [hx_eq, hxy_norm, hxy_H]
    constructor
    · dsimp only [y]
      rw [sum_dotProduct]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [smul_dotProduct, dotProduct_sum, smul_eq_mul]
      simp_rw [dotProduct_smul, smul_eq_mul, hu_orth]
      simp [hj, pow_two]
    · have hBy : B *ᵥ y = ∑ j ∈ S₁, (c j * mu j) • u j := by
        dsimp only [y]
        rw [Matrix.mulVec_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.mulVec_smul, hBu j, smul_smul]
      rw [hBy]
      dsimp only [y]
      rw [sum_dotProduct]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [smul_dotProduct, dotProduct_sum, smul_eq_mul]
      simp_rw [dotProduct_smul, smul_eq_mul, hu_orth]
      simp [hj, pow_two]
      ring
  have hinter : ∀ (S₁ : Finset (Fin m)) (S₂ : Finset (Fin N)), N < S₁.card + S₂.card →
      ∃ (x : Fin N → ℝ) (c : Fin m → ℝ) (a : Fin N → ℝ),
        x ≠ 0 ∧ x = ∑ j ∈ S₁, c j • wvec j ∧ x = ∑ r ∈ S₂, a r • v r := by
    intro S₁ S₂ hcard
    let U₁ : Submodule ℝ (Fin N → ℝ) := Submodule.span ℝ (Set.range fun j : S₁ => wvec j.1)
    let U₂ : Submodule ℝ (Fin N → ℝ) := Submodule.span ℝ (Set.range fun r : S₂ => v r.1)
    have hli1 : LinearIndependent ℝ (fun j : S₁ => wvec j.1) :=
      linearIndependent_of_orthonormal_dot _ fun i j => by
        rw [hw_orth]
        by_cases hij : i = j
        · subst hij; simp
        · have hne : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
          simp [hij, hne]
    have hli2 : LinearIndependent ℝ (fun r : S₂ => v r.1) :=
      linearIndependent_of_orthonormal_dot _ fun r s => by
        rw [hv_orth]
        by_cases hrs : r = s
        · subst hrs; simp
        · have hne : r.1 ≠ s.1 := fun h => hrs (Subtype.ext h)
          simp [hrs, hne]
    have hdim1 : Module.finrank ℝ U₁ = S₁.card := by
      simpa [U₁] using finrank_span_eq_card hli1
    have hdim2 : Module.finrank ℝ U₂ = S₂.card := by
      simpa [U₂] using finrank_span_eq_card hli2
    have hdim_sup : Module.finrank ℝ (U₁ ⊔ U₂ : Submodule ℝ (Fin N → ℝ)) ≤ N := by
      simpa using Submodule.finrank_le (U₁ ⊔ U₂)
    have hsum_dim := Submodule.finrank_sup_add_finrank_inf_eq U₁ U₂
    have hdim_inf : 0 < Module.finrank ℝ (U₁ ⊓ U₂ : Submodule ℝ (Fin N → ℝ)) := by omega
    have hne_bot : (U₁ ⊓ U₂ : Submodule ℝ (Fin N → ℝ)) ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hdim_inf
      omega
    obtain ⟨x, hx_mem, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    obtain ⟨hx1, hx2⟩ := hx_mem
    dsimp only [U₁] at hx1
    dsimp only [U₂] at hx2
    rw [SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun] at hx1 hx2
    obtain ⟨c', hc'⟩ := hx1
    obtain ⟨a', ha'⟩ := hx2
    let c : Fin m → ℝ := fun j => if hj : j ∈ S₁ then c' ⟨j, hj⟩ else 0
    let a : Fin N → ℝ := fun r => if hr : r ∈ S₂ then a' ⟨r, hr⟩ else 0
    refine ⟨x, c, a, hx_ne, ?_, ?_⟩
    · rw [← hc', ← Finset.sum_coe_sort S₁ (fun j => c j • wvec j)]
      refine Finset.sum_congr rfl fun j _ => by simp [c, j.2]
    · rw [← ha', ← Finset.sum_coe_sort S₂ (fun r => a r • v r)]
      refine Finset.sum_congr rfl fun r _ => by simp [a, r.2]
  have hpos_norm : ∀ x : Fin N → ℝ, x ≠ 0 → 0 < x ⬝ᵥ x := by
    intro x hx
    have hne : ∃ i : Fin N, x i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hx (funext hall)
    obtain ⟨i₀, hi₀⟩ := hne
    simpa [dotProduct, pow_two] using
      Finset.sum_pos' (s := Finset.univ) (f := fun i : Fin N => (x i) ^ 2)
        (fun i _ => sq_nonneg (x i)) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
  constructor
  · -- Lower bound: `lam ⟨k.1, hk₁⟩ ≤ mu k`
    let S₁ : Finset (Fin m) := Finset.univ.filter (fun j : Fin m => j.1 ≤ k.1)
    let S₂ : Finset (Fin N) := Finset.univ.filter (fun r : Fin N => k.1 ≤ r.1)
    have hcard1 : S₁.card = k.1 + 1 := by
      have hbij : S₁.card = (Finset.range (k.1 + 1)).card := by
        refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
        · intro j hj
          simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
        · intro j₁ _ j₂ _ h; exact Fin.ext h
        · intro b hb
          have hlt : b < k.1 + 1 := Finset.mem_range.mp hb
          refine ⟨⟨b, by omega⟩, ?_, rfl⟩
          simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and]
          omega
      rw [hbij, Finset.card_range]
    have hcard2 : S₂.card = N - k.1 := by
      have hbij : S₂.card = (Finset.Ico k.1 N).card := by
        refine Finset.card_bij (fun r _ => r.1) ?_ ?_ ?_
        · intro r hr
          simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hr
          exact Finset.mem_Ico.mpr ⟨hr, r.2⟩
        · intro r₁ _ r₂ _ h; exact Fin.ext h
        · intro b hb
          obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hb
          refine ⟨⟨b, h2⟩, ?_, rfl⟩
          simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and]
          exact h1
      rw [hbij, Nat.card_Ico]
    obtain ⟨x, c, a, hx_ne, hx1, hx2⟩ := hinter S₁ S₂ (by omega)
    have ⟨hn1, hr1⟩ := hray_w S₁ c
    have ⟨hn2, hr2⟩ := hray_v S₂ a
    rw [← hx1] at hn1 hr1
    rw [← hx2] at hn2 hr2
    have hupper : x ⬝ᵥ (H *ᵥ x) ≤ mu k * (x ⬝ᵥ x) := by
      rw [hr1, hn1, Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hle : mu j ≤ mu k := hmu_mono (Fin.mk_le_mk.mpr hj)
      exact mul_le_mul_of_nonneg_right hle (sq_nonneg (c j))
    have hlower : lam ⟨k.1, hk₁⟩ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (H *ᵥ x) := by
      rw [hr2, hn2, Finset.mul_sum]
      refine Finset.sum_le_sum fun r hr => ?_
      simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      have hle : lam ⟨k.1, hk₁⟩ ≤ lam r := hlam_mono (Fin.mk_le_mk.mpr hr)
      exact mul_le_mul_of_nonneg_right hle (sq_nonneg (a r))
    have hprod : lam ⟨k.1, hk₁⟩ * (x ⬝ᵥ x) ≤ mu k * (x ⬝ᵥ x) := hlower.trans hupper
    exact le_of_mul_le_mul_right hprod (hpos_norm x hx_ne)
  · -- Upper bound: `mu k ≤ lam ⟨N - m + k.1, hk₂⟩`
    let S₁ : Finset (Fin m) := Finset.univ.filter (fun j : Fin m => k.1 ≤ j.1)
    let S₂ : Finset (Fin N) := Finset.univ.filter (fun r : Fin N => r.1 ≤ N - m + k.1)
    have hcard1 : S₁.card = m - k.1 := by
      have hbij : S₁.card = (Finset.Ico k.1 m).card := by
        refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
        · intro j hj
          simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact Finset.mem_Ico.mpr ⟨hj, j.2⟩
        · intro j₁ _ j₂ _ h; exact Fin.ext h
        · intro b hb
          obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hb
          refine ⟨⟨b, h2⟩, ?_, rfl⟩
          simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and]
          exact h1
      rw [hbij, Nat.card_Ico]
    have hcard2 : S₂.card = N - m + k.1 + 1 := by
      have hbij : S₂.card = (Finset.range (N - m + k.1 + 1)).card := by
        refine Finset.card_bij (fun r _ => r.1) ?_ ?_ ?_
        · intro r hr
          simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hr
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le hr)
        · intro r₁ _ r₂ _ h; exact Fin.ext h
        · intro b hb
          have hlt : b < N - m + k.1 + 1 := Finset.mem_range.mp hb
          refine ⟨⟨b, by omega⟩, ?_, rfl⟩
          simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and]
          omega
      rw [hbij, Finset.card_range]
    obtain ⟨x, c, a, hx_ne, hx1, hx2⟩ := hinter S₁ S₂ (by omega)
    have ⟨hn1, hr1⟩ := hray_w S₁ c
    have ⟨hn2, hr2⟩ := hray_v S₂ a
    rw [← hx1] at hn1 hr1
    rw [← hx2] at hn2 hr2
    have hlower : mu k * (x ⬝ᵥ x) ≤ x ⬝ᵥ (H *ᵥ x) := by
      rw [hr1, hn1, Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hle : mu k ≤ mu j := hmu_mono (Fin.mk_le_mk.mpr hj)
      exact mul_le_mul_of_nonneg_right hle (sq_nonneg (c j))
    have hupper : x ⬝ᵥ (H *ᵥ x) ≤ lam ⟨N - m + k.1, hk₂⟩ * (x ⬝ᵥ x) := by
      rw [hr2, hn2, Finset.mul_sum]
      refine Finset.sum_le_sum fun r hr => ?_
      simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      have hle : lam r ≤ lam ⟨N - m + k.1, hk₂⟩ := hlam_mono (Fin.mk_le_mk.mpr hr)
      exact mul_le_mul_of_nonneg_right hle (sq_nonneg (a r))
    have hprod : mu k * (x ⬝ᵥ x) ≤ lam ⟨N - m + k.1, hk₂⟩ * (x ⬝ᵥ x) := hlower.trans hupper
    exact le_of_mul_le_mul_right hprod (hpos_norm x hx_ne)

private lemma symmetrized_isHermitian {N : ℕ} {w : Fin N → ℝ} (hw : ∀ v, 0 < w v)
    {M : Matrix (Fin N) (Fin N) ℝ} (hrev : Matrix.diagonal w * M = Mᵀ * Matrix.diagonal w) :
    (Matrix.diagonal (fun v => Real.sqrt (w v)) * M *
      Matrix.diagonal (fun v => (Real.sqrt (w v))⁻¹)).IsHermitian := by
  change (Matrix.diagonal (fun v => Real.sqrt (w v)) * M *
    Matrix.diagonal (fun v => (Real.sqrt (w v))⁻¹))ᵀ = _
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose,
    Matrix.diagonal_transpose, ← Matrix.mul_assoc]
  have h1 : Matrix.diagonal (fun v => Real.sqrt (w v)) =
      Matrix.diagonal w * Matrix.diagonal (fun v => (Real.sqrt (w v))⁻¹) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; ext v
    have hsq : Real.sqrt (w v) ≠ 0 := Real.sqrt_ne_zero'.mpr (hw v)
    symm
    calc
      w v * (Real.sqrt (w v))⁻¹ = (Real.sqrt (w v) * Real.sqrt (w v)) * (Real.sqrt (w v))⁻¹ := by
        rw [Real.mul_self_sqrt (hw v).le]
      _ = Real.sqrt (w v) := by field_simp [hsq]
  have h2 : Matrix.diagonal (fun v => (Real.sqrt (w v))⁻¹) * Matrix.diagonal w =
      Matrix.diagonal (fun v => Real.sqrt (w v)) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; ext v
    have hsq : Real.sqrt (w v) ≠ 0 := Real.sqrt_ne_zero'.mpr (hw v)
    calc
      (Real.sqrt (w v))⁻¹ * w v = (Real.sqrt (w v))⁻¹ * (Real.sqrt (w v) * Real.sqrt (w v)) := by
        rw [Real.mul_self_sqrt (hw v).le]
      _ = Real.sqrt (w v) := by field_simp [hsq]
  calc
    Matrix.diagonal (fun v => (Real.sqrt (w v))⁻¹) * Mᵀ *
        Matrix.diagonal (fun v => Real.sqrt (w v))
        = Matrix.diagonal (fun v => (Real.sqrt (w v))⁻¹) * (Mᵀ * Matrix.diagonal w) *
            Matrix.diagonal (fun v => (Real.sqrt (w v))⁻¹) := by
          rw [h1]; simp only [Matrix.mul_assoc]
    _ = Matrix.diagonal (fun v => (Real.sqrt (w v))⁻¹) * (Matrix.diagonal w * M) *
            Matrix.diagonal (fun v => (Real.sqrt (w v))⁻¹) := by rw [← hrev]
    _ = (Matrix.diagonal (fun v => (Real.sqrt (w v))⁻¹) * Matrix.diagonal w) * M *
            Matrix.diagonal (fun v => (Real.sqrt (w v))⁻¹) := by simp only [Matrix.mul_assoc]
    _ = Matrix.diagonal (fun v => Real.sqrt (w v)) * M *
            Matrix.diagonal (fun v => (Real.sqrt (w v))⁻¹) := by rw [h2]

private lemma symQuotMat_isHermitian {N m : ℕ} {H : Matrix (Fin N) (Fin N) ℝ}
    (hH : Hᵀ = H) (P : Matrix (Fin N) (Fin m) ℝ) : (Pᵀ * H * P)ᵀ = Pᵀ * H * P := by
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hH, Matrix.mul_assoc]

private lemma frob_err_identity {N m : ℕ} {H : Matrix (Fin N) (Fin N) ℝ}
    {P : Matrix (Fin N) (Fin m) ℝ} (hH : Hᵀ = H) (hP : Pᵀ * P = 1) :
    let B := Pᵀ * H * P
    let E := H * P - P * B
    Eᵀ * E = Pᵀ * H * H * P - B * B := by
  intro B E
  have hB_sym : Bᵀ = B := symQuotMat_isHermitian hH P
  dsimp only [E]
  rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, hH, hB_sym]
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
  have h1 : Pᵀ * H * (P * B) = B * B := by rw [← Matrix.mul_assoc]
  have h2 : B * Pᵀ * (H * P) = B * B := by
    calc
      B * Pᵀ * (H * P) = B * (Pᵀ * H * P) := by simp only [Matrix.mul_assoc]
      _ = B * B := rfl
  have h3 : B * Pᵀ * (P * B) = B * B := by
    calc
      B * Pᵀ * (P * B) = B * (Pᵀ * P) * B := by simp only [Matrix.mul_assoc]
      _ = B * B := by rw [hP, Matrix.mul_one]
  have h4 : Pᵀ * H * (H * P) = Pᵀ * H * H * P := by simp only [Matrix.mul_assoc]
  rw [h1, h2, h3, h4]
  abel

private lemma part2_interlacing (N m : ℕ) (π : Fin N → Fin m) (hπ : Function.Surjective π)
    (w : Fin N → ℝ) (hw : ∀ v, 0 < w v) (M : Matrix (Fin N) (Fin N) ℝ)
    (hrev : Matrix.diagonal w * M = Mᵀ * Matrix.diagonal w) :
    let H := Matrix.diagonal (fun v => Real.sqrt (w v)) * M *
      Matrix.diagonal (fun v => (Real.sqrt (w v))⁻¹)
    let B := OMA.S_mo_250934.symQuotMat π w M
    m ≤ N ∧
    (OMA.S_mo_250934.P_W π w)ᵀ * OMA.S_mo_250934.P_W π w = 1 ∧
    H.IsHermitian ∧
    B.IsHermitian ∧
    H.charpoly = M.charpoly ∧
    B.charpoly = (OMA.S_mo_250934.quotMat π w M).charpoly ∧
    (∀ (hH : H.IsHermitian) (hB : B.IsHermitian) (k : Fin m)
      (hk₁ : k.1 < N) (hk₂ : N - m + k.1 < N),
      OMA.S_mo_250934.sortedEigenvalues hH ⟨k.1, hk₁⟩ ≤ OMA.S_mo_250934.sortedEigenvalues hB k ∧
      OMA.S_mo_250934.sortedEigenvalues hB k ≤
        OMA.S_mo_250934.sortedEigenvalues hH ⟨N - m + k.1, hk₂⟩) := by
  dsimp only
  have hmN : m ≤ N := by simpa using Fintype.card_le_of_surjective π hπ
  have hP : (OMA.S_mo_250934.P_W π w)ᵀ * OMA.S_mo_250934.P_W π w = 1 :=
    P_W_transpose_mul_P_W hπ hw
  have hH : (Matrix.diagonal (fun v => Real.sqrt (w v)) * M *
      Matrix.diagonal (fun v => (Real.sqrt (w v))⁻¹)).IsHermitian :=
    symmetrized_isHermitian hw hrev
  have hB : (OMA.S_mo_250934.symQuotMat π w M).IsHermitian :=
    symQuotMat_isHermitian hH (OMA.S_mo_250934.P_W π w)
  have hW_inv : Matrix.diagonal (fun v => (Real.sqrt (w v))⁻¹) *
      Matrix.diagonal (fun v => Real.sqrt (w v)) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext v u
    by_cases hvu : v = u
    · subst hvu; simp [inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (hw v))]
    · simp [hvu]
  have hH_char : (Matrix.diagonal (fun v => Real.sqrt (w v)) * M *
      Matrix.diagonal (fun v => (Real.sqrt (w v))⁻¹)).charpoly = M.charpoly :=
    charpoly_conj_of_inv hW_inv
  have hD_inv : Matrix.diagonal (fun i => (Real.sqrt (OMA.S_mo_250934.blockWt π w i))⁻¹) *
      Matrix.diagonal (fun i => Real.sqrt (OMA.S_mo_250934.blockWt π w i)) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (blockWt_pos hπ hw i))]
    · simp [hij]
  have hB_char : (OMA.S_mo_250934.symQuotMat π w M).charpoly =
      (OMA.S_mo_250934.quotMat π w M).charpoly := by
    rw [symQuotMat_eq_conj_quotMat hπ hw M]
    exact charpoly_conj_of_inv hD_inv
  refine ⟨hmN, hP, hH, hB, hH_char, hB_char, fun hH' hB' k hk₁ hk₂ =>
    haemer_interlacing hH' hP hB' k hk₁ hk₂⟩

/-! ### Part 3: Exact Equitability Criterion (Frobenius-Norm / Trace-Square Equality) -/

private lemma part3_equitability_criterion (N m : ℕ) (π : Fin N → Fin m)
    (hπ : Function.Surjective π) (w : Fin N → ℝ) (hw : ∀ v, 0 < w v)
    (M : Matrix (Fin N) (Fin N) ℝ)
    (hrev : Matrix.diagonal w * M = Mᵀ * Matrix.diagonal w) :
    let H := Matrix.diagonal (fun v => Real.sqrt (w v)) * M *
      Matrix.diagonal (fun v => (Real.sqrt (w v))⁻¹)
    let P := OMA.S_mo_250934.P_W π w
    let B := OMA.S_mo_250934.symQuotMat π w M
    (B * B).trace ≤ (Pᵀ * H * H * P).trace ∧
    ((B * B).trace = (Pᵀ * H * H * P).trace ↔
      M * OMA.S_mo_250934.charMat π = OMA.S_mo_250934.charMat π * OMA.S_mo_250934.quotMat π w M) := by
  dsimp only
  let H := Matrix.diagonal (fun v => Real.sqrt (w v)) * M *
    Matrix.diagonal (fun v => (Real.sqrt (w v))⁻¹)
  let P := OMA.S_mo_250934.P_W π w
  let B := OMA.S_mo_250934.symQuotMat π w M
  let E := H * P - P * B
  have hP : Pᵀ * P = 1 := P_W_transpose_mul_P_W hπ hw
  have hH_sym : Hᵀ = H := symmetrized_isHermitian hw hrev
  have hEtE : Eᵀ * E = Pᵀ * H * H * P - B * B := frob_err_identity hH_sym hP
  have htr_frob : (Eᵀ * E).trace = ∑ j : Fin m, ∑ i : Fin N, (E i j) ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, pow_two]
  have htr_sub : (Pᵀ * H * H * P).trace - (B * B).trace = ∑ j : Fin m, ∑ i : Fin N, (E i j) ^ 2 := by
    rw [← Matrix.trace_sub, ← hEtE, htr_frob]
  have hsum_nn : 0 ≤ ∑ j : Fin m, ∑ i : Fin N, (E i j) ^ 2 :=
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => sq_nonneg (E i j)
  have hle : (B * B).trace ≤ (Pᵀ * H * H * P).trace := by linarith
  refine ⟨hle, ?_⟩
  have hiff1 : (B * B).trace = (Pᵀ * H * H * P).trace ↔ E = 0 := by
    constructor
    · intro heq_tr
      have hsum0 : ∑ j : Fin m, ∑ i : Fin N, (E i j) ^ 2 = 0 := by linarith
      have hj0 : ∀ j ∈ (Finset.univ : Finset (Fin m)), ∑ i : Fin N, (E i j) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
          Finset.sum_nonneg fun i _ => sq_nonneg (E i j)).mp hsum0
      ext i j
      have hi0 : ∀ i ∈ (Finset.univ : Finset (Fin N)), (E i j) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (E i j)).mp
          (hj0 j (Finset.mem_univ j))
      exact sq_eq_zero_iff.mp (hi0 i (Finset.mem_univ i))
    · intro hE0
      have hsum0 : ∑ j : Fin m, ∑ i : Fin N, (E i j) ^ 2 = 0 := by
        simp [hE0]
      linarith
  rw [hiff1]
  have hW_lr : Matrix.diagonal (fun v => (Real.sqrt (w v))⁻¹) *
      Matrix.diagonal (fun v => Real.sqrt (w v)) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext v u
    by_cases hvu : v = u
    · subst hvu; simp [inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (hw v))]
    · simp [hvu]
  have hD_lr : Matrix.diagonal (fun i => (Real.sqrt (OMA.S_mo_250934.blockWt π w i))⁻¹) *
      Matrix.diagonal (fun i => Real.sqrt (OMA.S_mo_250934.blockWt π w i)) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (blockWt_pos hπ hw i))]
    · simp [hij]
  have hHP : H * P = Matrix.diagonal (fun v => Real.sqrt (w v)) *
      (M * OMA.S_mo_250934.charMat π) *
      Matrix.diagonal (fun i => (Real.sqrt (OMA.S_mo_250934.blockWt π w i))⁻¹) := by
    dsimp only [H, P, OMA.S_mo_250934.P_W]
    calc
      (Matrix.diagonal (fun v => Real.sqrt (w v)) * M *
          Matrix.diagonal (fun v => (Real.sqrt (w v))⁻¹)) *
        (Matrix.diagonal (fun v => Real.sqrt (w v)) * OMA.S_mo_250934.charMat π *
          Matrix.diagonal (fun i => (Real.sqrt (OMA.S_mo_250934.blockWt π w i))⁻¹))
          = Matrix.diagonal (fun v => Real.sqrt (w v)) * M *
              (Matrix.diagonal (fun v => (Real.sqrt (w v))⁻¹) *
                Matrix.diagonal (fun v => Real.sqrt (w v))) *
              OMA.S_mo_250934.charMat π *
              Matrix.diagonal (fun i => (Real.sqrt (OMA.S_mo_250934.blockWt π w i))⁻¹) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun v => Real.sqrt (w v)) *
            (M * OMA.S_mo_250934.charMat π) *
            Matrix.diagonal (fun i => (Real.sqrt (OMA.S_mo_250934.blockWt π w i))⁻¹) := by
            rw [hW_lr, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hPB : P * B = Matrix.diagonal (fun v => Real.sqrt (w v)) *
      (OMA.S_mo_250934.charMat π * OMA.S_mo_250934.quotMat π w M) *
      Matrix.diagonal (fun i => (Real.sqrt (OMA.S_mo_250934.blockWt π w i))⁻¹) := by
    dsimp only [P, B]
    rw [symQuotMat_eq_conj_quotMat hπ hw M]
    unfold OMA.S_mo_250934.P_W
    calc
      (Matrix.diagonal (fun v => Real.sqrt (w v)) * OMA.S_mo_250934.charMat π *
          Matrix.diagonal (fun i => (Real.sqrt (OMA.S_mo_250934.blockWt π w i))⁻¹)) *
        (Matrix.diagonal (fun i => Real.sqrt (OMA.S_mo_250934.blockWt π w i)) *
          OMA.S_mo_250934.quotMat π w M *
          Matrix.diagonal (fun i => (Real.sqrt (OMA.S_mo_250934.blockWt π w i))⁻¹))
          = Matrix.diagonal (fun v => Real.sqrt (w v)) * OMA.S_mo_250934.charMat π *
              (Matrix.diagonal (fun i => (Real.sqrt (OMA.S_mo_250934.blockWt π w i))⁻¹) *
                Matrix.diagonal (fun i => Real.sqrt (OMA.S_mo_250934.blockWt π w i))) *
              OMA.S_mo_250934.quotMat π w M *
              Matrix.diagonal (fun i => (Real.sqrt (OMA.S_mo_250934.blockWt π w i))⁻¹) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun v => Real.sqrt (w v)) *
            (OMA.S_mo_250934.charMat π * OMA.S_mo_250934.quotMat π w M) *
            Matrix.diagonal (fun i => (Real.sqrt (OMA.S_mo_250934.blockWt π w i))⁻¹) := by
            rw [hD_lr, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  constructor
  · intro hE0
    have hHPePB : H * P = P * B := sub_eq_zero.mp hE0
    rw [hHP, hPB] at hHPePB
    have hmul := congrArg (fun X => Matrix.diagonal (fun v => (Real.sqrt (w v))⁻¹) * X *
      Matrix.diagonal (fun i => Real.sqrt (OMA.S_mo_250934.blockWt π w i))) hHPePB
    have hsim : ∀ Y : Matrix (Fin N) (Fin m) ℝ,
        Matrix.diagonal (fun v => (Real.sqrt (w v))⁻¹) *
          (Matrix.diagonal (fun v => Real.sqrt (w v)) * Y *
            Matrix.diagonal (fun i => (Real.sqrt (OMA.S_mo_250934.blockWt π w i))⁻¹)) *
          Matrix.diagonal (fun i => Real.sqrt (OMA.S_mo_250934.blockWt π w i)) = Y := by
      intro Y
      calc
        Matrix.diagonal (fun v => (Real.sqrt (w v))⁻¹) *
            (Matrix.diagonal (fun v => Real.sqrt (w v)) * Y *
              Matrix.diagonal (fun i => (Real.sqrt (OMA.S_mo_250934.blockWt π w i))⁻¹)) *
            Matrix.diagonal (fun i => Real.sqrt (OMA.S_mo_250934.blockWt π w i))
            = (Matrix.diagonal (fun v => (Real.sqrt (w v))⁻¹) *
                Matrix.diagonal (fun v => Real.sqrt (w v))) * Y *
              (Matrix.diagonal (fun i => (Real.sqrt (OMA.S_mo_250934.blockWt π w i))⁻¹) *
                Matrix.diagonal (fun i => Real.sqrt (OMA.S_mo_250934.blockWt π w i))) := by
              simp only [Matrix.mul_assoc]
        _ = Y := by rw [hW_lr, hD_lr, Matrix.one_mul, Matrix.mul_one]
    simpa [hsim] using hmul
  · intro heq_eq
    dsimp only [E]
    rw [hHP, hPB, heq_eq, sub_self]

/-! ### Part 4: Explicit 3-Vertex Directed Counterexample -/

private lemma part4_counterexample :
    Function.Surjective OMA.S_mo_250934.π₃ ∧
    OMA.S_mo_250934.A₃.charpoly = Polynomial.X ^ 3 ∧
    ((OMA.S_mo_250934.charMat OMA.S_mo_250934.π₃)ᵀ * OMA.S_mo_250934.A₃ *
      OMA.S_mo_250934.charMat OMA.S_mo_250934.π₃)ᵀ =
      (OMA.S_mo_250934.charMat OMA.S_mo_250934.π₃)ᵀ * OMA.S_mo_250934.A₃ *
        OMA.S_mo_250934.charMat OMA.S_mo_250934.π₃ ∧
    (OMA.S_mo_250934.quotMat OMA.S_mo_250934.π₃ (fun _ => 1) OMA.S_mo_250934.A₃).charpoly =
      (Polynomial.X - Polynomial.C (1 : ℝ)) * (Polynomial.X + Polynomial.C (1 / 2 : ℝ)) ∧
    (∀ r : ℝ, OMA.S_mo_250934.A₃.charpoly.eval r = 0 → r = 0) ∧
    (OMA.S_mo_250934.quotMat OMA.S_mo_250934.π₃ (fun _ => 1) OMA.S_mo_250934.A₃).charpoly.eval
      (-(1 / 2 : ℝ)) = 0 ∧
    (OMA.S_mo_250934.quotMat OMA.S_mo_250934.π₃ (fun _ => 1) OMA.S_mo_250934.A₃).charpoly.eval
      (1 : ℝ) = 0 := by
  have hsurj : Function.Surjective OMA.S_mo_250934.π₃ := by
    intro i
    fin_cases i
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  have hcharA : OMA.S_mo_250934.A₃.charpoly = Polynomial.X ^ 3 := by
    rw [Matrix.charpoly, Matrix.det_fin_three]
    simp [Matrix.charmatrix, OMA.S_mo_250934.A₃]
    ring
  have hsymQ : ((OMA.S_mo_250934.charMat OMA.S_mo_250934.π₃)ᵀ * OMA.S_mo_250934.A₃ *
      OMA.S_mo_250934.charMat OMA.S_mo_250934.π₃)ᵀ =
      (OMA.S_mo_250934.charMat OMA.S_mo_250934.π₃)ᵀ * OMA.S_mo_250934.A₃ *
        OMA.S_mo_250934.charMat OMA.S_mo_250934.π₃ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, OMA.S_mo_250934.charMat, OMA.S_mo_250934.π₃, OMA.S_mo_250934.A₃,
        Fin.sum_univ_three]
  have hQ3_eq : OMA.S_mo_250934.quotMat OMA.S_mo_250934.π₃ (fun _ => 1) OMA.S_mo_250934.A₃ =
      !![(1 / 2 : ℝ), 1 / 2; 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [OMA.S_mo_250934.quotMat, OMA.S_mo_250934.blockWt,
        OMA.S_mo_250934.charMat, OMA.S_mo_250934.π₃, OMA.S_mo_250934.A₃,
        Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three] <;>
      norm_cast
  have hcharQ : (OMA.S_mo_250934.quotMat OMA.S_mo_250934.π₃ (fun _ => 1)
      OMA.S_mo_250934.A₃).charpoly =
      (Polynomial.X - Polynomial.C (1 : ℝ)) * (Polynomial.X + Polynomial.C (1 / 2 : ℝ)) := by
    rw [hQ3_eq, Matrix.charpoly, Matrix.det_fin_two]
    simp [Matrix.charmatrix]
    have h2 : Polynomial.C (2⁻¹ : ℝ) + Polynomial.C (2⁻¹ : ℝ) = 1 := by
      rw [← map_add]; norm_num
    linear_combination -Polynomial.X * h2
  have hrootsA : ∀ r : ℝ, OMA.S_mo_250934.A₃.charpoly.eval r = 0 → r = 0 := by
    intro r hr
    rw [hcharA, Polynomial.eval_pow, Polynomial.eval_X] at hr
    exact eq_zero_of_pow_eq_zero hr
  have hrootQ1 : (OMA.S_mo_250934.quotMat OMA.S_mo_250934.π₃ (fun _ => 1)
      OMA.S_mo_250934.A₃).charpoly.eval (-(1 / 2 : ℝ)) = 0 := by
    rw [hcharQ]
    simp
  have hrootQ2 : (OMA.S_mo_250934.quotMat OMA.S_mo_250934.π₃ (fun _ => 1)
      OMA.S_mo_250934.A₃).charpoly.eval (1 : ℝ) = 0 := by
    rw [hcharQ]
    simp
  exact ⟨hsurj, hcharA, hsymQ, hcharQ, hrootsA, hrootQ1, hrootQ2⟩

end OMA_mo_250934

theorem OMA.solution : type_of% @OMA.S_mo_250934.main :=
  ⟨OMA_mo_250934.part1_equitable,
   OMA_mo_250934.part2_interlacing,
   OMA_mo_250934.part3_equitability_criterion,
   OMA_mo_250934.part4_counterexample⟩
