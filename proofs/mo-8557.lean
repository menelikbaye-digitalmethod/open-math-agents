import OMAStatements.S_mo_8557

open Matrix Filter Topology OMA.S_mo_8557

/-!
# Proof of transient results for the discrete-time Riccati equation (MathOverflow 8557)

We establish all five parts of `OMA.S_mo_8557.main`:
1. Completion of squares, Joseph form, PSD preservation, variational optimality, and monotonicity
   of the Riccati operator `riccatiOp`.
2. Discrete Lyapunov stability lemma (Schur stability, power convergence to `0`, and quadratic
   contraction in `P⁻¹`) and the Bitmead–Gevers–Petersen–Kaye monotone-decreasing transient
   stability theorem.
3. Constructive initial-condition criterion via a linear Lyapunov inequality.
4. Convergence of the monotone-decreasing transient `riccatiIter` to a stabilizing DARE fixed point.
5. Monotone-increasing behavior from `0` and an explicit `1 × 1` sharpness counterexample.
-/

private lemma isHermitian_eq_transpose {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) : Mᵀ = M := by
  simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hM

private lemma posSemidef_add_posDef {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (hB : B.PosDef) : (A + B).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (hA.isHermitian.add hB.isHermitian) fun x hx => ?_
  rw [Matrix.add_mulVec, dotProduct_add]
  exact add_pos_of_nonneg_of_pos (hA.dotProduct_mulVec_nonneg x) (hB.dotProduct_mulVec_pos hx)

private lemma posSemidef_mul_mul_transpose {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (B : Matrix (Fin m) (Fin n) ℝ) : (B * A * Bᵀ).PosSemidef := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.mul_mul_conjTranspose_same B

private lemma posDef_isUnit_det {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) : IsUnit M.det :=
  (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit

/-! ### Part 1: Completion of squares, Joseph form, PSD preservation, and monotonicity -/

private lemma innovation_posDef {n p : ℕ} (C : Matrix (Fin p) (Fin n) ℝ)
    (R : Matrix (Fin p) (Fin p) ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : P.PosSemidef) (hR : R.PosDef) : (C * P * Cᵀ + R).PosDef :=
  posSemidef_add_posDef (posSemidef_mul_mul_transpose hP C) hR

private lemma completion_of_squares {n p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (L : Matrix (Fin n) (Fin p) ℝ)
    (hP : P.PosSemidef) (hR : R.PosDef) :
    (A - L * C) * P * (A - L * C)ᵀ + L * R * Lᵀ + Q =
      riccatiOp A C Q R P +
        (L - kalmanGain A C R P) * (C * P * Cᵀ + R) * (L - kalmanGain A C R P)ᵀ := by
  set S : Matrix (Fin p) (Fin p) ℝ := C * P * Cᵀ + R
  set K : Matrix (Fin n) (Fin p) ℝ := kalmanGain A C R P
  have hS : S.PosDef := innovation_posDef C R P hP hR
  have hSu : IsUnit S.det := posDef_isUnit_det hS
  have hP_sym : Pᵀ = P := isHermitian_eq_transpose hP.isHermitian
  have hS_sym : Sᵀ = S := isHermitian_eq_transpose hS.isHermitian
  have hSinv_sym : S⁻¹ᵀ = S⁻¹ := by rw [Matrix.transpose_nonsing_inv, hS_sym]
  have hKS : K * S = A * P * Cᵀ := by
    calc K * S = (A * P * Cᵀ) * (S⁻¹ * S) := by
          change A * P * Cᵀ * S⁻¹ * S = (A * P * Cᵀ) * (S⁻¹ * S)
          simp only [Matrix.mul_assoc]
      _ = (A * P * Cᵀ) * (1 : Matrix (Fin p) (Fin p) ℝ) := by rw [Matrix.nonsing_inv_mul _ hSu]
      _ = A * P * Cᵀ := Matrix.mul_one _
  have hKT : Kᵀ = S⁻¹ * C * P * Aᵀ := by
    change (A * P * Cᵀ * S⁻¹)ᵀ = S⁻¹ * C * P * Aᵀ
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hSinv_sym, hP_sym,
      Matrix.mul_assoc]
  have hSKT : S * Kᵀ = C * P * Aᵀ := by
    rw [hKT]
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_nonsing_inv _ hSu, Matrix.one_mul]
  have hKSKT : K * S * Kᵀ = A * P * Cᵀ * S⁻¹ * C * P * Aᵀ := by
    rw [hKS, hKT]
    simp only [Matrix.mul_assoc]
  have hLHS :
      (A - L * C) * P * (A - L * C)ᵀ + L * R * Lᵀ + Q =
        A * P * Aᵀ - A * P * Cᵀ * Lᵀ - L * C * P * Aᵀ + L * S * Lᵀ + Q := by
    have hLS : L * S * Lᵀ = L * C * P * Cᵀ * Lᵀ + L * R * Lᵀ := by
      simp only [S, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    rw [hLS]
    simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_assoc]
    abel
  have hRHS :
      riccatiOp A C Q R P + (L - K) * S * (L - K)ᵀ =
        A * P * Aᵀ - A * P * Cᵀ * Lᵀ - L * C * P * Aᵀ + L * S * Lᵀ + Q := by
    have h1 : (L - K) * S * (L - K)ᵀ = L * S * Lᵀ - L * S * Kᵀ - K * S * Lᵀ + K * S * Kᵀ := by
      rw [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul]
      abel
    rw [h1, riccatiOp]
    change A * P * Aᵀ - A * P * Cᵀ * S⁻¹ * C * P * Aᵀ + Q +
        (L * S * Lᵀ - L * S * Kᵀ - K * S * Lᵀ + K * S * Kᵀ) = _
    have hLSKT : L * S * Kᵀ = L * C * P * Aᵀ := by
      rw [Matrix.mul_assoc, hSKT, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    have hKSLT : K * S * Lᵀ = A * P * Cᵀ * Lᵀ := by rw [hKS]
    rw [hLSKT, hKSLT, hKSKT]
    abel
  rw [hLHS, hRHS]

private lemma joseph_form {n p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : P.PosSemidef) (hR : R.PosDef) :
    riccatiOp A C Q R P =
      closedLoop A C R P * P * (closedLoop A C R P)ᵀ +
        kalmanGain A C R P * R * (kalmanGain A C R P)ᵀ + Q := by
  have h := completion_of_squares A C Q R P (kalmanGain A C R P) hP hR
  simpa [closedLoop] using h.symm

private lemma riccatiOp_sub_Q_posSemidef {n p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : P.PosSemidef) (hR : R.PosDef) :
    (riccatiOp A C Q R P - Q).PosSemidef := by
  rw [joseph_form A C Q R P hP hR, add_sub_cancel_right]
  exact (posSemidef_mul_mul_transpose hP (closedLoop A C R P)).add
    (posSemidef_mul_mul_transpose hR.posSemidef (kalmanGain A C R P))

private lemma riccatiOp_posSemidef {n p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) (hR : R.PosDef) :
    (riccatiOp A C Q R P).PosSemidef := by
  have h := (riccatiOp_sub_Q_posSemidef A C Q R P hP hR).add hQ
  simpa [sub_add_cancel] using h

private lemma variational_optimality {n p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (L : Matrix (Fin n) (Fin p) ℝ)
    (hP : P.PosSemidef) (hR : R.PosDef) :
    ((A - L * C) * P * (A - L * C)ᵀ + L * R * Lᵀ + Q - riccatiOp A C Q R P).PosSemidef := by
  rw [completion_of_squares A C Q R P L hP hR, add_sub_cancel_left]
  exact posSemidef_mul_mul_transpose (innovation_posDef C R P hP hR).posSemidef
    (L - kalmanGain A C R P)

private lemma riccatiOp_mono {n p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (P₁ P₂ : Matrix (Fin n) (Fin n) ℝ)
    (hR : R.PosDef) (hP₁ : P₁.PosSemidef) (hP₂ : P₂.PosSemidef) (h12 : (P₂ - P₁).PosSemidef) :
    (riccatiOp A C Q R P₂ - riccatiOp A C Q R P₁).PosSemidef := by
  set L := kalmanGain A C R P₂
  set F₂ := closedLoop A C R P₂
  have hJ₂ := joseph_form A C Q R P₂ hP₂ hR
  have hOpt₁ := variational_optimality A C Q R P₁ L hP₁ hR
  have hDiff :
      riccatiOp A C Q R P₂ - riccatiOp A C Q R P₁ =
        F₂ * (P₂ - P₁) * F₂ᵀ +
          ((A - L * C) * P₁ * (A - L * C)ᵀ + L * R * Lᵀ + Q - riccatiOp A C Q R P₁) := by
    rw [hJ₂]
    change F₂ * P₂ * F₂ᵀ + L * R * Lᵀ + Q - riccatiOp A C Q R P₁ =
      F₂ * (P₂ - P₁) * F₂ᵀ + (F₂ * P₁ * F₂ᵀ + L * R * Lᵀ + Q - riccatiOp A C Q R P₁)
    simp only [mul_sub, sub_mul]
    abel
  rw [hDiff]
  exact (posSemidef_mul_mul_transpose h12 F₂).add hOpt₁

/-! ### Part 2a: Discrete Lyapunov stability lemma -/

private lemma real_posDef_complex_quad_pos {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) {w : Fin n → ℂ} (hw : w ≠ 0) :
    0 < (star w ⬝ᵥ (M.map (algebraMap ℝ ℂ) *ᵥ w)).re := by
  let a : Fin n → ℝ := fun i => (w i).re
  let b : Fin n → ℝ := fun i => (w i).im
  have hre :
      (star w ⬝ᵥ (M.map (algebraMap ℝ ℂ) *ᵥ w)).re =
        a ⬝ᵥ (M *ᵥ a) + b ⬝ᵥ (M *ᵥ b) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Pi.star_apply, Complex.star_def,
      Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [a, b, Complex.coe_algebraMap]
    rw [show (starRingEnd ℂ (w i)) * ((M i j : ℂ) * w j) =
        ((M i j : ℂ) * (starRingEnd ℂ (w i) * w j)) by ring]
    rw [Complex.re_ofReal_mul]
    simp [Complex.mul_re]
    ring
  rw [hre]
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h
    push Not at h
    apply hw
    funext i
    exact Complex.ext (congr_fun h.1 i) (congr_fun h.2 i)
  rcases hab with ha | hb
  · exact add_pos_of_pos_of_nonneg (hM.dotProduct_mulVec_pos ha)
      (hM.posSemidef.dotProduct_mulVec_nonneg b)
  · exact add_pos_of_nonneg_of_pos (hM.posSemidef.dotProduct_mulVec_nonneg a)
      (hM.dotProduct_mulVec_pos hb)

private lemma lyapunov_schur_stable {n : ℕ} {F P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) (hL : (P - F * P * Fᵀ).PosDef) : IsSchurStable F := by
  intro μ v hv hFv
  set Fc : Matrix (Fin n) (Fin n) ℂ := F.map (algebraMap ℝ ℂ)
  set Pc : Matrix (Fin n) (Fin n) ℂ := P.map (algebraMap ℝ ℂ)
  have hdet0 : (Fc - μ • (1 : Matrix (Fin n) (Fin n) ℂ)).det = 0 := by
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨v, hv, ?_⟩
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hFv, sub_self]
  have hdetT : (Fcᵀ - μ • (1 : Matrix (Fin n) (Fin n) ℂ)).det = 0 := by
    have hT : (Fc - μ • (1 : Matrix (Fin n) (Fin n) ℂ))ᵀ =
        Fcᵀ - μ • (1 : Matrix (Fin n) (Fin n) ℂ) := by
      simp [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one]
    rw [← hT, Matrix.det_transpose, hdet0]
  obtain ⟨w, hw, hFw0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT
  have hFw : Fcᵀ *ᵥ w = μ • w := by
    have h := hFw0
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at h
    exact h
  have hmap : (P - F * P * Fᵀ).map (algebraMap ℝ ℂ) = Pc - Fc * Pc * Fcᵀ := by
    ext i j
    simp [Pc, Fc, Matrix.mul_apply]
  have hstar_vec : star w ᵥ* Fc = star (Fcᵀ *ᵥ w) := by
    ext j
    simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Pi.star_apply, Matrix.transpose_apply,
      Fc, Matrix.map_apply, star_sum, star_mul', Complex.star_def, Complex.coe_algebraMap,
      Complex.conj_ofReal, mul_comm]
  have hquad_eq :
      star w ⬝ᵥ ((P - F * P * Fᵀ).map (algebraMap ℝ ℂ) *ᵥ w) =
        ((1 - ‖μ‖ ^ 2 : ℝ) : ℂ) * (star w ⬝ᵥ (Pc *ᵥ w)) := by
    rw [hmap, Matrix.sub_mulVec, dotProduct_sub]
    have hterm : star w ⬝ᵥ ((Fc * Pc * Fcᵀ) *ᵥ w) =
        ((‖μ‖ ^ 2 : ℝ) : ℂ) * (star w ⬝ᵥ (Pc *ᵥ w)) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hstar_vec,
        ← Matrix.mulVec_mulVec, hFw, star_smul, Matrix.mulVec_smul, smul_dotProduct,
        dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc]
      congr 1
      rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    rw [hterm]
    push_cast
    ring
  have hposQ : 0 < (star w ⬝ᵥ ((P - F * P * Fᵀ).map (algebraMap ℝ ℂ) *ᵥ w)).re :=
    real_posDef_complex_quad_pos hL hw
  have hposP : 0 < (star w ⬝ᵥ (Pc *ᵥ w)).re :=
    real_posDef_complex_quad_pos hP hw
  rw [hquad_eq, Complex.re_ofReal_mul] at hposQ
  have h1 : 0 < 1 - ‖μ‖ ^ 2 := by nlinarith
  nlinarith [norm_nonneg μ]

private lemma posDef_quad_bounds {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ v : Fin n → ℝ,
      c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (M *ᵥ v) ∧ v ⬝ᵥ (M *ᵥ v) ≤ C * (v ⬝ᵥ v) := by
  by_cases hn : n = 0
  · subst hn
    refine ⟨1, 1, one_pos, one_pos, fun v => ?_⟩
    simp [dotProduct]
  · have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    set ev := hM.isHermitian.eigenvalues
    set c := Finset.univ.inf' Finset.univ_nonempty ev
    set C := Finset.univ.sup' Finset.univ_nonempty ev
    have hc : 0 < c := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ => hM.eigenvalues_pos i
    have hC : 0 < C :=
      lt_of_lt_of_le (hM.eigenvalues_pos ⟨0, Nat.pos_of_ne_zero hn⟩)
        (Finset.le_sup' ev (Finset.mem_univ _))
    set U : Matrix (Fin n) (Fin n) ℝ := (hM.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
    have hUU : U * Uᴴ = 1 := Unitary.coe_mul_star_self hM.isHermitian.eigenvectorUnitary
    have hspec : M = U * Matrix.diagonal ev * Uᴴ := by
      have hs := hM.isHermitian.spectral_theorem
      simpa [U, ev, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.mul_assoc,
        Matrix.star_eq_conjTranspose] using hs
    have hlow : (M - c • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
      have hdiag : (Matrix.diagonal fun i => ev i - c).PosSemidef := by
        rw [Matrix.posSemidef_diagonal_iff]
        intro i
        exact sub_nonneg.mpr (Finset.inf'_le ev (Finset.mem_univ i))
      have heq : M - c • (1 : Matrix (Fin n) (Fin n) ℝ) =
          U * Matrix.diagonal (fun i => ev i - c) * Uᴴ := by
        have hd : Matrix.diagonal (fun i => ev i - c) =
            Matrix.diagonal ev - c • (1 : Matrix (Fin n) (Fin n) ℝ) := by
          ext i j
          by_cases hij : i = j <;> simp [hij]
        rw [hd, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU, ← hspec]
      rw [heq]
      exact hdiag.mul_mul_conjTranspose_same U
    have hhigh : (C • (1 : Matrix (Fin n) (Fin n) ℝ) - M).PosSemidef := by
      have hdiag : (Matrix.diagonal fun i => C - ev i).PosSemidef := by
        rw [Matrix.posSemidef_diagonal_iff]
        intro i
        exact sub_nonneg.mpr (Finset.le_sup' ev (Finset.mem_univ i))
      have heq : C • (1 : Matrix (Fin n) (Fin n) ℝ) - M =
          U * Matrix.diagonal (fun i => C - ev i) * Uᴴ := by
        have hd : Matrix.diagonal (fun i => C - ev i) =
            C • (1 : Matrix (Fin n) (Fin n) ℝ) - Matrix.diagonal ev := by
          ext i j
          by_cases hij : i = j <;> simp [hij]
        rw [hd, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU, ← hspec]
      rw [heq]
      exact hdiag.mul_mul_conjTranspose_same U
    refine ⟨c, C, hc, hC, fun v => ⟨?_, ?_⟩⟩
    · have h := hlow.dotProduct_mulVec_nonneg v
      simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg] at h
      exact h
    · have h := hhigh.dotProduct_mulVec_nonneg v
      simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg] at h
      exact h

private lemma lyapunov_contraction_and_tendsto {n : ℕ} {F P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) (hL : (P - F * P * Fᵀ).PosDef) :
    Tendsto (fun k : ℕ => F ^ k) atTop (nhds 0) ∧
      ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ (k : ℕ) (v : Fin n → ℝ),
        dotProduct v (((F ^ k)ᵀ * P⁻¹ * (F ^ k)) *ᵥ v) ≤ ρ ^ k * dotProduct v (P⁻¹ *ᵥ v) := by
  obtain ⟨cP, CP, hcP, hCP, hP_bds⟩ := posDef_quad_bounds hP
  obtain ⟨cQ, _, hcQ, _, hQ_bds⟩ := posDef_quad_bounds hL
  set ρ : ℝ := max 0 (1 - cQ / CP)
  have hρ0 : 0 ≤ ρ := le_max_left _ _
  have hρ1 : ρ < 1 := max_lt one_pos (by linarith [div_pos hcQ hCP])
  have hstepT : ∀ v : Fin n → ℝ,
      (Fᵀ *ᵥ v) ⬝ᵥ (P *ᵥ (Fᵀ *ᵥ v)) ≤ ρ * (v ⬝ᵥ (P *ᵥ v)) := by
    intro v
    have hrew : (Fᵀ *ᵥ v) ⬝ᵥ (P *ᵥ (Fᵀ *ᵥ v)) = v ⬝ᵥ ((F * P * Fᵀ) *ᵥ v) := by
      calc (Fᵀ *ᵥ v) ⬝ᵥ (P *ᵥ (Fᵀ *ᵥ v))
          = (v ᵥ* F) ⬝ᵥ (P *ᵥ (Fᵀ *ᵥ v)) := by rw [Matrix.mulVec_transpose]
        _ = v ⬝ᵥ (F *ᵥ (P *ᵥ (Fᵀ *ᵥ v))) := (Matrix.dotProduct_mulVec v F _).symm
        _ = v ⬝ᵥ ((F * P * Fᵀ) *ᵥ v) := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hrew]
    have hdiff : v ⬝ᵥ (P *ᵥ v) - v ⬝ᵥ ((F * P * Fᵀ) *ᵥ v) = v ⬝ᵥ ((P - F * P * Fᵀ) *ᵥ v) := by
      rw [Matrix.sub_mulVec, dotProduct_sub]
    have hq1 : cQ * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((P - F * P * Fᵀ) *ᵥ v) := (hQ_bds v).1
    have hp2 : v ⬝ᵥ (P *ᵥ v) ≤ CP * (v ⬝ᵥ v) := (hP_bds v).2
    have hvv : 0 ≤ v ⬝ᵥ (P *ᵥ v) := by simpa using hP.posSemidef.dotProduct_mulVec_nonneg v
    have hratio : (cQ / CP) * (v ⬝ᵥ (P *ᵥ v)) ≤ cQ * (v ⬝ᵥ v) := by
      have : (cQ / CP) * (CP * (v ⬝ᵥ v)) = cQ * (v ⬝ᵥ v) := by field_simp
      calc (cQ / CP) * (v ⬝ᵥ (P *ᵥ v))
          ≤ (cQ / CP) * (CP * (v ⬝ᵥ v)) :=
            mul_le_mul_of_nonneg_left hp2 (le_of_lt (div_pos hcQ hCP))
        _ = cQ * (v ⬝ᵥ v) := this
    have h1 : v ⬝ᵥ ((F * P * Fᵀ) *ᵥ v) ≤ (1 - cQ / CP) * (v ⬝ᵥ (P *ᵥ v)) := by linarith
    exact le_trans h1 (mul_le_mul_of_nonneg_right (le_max_right _ _) hvv)
  have hpowT : ∀ (k : ℕ) (v : Fin n → ℝ),
      ((F ^ k)ᵀ *ᵥ v) ⬝ᵥ (P *ᵥ ((F ^ k)ᵀ *ᵥ v)) ≤ ρ ^ k * (v ⬝ᵥ (P *ᵥ v)) := by
    intro k
    induction k with
    | zero => intro v; simp
    | succ k ih =>
      intro v
      have hT : (F ^ (k + 1))ᵀ = Fᵀ * (F ^ k)ᵀ := by
        rw [pow_succ, Matrix.transpose_mul]
      rw [hT, ← Matrix.mulVec_mulVec]
      calc (Fᵀ *ᵥ ((F ^ k)ᵀ *ᵥ v)) ⬝ᵥ (P *ᵥ (Fᵀ *ᵥ ((F ^ k)ᵀ *ᵥ v)))
          ≤ ρ * (((F ^ k)ᵀ *ᵥ v) ⬝ᵥ (P *ᵥ ((F ^ k)ᵀ *ᵥ v))) := hstepT _
        _ ≤ ρ * (ρ ^ k * (v ⬝ᵥ (P *ᵥ v))) := mul_le_mul_of_nonneg_left (ih v) hρ0
        _ = ρ ^ (k + 1) * (v ⬝ᵥ (P *ᵥ v)) := by rw [pow_succ']; ring
  have htend : Tendsto (fun k : ℕ => F ^ k) atTop (nhds 0) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    have hsq : Tendsto (fun k : ℕ => ((F ^ k) i j) ^ 2) atTop (nhds 0) := by
      refine squeeze_zero (g := fun k => ρ ^ k * ((Pi.single i (1 : ℝ) ⬝ᵥ (P *ᵥ Pi.single i 1)) / cP))
        (fun k => sq_nonneg _) (fun k => ?_) ?_
      · let e : Fin n → ℝ := Pi.single i 1
        have hcomp : ((F ^ k)ᵀ *ᵥ e) j = (F ^ k) i j := by
          simp [e, Matrix.mulVec, dotProduct, Pi.single_apply]
        have hle1 : ((F ^ k) i j) ^ 2 ≤ ((F ^ k)ᵀ *ᵥ e) ⬝ᵥ ((F ^ k)ᵀ *ᵥ e) := by
          rw [← hcomp, dotProduct, sq]
          exact Finset.single_le_sum (f := fun l => ((F ^ k)ᵀ *ᵥ e) l * ((F ^ k)ᵀ *ᵥ e) l)
            (fun l _ => mul_self_nonneg _) (Finset.mem_univ j)
        have hle2 : cP * (((F ^ k)ᵀ *ᵥ e) ⬝ᵥ ((F ^ k)ᵀ *ᵥ e)) ≤ ρ ^ k * (e ⬝ᵥ (P *ᵥ e)) :=
          le_trans (hP_bds _).1 (hpowT k e)
        have hle3 : ((F ^ k) i j) ^ 2 ≤ ρ ^ k * ((e ⬝ᵥ (P *ᵥ e)) / cP) := by
          have : cP * ((F ^ k) i j) ^ 2 ≤ ρ ^ k * (e ⬝ᵥ (P *ᵥ e)) :=
            le_trans (mul_le_mul_of_nonneg_left hle1 (le_of_lt hcP)) hle2
          rw [mul_div_assoc', le_div_iff₀ hcP]
          linarith
        exact hle3
      · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).mul_const
          ((Pi.single i (1 : ℝ) ⬝ᵥ (P *ᵥ Pi.single i 1)) / cP)
    change Tendsto (fun k : ℕ => (F ^ k) i j) atTop (nhds 0)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsqrt : Tendsto (fun k : ℕ => Real.sqrt (((F ^ k) i j) ^ 2)) atTop (nhds (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp hsq
    simpa [Real.sqrt_sq_eq_abs, Real.norm_eq_abs] using hsqrt
  -- Dual contraction in P⁻¹ via Cauchy-Schwarz in the P-inner product
  have hPu : IsUnit P.det := posDef_isUnit_det hP
  have hPinv : P⁻¹.PosDef := Matrix.posDef_inv_iff.mpr hP
  have hP_sym : Pᵀ = P := isHermitian_eq_transpose hP.isHermitian
  have hstepInv : ∀ v : Fin n → ℝ,
      (F *ᵥ v) ⬝ᵥ (P⁻¹ *ᵥ (F *ᵥ v)) ≤ ρ * (v ⬝ᵥ (P⁻¹ *ᵥ v)) := by
    intro v
    set x := F *ᵥ v
    set y := P⁻¹ *ᵥ x
    set u := Fᵀ *ᵥ y
    set z := P⁻¹ *ᵥ v
    have hPy : P *ᵥ y = x := by
      simp only [y, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hPu, Matrix.one_mulVec]
    have hPz : P *ᵥ z = v := by
      simp only [z, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hPu, Matrix.one_mulVec]
    set B := x ⬝ᵥ y
    set C := v ⬝ᵥ z
    have hB_nonneg : 0 ≤ B := by
      simpa [B, y] using hPinv.posSemidef.dotProduct_mulVec_nonneg x
    have hC_nonneg : 0 ≤ C := by
      simpa [C, z] using hPinv.posSemidef.dotProduct_mulVec_nonneg v
    have hA_le : u ⬝ᵥ (P *ᵥ u) ≤ ρ * B := by
      calc u ⬝ᵥ (P *ᵥ u)
          ≤ ρ * (y ⬝ᵥ (P *ᵥ y)) := hstepT y
        _ = ρ * B := by rw [hPy, dotProduct_comm]
    have huPz : u ⬝ᵥ (P *ᵥ z) = B := by
      rw [hPz]
      calc (Fᵀ *ᵥ y) ⬝ᵥ v = v ⬝ᵥ (Fᵀ *ᵥ y) := dotProduct_comm _ _
        _ = (v ᵥ* Fᵀ) ⬝ᵥ y := Matrix.dotProduct_mulVec v Fᵀ y
        _ = (F *ᵥ v) ⬝ᵥ y := by rw [Matrix.vecMul_transpose]
        _ = B := rfl
    have hzPu : z ⬝ᵥ (P *ᵥ u) = B := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hP_sym, dotProduct_comm]
      exact huPz
    have hquad : ∀ t : ℝ, 0 ≤ u ⬝ᵥ (P *ᵥ u) - 2 * t * B + t ^ 2 * C := by
      intro t
      have hnn : 0 ≤ (u - t • z) ⬝ᵥ (P *ᵥ (u - t • z)) := by
        simpa using hP.posSemidef.dotProduct_mulVec_nonneg (u - t • z)
      have hexp : (u - t • z) ⬝ᵥ (P *ᵥ (u - t • z)) =
          u ⬝ᵥ (P *ᵥ u) - 2 * t * B + t ^ 2 * C := by
        rw [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub, dotProduct_sub,
          smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
          smul_eq_mul, smul_eq_mul, smul_eq_mul, huPz, hzPu, hPz, dotProduct_comm z v]
        ring
      linarith
    by_cases hC0 : C = 0
    · have hv0 : v = 0 := by
        by_contra hne
        have := hPinv.dotProduct_mulVec_pos hne
        simp only [star_trivial] at this
        linarith
      change (F *ᵥ v) ⬝ᵥ (P⁻¹ *ᵥ (F *ᵥ v)) ≤ ρ * (v ⬝ᵥ (P⁻¹ *ᵥ v))
      rw [hv0]
      simp
    · have hCpos : 0 < C := lt_of_le_of_ne hC_nonneg (Ne.symm hC0)
      have hdisc : B ^ 2 ≤ (u ⬝ᵥ (P *ᵥ u)) * C := by
        have h := hquad (B / C)
        have h1 : 0 ≤ (u ⬝ᵥ (P *ᵥ u)) * C - B ^ 2 := by
          have : ((u ⬝ᵥ (P *ᵥ u)) - 2 * (B / C) * B + (B / C) ^ 2 * C) * C =
              (u ⬝ᵥ (P *ᵥ u)) * C - B ^ 2 := by field_simp; ring
          nlinarith
        linarith
      have hB2 : B ^ 2 ≤ ρ * B * C := by
        calc B ^ 2 ≤ (u ⬝ᵥ (P *ᵥ u)) * C := hdisc
          _ ≤ (ρ * B) * C := mul_le_mul_of_nonneg_right hA_le hC_nonneg
      by_cases hB0 : B = 0
      · change B ≤ ρ * C
        rw [hB0]
        exact mul_nonneg hρ0 hC_nonneg
      · have hBpos : 0 < B := lt_of_le_of_ne hB_nonneg (Ne.symm hB0)
        change B ≤ ρ * C
        nlinarith
  refine ⟨htend, ρ, hρ0, hρ1, fun k => ?_⟩
  induction k with
  | zero => intro v; simp
  | succ k ih =>
    intro v
    have hrew : ∀ (M : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ),
        w ⬝ᵥ ((Mᵀ * P⁻¹ * M) *ᵥ w) = (M *ᵥ w) ⬝ᵥ (P⁻¹ *ᵥ (M *ᵥ w)) := by
      intro M w
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose, Matrix.mulVec_mulVec]
    rw [hrew (F ^ (k + 1)) v, pow_succ', ← Matrix.mulVec_mulVec]
    calc (F *ᵥ ((F ^ k) *ᵥ v)) ⬝ᵥ (P⁻¹ *ᵥ (F *ᵥ ((F ^ k) *ᵥ v)))
        ≤ ρ * (((F ^ k) *ᵥ v) ⬝ᵥ (P⁻¹ *ᵥ ((F ^ k) *ᵥ v))) := hstepInv _
      _ = ρ * (v ⬝ᵥ (((F ^ k)ᵀ * P⁻¹ * (F ^ k)) *ᵥ v)) := by rw [← hrew (F ^ k) v]
      _ ≤ ρ * (ρ ^ k * (v ⬝ᵥ (P⁻¹ *ᵥ v))) := mul_le_mul_of_nonneg_left (ih v) hρ0
      _ = ρ ^ (k + 1) * (v ⬝ᵥ (P⁻¹ *ᵥ v)) := by rw [pow_succ']; ring

/-! ### Part 2b: Bitmead–Gevers–Petersen–Kaye transient stability theorem -/

private lemma bgpk_transient {n p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (P₀ : Matrix (Fin n) (Fin n) ℝ)
    (hP₀ : P₀.PosSemidef) (hQ : Q.PosDef) (hR : R.PosDef)
    (hdec : (P₀ - riccatiOp A C Q R P₀).PosSemidef) :
    ∀ t : ℕ,
      let Pt := riccatiIter A C Q R P₀ t
      let Ft := closedLoop A C R Pt
      (Pt - riccatiIter A C Q R P₀ (t + 1)).PosSemidef ∧
      (Pt - Q).PosSemidef ∧
      Pt.PosDef ∧
      (Pt - Ft * Pt * Ftᵀ - Q).PosSemidef ∧
      (Pt - Ft * Pt * Ftᵀ).PosDef ∧
      IsSchurStable Ft ∧
      Tendsto (fun k : ℕ => Ft ^ k) atTop (nhds 0) := by
  have hpsd : ∀ t : ℕ, (riccatiIter A C Q R P₀ t).PosSemidef := by
    intro t
    induction t with
    | zero => exact hP₀
    | succ t ih => exact riccatiOp_posSemidef A C Q R _ ih hQ.posSemidef hR
  have hmono : ∀ t : ℕ, (riccatiIter A C Q R P₀ t - riccatiIter A C Q R P₀ (t + 1)).PosSemidef := by
    intro t
    induction t with
    | zero => exact hdec
    | succ t ih => exact riccatiOp_mono A C Q R _ _ hR (hpsd (t + 1)) (hpsd t) ih
  intro t
  set Pt := riccatiIter A C Q R P₀ t
  set Ft := closedLoop A C R Pt
  set Kt := kalmanGain A C R Pt
  have hPt_psd : Pt.PosSemidef := hpsd t
  have hstep : (Pt - riccatiIter A C Q R P₀ (t + 1)).PosSemidef := hmono t
  have hnext_Q : (riccatiIter A C Q R P₀ (t + 1) - Q).PosSemidef :=
    riccatiOp_sub_Q_posSemidef A C Q R Pt hPt_psd hR
  have hPt_Q : (Pt - Q).PosSemidef := by
    have h := hstep.add hnext_Q
    simpa [sub_add_sub_cancel] using h
  have hPt_pd : Pt.PosDef := by
    have h := posSemidef_add_posDef hPt_Q hQ
    simpa [sub_add_cancel] using h
  have hJ := joseph_form A C Q R Pt hPt_psd hR
  have hlyap_Q : (Pt - Ft * Pt * Ftᵀ - Q).PosSemidef := by
    have heq : Pt - Ft * Pt * Ftᵀ - Q =
        (Pt - riccatiIter A C Q R P₀ (t + 1)) + Kt * R * Ktᵀ := by
      change Pt - Ft * Pt * Ftᵀ - Q = (Pt - riccatiOp A C Q R Pt) + Kt * R * Ktᵀ
      rw [hJ]
      abel
    rw [heq]
    exact hstep.add (posSemidef_mul_mul_transpose hR.posSemidef Kt)
  have hlyap_pd : (Pt - Ft * Pt * Ftᵀ).PosDef := by
    have h := posSemidef_add_posDef hlyap_Q hQ
    simpa [sub_add_cancel] using h
  exact ⟨hstep, hPt_Q, hPt_pd, hlyap_Q, hlyap_pd,
    lyapunov_schur_stable hPt_pd hlyap_pd,
    (lyapunov_contraction_and_tendsto hPt_pd hlyap_pd).1⟩

/-! ### Part 4: Convergence to a stabilizing DARE fixed point -/

private lemma continuousAt_matrix_mul_pair {a b c : ℕ} {X : Type*} [TopologicalSpace X]
    {f : X → Matrix (Fin a) (Fin b) ℝ} {g : X → Matrix (Fin b) (Fin c) ℝ} {x : X}
    (hf : ContinuousAt f x) (hg : ContinuousAt g x) :
    ContinuousAt (fun y => f y * g y) x :=
  (continuous_fst.matrix_mul continuous_snd).continuousAt.comp (hf.prodMk hg)

private lemma riccatiOp_continuousAt {n p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef) (hR : R.PosDef) :
    ContinuousAt (riccatiOp A C Q R) P := by
  have hS : (C * P * Cᵀ + R).PosDef := innovation_posDef C R P hP hR
  have hdet_ne : (C * P * Cᵀ + R).det ≠ 0 := ne_of_gt hS.det_pos
  have hinv_S : ContinuousAt Inv.inv (C * P * Cᵀ + R) := by
    refine continuousAt_matrix_inv (C * P * Cᵀ + R) ?_
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hdet_ne
  have hS_cont : Continuous (fun X : Matrix (Fin n) (Fin n) ℝ => C * X * Cᵀ + R) := by
    fun_prop
  have h1 : Continuous (fun X : Matrix (Fin n) (Fin n) ℝ => A * X * Aᵀ) := by fun_prop
  have h2 : Continuous (fun X : Matrix (Fin n) (Fin n) ℝ => A * X * Cᵀ) := by fun_prop
  have h3 : Continuous (fun X : Matrix (Fin n) (Fin n) ℝ => C * X * Aᵀ) := by fun_prop
  have hinv_comp : ContinuousAt (fun X : Matrix (Fin n) (Fin n) ℝ => (C * X * Cᵀ + R)⁻¹) P :=
    ContinuousAt.comp (g := Inv.inv) (f := fun X => C * X * Cᵀ + R) hinv_S hS_cont.continuousAt
  change ContinuousAt
    (fun X => A * X * Aᵀ - A * X * Cᵀ * (C * X * Cᵀ + R)⁻¹ * C * X * Aᵀ + Q) P
  have hmid : ContinuousAt
      (fun X => (A * X * Cᵀ * (C * X * Cᵀ + R)⁻¹) * (C * X * Aᵀ)) P :=
    continuousAt_matrix_mul_pair
      (continuousAt_matrix_mul_pair h2.continuousAt hinv_comp)
      h3.continuousAt
  have hmid' : ContinuousAt
      (fun X => A * X * Cᵀ * (C * X * Cᵀ + R)⁻¹ * C * X * Aᵀ) P := by
    refine hmid.congr (Filter.Eventually.of_forall fun X => ?_)
    simp only [Matrix.mul_assoc]
  exact (h1.continuousAt.sub hmid').add continuousAt_const

private lemma bgpk_convergence {n p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (P₀ : Matrix (Fin n) (Fin n) ℝ)
    (hP₀ : P₀.PosSemidef) (hQ : Q.PosDef) (hR : R.PosDef)
    (hdec : (P₀ - riccatiOp A C Q R P₀).PosSemidef) :
    ∃ P_inf : Matrix (Fin n) (Fin n) ℝ,
      Tendsto (riccatiIter A C Q R P₀) atTop (nhds P_inf) ∧
      (P_inf - Q).PosSemidef ∧
      P_inf.PosDef ∧
      riccatiOp A C Q R P_inf = P_inf ∧
      IsSchurStable (closedLoop A C R P_inf) := by
  have hall := bgpk_transient A C Q R P₀ hP₀ hQ hR hdec
  set P := riccatiIter A C Q R P₀
  let q : (Fin n → ℝ) → ℕ → ℝ := fun v t => v ⬝ᵥ (P t *ᵥ v)
  have hq_anti : ∀ v : Fin n → ℝ, Antitone (q v) := fun v =>
    antitone_nat_of_succ_le fun t => by
      have h := (hall t).1.dotProduct_mulVec_nonneg v
      simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] at h
      exact h
  have hq_bdd : ∀ v : Fin n → ℝ, BddBelow (Set.range (q v)) := fun v =>
    ⟨0, by
      rintro _ ⟨t, rfl⟩
      simpa [q] using (hall t).2.2.1.posSemidef.dotProduct_mulVec_nonneg v⟩
  have hq_tend : ∀ v : Fin n → ℝ, Tendsto (q v) atTop (nhds (⨅ t, q v t)) := fun v =>
    tendsto_atTop_ciInf (hq_anti v) (hq_bdd v)
  let e : Fin n → Fin n → ℝ := fun i => Pi.single i 1
  let P_inf : Matrix (Fin n) (Fin n) ℝ := fun i j =>
    ((⨅ t, q (e i + e j) t) - (⨅ t, q (e i) t) - (⨅ t, q (e j) t)) / 2
  have hpol : ∀ (t : ℕ) (i j : Fin n),
      P t i j = (q (e i + e j) t - q (e i) t - q (e j) t) / 2 := by
    intro t i j
    have hsym : P t j i = P t i j := by
      have h := congr_fun (congr_fun (isHermitian_eq_transpose (hall t).2.2.1.isHermitian) i) j
      simpa [Matrix.transpose_apply] using h
    have he : ∀ k l : Fin n, e k ⬝ᵥ (P t *ᵥ e l) = P t k l := by
      intro k l
      simp [e, Matrix.mulVec, dotProduct, Pi.single_apply]
    have hsum : q (e i + e j) t = P t i i + 2 * P t i j + P t j j := by
      simp only [q, Matrix.mulVec_add, add_dotProduct, dotProduct_add, he, hsym]
      ring
    rw [hsum, show q (e i) t = P t i i from he i i, show q (e j) t = P t j j from he j j]
    ring
  have hentry : ∀ i j : Fin n, Tendsto (fun t => P t i j) atTop (nhds (P_inf i j)) := by
    intro i j
    have h := (((hq_tend (e i + e j)).sub (hq_tend (e i))).sub (hq_tend (e j))).div_const 2
    refine h.congr fun t => (hpol t i j).symm
  have hPtend : Tendsto P atTop (nhds P_inf) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => hentry i j
  have hPinf_herm : P_inf.IsHermitian := by
    ext i j
    have h1 : Tendsto (fun t => P t j i) atTop (nhds (P_inf j i)) := hentry j i
    have h2 : Tendsto (fun t => P t j i) atTop (nhds (P_inf i j)) := by
      refine (hentry i j).congr fun t => ?_
      have h := congr_fun (congr_fun (isHermitian_eq_transpose (hall t).2.2.1.isHermitian) i) j
      simpa [Matrix.transpose_apply] using h.symm
    simpa [Matrix.conjTranspose_apply] using tendsto_nhds_unique h1 h2
  have hPinf_Q : (P_inf - Q).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hPinf_herm.sub hQ.isHermitian) fun v => ?_
    have hcont : Continuous (fun X : Matrix (Fin n) (Fin n) ℝ => v ⬝ᵥ ((X - Q) *ᵥ v)) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply]
      fun_prop
    have ht : Tendsto (fun t => v ⬝ᵥ ((P t - Q) *ᵥ v)) atTop (nhds (v ⬝ᵥ ((P_inf - Q) *ᵥ v))) :=
      (hcont.tendsto P_inf).comp hPtend
    have hnn : ∀ t, 0 ≤ v ⬝ᵥ ((P t - Q) *ᵥ v) := fun t => by
      simpa using (hall t).2.1.dotProduct_mulVec_nonneg v
    simpa using ge_of_tendsto' ht hnn
  have hPinf_pd : P_inf.PosDef := by
    have h := posSemidef_add_posDef hPinf_Q hQ
    simpa [sub_add_cancel] using h
  have hfix : riccatiOp A C Q R P_inf = P_inf := by
    have hcont : ContinuousAt (riccatiOp A C Q R) P_inf :=
      riccatiOp_continuousAt A C Q R hPinf_pd.posSemidef hR
    have h1 : Tendsto (fun t => riccatiOp A C Q R (P t)) atTop (nhds (riccatiOp A C Q R P_inf)) :=
      hcont.tendsto.comp hPtend
    have h2 : Tendsto (fun t => P (t + 1)) atTop (nhds P_inf) :=
      (tendsto_add_atTop_iff_nat 1).mpr hPtend
    exact tendsto_nhds_unique h1 h2
  have hstab : IsSchurStable (closedLoop A C R P_inf) := by
    have h0 : (P_inf - riccatiOp A C Q R P_inf).PosSemidef := by
      rw [hfix, sub_self]
      exact Matrix.PosSemidef.zero
    exact (bgpk_transient A C Q R P_inf hPinf_pd.posSemidef hQ hR h0 0).2.2.2.2.2.1
  exact ⟨P_inf, hPtend, hPinf_Q, hPinf_pd, hfix, hstab⟩

/-! ### Part 5: Monotone increasing from `0` and `1 × 1` sharpness counterexample -/

private lemma mul_oneByOne (a b : ℝ) :
    (!![a] : Matrix (Fin 1) (Fin 1) ℝ) * !![b] = !![a * b] := by
  ext i j
  fin_cases i; fin_cases j
  simp [Matrix.mul_apply]

private lemma add_oneByOne (a b : ℝ) :
    (!![a] : Matrix (Fin 1) (Fin 1) ℝ) + !![b] = !![a + b] := by
  ext i j
  fin_cases i; fin_cases j
  simp

private lemma sub_oneByOne (a b : ℝ) :
    (!![a] : Matrix (Fin 1) (Fin 1) ℝ) - !![b] = !![a - b] := by
  ext i j
  fin_cases i; fin_cases j
  simp

private lemma transpose_oneByOne (a : ℝ) :
    (!![a] : Matrix (Fin 1) (Fin 1) ℝ)ᵀ = !![a] := by
  ext i j
  fin_cases i; fin_cases j
  simp

private lemma posSemidef_oneByOne_iff (a : ℝ) :
    (!![a] : Matrix (Fin 1) (Fin 1) ℝ).PosSemidef ↔ 0 ≤ a := by
  constructor
  · intro h
    simpa using h.diag_nonneg (i := 0)
  · intro ha
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
    · ext i j
      fin_cases i; fin_cases j; simp
    · simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_one, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_fin_one]
      have : x 0 * (a * x 0) = a * (x 0) ^ 2 := by ring
      rw [this]
      exact mul_nonneg ha (sq_nonneg _)

private lemma posDef_oneByOne_iff (a : ℝ) :
    (!![a] : Matrix (Fin 1) (Fin 1) ℝ).PosDef ↔ 0 < a := by
  constructor
  · intro h
    simpa using h.diag_pos (i := 0)
  · intro ha
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
    · ext i j
      fin_cases i; fin_cases j; simp
    · have hx0 : x 0 ≠ 0 := by
        intro h0
        apply hx
        ext i
        fin_cases i
        exact h0
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_one, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_fin_one]
      have : x 0 * (a * x 0) = a * (x 0) ^ 2 := by ring
      rw [this]
      exact mul_pos ha (sq_pos_of_ne_zero hx0)

private lemma inv_oneByOne {a : ℝ} (ha : a ≠ 0) :
    (!![a] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = !![a⁻¹] := by
  have hu : IsUnit (!![a] : Matrix (Fin 1) (Fin 1) ℝ).det := by
    simp [ha]
  have hmul : (!![a] : Matrix (Fin 1) (Fin 1) ℝ) * !![a⁻¹] = 1 := by
    rw [mul_oneByOne, mul_inv_cancel₀ ha]
    ext i j
    fin_cases i; fin_cases j
    simp
  calc (!![a] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹
      = (!![a] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ * 1 := by rw [Matrix.mul_one]
    _ = (!![a] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ * (!![a] * !![a⁻¹]) := by rw [hmul]
    _ = ((!![a] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ * !![a]) * !![a⁻¹] := by rw [Matrix.mul_assoc]
    _ = 1 * !![a⁻¹] := by rw [Matrix.nonsing_inv_mul _ hu]
    _ = !![a⁻¹] := Matrix.one_mul _

theorem OMA.solution : type_of% @OMA.S_mo_8557.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  -- Part 1
  · intro n p A C Q R hQ hR
    refine ⟨fun P hP => ?_, fun P₁ P₂ hP₁ hP₂ h12 => riccatiOp_mono A C Q R P₁ P₂ hR hP₁ hP₂ h12⟩
    exact ⟨innovation_posDef C R P hP hR,
      fun L => completion_of_squares A C Q R P L hP hR,
      joseph_form A C Q R P hP hR,
      riccatiOp_sub_Q_posSemidef A C Q R P hP hR,
      riccatiOp_posSemidef A C Q R P hP hQ hR,
      fun L => variational_optimality A C Q R P L hP hR⟩
  -- Part 2a
  · intro n F P hP hL
    exact ⟨lyapunov_schur_stable hP hL, lyapunov_contraction_and_tendsto hP hL⟩
  -- Part 2b
  · intro n p A C Q R P₀ hP₀ hQ hR hdec
    exact bgpk_transient A C Q R P₀ hP₀ hQ hR hdec
  -- Part 3
  · intro n p A C Q R P₀ hP₀ hQ hR ⟨L, hL⟩
    have hdec : (P₀ - riccatiOp A C Q R P₀).PosSemidef := by
      have h := hL.add (variational_optimality A C Q R P₀ L hP₀ hR)
      simpa [sub_add_sub_cancel] using h
    refine ⟨hdec, fun t => ?_⟩
    have ht := bgpk_transient A C Q R P₀ hP₀ hQ hR hdec t
    exact ⟨ht.1, ht.2.2.2.2.2.1⟩
  -- Part 4
  · intro n p A C Q R P₀ hP₀ hQ hR hdec
    exact bgpk_convergence A C Q R P₀ hP₀ hQ hR hdec
  -- Part 5
  · refine ⟨?_, ?_, ?_⟩
    -- Monotone increasing from 0
    · intro n p A C Q R hQ hR
      have hpsd : ∀ t : ℕ, (riccatiIter A C Q R 0 t).PosSemidef := by
        intro t
        induction t with
        | zero => exact Matrix.PosSemidef.zero
        | succ t ih => exact riccatiOp_posSemidef A C Q R _ ih hQ hR
      intro t
      induction t with
      | zero =>
        have h1 : riccatiIter A C Q R 0 1 - riccatiIter A C Q R 0 0 = Q := by
          simp [riccatiIter, riccatiOp]
        rw [h1]
        exact hQ
      | succ t ih =>
        exact riccatiOp_mono A C Q R _ _ hR (hpsd t) (hpsd (t + 1)) ih
    -- 1x1 counterexample for 0 ≤ p₀ < 1
    · intro p₀ hp₀ hp₀_lt
      refine ⟨(posSemidef_oneByOne_iff p₀).mpr hp₀, ?_⟩
      intro hstab
      have hden_pos : 0 < p₀ + 1 := by linarith
      have hden_ne : p₀ + 1 ≠ 0 := ne_of_gt hden_pos
      have hF : closedLoop (!![(2 : ℝ)]) !![1] !![1] !![p₀] = !![2 / (p₀ + 1)] := by
        simp only [closedLoop, kalmanGain, transpose_oneByOne, mul_oneByOne, add_oneByOne,
          one_mul, mul_one, inv_oneByOne hden_ne, sub_oneByOne]
        ext i j; fin_cases i; fin_cases j
        simp
        field_simp
        ring
      have hv_ne : (fun _ : Fin 1 => (1 : ℂ)) ≠ 0 := by
        intro h
        have := congr_fun h 0
        norm_num at this
      have heig : (closedLoop (!![(2 : ℝ)]) !![1] !![1] !![p₀]).map (algebraMap ℝ ℂ) *ᵥ
          (fun _ : Fin 1 => (1 : ℂ)) =
          ((2 / (p₀ + 1) : ℝ) : ℂ) • (fun _ : Fin 1 => (1 : ℂ)) := by
        rw [hF]
        ext i; fin_cases i
        simp [Matrix.mulVec, dotProduct]
      have hlt := hstab ((2 / (p₀ + 1) : ℝ) : ℂ) (fun _ => (1 : ℂ)) hv_ne heig
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos two_pos hden_pos)] at hlt
      have : 2 < p₀ + 1 := (div_lt_one hden_pos).mp hlt
      linarith
    -- 1x1 positive example for P₀ = !![5]
    · have hP5 : (!![(5 : ℝ)] : Matrix (Fin 1) (Fin 1) ℝ).PosSemidef :=
        (posSemidef_oneByOne_iff 5).mpr (by norm_num)
      have hQ1 : (!![(1 : ℝ)] : Matrix (Fin 1) (Fin 1) ℝ).PosDef :=
        (posDef_oneByOne_iff 1).mpr one_pos
      have hdec5 : (!![(5 : ℝ)] - riccatiOp !![(2 : ℝ)] !![1] !![1] !![1] !![(5 : ℝ)]).PosSemidef := by
        have hdiff :
            (!![(5 : ℝ)] : Matrix (Fin 1) (Fin 1) ℝ) -
              riccatiOp !![(2 : ℝ)] !![1] !![1] !![1] !![(5 : ℝ)] = !![(2 / 3 : ℝ)] := by
          simp only [riccatiOp, transpose_oneByOne, mul_oneByOne, add_oneByOne,
            inv_oneByOne (by norm_num : ((1 : ℝ) * 5 * 1 + 1) ≠ 0), sub_oneByOne]
          ext i j; fin_cases i; fin_cases j
          simp
          norm_num
        rw [hdiff]
        exact (posSemidef_oneByOne_iff (2 / 3)).mpr (by norm_num)
      refine ⟨hP5, hdec5, fun t => ?_⟩
      exact (bgpk_transient !![(2 : ℝ)] !![1] !![1] !![1] !![(5 : ℝ)] hP5 hQ1 hQ1 hdec5 t).2.2.2.2.2.1
