import OMAStatements.S_mo_312794
-- Credit: @LordMike. Shortened from the proof by @Air-crypto.
import Mathlib
open Matrix


-- Solve A P + P Aᵀ = -1 with P positive definite (Cayley transform B = (1-A)⁻¹(1+A) has spectral radius < 1, and
-- P = ∑ B^k M (Bᵀ)^k with M = 2 (1-A)⁻¹ (1-A)⁻ᵀ). Diagonalise P = Q D Qᵀ: then S = Qᵀ A Q satisfies S D + D Sᵀ = -1,
-- so S_ii < 0 and the off-diagonal part of S D is skew-symmetric.

namespace OMA.MO312794

open Matrix Filter Topology
open scoped Norms.Frobenius

variable {n : ℕ}

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

noncomputable def toC (A : Mat n) : Matrix (Fin n) (Fin n) ℂ := A.map (algebraMap ℝ ℂ)

lemma toC_mul (A B : Mat n) : toC (A * B) = toC A * toC B := by
  unfold toC; rw [Matrix.map_mul]

lemma toC_one : toC (1 : Mat n) = 1 := by
  unfold toC; exact Matrix.map_one _ (map_zero _) (map_one _)

lemma toC_pow (A : Mat n) (k : ℕ) : toC (A ^ k) = toC A ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, toC_one]
  | succ k ih => rw [pow_succ, pow_succ, toC_mul, ih]

lemma norm_toC (A : Mat n) : ‖toC A‖ = ‖A‖ := by
  unfold toC
  exact frobenius_norm_map_eq A (algebraMap ℝ ℂ) fun a => by simp

/-- eigenvectors -/
lemma exists_eig {A : Matrix (Fin n) (Fin n) ℂ} {μ : ℂ} (h : μ ∈ spectrum ℂ A) :
    ∃ v, v ≠ 0 ∧ A *ᵥ v = μ • v := by
  rw [← spectrum_toLin'] at h
  obtain ⟨v, hv⟩ := (Module.End.hasEigenvalue_iff_mem_spectrum.2 h).exists_hasEigenvector
  exact ⟨v, hv.2, by simpa using hv.apply_eq_smul⟩

lemma mem_spec {A : Matrix (Fin n) (Fin n) ℂ} {μ : ℂ} {v : Fin n → ℂ} (hv : v ≠ 0)
    (h : A *ᵥ v = μ • v) : μ ∈ spectrum ℂ A := by
  rw [← spectrum_toLin']
  apply Module.End.hasEigenvalue_iff_mem_spectrum.1
  exact Module.End.hasEigenvalue_of_hasEigenvector (x := v)
    ⟨Module.End.mem_eigenspace_iff.2 (by simpa using h), hv⟩

/-- powers of a matrix with spectral radius `< 1` -/
lemma pow_bound [NeZero n] (B : Mat n) (h : ∀ μ ∈ spectrum ℂ (toC B), ‖μ‖ < 1) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ᶠ k : ℕ in atTop, ‖B ^ k‖ ≤ r ^ k := by
  have : Nonempty (Fin n) := ⟨0⟩
  have : CompleteSpace (Matrix (Fin n) (Fin n) ℂ) := FiniteDimensional.complete ℂ _
  have h1 : spectralRadius ℂ (toC B) < ((1 : NNReal) : ENNReal) :=
    spectrum.spectralRadius_lt_of_forall_lt (toC B) fun z hz => by
      have := h z hz
      exact_mod_cast this
  obtain ⟨r, hr1, hr2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h1
  have hr2' : r < 1 := by exact_mod_cast hr2
  refine ⟨r, r.2, by exact_mod_cast hr2', ?_⟩
  have h2 := spectrum.pow_nnnorm_pow_one_div_tendsto_nhds_spectralRadius (toC B)
  filter_upwards [h2.eventually (gt_mem_nhds hr1), eventually_gt_atTop 0] with k hk hk0
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk0
  have h3 : ((‖toC B ^ k‖₊ : ENNReal) ^ (1 / k : ℝ)) ^ (k : ℝ) ≤ (r : ENNReal) ^ (k : ℝ) :=
    ENNReal.rpow_le_rpow hk.le hk'.le
  rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hk'.ne', ENNReal.rpow_one, ENNReal.rpow_natCast] at h3
  have h4 : ‖toC B ^ k‖₊ ≤ r ^ k := by exact_mod_cast h3
  rw [← norm_toC, toC_pow]
  exact_mod_cast h4

/-- Stein equation -/
lemma stein [NeZero n] (B M : Mat n) (h : ∀ μ ∈ spectrum ℂ (toC B), ‖μ‖ < 1)
    (hM : Mᵀ = M) (hpos : ∀ x, x ≠ 0 → 0 < x ⬝ᵥ (M *ᵥ x)) :
    ∃ P : Mat n, Pᵀ = P ∧ (∀ x, x ≠ 0 → 0 < x ⬝ᵥ (P *ᵥ x)) ∧ P = M + B * P * Bᵀ := by
  obtain ⟨r, hr0, hr1, hr⟩ := pow_bound B h
  have : CompleteSpace (Mat n) := FiniteDimensional.complete ℝ _
  let f : ℕ → Mat n := fun k => B ^ k * M * (B ^ k)ᵀ
  have hf : Summable f := by
    refine Summable.of_norm_bounded_eventually_nat (g := fun k => ‖M‖ * (r ^ 2) ^ k)
      ((summable_geometric_of_lt_one (by positivity) (by nlinarith)).mul_left _) ?_
    filter_upwards [hr] with k hk
    have h0 : 0 ≤ r ^ k := pow_nonneg hr0 k
    calc ‖f k‖ ≤ ‖B ^ k‖ * ‖M‖ * ‖(B ^ k)ᵀ‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ = ‖B ^ k‖ * ‖M‖ * ‖B ^ k‖ := by rw [frobenius_norm_transpose]
      _ ≤ r ^ k * ‖M‖ * r ^ k := by gcongr
      _ = ‖M‖ * (r ^ 2) ^ k := by rw [← pow_mul, mul_comm 2 k, pow_mul]; ring
  have hf0 : f 0 = M := by simp [f]
  have hfs : ∀ k, f (k + 1) = B * f k * Bᵀ := by
    intro k
    simp only [f, pow_succ', transpose_mul]
    noncomm_ring
  have hft : ∀ k, (f k)ᵀ = f k := by
    intro k
    simp only [f, transpose_mul, transpose_transpose, hM, mul_assoc]
  refine ⟨∑' k, f k, ?_, ?_, ?_⟩
  · let T : Mat n →L[ℝ] Mat n := LinearMap.toContinuousLinearMap (transposeLinearEquiv (Fin n) (Fin n) ℝ ℝ).toLinearMap
    have h1 := T.map_tsum hf
    change (∑' k, f k)ᵀ = ∑' k, (f k)ᵀ at h1
    rw [h1]; simp only [hft]
  · intro x hx
    let q : Mat n →ₗ[ℝ] ℝ :=
      { toFun := fun X => x ⬝ᵥ (X *ᵥ x)
        map_add' := fun X Y => by rw [add_mulVec, dotProduct_add]
        map_smul' := fun c X => by rw [smul_mulVec, dotProduct_smul]; rfl }
    let qc : Mat n →L[ℝ] ℝ := LinearMap.toContinuousLinearMap q
    have h1 := qc.map_tsum hf
    change x ⬝ᵥ ((∑' k, f k) *ᵥ x) = ∑' k, x ⬝ᵥ (f k *ᵥ x) at h1
    rw [h1]
    have hs : Summable fun k => x ⬝ᵥ (f k *ᵥ x) := hf.map qc qc.continuous
    have hnn : ∀ k, 0 ≤ x ⬝ᵥ (f k *ᵥ x) := by
      intro k
      have e : x ⬝ᵥ (f k *ᵥ x) = ((B ^ k)ᵀ *ᵥ x) ⬝ᵥ (M *ᵥ ((B ^ k)ᵀ *ᵥ x)) := by
        simp only [f, ← mulVec_mulVec]
        rw [dotProduct_mulVec, ← mulVec_transpose]
      rw [e]
      by_cases hz : (B ^ k)ᵀ *ᵥ x = 0
      · rw [hz]; simp
      · exact (hpos _ hz).le
    calc 0 < x ⬝ᵥ (f 0 *ᵥ x) := by rw [hf0]; exact hpos x hx
      _ ≤ _ := hs.le_tsum 0 fun k _ => hnn k
  · let T : Mat n →ₗ[ℝ] Mat n :=
      { toFun := fun X => B * X * Bᵀ
        map_add' := fun X Y => by rw [mul_add, add_mul]
        map_smul' := fun c X => by rw [Matrix.mul_smul, smul_mul]; rfl }
    have h1 := (LinearMap.toContinuousLinearMap T).map_tsum hf
    change B * (∑' k, f k) * Bᵀ = ∑' k, B * f k * Bᵀ at h1
    rw [h1]
    refine (hf.tsum_eq_zero_add).trans ?_
    rw [hf0]
    simp only [hfs]

/-- Lyapunov equation -/
lemma lyapunov [NeZero n] (A : Mat n) (hA : ∀ μ ∈ spectrum ℂ (toC A), μ.re < 0) :
    ∃ P : Mat n, Pᵀ = P ∧ (∀ x, x ≠ 0 → 0 < x ⬝ᵥ (P *ᵥ x)) ∧ A * P + P * Aᵀ = -1 := by
  let N : Mat n := 1 - A
  have hdet : IsUnit N.det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    have h1 : (toC N).det = 0 := by
      have := RingHom.map_det (algebraMap ℝ ℂ) N
      rw [h0, map_zero] at this
      exact this.symm
    obtain ⟨v, hv, hv0⟩ := exists_mulVec_eq_zero_iff.2 h1
    have e : toC N = 1 - toC A := by
      ext i j; simp [toC, N, one_apply, apply_ite]
    rw [e, sub_mulVec, one_mulVec, sub_eq_zero] at hv0
    have := hA 1 (mem_spec hv (by rw [one_smul]; exact hv0.symm))
    norm_num at this
  have hN1 : N * N⁻¹ = 1 := mul_nonsing_inv N hdet
  have hN2 : N⁻¹ * N = 1 := nonsing_inv_mul N hdet
  let B : Mat n := N⁻¹ * (1 + A)
  have hNB : N * B = 1 + A := by simp only [B]; rw [← mul_assoc, hN1, one_mul]
  have hB : ∀ μ ∈ spectrum ℂ (toC B), ‖μ‖ < 1 := by
    intro ν hν
    obtain ⟨v, hv, hBv⟩ := exists_eig hν
    have e1 : toC N * toC B = toC (1 + A) := by rw [← toC_mul, hNB]
    have eN : toC N = 1 - toC A := by
      ext i j; simp [toC, N, one_apply, apply_ite]
    have eA : toC (1 + A) = 1 + toC A := by
      ext i j; simp [toC, one_apply, apply_ite]
    have e2 : (1 + toC A) *ᵥ v = ν • ((1 - toC A) *ᵥ v) := by
      rw [← eA, ← e1, ← mulVec_mulVec, hBv, mulVec_smul, eN]
    rw [add_mulVec, sub_mulVec, one_mulVec] at e2
    set w := toC A *ᵥ v with hw
    have e3 : (1 + ν) • w = (ν - 1) • v := by
      ext i
      have := congrFun e2 i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at this ⊢
      linear_combination this
    have hne : 1 + ν ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at e3
      have h2 : ν - 1 ≠ 0 := by
        have : ν = -1 := by linear_combination h0
        rw [this]; norm_num
      exact hv ((smul_eq_zero.1 e3.symm).resolve_left h2)
    have hμ := hA ((ν - 1) / (1 + ν)) (mem_spec hv (by
      rw [← hw, div_eq_inv_mul, mul_smul, ← e3, smul_smul, inv_mul_cancel₀ hne, one_smul]))
    rw [Complex.div_re, ← add_div] at hμ
    have hns : 0 < Complex.normSq (1 + ν) := Complex.normSq_pos.2 hne
    have h4 := (div_neg_iff.1 hμ)
    have h5 : (ν - 1).re * (1 + ν).re + (ν - 1).im * (1 + ν).im < 0 := by
      rcases h4 with ⟨_, h⟩ | ⟨h, _⟩
      · linarith
      · exact h
    simp at h5
    have h6 : ‖ν‖ ^ 2 < 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      nlinarith
    nlinarith [norm_nonneg ν]
  let M : Mat n := (2 : ℝ) • (N⁻¹ * (N⁻¹)ᵀ)
  have hMt : Mᵀ = M := by simp [M, transpose_smul, transpose_mul]
  have hMp : ∀ x, x ≠ 0 → 0 < x ⬝ᵥ (M *ᵥ x) := by
    intro x hx
    have e : x ⬝ᵥ (M *ᵥ x) = 2 * (((N⁻¹)ᵀ *ᵥ x) ⬝ᵥ ((N⁻¹)ᵀ *ᵥ x)) := by
      simp only [M]
      rw [smul_mulVec, dotProduct_smul, ← mulVec_mulVec, dotProduct_mulVec,
        ← mulVec_transpose, smul_eq_mul]
    rw [e]
    have hy : (N⁻¹)ᵀ *ᵥ x ≠ 0 := by
      intro h0
      apply hx
      have : Nᵀ *ᵥ ((N⁻¹)ᵀ *ᵥ x) = x := by
        rw [mulVec_mulVec, ← transpose_mul, hN2, transpose_one, one_mulVec]
      rw [← this, h0, mulVec_zero]
    have h1 : 0 ≤ ((N⁻¹)ᵀ *ᵥ x) ⬝ᵥ ((N⁻¹)ᵀ *ᵥ x) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have h2 : ((N⁻¹)ᵀ *ᵥ x) ⬝ᵥ ((N⁻¹)ᵀ *ᵥ x) ≠ 0 := fun h => hy (dotProduct_self_eq_zero.1 h)
    have : 0 < ((N⁻¹)ᵀ *ᵥ x) ⬝ᵥ ((N⁻¹)ᵀ *ᵥ x) := lt_of_le_of_ne h1 h2.symm
    linarith
  obtain ⟨P, hPt, hPp, hP⟩ := stein B M hB hMt hMp
  refine ⟨P, hPt, hPp, ?_⟩
  have e1 : N * P * Nᵀ = (2 : ℝ) • (1 : Mat n) + (1 + A) * P * (1 + A)ᵀ := by
    conv_lhs => rw [hP]
    have e2 : N * M * Nᵀ = (2 : ℝ) • (1 : Mat n) := by
      simp only [M]
      rw [Matrix.mul_smul, smul_mul, ← mul_assoc, hN1, one_mul,
        ← transpose_mul, hN1, transpose_one]
    have e5 : N * (B * P * Bᵀ) * Nᵀ = (1 + A) * P * (1 + A)ᵀ := by
      calc _ = (N * B) * P * (N * B)ᵀ := by simp only [transpose_mul, mul_assoc]
        _ = _ := by rw [hNB]
    rw [mul_add, add_mul, e2, e5]
  have e3 : N * P * Nᵀ = P - A * P - P * Aᵀ + A * P * Aᵀ := by
    simp only [N, transpose_sub, transpose_one]; noncomm_ring
  have e4 : (1 + A) * P * (1 + A)ᵀ = P + A * P + P * Aᵀ + A * P * Aᵀ := by
    simp only [transpose_add, transpose_one]; noncomm_ring
  rw [e3, e4] at e1
  ext i j
  have := congrFun (congrFun e1 i) j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul] at this ⊢
  linarith

end OMA.MO312794

open Matrix OMA.MO312794 in
theorem OMA.solution : type_of% @OMA.S_mo_312794.main := by
  intro n A hA
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨1, fun _ => 1, by simp, fun i => i.elim0, fun i => i.elim0, by ext i; exact i.elim0⟩
  have : NeZero n := ⟨by omega⟩
  obtain ⟨P, hPt, hPp, hP⟩ := lyapunov A hA
  have hPd : P.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos (by simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hPt) fun x hx => ?_
    simpa using hPp x hx
  let U : Matrix (Fin n) (Fin n) ℝ := (hPd.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  let d : Fin n → ℝ := hPd.1.eigenvalues
  have hU1 : Uᵀ * U = 1 := by
    have := UnitaryGroup.star_mul_self hPd.1.eigenvectorUnitary
    simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using this
  have hU2 : U * Uᵀ = 1 := mul_eq_one_comm.1 hU1
  have hD : Uᵀ * P * U = diagonal d := by
    have h := hPd.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    have h' : P = U * diagonal d * Uᵀ := by
      simpa [U, d, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, Function.comp_def] using h
    calc Uᵀ * P * U = Uᵀ * (U * diagonal d * Uᵀ) * U := by rw [← h']
      _ = (Uᵀ * U) * diagonal d * (Uᵀ * U) := by simp only [mul_assoc]
      _ = _ := by rw [hU1, one_mul, mul_one]
  set S := Uᵀ * A * U with hS
  have hSD : S * diagonal d + diagonal d * Sᵀ = -1 := by
    rw [← hD, hS]
    have e1 : Uᵀ * A * U * (Uᵀ * P * U) = Uᵀ * (A * P) * U := by
      calc _ = Uᵀ * A * (U * Uᵀ) * P * U := by simp only [mul_assoc]
        _ = _ := by rw [hU2]; simp only [mul_assoc, one_mul]
    have e2 : Uᵀ * P * U * (Uᵀ * A * U)ᵀ = Uᵀ * (P * Aᵀ) * U := by
      calc _ = Uᵀ * P * (U * Uᵀ) * Aᵀ * U := by
            simp only [transpose_mul, transpose_transpose, mul_assoc]
        _ = _ := by rw [hU2]; simp only [mul_assoc, one_mul]
    rw [e1, e2, ← add_mul, ← mul_add, hP]
    simp [hU1]
  have hd : ∀ i, 0 < d i := hPd.eigenvalues_pos
  have hent : ∀ i j, S i j * d j + d i * S j i = if i = j then -1 else 0 := by
    intro i j
    have := congrFun (congrFun hSD i) j
    simp only [Matrix.add_apply, mul_diagonal, diagonal_mul, transpose_apply,
      Matrix.neg_apply, one_apply] at this
    rw [this]; split_ifs <;> simp
  refine ⟨U, d, hU1, hd, fun i => ?_, ?_⟩
  · have := hent i i
    rw [if_pos rfl] at this
    have := hd i
    nlinarith
  · ext i j
    simp only [transpose_apply, mul_diagonal, Matrix.sub_apply, Matrix.neg_apply,
      diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp
    · have := hent i j
      rw [if_neg hij] at this
      rw [if_neg hij, if_neg (Ne.symm hij)]
      linarith
