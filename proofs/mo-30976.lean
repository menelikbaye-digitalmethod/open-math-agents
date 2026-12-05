import OMAStatements.S_mo_30976

namespace OMA.P_mo_30976

open Matrix OMA.S_mo_30976

private noncomputable def alpha (n : ℕ) : ℝ :=
  (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)

private noncomputable def beta (n : ℕ) : ℝ :=
  (n : ℝ) ^ 2 / ((n : ℝ) + 1) ^ 2

private lemma alpha_pos {n : ℕ} (hn : 2 ≤ n) : 0 < alpha n := by
  have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  unfold alpha
  apply div_pos <;> nlinarith

private lemma beta_pos {n : ℕ} (hn : 2 ≤ n) : 0 < beta n := by
  have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  unfold beta
  apply div_pos <;> nlinarith

private lemma beta_le_alpha {n : ℕ} (hn : 2 ≤ n) : beta n ≤ alpha n := by
  have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  unfold alpha beta
  have h1 : (0 : ℝ) < (n : ℝ) ^ 2 - 1 := by nlinarith
  have h2 : (0 : ℝ) < ((n : ℝ) + 1) ^ 2 := by nlinarith
  rw [div_le_div_iff₀ h2 h1]
  nlinarith

private lemma alpha_mul_one_sub {n : ℕ} (hn : 2 ≤ n) :
    alpha n * (1 - 2 / ((n : ℝ) + 1)) = beta n := by
  have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  unfold alpha beta
  have h1 : (n : ℝ) + 1 ≠ 0 := by linarith
  have h2 : (n : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  field_simp [h1, h2]
  ring

private lemma alpha_div_beta {n : ℕ} (hn : 2 ≤ n) :
    alpha n / beta n = ((n : ℝ) + 1) / ((n : ℝ) - 1) := by
  have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  unfold alpha beta
  have h0 : (n : ℝ) ≠ 0 := by linarith
  have h1 : (n : ℝ) + 1 ≠ 0 := by linarith
  have h2 : (n : ℝ) - 1 ≠ 0 := by linarith
  have h3 : (n : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  field_simp [h0, h1, h2, h3]
  ring

private lemma dotProduct_self_pos {n : ℕ} {v : Fin n → ℝ} (hv : v ≠ 0) :
    0 < v ⬝ᵥ v := by
  have ⟨i, hi⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.mp hv
  have hle : v i * v i ≤ ∑ j : Fin n, v j * v j :=
    Finset.single_le_sum (fun j _ => mul_self_nonneg (v j)) (Finset.mem_univ i)
  have hpos : 0 < v i * v i := mul_self_pos.mpr hi
  exact lt_of_lt_of_le hpos hle

private lemma mulVec_vecMulVec_eq {n : ℕ} (a y : Fin n → ℝ) :
    vecMulVec a a *ᵥ y = (a ⬝ᵥ y) • a := by
  ext i
  simp [mulVec, dotProduct, vecMulVec, Finset.mul_sum, mul_left_comm, mul_comm]

private lemma vecMulVec_mul_self {n : ℕ} (a : Fin n → ℝ) :
    vecMulVec a a * vecMulVec a a = (a ⬝ᵥ a) • vecMulVec a a := by
  ext i j
  simp [Matrix.mul_apply, vecMulVec, dotProduct, Finset.mul_sum, mul_left_comm, mul_comm]

private lemma mem_spectrum_iff_exists_eigenvector {n : ℕ}
    (S : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ) :
    μ ∈ spectrum ℝ S ↔ ∃ v : Fin n → ℝ, v ≠ 0 ∧ S *ᵥ v = μ • v := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    ← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨v, hv, hMv⟩
    refine ⟨v, hv, ?_⟩
    rw [Algebra.algebraMap_eq_smul_one, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, sub_eq_zero] at hMv
    exact hMv.symm
  · rintro ⟨v, hv, hSv⟩
    refine ⟨v, hv, ?_⟩
    rw [Algebra.algebraMap_eq_smul_one, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, hSv, sub_self]

private lemma isHermitian_transpose_eq {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.IsHermitian) : Sᵀ = S := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hS.eq

private lemma dotProduct_mulVec_comm {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : Sᵀ = S) (x y : Fin n → ℝ) :
    x ⬝ᵥ (S *ᵥ y) = y ⬝ᵥ (S *ᵥ x) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hS, dotProduct_comm]

private lemma spectrum_eq_range_eigenvalues {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.IsHermitian) :
    spectrum ℝ S = Set.range hS.eigenvalues := by
  let U : Matrix (Fin n) (Fin n) ℝ := (hS.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hspec : S = U * diagonal hS.eigenvalues * Uᵀ := by
    have h := hS.spectral_theorem
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      Function.comp_def] using h
  have hUtU : Uᵀ * U = 1 := by
    have h := Unitary.coe_star_mul_self hS.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hUUt : U * Uᵀ = 1 := by
    have h := Unitary.coe_mul_star_self hS.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  ext μ
  rw [mem_spectrum_iff_exists_eigenvector]
  constructor
  · rintro ⟨v, hv, hSv⟩
    let y : Fin n → ℝ := Uᵀ *ᵥ v
    have hy : y ≠ 0 := by
      intro hy0
      apply hv
      have : U *ᵥ y = 0 := by simp [hy0]
      rwa [Matrix.mulVec_mulVec, hUUt, Matrix.one_mulVec] at this
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    have hdiag : diagonal hS.eigenvalues *ᵥ y = μ • y := by
      have h1 : Uᵀ *ᵥ (S *ᵥ v) = Uᵀ *ᵥ (μ • v) := congrArg (Uᵀ *ᵥ ·) hSv
      rw [hspec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hUtU,
        Matrix.one_mul, ← Matrix.mulVec_mulVec, Matrix.mulVec_smul] at h1
      exact h1
    have hi_eq := congrFun hdiag i
    simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hi_eq
    exact ⟨i, mul_right_cancel₀ hi hi_eq⟩
  · rintro ⟨i, rfl⟩
    let v : Fin n → ℝ := U *ᵥ Pi.single i (1 : ℝ)
    refine ⟨v, ?_, ?_⟩
    · intro hv0
      have h1 : Uᵀ *ᵥ v = 0 := by simp [hv0]
      rw [Matrix.mulVec_mulVec, hUtU, Matrix.one_mulVec] at h1
      have h2 := congrFun h1 i
      simp at h2
    · conv_lhs => rw [hspec]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      dsimp only [v]
      have hUtUv : Uᵀ *ᵥ (U *ᵥ Pi.single i (1 : ℝ)) = Pi.single i (1 : ℝ) := by
        rw [Matrix.mulVec_mulVec, hUtU, Matrix.one_mulVec]
      rw [hUtUv]
      have hd : diagonal hS.eigenvalues *ᵥ Pi.single i (1 : ℝ) =
          hS.eigenvalues i • Pi.single i (1 : ℝ) := by
        ext j
        by_cases hji : j = i
        · subst hji; simp [Matrix.mulVec_diagonal]
        · simp [Matrix.mulVec_diagonal, Pi.single_eq_of_ne hji]
      rw [hd, Matrix.mulVec_smul]

private lemma posDef_dotProduct_pos {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) {x : Fin n → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ (S *ᵥ x) := by
  have h := (Matrix.posDef_iff_dotProduct_mulVec.mp hS).2 hx
  simpa using h

private lemma spectral_bounds {n : ℕ} (hn : 2 ≤ n) {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) :
    (spectrum ℝ S).Nonempty ∧ (spectrum ℝ S).Finite ∧
    0 < sInf (spectrum ℝ S) ∧
    (∀ x : Fin n → ℝ,
      sInf (spectrum ℝ S) * (x ⬝ᵥ x) ≤ x ⬝ᵥ (S *ᵥ x) ∧
      x ⬝ᵥ (S *ᵥ x) ≤ sSup (spectrum ℝ S) * (x ⬝ᵥ x)) := by
  have hH : S.IsHermitian := hS.isHermitian
  have hspec_eq : spectrum ℝ S = Set.range hH.eigenvalues := spectrum_eq_range_eigenvalues hH
  have hne : (spectrum ℝ S).Nonempty := by
    rw [hspec_eq]
    exact ⟨hH.eigenvalues ⟨0, by omega⟩, ⟨0, by omega⟩, rfl⟩
  have hfin : (spectrum ℝ S).Finite := by
    rw [hspec_eq]
    exact Set.finite_range _
  have hinf_mem : sInf (spectrum ℝ S) ∈ spectrum ℝ S :=
    hfin.isClosed.csInf_mem hne hfin.bddBelow
  have hinf_pos : 0 < sInf (spectrum ℝ S) := by
    obtain ⟨v, hv, hSv⟩ := (mem_spectrum_iff_exists_eigenvector S _).mp hinf_mem
    have hvpos : 0 < v ⬝ᵥ v := dotProduct_self_pos hv
    have hpos : 0 < v ⬝ᵥ (S *ᵥ v) := posDef_dotProduct_pos hS hv
    rw [hSv, dotProduct_smul, smul_eq_mul] at hpos
    exact pos_of_mul_pos_left hpos hvpos.le
  refine ⟨hne, hfin, hinf_pos, ?_⟩
  let U : Matrix (Fin n) (Fin n) ℝ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hspec : S = U * diagonal hH.eigenvalues * Uᵀ := by
    have h := hH.spectral_theorem
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      Function.comp_def] using h
  have hUUt : U * Uᵀ = 1 := by
    have h := Unitary.coe_mul_star_self hH.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  intro x
  let y : Fin n → ℝ := Uᵀ *ᵥ x
  have hyy : y ⬝ᵥ y = x ⬝ᵥ x := by
    dsimp only [y]
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
      Matrix.mulVec_mulVec, hUUt, Matrix.one_mulVec]
  have hquad : x ⬝ᵥ (S *ᵥ x) = ∑ i : Fin n, hH.eigenvalues i * (y i * y i) := by
    conv_lhs => rw [hspec]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose]
    change y ⬝ᵥ (diagonal hH.eigenvalues *ᵥ y) = _
    simp [dotProduct, Matrix.mulVec_diagonal, mul_left_comm]
  have hlow : ∀ i : Fin n, sInf (spectrum ℝ S) ≤ hH.eigenvalues i := fun i =>
    csInf_le hfin.bddBelow (by rw [hspec_eq]; exact ⟨i, rfl⟩)
  have hhigh : ∀ i : Fin n, hH.eigenvalues i ≤ sSup (spectrum ℝ S) := fun i =>
    le_csSup hfin.bddAbove (by rw [hspec_eq]; exact ⟨i, rfl⟩)
  constructor
  · rw [← hyy, hquad, dotProduct, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (hlow i) (mul_self_nonneg (y i))
  · rw [← hyy, hquad, dotProduct, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (hhigh i) (mul_self_nonneg (y i))

private lemma posDef_cauchy_schwarz {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) {a : Fin n → ℝ} (ha : a ≠ 0) (x : Fin n → ℝ) :
    (x ⬝ᵥ (S *ᵥ a)) ^ 2 ≤ (x ⬝ᵥ (S *ᵥ x)) * (a ⬝ᵥ (S *ᵥ a)) := by
  have hsym : Sᵀ = S := isHermitian_transpose_eq hS.isHermitian
  have haSa : 0 < a ⬝ᵥ (S *ᵥ a) := posDef_dotProduct_pos hS ha
  let t : ℝ := (x ⬝ᵥ (S *ᵥ a)) / (a ⬝ᵥ (S *ᵥ a))
  have hnonneg : 0 ≤ (x - t • a) ⬝ᵥ (S *ᵥ (x - t • a)) := by
    rcases eq_or_ne (x - t • a) 0 with h0 | hne
    · simp [h0]
    · exact (posDef_dotProduct_pos hS hne).le
  have hexp : (x - t • a) ⬝ᵥ (S *ᵥ (x - t • a)) =
      x ⬝ᵥ (S *ᵥ x) - 2 * t * (x ⬝ᵥ (S *ᵥ a)) + t ^ 2 * (a ⬝ᵥ (S *ᵥ a)) := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul,
      dotProduct_mulVec_comm hsym a x]
    simp only [smul_eq_mul]
    ring
  rw [hexp] at hnonneg
  have hmul : 0 ≤ (x ⬝ᵥ (S *ᵥ x) - 2 * t * (x ⬝ᵥ (S *ᵥ a)) + t ^ 2 * (a ⬝ᵥ (S *ᵥ a))) *
      (a ⬝ᵥ (S *ᵥ a)) := mul_nonneg hnonneg haSa.le
  have halg : (x ⬝ᵥ (S *ᵥ x) - 2 * t * (x ⬝ᵥ (S *ᵥ a)) + t ^ 2 * (a ⬝ᵥ (S *ᵥ a))) *
      (a ⬝ᵥ (S *ᵥ a)) = (x ⬝ᵥ (S *ᵥ x)) * (a ⬝ᵥ (S *ᵥ a)) - (x ⬝ᵥ (S *ᵥ a)) ^ 2 := by
    dsimp only [t]
    field_simp [haSa.ne']
    ring
  linarith

private lemma cutUpdate_quad_bounds {n : ℕ} (hn : 2 ≤ n) {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) {a : Fin n → ℝ} (ha : a ≠ 0) (x : Fin n → ℝ) :
    beta n * (x ⬝ᵥ (S *ᵥ x)) ≤ x ⬝ᵥ (cutUpdate S a *ᵥ x) ∧
    x ⬝ᵥ (cutUpdate S a *ᵥ x) ≤ alpha n * (x ⬝ᵥ (S *ᵥ x)) := by
  have hsym : Sᵀ = S := isHermitian_transpose_eq hS.isHermitian
  have haSa : 0 < a ⬝ᵥ (S *ᵥ a) := posDef_dotProduct_pos hS ha
  have hα : 0 < alpha n := alpha_pos hn
  have h2n : 0 ≤ 2 / ((n : ℝ) + 1) := by positivity
  have hrank : x ⬝ᵥ ((S * vecMulVec a a * S) *ᵥ x) = (x ⬝ᵥ (S *ᵥ a)) ^ 2 := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, mulVec_vecMulVec_eq, Matrix.mulVec_smul,
      dotProduct_smul, smul_eq_mul, dotProduct_mulVec_comm hsym a x, sq]
  have hq : x ⬝ᵥ (cutUpdate S a *ᵥ x) =
      alpha n * (x ⬝ᵥ (S *ᵥ x) -
        (2 / ((n : ℝ) + 1)) * ((x ⬝ᵥ (S *ᵥ a)) ^ 2 / (a ⬝ᵥ (S *ᵥ a)))) := by
    unfold cutUpdate alpha
    rw [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_smul,
      dotProduct_sub, dotProduct_smul, hrank]
    simp only [smul_eq_mul]
    ring
  have hcs : (x ⬝ᵥ (S *ᵥ a)) ^ 2 / (a ⬝ᵥ (S *ᵥ a)) ≤ x ⬝ᵥ (S *ᵥ x) :=
    (div_le_iff₀ haSa).mpr (posDef_cauchy_schwarz hS ha x)
  have hsq_nonneg : 0 ≤ (x ⬝ᵥ (S *ᵥ a)) ^ 2 / (a ⬝ᵥ (S *ᵥ a)) :=
    div_nonneg (sq_nonneg _) haSa.le
  rw [hq]
  constructor
  · have h1 : (1 - 2 / ((n : ℝ) + 1)) * (x ⬝ᵥ (S *ᵥ x)) ≤
        x ⬝ᵥ (S *ᵥ x) - (2 / ((n : ℝ) + 1)) * ((x ⬝ᵥ (S *ᵥ a)) ^ 2 / (a ⬝ᵥ (S *ᵥ a))) := by
      nlinarith
    have h2 : alpha n * ((1 - 2 / ((n : ℝ) + 1)) * (x ⬝ᵥ (S *ᵥ x))) ≤
        alpha n * (x ⬝ᵥ (S *ᵥ x) -
          (2 / ((n : ℝ) + 1)) * ((x ⬝ᵥ (S *ᵥ a)) ^ 2 / (a ⬝ᵥ (S *ᵥ a)))) :=
      mul_le_mul_of_nonneg_left h1 hα.le
    rw [← mul_assoc, alpha_mul_one_sub hn] at h2
    exact h2
  · have h1 : x ⬝ᵥ (S *ᵥ x) - (2 / ((n : ℝ) + 1)) * ((x ⬝ᵥ (S *ᵥ a)) ^ 2 / (a ⬝ᵥ (S *ᵥ a))) ≤
        x ⬝ᵥ (S *ᵥ x) := by nlinarith
    exact mul_le_mul_of_nonneg_left h1 hα.le

private lemma cutUpdate_posDef {n : ℕ} (hn : 2 ≤ n) {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) {a : Fin n → ℝ} (ha : a ≠ 0) :
    (cutUpdate S a).PosDef := by
  have hsym : Sᵀ = S := isHermitian_transpose_eq hS.isHermitian
  have hH : (cutUpdate S a).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    unfold cutUpdate
    simp [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_mul,
      Matrix.transpose_vecMulVec, hsym, Matrix.mul_assoc]
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hH, fun {x} hx => ?_⟩
  have hpos : 0 < x ⬝ᵥ (S *ᵥ x) := posDef_dotProduct_pos hS hx
  have hlow := (cutUpdate_quad_bounds hn hS ha x).1
  simpa using lt_of_lt_of_le (mul_pos (beta_pos hn) hpos) hlow

private lemma condNum_cutUpdate_le {n : ℕ} (hn : 2 ≤ n) {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) {a : Fin n → ℝ} (ha : a ≠ 0) :
    condNum (cutUpdate S a) ≤ (((n : ℝ) + 1) / ((n : ℝ) - 1)) * condNum S := by
  have hS' : (cutUpdate S a).PosDef := cutUpdate_posDef hn hS ha
  obtain ⟨_, _, hinf_pos, hray⟩ := spectral_bounds hn hS
  obtain ⟨hne', _, hinf'_pos, _⟩ := spectral_bounds hn hS'
  have hmem_bounds : ∀ μ ∈ spectrum ℝ (cutUpdate S a),
      beta n * sInf (spectrum ℝ S) ≤ μ ∧ μ ≤ alpha n * sSup (spectrum ℝ S) := by
    intro μ hμ
    obtain ⟨v, hv, hMv⟩ := (mem_spectrum_iff_exists_eigenvector _ _).mp hμ
    have hvpos : 0 < v ⬝ᵥ v := dotProduct_self_pos hv
    have hq := cutUpdate_quad_bounds hn hS ha v
    have hr := hray v
    have hMv_dot : v ⬝ᵥ (cutUpdate S a *ᵥ v) = μ * (v ⬝ᵥ v) := by
      rw [hMv, dotProduct_smul, smul_eq_mul]
    rw [hMv_dot] at hq
    constructor
    · have h1 : beta n * sInf (spectrum ℝ S) * (v ⬝ᵥ v) ≤ μ * (v ⬝ᵥ v) := by
        have := mul_le_mul_of_nonneg_left hr.1 (beta_pos hn).le
        linarith
      exact le_of_mul_le_mul_right h1 hvpos
    · have h1 : μ * (v ⬝ᵥ v) ≤ alpha n * sSup (spectrum ℝ S) * (v ⬝ᵥ v) := by
        have := mul_le_mul_of_nonneg_left hr.2 (alpha_pos hn).le
        linarith
      exact le_of_mul_le_mul_right h1 hvpos
  have hsup_le : sSup (spectrum ℝ (cutUpdate S a)) ≤ alpha n * sSup (spectrum ℝ S) :=
    csSup_le hne' fun μ hμ => (hmem_bounds μ hμ).2
  have hinf_ge : beta n * sInf (spectrum ℝ S) ≤ sInf (spectrum ℝ (cutUpdate S a)) :=
    le_csInf hne' fun μ hμ => (hmem_bounds μ hμ).1
  have hsup_nonneg : 0 ≤ alpha n * sSup (spectrum ℝ S) := by
    have hle : sInf (spectrum ℝ (cutUpdate S a)) ≤ alpha n * sSup (spectrum ℝ S) := by
      obtain ⟨μ, hμ⟩ := hne'
      exact le_trans (csInf_le (spectral_bounds hn hS').2.1.bddBelow hμ) (hmem_bounds μ hμ).2
    linarith
  have hden_pos : 0 < beta n * sInf (spectrum ℝ S) := mul_pos (beta_pos hn) hinf_pos
  unfold condNum
  calc
    sSup (spectrum ℝ (cutUpdate S a)) / sInf (spectrum ℝ (cutUpdate S a))
      ≤ (alpha n * sSup (spectrum ℝ S)) / (beta n * sInf (spectrum ℝ S)) :=
        div_le_div₀ hsup_nonneg hsup_le hden_pos hinf_ge
    _ = (alpha n / beta n) * (sSup (spectrum ℝ S) / sInf (spectrum ℝ S)) := by ring
    _ = (((n : ℝ) + 1) / ((n : ℝ) - 1)) * (sSup (spectrum ℝ S) / sInf (spectrum ℝ S)) := by
        rw [alpha_div_beta hn]

private lemma part1 {n : ℕ} (hn : 2 ≤ n) (S₀ : Matrix (Fin n) (Fin n) ℝ) (hS₀ : S₀.PosDef)
    (a : ℕ → Fin n → ℝ) (ha : ∀ k, a k ≠ 0) :
    ∀ k : ℕ, (shape S₀ a k).PosDef ∧
      condNum (shape S₀ a k) ≤ (((n : ℝ) + 1) / ((n : ℝ) - 1)) ^ k * condNum S₀ := by
  have hr_nonneg : 0 ≤ ((n : ℝ) + 1) / ((n : ℝ) - 1) := by
    have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    apply div_nonneg <;> linarith
  intro k
  induction k with
  | zero =>
    exact ⟨hS₀, by simp [shape]⟩
  | succ k ih =>
    refine ⟨cutUpdate_posDef hn ih.1 (ha k), ?_⟩
    calc
      condNum (shape S₀ a (k + 1))
        = condNum (cutUpdate (shape S₀ a k) (a k)) := rfl
      _ ≤ (((n : ℝ) + 1) / ((n : ℝ) - 1)) * condNum (shape S₀ a k) :=
          condNum_cutUpdate_le hn ih.1 (ha k)
      _ ≤ (((n : ℝ) + 1) / ((n : ℝ) - 1)) *
            ((((n : ℝ) + 1) / ((n : ℝ) - 1)) ^ k * condNum S₀) :=
          mul_le_mul_of_nonneg_left ih.2 hr_nonneg
      _ = (((n : ℝ) + 1) / ((n : ℝ) - 1)) ^ (k + 1) * condNum S₀ := by
          rw [pow_succ', mul_assoc]

private lemma part2 {n : ℕ} (hn : 2 ≤ n) (a₀ : Fin n → ℝ) (ha₀ : a₀ ≠ 0) (k : ℕ) :
    condNum (shape 1 (fun _ => a₀) k) = (((n : ℝ) + 1) / ((n : ℝ) - 1)) ^ k := by
  let c₀ : ℝ := a₀ ⬝ᵥ a₀
  have hc₀ : 0 < c₀ := dotProduct_self_pos ha₀
  set P : Matrix (Fin n) (Fin n) ℝ := c₀⁻¹ • vecMulVec a₀ a₀ with hP_def
  have hPa : P *ᵥ a₀ = a₀ := by
    rw [hP_def, Matrix.smul_mulVec, mulVec_vecMulVec_eq, smul_smul, inv_mul_cancel₀ hc₀.ne',
      one_smul]
  have hPP : P * P = P := by
    rw [hP_def, Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul_self, smul_smul, smul_smul]
    congr 1
    change c₀⁻¹ * c₀⁻¹ * c₀ = c₀⁻¹
    field_simp [hc₀.ne']
  have hvv : vecMulVec a₀ a₀ = c₀ • P := by
    rw [hP_def, smul_smul, mul_inv_cancel₀ hc₀.ne', one_smul]
  have h1PP : (1 - P) * P = 0 := by rw [sub_mul, one_mul, hPP, sub_self]
  have hP1P : P * (1 - P) = 0 := by rw [mul_sub, mul_one, hPP, sub_self]
  have hshape : ∀ m : ℕ,
      shape 1 (fun _ => a₀) m = (alpha n ^ m) • (1 - P) + (beta n ^ m) • P := by
    intro m
    induction m with
    | zero =>
      simp [shape]
    | succ m ih =>
      show cutUpdate (shape 1 (fun _ => a₀) m) a₀ = _
      rw [ih]
      set S : Matrix (Fin n) (Fin n) ℝ := (alpha n ^ m) • (1 - P) + (beta n ^ m) • P
      have hSa : S *ᵥ a₀ = (beta n ^ m) • a₀ := by
        simp [S, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec, hPa]
      have haSa : a₀ ⬝ᵥ (S *ᵥ a₀) = beta n ^ m * c₀ := by
        rw [hSa, dotProduct_smul, smul_eq_mul]
      have hSP : S * P = (beta n ^ m) • P := by
        simp [S, add_mul, h1PP, hPP]
      have hPS : P * S = (beta n ^ m) • P := by
        simp [S, mul_add, hP1P, hPP]
      have hSvS : S * vecMulVec a₀ a₀ * S = (c₀ * (beta n ^ m) ^ 2) • P := by
        calc
          S * vecMulVec a₀ a₀ * S = S * (c₀ • P) * S := by rw [hvv]
          _ = c₀ • ((S * P) * S) := by rw [Matrix.mul_smul, Matrix.smul_mul]
          _ = c₀ • ((beta n ^ m • P) * S) := by rw [hSP]
          _ = (c₀ * beta n ^ m) • (P * S) := by rw [Matrix.smul_mul, smul_smul]
          _ = (c₀ * (beta n ^ m) ^ 2) • P := by rw [hPS, smul_smul]; congr 1; ring
      have hβm : beta n ^ m ≠ 0 := pow_ne_zero m (beta_pos hn).ne'
      unfold cutUpdate
      rw [haSa, hSvS, smul_smul]
      have hcoeff : 2 / ((n : ℝ) + 1) / (beta n ^ m * c₀) * (c₀ * (beta n ^ m) ^ 2) =
          (2 / ((n : ℝ) + 1)) * beta n ^ m := by
        field_simp [hβm, hc₀.ne']
      rw [hcoeff]
      change alpha n •
        (((alpha n ^ m) • (1 - P) + (beta n ^ m) • P) -
          ((2 / ((n : ℝ) + 1)) * beta n ^ m) • P) = _
      rw [add_sub_assoc, ← sub_smul, smul_add, smul_smul, smul_smul, pow_succ', pow_succ']
      congr 2
      have hstep : alpha n * (beta n ^ m - 2 / ((n : ℝ) + 1) * beta n ^ m) =
          (alpha n * (1 - 2 / ((n : ℝ) + 1))) * beta n ^ m := by ring
      rw [hstep, alpha_mul_one_sub hn]
  have hSk : shape 1 (fun _ => a₀) k = (alpha n ^ k) • (1 - P) + (beta n ^ k) • P := hshape k
  set S : Matrix (Fin n) (Fin n) ℝ := (alpha n ^ k) • (1 - P) + (beta n ^ k) • P
  have hspec : spectrum ℝ S = {beta n ^ k, alpha n ^ k} := by
    ext μ
    rw [mem_spectrum_iff_exists_eigenvector, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨v, hv, hSv⟩
      by_cases hPv : P *ᵥ v = 0
      · have h1 : S *ᵥ v = (alpha n ^ k) • v := by
          simp [S, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec, hPv]
        rw [h1] at hSv
        have hsub : (alpha n ^ k - μ) • v = 0 := by rw [sub_smul, hSv, sub_self]
        have heq : alpha n ^ k - μ = 0 := (smul_eq_zero.mp hsub).resolve_right hv
        exact Or.inr (by linarith)
      · have hPS : P * S = (beta n ^ k) • P := by
          simp [S, mul_add, hP1P, hPP]
        have h1 : P *ᵥ (S *ᵥ v) = P *ᵥ (μ • v) := congrArg (P *ᵥ ·) hSv
        rw [Matrix.mulVec_mulVec, hPS, Matrix.smul_mulVec, Matrix.mulVec_smul] at h1
        have hsub : (beta n ^ k - μ) • (P *ᵥ v) = 0 := by rw [sub_smul, h1, sub_self]
        have heq : beta n ^ k - μ = 0 := (smul_eq_zero.mp hsub).resolve_right hPv
        exact Or.inl (by linarith)
    · rintro (rfl | rfl)
      · refine ⟨a₀, ha₀, ?_⟩
        simp [S, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec, hPa]
      · let i₀ : Fin n := ⟨0, by omega⟩
        let i₁ : Fin n := ⟨1, by omega⟩
        have hi01 : i₀ ≠ i₁ := by intro h; simp [i₀, i₁] at h
        have ⟨w, hw_ne, haw⟩ : ∃ w : Fin n → ℝ, w ≠ 0 ∧ a₀ ⬝ᵥ w = 0 := by
          by_cases h0 : a₀ i₀ = 0
          · refine ⟨Pi.single i₀ 1, ?_, ?_⟩
            · intro h; have := congrFun h i₀; simp at this
            · simp [dotProduct, Pi.single_apply, h0]
          · refine ⟨a₀ i₁ • Pi.single i₀ (1 : ℝ) - a₀ i₀ • Pi.single i₁ (1 : ℝ), ?_, ?_⟩
            · intro h
              have h1 := congrFun h i₁
              simp [Pi.single_eq_of_ne hi01.symm, h0] at h1
            · rw [dotProduct_sub, dotProduct_smul, dotProduct_smul]
              simp [dotProduct, Pi.single_apply, smul_eq_mul, mul_comm]
        have hPw : P *ᵥ w = 0 := by
          dsimp only [P]
          rw [Matrix.smul_mulVec, mulVec_vecMulVec_eq, haw, zero_smul, smul_zero]
        refine ⟨w, hw_ne, ?_⟩
        simp [S, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec, hPw]
  have hpow_le : beta n ^ k ≤ alpha n ^ k :=
    pow_le_pow_left₀ (beta_pos hn).le (beta_le_alpha hn) k
  rw [hSk]
  unfold condNum
  rw [hspec, csSup_pair, csInf_pair, max_eq_right hpow_le, min_eq_left hpow_le,
    ← div_pow, alpha_div_beta hn]

theorem main_proof : type_of% @OMA.S_mo_30976.main := by
  intro n hn
  refine ⟨?_, ?_⟩
  · intro S₀ hS₀ a ha k
    exact (part1 hn S₀ hS₀ a ha k).2
  · intro a₀ ha₀ k
    exact part2 hn a₀ ha₀ k

end OMA.P_mo_30976

theorem OMA.solution : type_of% @OMA.S_mo_30976.main :=
  OMA.P_mo_30976.main_proof
