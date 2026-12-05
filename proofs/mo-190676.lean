import OMAStatements.S_mo_190676

open scoped Matrix MatrixOrder
open Matrix

namespace OMA_mo_190676

/-! ## Section 1: Basic Matrix PosDef / PosSemidef / Trace Lemmas -/

lemma isHermitian_iff_transpose_eq {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} :
    A.IsHermitian ↔ Aᵀ = A := by
  simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]

lemma posDef_isUnit {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) : IsUnit A :=
  (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hA.det_pos.ne')

lemma posDef_mul_inv_self {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) :
    A * A⁻¹ = 1 :=
  Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp (posDef_isUnit hA))

lemma posDef_inv_mul_self {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) :
    A⁻¹ * A = 1 :=
  Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp (posDef_isUnit hA))

lemma mulVec_dotProduct_eq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (u v : Fin d → ℝ) :
    (A *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (Aᵀ *ᵥ v) := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

lemma cs_matrix_vecs {n d : ℕ} (u w : Fin n → Fin d → ℝ) :
    (∑ i, u i ⬝ᵥ w i) ^ 2 ≤ (∑ i, u i ⬝ᵥ u i) * (∑ i, w i ⬝ᵥ w i) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n × Fin d))
    (fun p => u p.1 p.2) (fun p => w p.1 p.2)
  simpa only [Fintype.sum_prod_type, dotProduct, sq] using hcs

lemma posDef_sqrt {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) :
    (CFC.sqrt A).PosDef := by
  have hps : (CFC.sqrt A).PosSemidef := (CFC.sqrt_nonneg A).posSemidef
  have hsq : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hps.isHermitian, fun x hx => ?_⟩
  have hnn : 0 ≤ star x ⬝ᵥ (CFC.sqrt A *ᵥ x) := hps.dotProduct_mulVec_nonneg x
  rcases eq_or_lt_of_le hnn with heq | hlt
  · exfalso
    have hzero : CFC.sqrt A *ᵥ x = 0 := (hps.dotProduct_mulVec_zero_iff x).mp heq.symm
    have hAx : A *ᵥ x = 0 := by
      rw [← hsq, ← Matrix.mulVec_mulVec, hzero, Matrix.mulVec_zero]
    have hpos : 0 < star x ⬝ᵥ (A *ᵥ x) := hA.dotProduct_mulVec_pos hx
    rw [hAx, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  · exact hlt

lemma posSemidef_trace_mul_nonneg {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace := by
  have hS : (CFC.sqrt A).PosSemidef := (CFC.sqrt_nonneg A).posSemidef
  have hsq : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  have htr : (A * B).trace = ((CFC.sqrt A)ᴴ * B * CFC.sqrt A).trace := by
    rw [hS.isHermitian.eq]
    conv_lhs => rw [← hsq]
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm (CFC.sqrt A)]
  rw [htr]
  exact (hB.conjTranspose_mul_mul_same (CFC.sqrt A)).trace_nonneg

lemma trace_mul_le_of_le {d : ℕ} {A B Y : Matrix (Fin d) (Fin d) ℝ}
    (hAB : A ≤ B) (hY : Y.PosSemidef) : (A * Y).trace ≤ (B * Y).trace := by
  have hsub : (B - A).PosSemidef := hAB
  have hnn : 0 ≤ ((B - A) * Y).trace := posSemidef_trace_mul_nonneg hsub hY
  rw [sub_mul, Matrix.trace_sub] at hnn
  linarith

lemma posDef_conj_by_posDef {d : ℕ} {S Y : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) (hY : Y.PosDef) : (S * Y * S).PosDef := by
  have hsym : Sᴴ = S := hS.isHermitian.eq
  have hmul : S * Y * S = Sᴴ * Y * S := by rw [hsym]
  rw [hmul]
  refine hY.conjTranspose_mul_mul_same ?_
  intro x y hxy
  have h1 : S *ᵥ (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
  have h2 : S⁻¹ *ᵥ (S *ᵥ (x - y)) = 0 := by rw [h1, Matrix.mulVec_zero]
  rw [Matrix.mulVec_mulVec, posDef_inv_mul_self hS, Matrix.one_mulVec] at h2
  exact sub_eq_zero.mp h2

lemma inv_mul_three {d : ℕ} {A B C : Matrix (Fin d) (Fin d) ℝ}
    (hA : IsUnit A) (hB : IsUnit B) (hC : IsUnit C) :
    (A * B * C)⁻¹ = C⁻¹ * B⁻¹ * A⁻¹ := by
  have hAB : IsUnit (A * B) := hA.mul hB
  have hABC : IsUnit (A * B * C) := hAB.mul hC
  have hdetA : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hdetB : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB
  have hdetC : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det C).mp hC
  have hdetABC : IsUnit (A * B * C).det := (Matrix.isUnit_iff_isUnit_det _).mp hABC
  have hmul : (A * B * C) * (C⁻¹ * B⁻¹ * A⁻¹) = 1 := by
    calc (A * B * C) * (C⁻¹ * B⁻¹ * A⁻¹)
        = A * (B * ((C * C⁻¹) * B⁻¹)) * A⁻¹ := by simp only [Matrix.mul_assoc]
      _ = A * (B * (1 * B⁻¹)) * A⁻¹ := by rw [Matrix.mul_nonsing_inv C hdetC]
      _ = A * (B * B⁻¹) * A⁻¹ := by rw [Matrix.one_mul]
      _ = A * 1 * A⁻¹ := by rw [Matrix.mul_nonsing_inv B hdetB]
      _ = A * A⁻¹ := by rw [Matrix.mul_one]
      _ = 1 := Matrix.mul_nonsing_inv A hdetA
  calc (A * B * C)⁻¹
      = (A * B * C)⁻¹ * 1 := (Matrix.mul_one _).symm
    _ = (A * B * C)⁻¹ * ((A * B * C) * (C⁻¹ * B⁻¹ * A⁻¹)) := by rw [hmul]
    _ = ((A * B * C)⁻¹ * (A * B * C)) * (C⁻¹ * B⁻¹ * A⁻¹) := by rw [← Matrix.mul_assoc]
    _ = 1 * (C⁻¹ * B⁻¹ * A⁻¹) := by rw [Matrix.nonsing_inv_mul _ hdetABC]
    _ = C⁻¹ * B⁻¹ * A⁻¹ := Matrix.one_mul _

/-- Reduction of `SatisfiesAHM Λ` via the bijection `Xᵢ = Λᵢ^{1/2} Yᵢ Λᵢ^{1/2}`:
    `SatisfiesAHM Λ` holds iff `tr[(∑ Yᵢ⁻¹)⁻¹] ≤ tr(∑ Λᵢ² Yᵢ)` for all PD `Yᵢ`. -/
lemma satisfiesAHM_iff_reduced {n d : ℕ} (Λ : Fin n → Matrix (Fin d) (Fin d) ℝ)
    (hΛ : ∀ i, (Λ i).PosDef) :
    OMA.S_mo_190676.SatisfiesAHM Λ ↔
      ∀ Y : Fin n → Matrix (Fin d) (Fin d) ℝ,
        (∀ i, (Y i).PosDef) →
        (∑ i, (Y i)⁻¹)⁻¹.trace ≤ (∑ i, Λ i * Λ i * Y i).trace := by
  let S : Fin n → Matrix (Fin d) (Fin d) ℝ := fun i => CFC.sqrt (Λ i)
  have hS_pd : ∀ i, (S i).PosDef := fun i => posDef_sqrt (hΛ i)
  have hS_sq : ∀ i, S i * S i = Λ i := fun i => CFC.sqrt_mul_sqrt_self (Λ i) (hΛ i).posSemidef.nonneg
  have hS_u : ∀ i, IsUnit (S i) := fun i => posDef_isUnit (hS_pd i)
  constructor
  · intro hAHM Y hY
    let X : Fin n → Matrix (Fin d) (Fin d) ℝ := fun i => S i * Y i * S i
    have hX_pd : ∀ i, (X i).PosDef := fun i => posDef_conj_by_posDef (hS_pd i) (hY i)
    have hspec := hAHM X hX_pd
    have htermL : ∀ i, S i * (X i)⁻¹ * S i = (Y i)⁻¹ := fun i => by
      have hinv : (X i)⁻¹ = (S i)⁻¹ * (Y i)⁻¹ * (S i)⁻¹ :=
        inv_mul_three (hS_u i) (posDef_isUnit (hY i)) (hS_u i)
      rw [hinv]
      calc S i * ((S i)⁻¹ * (Y i)⁻¹ * (S i)⁻¹) * S i
          = (S i * (S i)⁻¹) * (Y i)⁻¹ * ((S i)⁻¹ * S i) := by simp only [Matrix.mul_assoc]
        _ = 1 * (Y i)⁻¹ * 1 := by rw [posDef_mul_inv_self (hS_pd i), posDef_inv_mul_self (hS_pd i)]
        _ = (Y i)⁻¹ := by rw [Matrix.one_mul, Matrix.mul_one]
    have htermR : ∀ i, (Λ i * X i).trace = (Λ i * Λ i * Y i).trace := fun i => by
      change (Λ i * (S i * Y i * S i)).trace = (Λ i * Λ i * Y i).trace
      calc (Λ i * (S i * Y i * S i)).trace
          = ((Λ i * S i * Y i) * S i).trace := by simp only [Matrix.mul_assoc]
        _ = (S i * (Λ i * S i * Y i)).trace := Matrix.trace_mul_comm _ _
        _ = ((S i * (S i * S i) * S i) * Y i).trace := by rw [hS_sq i]; simp only [Matrix.mul_assoc]
        _ = (((S i * S i) * (S i * S i)) * Y i).trace := by simp only [Matrix.mul_assoc]
        _ = (Λ i * Λ i * Y i).trace := by rw [hS_sq i]
    have hL : (∑ i, CFC.sqrt (Λ i) * (X i)⁻¹ * CFC.sqrt (Λ i)) = ∑ i, (Y i)⁻¹ :=
      Finset.sum_congr rfl fun i _ => htermL i
    have hR : (∑ i, Λ i * X i).trace = (∑ i, Λ i * Λ i * Y i).trace := by
      rw [Matrix.trace_sum, Matrix.trace_sum]
      exact Finset.sum_congr rfl fun i _ => htermR i
    rwa [hL, hR] at hspec
  · intro hRed X hX
    let Y : Fin n → Matrix (Fin d) (Fin d) ℝ := fun i => (S i)⁻¹ * X i * (S i)⁻¹
    have hY_pd : ∀ i, (Y i).PosDef := fun i => posDef_conj_by_posDef (hS_pd i).inv (hX i)
    have hspec := hRed Y hY_pd
    have hSinv_u : ∀ i, IsUnit (S i)⁻¹ := fun i => posDef_isUnit (hS_pd i).inv
    have htermL : ∀ i, (Y i)⁻¹ = S i * (X i)⁻¹ * S i := fun i => by
      have hinv : (Y i)⁻¹ = ((S i)⁻¹)⁻¹ * (X i)⁻¹ * ((S i)⁻¹)⁻¹ :=
        inv_mul_three (hSinv_u i) (posDef_isUnit (hX i)) (hSinv_u i)
      have hSS : ((S i)⁻¹)⁻¹ = S i :=
        Matrix.nonsing_inv_nonsing_inv (S i) ((Matrix.isUnit_iff_isUnit_det _).mp (hS_u i))
      rw [hinv, hSS]
    have htermR : ∀ i, (Λ i * Λ i * Y i).trace = (Λ i * X i).trace := fun i => by
      change (Λ i * Λ i * ((S i)⁻¹ * X i * (S i)⁻¹)).trace = (Λ i * X i).trace
      calc (Λ i * Λ i * ((S i)⁻¹ * X i * (S i)⁻¹)).trace
          = ((Λ i * Λ i * (S i)⁻¹ * X i) * (S i)⁻¹).trace := by simp only [Matrix.mul_assoc]
        _ = ((S i)⁻¹ * (Λ i * Λ i * (S i)⁻¹ * X i)).trace := Matrix.trace_mul_comm _ _
        _ = (((S i)⁻¹ * (S i * S i) * (S i * S i) * (S i)⁻¹) * X i).trace := by
            rw [hS_sq i]; simp only [Matrix.mul_assoc]
        _ = ((((S i)⁻¹ * S i) * (S i * S i) * (S i * (S i)⁻¹)) * X i).trace := by
            simp only [Matrix.mul_assoc]
        _ = ((1 * Λ i * 1) * X i).trace := by
            rw [posDef_inv_mul_self (hS_pd i), posDef_mul_inv_self (hS_pd i), hS_sq i]
        _ = (Λ i * X i).trace := by rw [Matrix.one_mul, Matrix.mul_one]
    have hL : (∑ i, (Y i)⁻¹) = ∑ i, CFC.sqrt (Λ i) * (X i)⁻¹ * CFC.sqrt (Λ i) :=
      Finset.sum_congr rfl fun i _ => htermL i
    have hR : (∑ i, Λ i * Λ i * Y i).trace = (∑ i, Λ i * X i).trace := by
      rw [Matrix.trace_sum, Matrix.trace_sum]
      exact Finset.sum_congr rfl fun i _ => htermR i
    rwa [hL, hR] at hspec

/-! ## Section 2: Harmonic Mean Variational Inequality -/

/-- Exact harmonic-mean upper bound: for any PD `Y₁, …, Yₙ` (`n > 0`) and any matrices
    `C₁, …, Cₙ` summing to `1`,
    `tr[(∑ Yᵢ⁻¹)⁻¹] ≤ ∑ tr(Cᵢ Cᵢᵀ Yᵢ)`. -/
lemma trace_inv_sum_inv_le {n d : ℕ} (hn : 0 < n)
    (Y : Fin n → Matrix (Fin d) (Fin d) ℝ) (hY : ∀ i, (Y i).PosDef)
    (C : Fin n → Matrix (Fin d) (Fin d) ℝ) (hC : ∑ i, C i = 1) :
    (∑ i, (Y i)⁻¹)⁻¹.trace ≤ ∑ i, (C i * (C i)ᵀ * Y i).trace := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hsum_pd : (∑ i, (Y i)⁻¹).PosDef :=
    Matrix.posDef_sum hne fun i _ => (hY i).inv
  set M := (∑ i, (Y i)⁻¹)⁻¹
  have hM_pd : M.PosDef := hsum_pd.inv
  have hM_sym : Mᵀ = M := isHermitian_iff_transpose_eq.mp hM_pd.isHermitian
  have hM_inv : (∑ i, (Y i)⁻¹) * M = 1 := posDef_mul_inv_self hsum_pd
  -- Step 1: Pointwise quadratic-form inequality `x ⬝ᵥ M *ᵥ x ≤ ∑ i, x ⬝ᵥ (Cᵢᵀ Yᵢ Cᵢ) *ᵥ x`!
  have hquad : ∀ x : Fin d → ℝ,
      x ⬝ᵥ (M *ᵥ x) ≤ ∑ i, x ⬝ᵥ (((C i)ᵀ * Y i * C i) *ᵥ x) := by
    intro x
    by_cases hx : x = 0
    · subst hx; simp
    let S : Fin n → Matrix (Fin d) (Fin d) ℝ := fun i => CFC.sqrt (Y i)
    have hS_pd : ∀ i, (S i).PosDef := fun i => posDef_sqrt (hY i)
    have hS_sym : ∀ i, (S i)ᵀ = S i := fun i => isHermitian_iff_transpose_eq.mp (hS_pd i).isHermitian
    have hSinv_sym : ∀ i, ((S i)⁻¹)ᵀ = (S i)⁻¹ := fun i =>
      isHermitian_iff_transpose_eq.mp (hS_pd i).inv.isHermitian
    have hS_sq : ∀ i, S i * S i = Y i := fun i => CFC.sqrt_mul_sqrt_self (Y i) (hY i).posSemidef.nonneg
    have hSinv_sq : ∀ i, (S i)⁻¹ * (S i)⁻¹ = (Y i)⁻¹ := fun i => by
      have h1 : (S i * S i)⁻¹ = (S i)⁻¹ * (S i)⁻¹ := by
        have hu := posDef_isUnit (hS_pd i)
        have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hu
        have hdet2 := (Matrix.isUnit_iff_isUnit_det _).mp (hu.mul hu)
        have hm : (S i * S i) * ((S i)⁻¹ * (S i)⁻¹) = 1 := by
          calc (S i * S i) * ((S i)⁻¹ * (S i)⁻¹)
              = S i * ((S i * (S i)⁻¹) * (S i)⁻¹) := by simp only [Matrix.mul_assoc]
            _ = S i * (1 * (S i)⁻¹) := by rw [posDef_mul_inv_self (hS_pd i)]
            _ = S i * (S i)⁻¹ := by rw [Matrix.one_mul]
            _ = 1 := posDef_mul_inv_self (hS_pd i)
        calc (S i * S i)⁻¹
            = (S i * S i)⁻¹ * 1 := (Matrix.mul_one _).symm
          _ = (S i * S i)⁻¹ * ((S i * S i) * ((S i)⁻¹ * (S i)⁻¹)) := by rw [hm]
          _ = ((S i * S i)⁻¹ * (S i * S i)) * ((S i)⁻¹ * (S i)⁻¹) := by rw [← Matrix.mul_assoc]
          _ = 1 * ((S i)⁻¹ * (S i)⁻¹) := by rw [Matrix.nonsing_inv_mul _ hdet2]
          _ = (S i)⁻¹ * (S i)⁻¹ := Matrix.one_mul _
      rw [← h1, hS_sq i]
    let u : Fin n → Fin d → ℝ := fun i => S i *ᵥ (C i *ᵥ x)
    let w : Fin n → Fin d → ℝ := fun i => (S i)⁻¹ *ᵥ (M *ᵥ x)
    have hsum_dp : ∀ (f : Fin n → Fin d → ℝ) (v : Fin d → ℝ),
        (∑ i, f i ⬝ᵥ v) = (∑ i, f i) ⬝ᵥ v := fun f v => by
      simp only [dotProduct, Finset.sum_apply, Finset.sum_mul]
      exact Finset.sum_comm
    have hdp_sum : ∀ (v : Fin d → ℝ) (f : Fin n → Fin d → ℝ),
        (∑ i, v ⬝ᵥ f i) = v ⬝ᵥ (∑ i, f i) := fun v f => by
      simp only [dotProduct, Finset.sum_apply, Finset.mul_sum]
      exact Finset.sum_comm
    have huw : ∑ i, u i ⬝ᵥ w i = x ⬝ᵥ (M *ᵥ x) := by
      have hterm : ∀ i, u i ⬝ᵥ w i = (C i *ᵥ x) ⬝ᵥ (M *ᵥ x) := fun i => by
        simp only [u, w]
        rw [mulVec_dotProduct_eq, hS_sym i, Matrix.mulVec_mulVec, posDef_mul_inv_self (hS_pd i),
          Matrix.one_mulVec]
      simp_rw [hterm]
      rw [hsum_dp, ← Matrix.sum_mulVec, hC, Matrix.one_mulVec]
    have huu : ∑ i, u i ⬝ᵥ u i = ∑ i, x ⬝ᵥ (((C i)ᵀ * Y i * C i) *ᵥ x) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [u]
      rw [mulVec_dotProduct_eq, hS_sym i, Matrix.mulVec_mulVec, hS_sq i,
        mulVec_dotProduct_eq, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have hww : ∑ i, w i ⬝ᵥ w i = x ⬝ᵥ (M *ᵥ x) := by
      have hterm : ∀ i, w i ⬝ᵥ w i = (M *ᵥ x) ⬝ᵥ ((Y i)⁻¹ *ᵥ (M *ᵥ x)) := fun i => by
        simp only [w]
        rw [mulVec_dotProduct_eq, hSinv_sym i, Matrix.mulVec_mulVec, hSinv_sq i]
      simp_rw [hterm]
      rw [hdp_sum, ← Matrix.sum_mulVec, Matrix.mulVec_mulVec, hM_inv,
        Matrix.one_mulVec, dotProduct_comm]
    have hcs := cs_matrix_vecs u w
    rw [huw, huu, hww] at hcs
    have hpos : 0 < x ⬝ᵥ (M *ᵥ x) := by
      simpa using hM_pd.dotProduct_mulVec_pos hx
    nlinarith
  -- Step 2: Sum over the standard basis `e_j = Pi.single j 1` to take the trace!
  have htr_diag : ∀ (A : Matrix (Fin d) (Fin d) ℝ),
      A.trace = ∑ j : Fin d, (Pi.single j (1 : ℝ)) ⬝ᵥ (A *ᵥ Pi.single j 1) := by
    intro A
    simp [Matrix.trace, Matrix.diag, Matrix.mulVec_single]
  calc M.trace
      = ∑ j : Fin d, (Pi.single j (1 : ℝ)) ⬝ᵥ (M *ᵥ Pi.single j 1) := htr_diag M
    _ ≤ ∑ j : Fin d, ∑ i : Fin n, (Pi.single j (1 : ℝ)) ⬝ᵥ (((C i)ᵀ * Y i * C i) *ᵥ Pi.single j 1) :=
        Finset.sum_le_sum fun j _ => hquad (Pi.single j 1)
    _ = ∑ i : Fin n, ∑ j : Fin d, (Pi.single j (1 : ℝ)) ⬝ᵥ (((C i)ᵀ * Y i * C i) *ᵥ Pi.single j 1) :=
        Finset.sum_comm
    _ = ∑ i : Fin n, ((C i)ᵀ * Y i * C i).trace := by
        refine Finset.sum_congr rfl fun i _ => (htr_diag _).symm
    _ = ∑ i : Fin n, (C i * (C i)ᵀ * Y i).trace := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.trace_mul_comm ((C i)ᵀ * Y i) (C i), Matrix.mul_assoc]

/-! ## Section 3: Convexity, Closedness, and Hahn-Banach Separation -/

/-- The feasible convex cone-shifted set `K` of tuples of symmetric matrices `A₁, …, Aₙ`
    dominating `Cᵢ Cᵢᵀ` for some `C₁, …, Cₙ` with `∑ Cᵢ = 1`, viewed in `Fin n → Fin d → Fin d → ℝ`
    so standard `Pi` topology and `LocallyConvexSpace` instances apply directly. -/
def feasibleSet (n d : ℕ) : Set (Fin n → Fin d → Fin d → ℝ) :=
  {A | ∃ C : Fin n → Matrix (Fin d) (Fin d) ℝ,
    (∑ i, C i = 1) ∧ ∀ i, (Matrix.of (A i)).IsHermitian ∧ C i * (C i)ᵀ ≤ Matrix.of (A i)}

lemma feasibleSet_convex (n d : ℕ) : Convex ℝ (feasibleSet n d) := by
  rintro A ⟨CA, hCA_sum, hCA⟩ B ⟨CB, hCB_sum, hCB⟩ a b ha hb hab
  refine ⟨fun i => a • CA i + b • CB i, ?_, fun i => ?_⟩
  · simp_rw [Finset.sum_add_distrib, ← Finset.smul_sum, hCA_sum, hCB_sum, ← add_smul, hab, one_smul]
  · have hM_eq : Matrix.of ((a • A + b • B) i) = a • Matrix.of (A i) + b • Matrix.of (B i) := rfl
    rw [hM_eq]
    refine ⟨?_, ?_⟩
    · rw [isHermitian_iff_transpose_eq]
      simp only [Matrix.transpose_add, Matrix.transpose_smul,
        isHermitian_iff_transpose_eq.mp (hCA i).1, isHermitian_iff_transpose_eq.mp (hCB i).1]
    · -- Show `(a • A i + b • B i) - (a • CA i + b • CB i) * (a • CA i + b • CB i)ᵀ` is PSD!
      rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, fun x => ?_⟩
      · rw [isHermitian_iff_transpose_eq]
        simp only [Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_smul,
          Matrix.transpose_mul, Matrix.transpose_transpose,
          isHermitian_iff_transpose_eq.mp (hCA i).1, isHermitian_iff_transpose_eq.mp (hCB i).1]
      · simp only [star_trivial, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
          dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul]
        have hA_le : 0 ≤ x ⬝ᵥ ((Matrix.of (A i) - CA i * (CA i)ᵀ) *ᵥ x) := by
          simpa using (hCA i).2.dotProduct_mulVec_nonneg x
        have hB_le : 0 ≤ x ⬝ᵥ ((Matrix.of (B i) - CB i * (CB i)ᵀ) *ᵥ x) := by
          simpa using (hCB i).2.dotProduct_mulVec_nonneg x
        simp only [Matrix.sub_mulVec, dotProduct_sub] at hA_le hB_le
        -- Rewrite `x ⬝ᵥ (M * Mᵀ *ᵥ x) = (Mᵀ *ᵥ x) ⬝ᵥ (Mᵀ *ᵥ x)`!
        have hquad_sq : ∀ M : Matrix (Fin d) (Fin d) ℝ,
            x ⬝ᵥ ((M * Mᵀ) *ᵥ x) = (Mᵀ *ᵥ x) ⬝ᵥ (Mᵀ *ᵥ x) := fun M => by
          rw [← Matrix.mulVec_mulVec, dotProduct_comm, mulVec_dotProduct_eq]
        have hlin : (a • CA i + b • CB i)ᵀ *ᵥ x = a • ((CA i)ᵀ *ᵥ x) + b • ((CB i)ᵀ *ᵥ x) := by
          simp [Matrix.add_mulVec, Matrix.smul_mulVec]
        rw [hquad_sq, hlin]
        rw [hquad_sq] at hA_le hB_le
        set u := (CA i)ᵀ *ᵥ x
        set w := (CB i)ᵀ *ᵥ x
        have hconv : (a • u + b • w) ⬝ᵥ (a • u + b • w) ≤ a * (u ⬝ᵥ u) + b * (w ⬝ᵥ w) := by
          have hdiff : a * (u ⬝ᵥ u) + b * (w ⬝ᵥ w) - (a • u + b • w) ⬝ᵥ (a • u + b • w) =
              a * b * ((u - w) ⬝ᵥ (u - w)) := by
            simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
              sub_dotProduct, dotProduct_sub, smul_eq_mul, dotProduct_comm w u]
            linear_combination -(a * (u ⬝ᵥ u) + b * (w ⬝ᵥ w)) * hab
          have hsq_nn : 0 ≤ (u - w) ⬝ᵥ (u - w) :=
            Finset.sum_nonneg fun j _ => mul_self_nonneg _
          have hab_nn : 0 ≤ a * b := mul_nonneg ha hb
          nlinarith
        nlinarith

lemma feasibleSet_isClosed (n d : ℕ) : IsClosed (feasibleSet n d) := by
  rw [← isSeqClosed_iff_isClosed]
  intro Aseq A hmem hlim
  choose Cseq hC_sum hC_le using hmem
  -- Step 1: Bound `|Cseq k i a b| ≤ R` uniformly in `k, i, a, b` using convergence of `Aseq k`!
  have hdiag_bound : ∀ (i : Fin n) (a : Fin d), ∃ M : ℝ, 0 ≤ M ∧ ∀ k, Aseq k i a a ≤ M := by
    intro i a
    have hconv : Filter.Tendsto (fun k => Aseq k i a a) Filter.atTop (nhds (A i a a)) :=
      ((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hlim) i)) a)) a)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hconv) 1 zero_lt_one
    let finMax := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
      (fun k => |Aseq k i a a|)
    refine ⟨max 0 (max finMax (|A i a a| + 1)), le_max_left _ _, fun k => ?_⟩
    by_cases hk : k ≤ N
    · have hle1 : |Aseq k i a a| ≤ finMax :=
        Finset.le_sup' (fun m => |Aseq m i a a|) (Finset.mem_range.mpr (by omega))
      exact (le_abs_self _).trans (hle1.trans ((le_max_left _ _).trans (le_max_right _ _)))
    · have hdist : |Aseq k i a a - A i a a| < 1 := by
        simpa [Real.dist_eq] using hN k (by omega)
      have hle2 : Aseq k i a a ≤ |A i a a| + 1 := by
        have := (abs_lt.mp hdist).2
        linarith [le_abs_self (A i a a)]
      exact hle2.trans ((le_max_right _ _).trans (le_max_right _ _))
  choose M_bd hM_nn hM_le using hdiag_bound
  let R : ℝ := Real.sqrt (∑ i : Fin n, ∑ a : Fin d, M_bd i a) + 1
  have hR_pos : 0 ≤ R := by positivity
  -- Every entry satisfies `|Cseq k i a b| ≤ R`!
  let Cfun : ℕ → Fin n → Fin d → Fin d → ℝ := fun k i a b => Cseq k i a b
  have hC_in_box : ∀ k, Cfun k ∈ Set.pi Set.univ (fun _ : Fin n =>
      Set.pi Set.univ (fun _ : Fin d => Set.pi Set.univ (fun _ : Fin d => Set.Icc (-R) R))) := by
    intro k i _ a _ b _
    have hdiag : (Cseq k i * (Cseq k i)ᵀ) a a ≤ Aseq k i a a := by
      have h0 : 0 ≤ (Matrix.of (Aseq k i) - Cseq k i * (Cseq k i)ᵀ) a a := (hC_le k i).2.diag_nonneg
      simp only [Matrix.sub_apply, Matrix.of_apply, sub_nonneg] at h0
      exact h0
    have hsq_le : (Cseq k i a b) ^ 2 ≤ (Cseq k i * (Cseq k i)ᵀ) a a := by
      rw [Matrix.mul_apply]
      have hle := Finset.single_le_sum (f := fun c : Fin d => Cseq k i a c * (Cseq k i)ᵀ c a)
        (fun c _ => by simp only [Matrix.transpose_apply]; exact mul_self_nonneg _)
        (Finset.mem_univ b)
      simpa [sq, Matrix.transpose_apply] using hle
    have hM_sum : Aseq k i a a ≤ ∑ i' : Fin n, ∑ a' : Fin d, M_bd i' a' := by
      have h1 : M_bd i a ≤ ∑ a' : Fin d, M_bd i a' :=
        Finset.single_le_sum (fun a' _ => hM_nn i a') (Finset.mem_univ a)
      have h2 : (∑ a' : Fin d, M_bd i a') ≤ ∑ i' : Fin n, ∑ a' : Fin d, M_bd i' a' :=
        Finset.single_le_sum (fun i' _ => Finset.sum_nonneg fun a' _ => hM_nn i' a') (Finset.mem_univ i)
      exact (hM_le i a k).trans (h1.trans h2)
    have hsq_le_R : (Cseq k i a b) ^ 2 ≤ R ^ 2 := by
      have hS_nn : 0 ≤ ∑ i' : Fin n, ∑ a' : Fin d, M_bd i' a' :=
        Finset.sum_nonneg fun i' _ => Finset.sum_nonneg fun a' _ => hM_nn i' a'
      have hsqrt_sq : (Real.sqrt (∑ i' : Fin n, ∑ a' : Fin d, M_bd i' a')) ^ 2 =
          ∑ i' : Fin n, ∑ a' : Fin d, M_bd i' a' := Real.sq_sqrt hS_nn
      have hsqrt_nn : 0 ≤ Real.sqrt (∑ i' : Fin n, ∑ a' : Fin d, M_bd i' a') := Real.sqrt_nonneg _
      nlinarith
    have habs : |Cseq k i a b| ≤ R := by
      rw [← abs_of_nonneg hR_pos]
      exact sq_le_sq.mp hsq_le_R
    exact abs_le.mp habs
  -- Compactness of the product cube gives a convergent subsequence!
  have hcomp : IsCompact (Set.pi Set.univ (fun _ : Fin n =>
      Set.pi Set.univ (fun _ : Fin d => Set.pi Set.univ (fun _ : Fin d => Set.Icc (-R) R)))) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨Clim, _, φ, hφ_mono, hC_lim⟩ := hcomp.tendsto_subseq hC_in_box
  let C : Fin n → Matrix (Fin d) (Fin d) ℝ := fun i => Matrix.of (Clim i)
  have hA_sub : Filter.Tendsto (Aseq ∘ φ) Filter.atTop (nhds A) :=
    hlim.comp hφ_mono.tendsto_atTop
  -- Pass to the limit along `φ`!
  refine ⟨C, ?_, fun i => ?_⟩
  · -- `∑ i, C i = 1`
    ext a b
    have hsum_lim : Filter.Tendsto (fun m => ∑ i : Fin n, Cseq (φ m) i a b)
        Filter.atTop (nhds (∑ i : Fin n, C i a b)) :=
      tendsto_finsetSum Finset.univ fun i _ =>
        ((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hC_lim) i)) a)) b)
    have hconst : Filter.Tendsto (fun m => ∑ i : Fin n, Cseq (φ m) i a b)
        Filter.atTop (nhds ((1 : Matrix (Fin d) (Fin d) ℝ) a b)) := by
      have heq : (fun m => ∑ i : Fin n, Cseq (φ m) i a b) = fun _ => (1 : Matrix (Fin d) (Fin d) ℝ) a b := by
        funext m
        have h1 := congrFun (congrFun (hC_sum (φ m)) a) b
        simpa [Matrix.sum_apply] using h1
      rw [heq]; exact tendsto_const_nhds
    have hfin := tendsto_nhds_unique hsum_lim hconst
    simpa [Matrix.sum_apply] using hfin
  · have hAh : (Matrix.of (A i)).IsHermitian := by
      rw [isHermitian_iff_transpose_eq]
      ext a b
      have h1 : Filter.Tendsto (fun m => Aseq (φ m) i b a) Filter.atTop (nhds (A i b a)) :=
        ((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hA_sub) i)) b)) a)
      have h2 : Filter.Tendsto (fun m => Aseq (φ m) i a b) Filter.atTop (nhds (A i a b)) :=
        ((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hA_sub) i)) a)) b)
      have heq : (fun m => Aseq (φ m) i b a) = (fun m => Aseq (φ m) i a b) := by
        funext m
        exact congrFun (congrFun (isHermitian_iff_transpose_eq.mp (hC_le (φ m) i).1) a) b
      rw [heq] at h1
      exact tendsto_nhds_unique h1 h2
    refine ⟨hAh, ?_⟩
    rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x => ?_⟩
    · rw [isHermitian_iff_transpose_eq]
      simp [isHermitian_iff_transpose_eq.mp hAh]
    · simp only [star_trivial]
      have hlim_q : Filter.Tendsto
          (fun m => x ⬝ᵥ ((Matrix.of (Aseq (φ m) i) - Cseq (φ m) i * (Cseq (φ m) i)ᵀ) *ᵥ x))
          Filter.atTop
          (nhds (x ⬝ᵥ ((Matrix.of (A i) - C i * (C i)ᵀ) *ᵥ x))) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.mul_apply,
          Matrix.transpose_apply, Matrix.of_apply]
        refine tendsto_finsetSum Finset.univ fun a _ =>
          tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ fun b _ => ?_)
        have hAab := ((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hA_sub) i)) a)) b)
        have hCab : Filter.Tendsto (fun m => ∑ c : Fin d, Cseq (φ m) i a c * Cseq (φ m) i b c)
            Filter.atTop (nhds (∑ c : Fin d, C i a c * C i b c)) :=
          tendsto_finsetSum Finset.univ fun c _ =>
            (((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hC_lim) i)) a)) c).mul
             ((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hC_lim) i)) b)) c))
        exact (hAab.sub hCab).mul tendsto_const_nhds
      exact ge_of_tendsto' hlim_q fun m => by
        simpa using (hC_le (φ m) i).2.dotProduct_mulVec_nonneg x

/-- Riesz representation for linear functionals on `Fin n → Fin d → Fin d → ℝ`:
    every linear functional `f` has the form `f A = ∑ i, (Matrix.of (A i) * Y i).trace`
    on tuples of symmetric matrices, with `Y i` symmetric. -/
lemma linear_functional_trace_repr {n d : ℕ}
    (f : (Fin n → Fin d → Fin d → ℝ) →ₗ[ℝ] ℝ) :
    ∃ Y : Fin n → Matrix (Fin d) (Fin d) ℝ,
      (∀ i, (Y i).IsHermitian) ∧
      ∀ A : Fin n → Fin d → Fin d → ℝ,
        (∀ i, (Matrix.of (A i)).IsHermitian) →
        f A = ∑ i, (Matrix.of (A i) * Y i).trace := by
  let e_basis : Fin n → Fin d → Fin d → (Fin n → Fin d → Fin d → ℝ) :=
    fun i a b i' a' b' => if i' = i ∧ a' = a ∧ b' = b then 1 else 0
  let W : Fin n → Matrix (Fin d) (Fin d) ℝ := fun i a b => f (e_basis i b a)
  have hfW : ∀ A : Fin n → Fin d → Fin d → ℝ, f A = ∑ i, (Matrix.of (A i) * W i).trace := by
    intro A
    have hA_eq : A = ∑ i : Fin n, ∑ a : Fin d, ∑ b : Fin d,
        (A i a b) • e_basis i a b := by
      funext i a b
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, e_basis]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single b]
          · simp
          · intro b' _ hb'; simp [hb'.symm]
          · intro hnt; exact absurd (Finset.mem_univ b) hnt
        · intro a' _ ha'
          refine Finset.sum_eq_zero fun b' _ => ?_
          simp [ha'.symm]
        · intro hnt; exact absurd (Finset.mem_univ a) hnt
      · intro i' _ hi'
        refine Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun b' _ => ?_
        simp [hi'.symm]
      · intro hnt; exact absurd (Finset.mem_univ i) hnt
    conv_lhs => rw [hA_eq]
    simp only [map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.trace, Matrix.diag]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.mul_apply]
    rfl
  let Y : Fin n → Matrix (Fin d) (Fin d) ℝ := fun i => (1 / 2 : ℝ) • (W i + (W i)ᵀ)
  refine ⟨Y, fun i => ?_, fun A hA => ?_⟩
  · rw [isHermitian_iff_transpose_eq]
    simp [Y, add_comm]
  · rw [hfW A]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hAt : (Matrix.of (A i))ᵀ = Matrix.of (A i) := isHermitian_iff_transpose_eq.mp (hA i)
    have htr_t : (Matrix.of (A i) * (W i)ᵀ).trace = (Matrix.of (A i) * W i).trace := by
      calc (Matrix.of (A i) * (W i)ᵀ).trace
          = ((Matrix.of (A i) * (W i)ᵀ)ᵀ).trace := (Matrix.trace_transpose _).symm
        _ = (W i * (Matrix.of (A i))ᵀ).trace := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
        _ = (W i * Matrix.of (A i)).trace := by rw [hAt]
        _ = (Matrix.of (A i) * W i).trace := Matrix.trace_mul_comm _ _
    simp only [Y, Matrix.mul_smul, Matrix.mul_add, Matrix.trace_smul, Matrix.trace_add, htr_t,
      smul_eq_mul]
    ring

/-! ## Section 4: Main Characterization, Sufficiency, and Non-Necessity -/

/-- Exact characterization of `SatisfiesAHM Λ` (Part 1 of MO #190676). -/
lemma main_characterization {n d : ℕ} (hn : 0 < n)
    (Λ : Fin n → Matrix (Fin d) (Fin d) ℝ) (hΛ : ∀ i, (Λ i).PosDef) :
    OMA.S_mo_190676.SatisfiesAHM Λ ↔
      ∃ Q : Fin n → Matrix (Fin d) (Fin d) ℝ,
        (∑ i, Λ i * Q i = 1) ∧ ∀ i, Q i * (Q i)ᵀ ≤ 1 := by
  rw [satisfiesAHM_iff_reduced Λ hΛ]
  constructor
  · -- Necessity (`⇒`) via geometric Hahn-Banach separation!
    intro hRed
    have hmemK : (fun i a b => (Λ i * Λ i) a b) ∈ feasibleSet n d := by
      by_contra hnot
      obtain ⟨f, u, hfx, hfb⟩ :=
        geometric_hahn_banach_point_closed (feasibleSet_convex n d) (feasibleSet_isClosed n d) hnot
      obtain ⟨Y, hY_sym, hY_repr⟩ := linear_functional_trace_repr f.toLinearMap
      have hΛ2_sym : ∀ i, (Matrix.of (fun a b => (Λ i * Λ i) a b)).IsHermitian := fun i => by
        rw [isHermitian_iff_transpose_eq]
        change (Λ i * Λ i)ᵀ = Λ i * Λ i
        rw [Matrix.transpose_mul, isHermitian_iff_transpose_eq.mp (hΛ i).isHermitian]
      have hfx' : (∑ i, (Λ i * Λ i * Y i).trace) < u := by
        have h1 := hY_repr (fun i a b => (Λ i * Λ i) a b) hΛ2_sym
        change f (fun i a b => (Λ i * Λ i) a b) = ∑ i, (Λ i * Λ i * Y i).trace at h1
        rwa [← h1]
      have hfb' : ∀ A ∈ feasibleSet n d, u < ∑ i, (Matrix.of (A i) * Y i).trace := fun A hA => by
        have hfbA := hfb A hA
        obtain ⟨_, _, hAs⟩ := hA
        rwa [← hY_repr A (fun i => (hAs i).1)]
      -- Pick a basepoint `A0 ∈ feasibleSet n d`: `C0 i = if i = 0 then 1 else 0`, `A0 i = C0 i`!
      let i0 : Fin n := ⟨0, hn⟩
      let C0 : Fin n → Matrix (Fin d) (Fin d) ℝ := fun i => if i = i0 then 1 else 0
      let A0 : Fin n → Fin d → Fin d → ℝ := fun i a b => (C0 i * (C0 i)ᵀ) a b
      have hC0_sum : ∑ i : Fin n, C0 i = 1 := by
        rw [Finset.sum_eq_single i0]
        · simp [C0]
        · intro i _ hi; simp [C0, hi]
        · intro hnt; exact absurd (Finset.mem_univ i0) hnt
      have hA0_mem : A0 ∈ feasibleSet n d :=
        ⟨C0, hC0_sum, fun i => by
          have hA0i : Matrix.of (A0 i) = C0 i * (C0 i)ᵀ := rfl
          rw [hA0i]
          exact ⟨by rw [isHermitian_iff_transpose_eq]; simp, le_refl _⟩⟩
      -- Fact A: Every `Y i` is positive semidefinite!
      have hY_psd : ∀ i, (Y i).PosSemidef := by
        intro i
        rw [Matrix.posSemidef_iff_dotProduct_mulVec]
        refine ⟨hY_sym i, fun v => ?_⟩
        let P : Matrix (Fin d) (Fin d) ℝ := Matrix.vecMulVec v v
        have hP_sym : P.IsHermitian := by
          rw [isHermitian_iff_transpose_eq]
          ext a b; simp [P, Matrix.vecMulVec, mul_comm]
        have hP_psd : P.PosSemidef := by
          rw [Matrix.posSemidef_iff_dotProduct_mulVec]
          refine ⟨hP_sym, fun w => ?_⟩
          have heq : star w ⬝ᵥ (P *ᵥ w) = (w ⬝ᵥ v) ^ 2 := by
            simp only [star_trivial, P, dotProduct, Matrix.mulVec, Matrix.vecMulVec, Matrix.of_apply, sq]
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => by ring
          rw [heq]; exact sq_nonneg _
        have htr_P : (P * Y i).trace = v ⬝ᵥ (Y i *ᵥ v) := by
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, P, Matrix.vecMulVec,
            dotProduct, Matrix.mulVec]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          have hYba : Y i b a = Y i a b :=
            congrFun (congrFun (isHermitian_iff_transpose_eq.mp (hY_sym i)) a) b
          simp only [Matrix.of_apply, hYba]
          ring
        by_contra hneg
        push Not at hneg
        simp only [star_trivial] at hneg
        -- For large `t > 0`, `A0 + t • Pi.single i P ∈ K` violates `u < ∑ tr(A_j Y_j)`!
        set base := ∑ j, (Matrix.of (A0 j) * Y j).trace
        set val := v ⬝ᵥ (Y i *ᵥ v)
        let t : ℝ := (base - u + 1) / (-val)
        have hbase_gt : u < base := hfb' A0 hA0_mem
        have ht_nn : 0 ≤ t := div_nonneg (by linarith) (by linarith)
        let At : Fin n → Fin d → Fin d → ℝ := fun j a b =>
          (Matrix.of (A0 j) + if j = i then t • P else 0) a b
        have hAt_mem : At ∈ feasibleSet n d := by
          refine ⟨C0, hC0_sum, fun j => ?_⟩
          by_cases hji : j = i
          · subst hji
            have hAtj : Matrix.of (At j) = C0 j * (C0 j)ᵀ + t • P := by
              ext a b; simp [At, A0]
            refine ⟨?_, ?_⟩
            · rw [isHermitian_iff_transpose_eq, hAtj]
              simp [isHermitian_iff_transpose_eq.mp hP_sym]
            · rw [Matrix.le_iff, hAtj, add_sub_cancel_left]
              exact hP_psd.smul ht_nn
          · have hAtj : Matrix.of (At j) = C0 j * (C0 j)ᵀ := by
              ext a b; simp [At, A0, hji]
            refine ⟨?_, ?_⟩
            · rw [isHermitian_iff_transpose_eq, hAtj]; simp
            · rw [hAtj]
        have hAt_gt : u < ∑ j, (Matrix.of (At j) * Y j).trace := hfb' At hAt_mem
        have hAt_val : (∑ j, (Matrix.of (At j) * Y j).trace) = base + t * val := by
          have hterm : ∀ j, (Matrix.of (At j) * Y j).trace = (Matrix.of (A0 j) * Y j).trace +
              if j = i then t * val else 0 := fun j => by
            by_cases hji : j = i
            · subst hji
              have hM : Matrix.of (At j) = Matrix.of (A0 j) + t • P := by ext a b; simp [At]
              rw [hM]
              simp [add_mul, Matrix.trace_add, Matrix.trace_smul, htr_P, val]
            · have hM : Matrix.of (At j) = Matrix.of (A0 j) := by ext a b; simp [At, hji]
              rw [hM]; simp [hji]
          simp_rw [hterm]
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
          simp [base]
        have htv : t * val = -(base - u + 1) := by
          simp only [t]
          have hne : val ≠ 0 := by linarith
          field_simp [hne]
        linarith
      -- Fact B: Perturb `Z i := Y i + ε • 1` (strictly PD!) so still `< u` on `Λ²` and `> u` on `K`!
      set TrL2 := ∑ i : Fin n, (Λ i * Λ i).trace
      have hTrL2_nn : 0 ≤ TrL2 := Finset.sum_nonneg fun i _ => by
        have hsq : (Λ i * Λ i).PosSemidef := by
          have h1 := (hΛ i).isHermitian.eq
          have : Λ i * Λ i = (Λ i)ᴴ * Λ i := by rw [h1]
          rw [this]; exact Matrix.posSemidef_conjTranspose_mul_self (Λ i)
        exact hsq.trace_nonneg
      let ε : ℝ := (u - ∑ i, (Λ i * Λ i * Y i).trace) / (2 * (TrL2 + 1))
      have hε_pos : 0 < ε := div_pos (by linarith) (by linarith)
      let Z : Fin n → Matrix (Fin d) (Fin d) ℝ := fun i => Y i + ε • 1
      have hZ_pd : ∀ i, (Z i).PosDef := fun i =>
        Matrix.PosDef.posSemidef_add (hY_psd i) (Matrix.PosDef.one.smul hε_pos)
      have hZ_lt : (∑ i, (Λ i * Λ i * Z i).trace) < u := by
        have hsum : (∑ i, (Λ i * Λ i * Z i).trace) =
            (∑ i, (Λ i * Λ i * Y i).trace) + ε * TrL2 := by
          simp only [Z, mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_add,
            Matrix.trace_smul, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, TrL2]
        rw [hsum]
        have hbound : ε * TrL2 ≤ (u - ∑ i, (Λ i * Λ i * Y i).trace) / 2 := by
          simp only [ε]
          have hden : 0 < TrL2 + 1 := by linarith
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) zero_lt_two]
          nlinarith
        linarith
      -- Evaluate `Z` at `C i := (Z i)⁻¹ * (∑ j, (Z j)⁻¹)⁻¹`!
      have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      have hsumZ_pd : (∑ j, (Z j)⁻¹).PosDef := Matrix.posDef_sum hne fun j _ => (hZ_pd j).inv
      set M := (∑ j, (Z j)⁻¹)⁻¹
      have hM_pd : M.PosDef := hsumZ_pd.inv
      let C : Fin n → Matrix (Fin d) (Fin d) ℝ := fun i => (Z i)⁻¹ * M
      have hC_sum : ∑ i, C i = 1 := by
        simp only [C, ← Finset.sum_mul]
        exact posDef_mul_inv_self hsumZ_pd
      let AC : Fin n → Fin d → Fin d → ℝ := fun i a b => (C i * (C i)ᵀ) a b
      have hAC_mem : AC ∈ feasibleSet n d :=
        ⟨C, hC_sum, fun i => by
          have hACi : Matrix.of (AC i) = C i * (C i)ᵀ := rfl
          rw [hACi]
          exact ⟨by rw [isHermitian_iff_transpose_eq]; simp, le_refl _⟩⟩
      have hAC_gt_Y : u < ∑ i, (Matrix.of (AC i) * Y i).trace := hfb' AC hAC_mem
      have hAC_ge_Y : (∑ i, (Matrix.of (AC i) * Y i).trace) ≤ ∑ i, (C i * (C i)ᵀ * Z i).trace := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hM_eq : Matrix.of (AC i) = C i * (C i)ᵀ := rfl
        rw [hM_eq]
        simp only [Z, mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_add, Matrix.trace_smul,
          smul_eq_mul]
        have hAC_psd : (C i * (C i)ᵀ).PosSemidef := by
          have : C i * (C i)ᵀ = C i * (C i)ᴴ := by simp [Matrix.conjTranspose_eq_transpose_of_trivial]
          rw [this]; exact Matrix.posSemidef_self_mul_conjTranspose (C i)
        linarith [mul_nonneg hε_pos.le hAC_psd.trace_nonneg]
      have hAC_eq_M : (∑ i, (C i * (C i)ᵀ * Z i).trace) = M.trace := by
        have hterm : ∀ i, (C i * (C i)ᵀ * Z i).trace = (M * (Z i)⁻¹ * M).trace := fun i => by
          have hZi_sym : ((Z i)⁻¹)ᵀ = (Z i)⁻¹ :=
            isHermitian_iff_transpose_eq.mp (hZ_pd i).inv.isHermitian
          have hM_sym : Mᵀ = M := isHermitian_iff_transpose_eq.mp hM_pd.isHermitian
          calc (C i * (C i)ᵀ * Z i).trace
              = ((Z i)⁻¹ * M * (Mᵀ * ((Z i)⁻¹)ᵀ) * Z i).trace := by
                  simp [C, Matrix.transpose_mul, Matrix.mul_assoc]
            _ = (((Z i)⁻¹ * M * M) * ((Z i)⁻¹ * Z i)).trace := by
                  rw [hZi_sym, hM_sym]; simp only [Matrix.mul_assoc]
            _ = ((Z i)⁻¹ * M * M).trace := by rw [posDef_inv_mul_self (hZ_pd i), Matrix.mul_one]
            _ = (M * ((Z i)⁻¹ * M)).trace := Matrix.trace_mul_comm ((Z i)⁻¹ * M) M
            _ = (M * (Z i)⁻¹ * M).trace := by rw [Matrix.mul_assoc]
        simp_rw [hterm]
        rw [← Matrix.trace_sum, ← Finset.sum_mul, ← Finset.mul_sum,
          Matrix.mul_assoc, posDef_mul_inv_self hsumZ_pd, Matrix.mul_one]
      have hRedZ : M.trace ≤ (∑ i, Λ i * Λ i * Z i).trace := hRed Z hZ_pd
      rw [Matrix.trace_sum] at hRedZ
      linarith
    -- Extract `C` from `hmemK` and set `Q i := (Λ i)⁻¹ * C i`!
    obtain ⟨C, hC_sum, hC_le⟩ := hmemK
    refine ⟨fun i => (Λ i)⁻¹ * C i, ?_, fun i => ?_⟩
    · have hterm : ∀ i, Λ i * ((Λ i)⁻¹ * C i) = C i := fun i => by
        rw [← Matrix.mul_assoc, posDef_mul_inv_self (hΛ i), Matrix.one_mul]
      simp_rw [hterm]; exact hC_sum
    · rw [Matrix.le_iff]
      have hLi_sym : ((Λ i)⁻¹)ᵀ = (Λ i)⁻¹ :=
        isHermitian_iff_transpose_eq.mp (hΛ i).inv.isHermitian
      have hLi_h : ((Λ i)⁻¹)ᴴ = (Λ i)⁻¹ := (hΛ i).inv.isHermitian.eq
      have hconj : 1 - ((Λ i)⁻¹ * C i) * ((Λ i)⁻¹ * C i)ᵀ =
          ((Λ i)⁻¹)ᴴ * (Λ i * Λ i - C i * (C i)ᵀ) * (Λ i)⁻¹ := by
        rw [hLi_h, Matrix.transpose_mul, hLi_sym, mul_sub, sub_mul]
        have h1 : (Λ i)⁻¹ * (Λ i * Λ i) * (Λ i)⁻¹ = 1 := by
          calc (Λ i)⁻¹ * (Λ i * Λ i) * (Λ i)⁻¹
              = ((Λ i)⁻¹ * Λ i) * (Λ i * (Λ i)⁻¹) := by simp only [Matrix.mul_assoc]
            _ = 1 * 1 := by rw [posDef_inv_mul_self (hΛ i), posDef_mul_inv_self (hΛ i)]
            _ = 1 := Matrix.mul_one 1
        rw [h1]
        simp only [Matrix.mul_assoc]
      rw [hconj]
      exact (hC_le i).2.conjTranspose_mul_mul_same (Λ i)⁻¹
  · -- Sufficiency (`⇐`) via the harmonic-mean variational inequality!
    rintro ⟨Q, hQ_sum, hQ_le⟩ Y hY
    let C : Fin n → Matrix (Fin d) (Fin d) ℝ := fun i => Λ i * Q i
    have hC_le : ∀ i, C i * (C i)ᵀ ≤ Λ i * Λ i := fun i => by
      rw [Matrix.le_iff]
      have hLs : (Λ i)ᵀ = Λ i := isHermitian_iff_transpose_eq.mp (hΛ i).isHermitian
      have hLh : (Λ i)ᴴ = Λ i := (hΛ i).isHermitian.eq
      have hconj : Λ i * Λ i - C i * (C i)ᵀ = (Λ i)ᴴ * (1 - Q i * (Q i)ᵀ) * Λ i := by
        rw [hLh, mul_sub, sub_mul, Matrix.mul_one]
        simp only [C, Matrix.transpose_mul, hLs, Matrix.mul_assoc]
      rw [hconj]
      exact (hQ_le i).conjTranspose_mul_mul_same (Λ i)
    calc (∑ i, (Y i)⁻¹)⁻¹.trace
        ≤ ∑ i, (C i * (C i)ᵀ * Y i).trace := trace_inv_sum_inv_le hn Y hY C hQ_sum
      _ ≤ ∑ i, (Λ i * Λ i * Y i).trace :=
          Finset.sum_le_sum fun i _ => trace_mul_le_of_le (hC_le i) (hY i).posSemidef
      _ = (∑ i, Λ i * Λ i * Y i).trace := (Matrix.trace_sum _ _).symm

/-- Sufficiency of `1 ≤ ∑ Λᵢ` (Part 2 of MO #190676). -/
lemma main_sufficient {n d : ℕ} (hn : 0 < n)
    (Λ : Fin n → Matrix (Fin d) (Fin d) ℝ) (hΛ : ∀ i, (Λ i).PosDef)
    (hsum : 1 ≤ ∑ i, Λ i) : OMA.S_mo_190676.SatisfiesAHM Λ := by
  rw [main_characterization hn Λ hΛ]
  set S := ∑ i, Λ i
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hS_pd : S.PosDef := Matrix.posDef_sum hne fun i _ => hΛ i
  refine ⟨fun _ => S⁻¹, ?_, fun _ => ?_⟩
  · rw [← Finset.sum_mul]
    exact posDef_mul_inv_self hS_pd
  · rw [Matrix.le_iff]
    have hSinv_sym : (S⁻¹)ᵀ = S⁻¹ := isHermitian_iff_transpose_eq.mp hS_pd.inv.isHermitian
    have hSinv_h : (S⁻¹)ᴴ = S⁻¹ := hS_pd.inv.isHermitian.eq
    have hD_psd : (S - 1).PosSemidef := hsum
    have hD_h : (S - 1)ᴴ = S - 1 := hD_psd.isHermitian.eq
    have hS2_sub : S * S - 1 = (S - 1)ᴴ * (S - 1) + (2 : ℝ) • (S - 1) := by
      rw [hD_h]
      have h1 : (S - 1) * (S - 1) = S * S - S - S + 1 := by
        rw [sub_mul, mul_sub, mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]
        abel
      have h2 : (2 : ℝ) • (S - 1) = S - 1 + (S - 1) := by
        rw [two_smul]
      rw [h1, h2]
      abel
    have hS2_psd : (S * S - 1).PosSemidef := by
      rw [hS2_sub]
      exact (Matrix.posSemidef_conjTranspose_mul_self (S - 1)).add (hD_psd.smul (by norm_num))
    have hconj : 1 - S⁻¹ * (S⁻¹)ᵀ = (S⁻¹)ᴴ * (S * S - 1) * S⁻¹ := by
      rw [hSinv_sym, hSinv_h, mul_sub, sub_mul, Matrix.mul_one]
      have h1 : S⁻¹ * (S * S) * S⁻¹ = 1 := by
        calc S⁻¹ * (S * S) * S⁻¹
            = (S⁻¹ * S) * (S * S⁻¹) := by simp only [Matrix.mul_assoc]
          _ = 1 * 1 := by rw [posDef_inv_mul_self hS_pd, posDef_mul_inv_self hS_pd]
          _ = 1 := Matrix.mul_one 1
      rw [h1]
    rw [hconj]
    exact hS2_psd.conjTranspose_mul_mul_same S⁻¹

/-- Non-necessity of `1 ≤ ∑ Λᵢ` (Part 3 of MO #190676): explicit rational `2 × 2` example. -/
lemma main_not_necessary :
    ∃ Λ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ,
      (∀ i, (Λ i).PosDef) ∧ OMA.S_mo_190676.SatisfiesAHM Λ ∧ ¬ (1 ≤ ∑ i, Λ i) := by
  let L0 : Matrix (Fin 2) (Fin 2) ℝ := !![(1 / 4 : ℝ), 7 / 16; 7 / 16, 17 / 12]
  let L1 : Matrix (Fin 2) (Fin 2) ℝ := !![(1 / 4 : ℝ), -(7 / 16); -(7 / 16), 17 / 12]
  let Λ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![L0, L1]
  let Q0 : Matrix (Fin 2) (Fin 2) ℝ := !![(3 / 5 : ℝ), -(4 / 5); 4 / 5, 3 / 5]
  let Q1 : Matrix (Fin 2) (Fin 2) ℝ := !![(3 / 5 : ℝ), 4 / 5; -(4 / 5), 3 / 5]
  let Q : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![Q0, Q1]
  have hL0_pd : L0.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx => ?_⟩
    · rw [isHermitian_iff_transpose_eq]
      ext i j; fin_cases i <;> fin_cases j <;> simp [L0]
    · have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
        by_contra h
        push Not at h
        apply hx
        ext i; fin_cases i <;> simp [h.1, h.2]
      have hval : star x ⬝ᵥ (L0 *ᵥ x) =
          (1 / 4 : ℝ) * (x 0 + 7 / 4 * x 1) ^ 2 + (125 / 192 : ℝ) * (x 1) ^ 2 := by
        simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, L0]
        ring
      rw [hval]
      rcases hne with h0 | h1
      · by_cases hx1 : x 1 = 0
        · rw [hx1]; nlinarith [sq_pos_of_ne_zero h0]
        · nlinarith [sq_nonneg (x 0 + 7 / 4 * x 1), sq_pos_of_ne_zero hx1]
      · nlinarith [sq_nonneg (x 0 + 7 / 4 * x 1), sq_pos_of_ne_zero h1]
  have hL1_pd : L1.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx => ?_⟩
    · rw [isHermitian_iff_transpose_eq]
      ext i j; fin_cases i <;> fin_cases j <;> simp [L1]
    · have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
        by_contra h
        push Not at h
        apply hx
        ext i; fin_cases i <;> simp [h.1, h.2]
      have hval : star x ⬝ᵥ (L1 *ᵥ x) =
          (1 / 4 : ℝ) * (x 0 - 7 / 4 * x 1) ^ 2 + (125 / 192 : ℝ) * (x 1) ^ 2 := by
        simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, L1]
        ring
      rw [hval]
      rcases hne with h0 | h1
      · by_cases hx1 : x 1 = 0
        · rw [hx1]; nlinarith [sq_pos_of_ne_zero h0]
        · nlinarith [sq_nonneg (x 0 - 7 / 4 * x 1), sq_pos_of_ne_zero hx1]
      · nlinarith [sq_nonneg (x 0 - 7 / 4 * x 1), sq_pos_of_ne_zero h1]
  have hΛ_pd : ∀ i, (Λ i).PosDef := fun i => by fin_cases i <;> assumption
  refine ⟨Λ, hΛ_pd, ?_, ?_⟩
  · rw [main_characterization (by norm_num : 0 < 2) Λ hΛ_pd]
    refine ⟨Q, ?_, ?_⟩
    · ext i j
      rw [Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;>
        simp [Λ, Q, L0, L1, Q0, Q1] <;> norm_num
    · intro i
      have hQeq : Q i * (Q i)ᵀ = 1 := by
        fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
          simp [Q, Q0, Q1, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
      rw [hQeq]
  · intro hge
    have h0 := hge.dotProduct_mulVec_nonneg ![1, 0]
    have hval : star (![(1 : ℝ), 0]) ⬝ᵥ (((∑ i, Λ i) - 1) *ᵥ ![1, 0]) = -(1 / 2 : ℝ) := by
      simp [Fin.sum_univ_two, dotProduct, Matrix.mulVec, Λ, L0, L1]
      norm_num
    linarith

end OMA_mo_190676

theorem OMA.solution : type_of% @OMA.S_mo_190676.main :=
  ⟨fun hn Λ hΛ => OMA_mo_190676.main_characterization hn Λ hΛ,
   fun hn Λ hΛ hsum => OMA_mo_190676.main_sufficient hn Λ hΛ hsum,
   OMA_mo_190676.main_not_necessary⟩
