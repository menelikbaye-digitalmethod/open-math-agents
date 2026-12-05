import OMAStatements.S_arxiv_2609_06553
import Mathlib.Analysis.Real.Sqrt

open Matrix
open OMA.S_arxiv_2609_06553

namespace OMA.R_arxiv_2609_06553_R1

private theorem scale_eq_of_kernel (K : FaceMatrix) (hs : Kᵀ = K)
    (S d : Fin 4 → ℝ)
    (hzero : (K * ((4 : ℝ) • diagonal (fun i => d i ^ 2) -
      vecMulVec d d) * K).mulVec S = 0) :
    ∀ i, d i * (K.mulVec S) i = d 0 * (K.mulVec S) 0 := by
  let v := K.mulVec S
  let M := (4 : ℝ) • diagonal (fun i => d i ^ 2) - vecMulVec d d
  have hz : K.mulVec (M.mulVec v) = 0 := by
    simpa only [v, M, mulVec_mulVec, Matrix.mul_assoc] using hzero
  have he : v ⬝ᵥ (M.mulVec v) = 0 := by
    calc
      v ⬝ᵥ (M.mulVec v) = (M.mulVec v) ⬝ᵥ (Kᵀ.mulVec S) := by
        rw [hs]
        exact dotProduct_comm _ _
      _ = S ⬝ᵥ (K.mulVec (M.mulVec v)) := dotProduct_transpose_mulVec _ _ _
      _ = 0 := by rw [hz, dotProduct_zero]
  have energy :
      4 * (∑ i, (d i * v i) ^ 2) - (∑ i, d i * v i) ^ 2 = 0 := by
    simp only [M, sub_mulVec, smul_mulVec, vecMulVec_mulVec, dotProduct,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec_diagonal, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op, Fin.sum_univ_four] at he ⊢
    nlinarith
  simp only [Fin.sum_univ_four] at energy
  have s01 := sq_nonneg (d 0 * v 0 - d 1 * v 1)
  have s02 := sq_nonneg (d 0 * v 0 - d 2 * v 2)
  have s03 := sq_nonneg (d 0 * v 0 - d 3 * v 3)
  have s12 := sq_nonneg (d 1 * v 1 - d 2 * v 2)
  have s13 := sq_nonneg (d 1 * v 1 - d 3 * v 3)
  have s23 := sq_nonneg (d 2 * v 2 - d 3 * v 3)
  intro i
  change d i * v i = d 0 * v 0
  have hsq : (d i * v i - d 0 * v 0) ^ 2 = 0 := by
    fin_cases i
    · change (d 0 * v 0 - d 0 * v 0) ^ 2 = 0
      simp
    · change (d 1 * v 1 - d 0 * v 0) ^ 2 = 0
      nlinarith only [energy, s01, s02, s03, s12, s13, s23]
    · change (d 2 * v 2 - d 0 * v 0) ^ 2 = 0
      nlinarith only [energy, s01, s02, s03, s12, s13, s23]
    · change (d 3 * v 3 - d 0 * v 0) ^ 2 = 0
      nlinarith only [energy, s01, s02, s03, s12, s13, s23]
  by_contra h
  exact (pow_ne_zero 2 (sub_ne_zero.mpr h)) hsq

private theorem mulVec_pos (K : FaceMatrix) (hd : ∀ i, K i i = 1)
    (ho : ∀ i j, i ≠ j → 1 < K i j ∧ K i j < 2)
    (S : Fin 4 → ℝ) (hS : ∀ i, 0 < S i) (i : Fin 4) : 0 < (K.mulVec S) i := by
  unfold Matrix.mulVec dotProduct
  apply Finset.sum_pos _ Finset.univ_nonempty
  intro j _
  apply mul_pos _ (hS j)
  by_cases hij : i = j
  · simp [hij, hd]
  · exact zero_lt_one.trans (ho i j hij).1

private theorem scale_middle (d u : Fin 4 → ℝ) (scale : ℝ)
    (d_eq : ∀ i, d i = scale * u i) :
    (4 : ℝ) • diagonal (fun i => d i ^ 2) - vecMulVec d d =
      scale ^ 2 • ((4 : ℝ) • diagonal (fun i => u i ^ 2) - vecMulVec u u) := by
  ext i j
  by_cases e : i = j
  · subst j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      diagonal_apply_eq, vecMulVec_apply, d_eq]
    ring
  · simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      diagonal_apply_ne _ e, vecMulVec_apply, d_eq]
    ring

private theorem normalize (K : FaceMatrix) (hs : Kᵀ = K)
    (hd : ∀ i, K i i = 1) (ho : ∀ i j, i ≠ j → 1 < K i j ∧ K i j < 2)
    (S : Fin 4 → ℝ) (hS : ∀ i, 0 < S i)
    (hker : (normalGram K).mulVec S = 0) (hm : RegularMorley K (normalGram K)) :
    let u := fun i => ((K.mulVec S) i)⁻¹
    let T := K * ((4 : ℝ) • diagonal (fun i => u i ^ 2) - vecMulVec u u) * K
    0 < T 0 0 ∧ (T 0 0 : ℝ) • normalGram K = T := by
  obtain ⟨d, _, hg⟩ := hm
  have vd := mulVec_pos K hd ho S hS
  have he := scale_eq_of_kernel K hs S d (by rw [← hg]; exact hker)
  let scale := d 0 * (K.mulVec S) 0
  let u := fun i => ((K.mulVec S) i)⁻¹
  let T := K * ((4 : ℝ) • diagonal (fun i => u i ^ 2) - vecMulVec u u) * K
  have d_eq (i : Fin 4) : d i = scale * u i := by
    change d i = scale * ((K.mulVec S) i)⁻¹
    rw [← div_eq_mul_inv, eq_div_iff (vd i).ne']
    exact he i
  have hT : normalGram K = scale ^ 2 • T := by
    rw [hg, scale_middle d u scale d_eq, Matrix.mul_smul, Matrix.smul_mul]
  have diagH : normalGram K 0 0 = 1 := by
    norm_num [normalGram, hd]
  have a0 : scale ^ 2 * T 0 0 = 1 := by
    simpa only [diagH, Matrix.smul_apply, smul_eq_mul] using
      (congrArg (fun A : FaceMatrix => A 0 0) hT).symm
  change 0 < T 0 0 ∧ T 0 0 • normalGram K = T
  constructor
  · by_contra! hn
    linarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg scale) hn]
  · rw [hT, smul_smul, mul_comm (T 0 0), a0, one_smul]

/-- The normalized Gram equation is equivalent to the existence of positive scales. -/
theorem regularMorley_iff_normalized (K : FaceMatrix) (hs : Kᵀ = K)
    (hd : ∀ i, K i i = 1) (ho : ∀ i j, i ≠ j → 1 < K i j ∧ K i j < 2)
    (S : Fin 4 → ℝ) (hS : ∀ i, 0 < S i) (hker : (normalGram K).mulVec S = 0) :
    let u := fun i => ((K.mulVec S) i)⁻¹
    let T := K * ((4 : ℝ) • diagonal (fun i => u i ^ 2) - vecMulVec u u) * K
    RegularMorley K (normalGram K) ↔ 0 < T 0 0 ∧ T 0 0 • normalGram K = T := by
  let u := fun i => ((K.mulVec S) i)⁻¹
  let T := K * ((4 : ℝ) • diagonal (fun i => u i ^ 2) - vecMulVec u u) * K
  change RegularMorley K (normalGram K) ↔ 0 < T 0 0 ∧ T 0 0 • normalGram K = T
  refine ⟨normalize K hs hd ho S hS hker, ?_⟩
  rintro ⟨hT, hEq⟩
  let scale := Real.sqrt ((T 0 0)⁻¹)
  have scale_pos : 0 < scale := Real.sqrt_pos.2 (inv_pos.2 hT)
  let d := fun i => scale * u i
  refine ⟨d, fun i => mul_pos scale_pos (inv_pos.2 (mulVec_pos K hd ho S hS i)), ?_⟩
  rw [scale_middle d u scale (fun _ => rfl), Matrix.mul_smul, Matrix.smul_mul]
  change normalGram K = scale ^ 2 • T
  have hsq : scale ^ 2 = (T 0 0)⁻¹ := Real.sq_sqrt (inv_nonneg.2 hT.le)
  rw [hsq]
  have scaled := congrArg (fun A : FaceMatrix => (T 0 0)⁻¹ • A) hEq
  simpa only [smul_smul, inv_mul_cancel₀ hT.ne', one_smul] using scaled

/-- Any solution of the scale-free, normalized Gram system has a nontrivial relabelling symmetry. -/
def H1 : Prop :=
  ∀ (K : FaceMatrix), Kᵀ = K → (∀ i, K i i = 1) →
    (∀ i j, i ≠ j → 1 < K i j ∧ K i j < 2) →
    (normalGram K).PosSemidef → (normalGram K).rank = 3 →
    ∀ (S : Fin 4 → ℝ), (∀ i, 0 < S i) → (normalGram K).mulVec S = 0 →
      let u := fun i => ((K.mulVec S) i)⁻¹
      let T := K * ((4 : ℝ) • diagonal (fun i => u i ^ 2) - vecMulVec u u) * K
      (0 < T 0 0 ∧ (T 0 0 : ℝ) • normalGram K = T) →
      ∃ τ : Equiv.Perm (Fin 4), τ ≠ 1 ∧ ∀ i j, K (τ i) (τ j) = K i j

/-- The symmetric case from Tran's paper, in the matrix formulation. -/
def H2 : Prop :=
  ∀ (K : FaceMatrix), Kᵀ = K → (∀ i, K i i = 1) →
    (∀ i j, i ≠ j → 1 < K i j ∧ K i j < 2) →
    (normalGram K).PosSemidef → (normalGram K).rank = 3 →
    (∃ S : Fin 4 → ℝ, (∀ i, 0 < S i) ∧ (normalGram K).mulVec S = 0) →
    RegularMorley K (normalGram K) →
    (∃ τ : Equiv.Perm (Fin 4), τ ≠ 1 ∧ ∀ i j, K (τ i) (τ j) = K i j) →
    ∃ σ : Equiv.Perm (Fin 4),
      K (σ 0) (σ 2) = K (σ 0) (σ 3) ∧
      K (σ 0) (σ 2) = K (σ 1) (σ 2) ∧
      K (σ 0) (σ 2) = K (σ 1) (σ 3)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2609_06553.main := by
  intro symmetry symmetric_case K hs hd ho H hp hr hS hm
  change (normalGram K).PosSemidef at hp
  change (normalGram K).rank = 3 at hr
  change (∃ S : Fin 4 → ℝ, (∀ i, 0 < S i) ∧ (normalGram K).mulVec S = 0) at hS
  change RegularMorley K (normalGram K) at hm
  obtain ⟨S, hpos, hker⟩ := hS
  exact symmetric_case K hs hd ho hp hr ⟨S, hpos, hker⟩ hm
    (symmetry K hs hd ho hp hr S hpos hker
      ((regularMorley_iff_normalized K hs hd ho S hpos hker).mp hm))

end OMA.R_arxiv_2609_06553_R1
