import OMAReductions.R_Green100_green_100_parts_ii_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
import Mathlib

/-!
Proof of step H2 (Alekseev-Liu-Thom Proposition 3.4, approximate orthogonality and resolvent energy).
-/

namespace OMA.Proof_Green100_H3_R1_H1

open Filter Matrix
open scoped Topology ComplexOrder


/- ### Section 1: Polymorphic Hilbert-Schmidt norm, operator bounds, spectral calculus, and SVD -/

noncomputable def ss {α β : Type*} [Fintype α] [Fintype β] (A : Matrix α β ℂ) : ℝ :=
  ∑ i, ∑ j, ‖A i j‖ ^ 2

lemma ss_nonneg {α β : Type*} [Fintype α] [Fintype β] (A : Matrix α β ℂ) : 0 ≤ ss A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma ss_zero {α β : Type*} [Fintype α] [Fintype β] : ss (0 : Matrix α β ℂ) = 0 := by
  simp [ss]

lemma ss_neg {α β : Type*} [Fintype α] [Fintype β] (A : Matrix α β ℂ) : ss (-A) = ss A := by
  simp [ss]

lemma ss_smul {α β : Type*} [Fintype α] [Fintype β] (c : ℂ) (A : Matrix α β ℂ) :
    ss (c • A) = ‖c‖ ^ 2 * ss A := by
  simp only [ss, Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum]

lemma ss_conjTranspose {α β : Type*} [Fintype α] [Fintype β] (A : Matrix α β ℂ) :
    ss Aᴴ = ss A := by
  unfold ss
  rw [Finset.sum_comm]
  simp [Matrix.conjTranspose_apply]



lemma trace_conjTranspose_mul_self_eq {α β : Type*} [Fintype α] [Fintype β] (A : Matrix α β ℂ) :
    (Aᴴ * A).trace = ((ss A : ℝ) : ℂ) := by
  simp only [ss, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.ofReal_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]

lemma re_trace_conjTranspose_mul_self {α β : Type*} [Fintype α] [Fintype β] (A : Matrix α β ℂ) :
    ((Aᴴ * A).trace).re = ss A := by
  rw [trace_conjTranspose_mul_self_eq, Complex.ofReal_re]


lemma re_trace_conjTranspose_mul_comm {α β : Type*} [Fintype α] [Fintype β] (A B : Matrix α β ℂ) :
    ((Aᴴ * B).trace).re = ((Bᴴ * A).trace).re := by
  have h : star (Aᴴ * B).trace = (Bᴴ * A).trace := by
    rw [Matrix.trace, star_sum, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, star_sum, star_mul', Matrix.conjTranspose_apply,
      star_star, mul_comm]
  rw [← Complex.conj_re, ← Complex.star_def, h]

lemma ss_add_eq' {α β : Type*} [Fintype α] [Fintype β] (A B : Matrix α β ℂ) :
    ss (A + B) = ss A + 2 * ((Aᴴ * B).trace).re + ss B := by
  rw [← re_trace_conjTranspose_mul_self, ← re_trace_conjTranspose_mul_self,
    ← re_trace_conjTranspose_mul_self]
  have h : (A + B)ᴴ * (A + B) = Aᴴ * A + Aᴴ * B + Bᴴ * A + Bᴴ * B := by
    rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    abel
  rw [h, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
    Complex.add_re, Complex.add_re, Complex.add_re, re_trace_conjTranspose_mul_comm B A]
  ring

lemma ss_sub_eq' {α β : Type*} [Fintype α] [Fintype β] (A B : Matrix α β ℂ) :
    ss (A - B) = ss A - 2 * ((Aᴴ * B).trace).re + ss B := by
  rw [← re_trace_conjTranspose_mul_self, ← re_trace_conjTranspose_mul_self,
    ← re_trace_conjTranspose_mul_self]
  have h : (A - B)ᴴ * (A - B) = Aᴴ * A - Aᴴ * B - Bᴴ * A + Bᴴ * B := by
    rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    abel
  rw [h, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub,
    Complex.add_re, Complex.sub_re, Complex.sub_re, re_trace_conjTranspose_mul_comm B A]
  ring

lemma ss_add_le' {α β : Type*} [Fintype α] [Fintype β] (A B : Matrix α β ℂ) :
    ss (A + B) ≤ 2 * ss A + 2 * ss B := by
  have h1 := ss_add_eq' A B
  have h2 := ss_sub_eq' A B
  have h3 := ss_nonneg (A - B)
  linarith


lemma norm_trace_conjTranspose_mul_le {α β : Type*} [Fintype α] [Fintype β] (A B : Matrix α β ℂ) :
    ‖(Aᴴ * B).trace‖ ≤ Real.sqrt (ss A) * Real.sqrt (ss B) := by
  let u : EuclideanSpace ℂ (α × β) := WithLp.toLp 2 (fun p => A p.1 p.2)
  let v : EuclideanSpace ℂ (α × β) := WithLp.toLp 2 (fun p => B p.1 p.2)
  have hu : ‖u‖ = Real.sqrt (ss A) := by
    rw [← Real.sqrt_sq (norm_nonneg u), EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]; rfl
  have hv : ‖v‖ = Real.sqrt (ss B) := by
    rw [← Real.sqrt_sq (norm_nonneg v), EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]; rfl
  have hin : @inner ℂ _ _ u v = (Aᴴ * B).trace := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type,
      Matrix.trace, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    change B j i * star (A j i) = star (A j i) * B j i
    rw [mul_comm]
  rw [← hu, ← hv, ← hin]
  exact norm_inner_le_norm u v

lemma abs_re_trace_conjTranspose_mul_le {α β : Type*} [Fintype α] [Fintype β] (A B : Matrix α β ℂ) :
    |((Aᴴ * B).trace).re| ≤ Real.sqrt (ss A) * Real.sqrt (ss B) :=
  (Complex.abs_re_le_norm _).trans (norm_trace_conjTranspose_mul_le A B)

lemma sqrt_ss_add_le' {α β : Type*} [Fintype α] [Fintype β] (A B : Matrix α β ℂ) :
    Real.sqrt (ss (A + B)) ≤ Real.sqrt (ss A) + Real.sqrt (ss B) := by
  have h1 : ss (A + B) ≤ (Real.sqrt (ss A) + Real.sqrt (ss B)) ^ 2 := by
    rw [ss_add_eq']
    have hab := (le_abs_self _).trans (abs_re_trace_conjTranspose_mul_le A B)
    have hsqA : Real.sqrt (ss A) ^ 2 = ss A := Real.sq_sqrt (ss_nonneg A)
    have hsqB : Real.sqrt (ss B) ^ 2 = ss B := Real.sq_sqrt (ss_nonneg B)
    nlinarith
  exact Real.sqrt_le_iff.2 ⟨by positivity, h1⟩



def OpBound {α β : Type*} [Fintype α] [Fintype β] (M : Matrix α β ℂ) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ v : β → ℂ, ∑ i, ‖(M.mulVec v) i‖ ^ 2 ≤ C ^ 2 * ∑ j, ‖v j‖ ^ 2

lemma opBound_mono {α β : Type*} [Fintype α] [Fintype β] {M : Matrix α β ℂ} {C1 C2 : ℝ}
    (h : OpBound M C1) (hle : C1 ≤ C2) : OpBound M C2 :=
  ⟨h.1.trans hle, fun v => (h.2 v).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ h.1 hle 2) (Finset.sum_nonneg fun _ _ => sq_nonneg _))⟩

lemma opBound_zero {α β : Type*} [Fintype α] [Fintype β] : OpBound (0 : Matrix α β ℂ) 0 :=
  ⟨le_rfl, fun _ => by simp⟩

lemma opBound_one {α : Type*} [Fintype α] [DecidableEq α] : OpBound (1 : Matrix α α ℂ) 1 :=
  ⟨by norm_num, fun v => by simp⟩

lemma opBound_mul {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    {A : Matrix α β ℂ} {B : Matrix β γ ℂ} {C1 C2 : ℝ}
    (hA : OpBound A C1) (hB : OpBound B C2) : OpBound (A * B) (C1 * C2) := by
  refine ⟨mul_nonneg hA.1 hB.1, fun v => ?_⟩
  rw [← Matrix.mulVec_mulVec, mul_pow, mul_assoc]
  exact (hA.2 (B.mulVec v)).trans (mul_le_mul_of_nonneg_left (hB.2 v) (sq_nonneg C1))

lemma opBound_smul {α β : Type*} [Fintype α] [Fintype β] (c : ℂ) {M : Matrix α β ℂ} {C : ℝ}
    (hM : OpBound M C) : OpBound (c • M) (‖c‖ * C) := by
  refine ⟨mul_nonneg (norm_nonneg c) hM.1, fun v => ?_⟩
  have h1 : ∀ i, ‖((c • M).mulVec v) i‖ ^ 2 = ‖c‖ ^ 2 * ‖(M.mulVec v) i‖ ^ 2 := fun i => by
    simp [Matrix.smul_mulVec, mul_pow]
  simp_rw [h1, ← Finset.mul_sum, mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hM.2 v) (sq_nonneg _)

lemma opBound_add {α β : Type*} [Fintype α] [Fintype β]
    {A B : Matrix α β ℂ} {C1 C2 : ℝ} (hA : OpBound A C1) (hB : OpBound B C2) :
    OpBound (A + B) (C1 + C2) := by
  refine ⟨add_nonneg hA.1 hB.1, fun v => ?_⟩
  let u1 : EuclideanSpace ℂ α := WithLp.toLp 2 (A.mulVec v)
  let u2 : EuclideanSpace ℂ α := WithLp.toLp 2 (B.mulVec v)
  have hnorm : ∀ w : α → ℂ, ‖(WithLp.toLp 2 w : EuclideanSpace ℂ α)‖ ^ 2 = ∑ i, ‖w i‖ ^ 2 :=
    fun w => EuclideanSpace.norm_sq_eq _
  have hu : u1 + u2 = WithLp.toLp 2 ((A + B).mulVec v) := by
    ext i; simp [u1, u2, Matrix.add_mulVec]
  have hv_nn : 0 ≤ ∑ j, ‖v j‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 : ‖u1‖ ≤ C1 * Real.sqrt (∑ j, ‖v j‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg u1), ← Real.sqrt_sq hA.1, ← Real.sqrt_mul (sq_nonneg C1)]
    exact Real.sqrt_le_sqrt (by rw [hnorm]; exact hA.2 v)
  have h2 : ‖u2‖ ≤ C2 * Real.sqrt (∑ j, ‖v j‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg u2), ← Real.sqrt_sq hB.1, ← Real.sqrt_mul (sq_nonneg C2)]
    exact Real.sqrt_le_sqrt (by rw [hnorm]; exact hB.2 v)
  have h3 : ‖u1 + u2‖ ≤ (C1 + C2) * Real.sqrt (∑ j, ‖v j‖ ^ 2) := by
    calc ‖u1 + u2‖ ≤ ‖u1‖ + ‖u2‖ := norm_add_le u1 u2
      _ ≤ _ := by linarith
  have h4 := pow_le_pow_left₀ (norm_nonneg _) h3 2
  rw [hu, hnorm, mul_pow, Real.sq_sqrt hv_nn] at h4
  exact h4


lemma vec_norm_sq_eq_dot {α : Type*} [Fintype α] (v : α → ℂ) :
    ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) = star v ⬝ᵥ v := by
  simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]

lemma opBound_conjTranspose {α β : Type*} [Fintype α] [Fintype β] {M : Matrix α β ℂ} {C : ℝ}
    (hM : OpBound M C) : OpBound Mᴴ C := by
  refine ⟨hM.1, fun u => ?_⟩
  let w : β → ℂ := Mᴴ.mulVec u
  have hdot : (star w ⬝ᵥ w) = star u ⬝ᵥ (M.mulVec w) := by
    symm
    rw [Matrix.dotProduct_mulVec]
    have hvm : star u ᵥ* M = star (Mᴴ.mulVec u) := by
      ext j
      simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, mul_comm]
    rw [hvm]
  have hcs : ‖star u ⬝ᵥ (M.mulVec w)‖ ≤
      Real.sqrt (∑ i, ‖u i‖ ^ 2) * Real.sqrt (∑ i, ‖(M.mulVec w) i‖ ^ 2) := by
    let eu : EuclideanSpace ℂ α := WithLp.toLp 2 u
    let em : EuclideanSpace ℂ α := WithLp.toLp 2 (M.mulVec w)
    have h1 : @inner ℂ _ _ eu em = star u ⬝ᵥ M.mulVec w := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, Pi.star_apply, eu, em]
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    have h2 : ‖eu‖ = Real.sqrt (∑ i, ‖u i‖ ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg eu), EuclideanSpace.norm_sq_eq]
    have h3 : ‖em‖ = Real.sqrt (∑ i, ‖(M.mulVec w) i‖ ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg em), EuclideanSpace.norm_sq_eq]
    rw [← h1, ← h2, ← h3]
    exact norm_inner_le_norm eu em
  have hw_nn : 0 ≤ ∑ j, ‖w j‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hu_nn : 0 ≤ ∑ i, ‖u i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hnorm_w : ∑ j, ‖w j‖ ^ 2 = ‖star w ⬝ᵥ w‖ := by
    rw [← vec_norm_sq_eq_dot, Complex.norm_real, Real.norm_of_nonneg hw_nn]
  have hbound : ∑ j, ‖w j‖ ^ 2 ≤ C * Real.sqrt (∑ i, ‖u i‖ ^ 2) * Real.sqrt (∑ j, ‖w j‖ ^ 2) := by
    calc ∑ j, ‖w j‖ ^ 2 = ‖star u ⬝ᵥ M.mulVec w‖ := by rw [hnorm_w, hdot]
      _ ≤ Real.sqrt (∑ i, ‖u i‖ ^ 2) * Real.sqrt (∑ i, ‖(M.mulVec w) i‖ ^ 2) := hcs
      _ ≤ Real.sqrt (∑ i, ‖u i‖ ^ 2) * Real.sqrt (C ^ 2 * ∑ j, ‖w j‖ ^ 2) := by
          gcongr; exact hM.2 w
      _ = C * Real.sqrt (∑ i, ‖u i‖ ^ 2) * Real.sqrt (∑ j, ‖w j‖ ^ 2) := by
          rw [Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hM.1]; ring
  by_cases hw0 : ∑ j, ‖w j‖ ^ 2 = 0
  · rw [hw0]; positivity
  · have hw_pos : 0 < Real.sqrt (∑ j, ‖w j‖ ^ 2) :=
      Real.sqrt_pos.2 (lt_of_le_of_ne hw_nn (Ne.symm hw0))
    have hsq : Real.sqrt (∑ j, ‖w j‖ ^ 2) ≤ C * Real.sqrt (∑ i, ‖u i‖ ^ 2) := by
      have hmul : Real.sqrt (∑ j, ‖w j‖ ^ 2) * Real.sqrt (∑ j, ‖w j‖ ^ 2) ≤
          (C * Real.sqrt (∑ i, ‖u i‖ ^ 2)) * Real.sqrt (∑ j, ‖w j‖ ^ 2) := by
        rw [Real.mul_self_sqrt hw_nn]; exact hbound
      exact le_of_mul_le_mul_right hmul hw_pos
    have hpow := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq 2
    rw [Real.sq_sqrt hw_nn, mul_pow, Real.sq_sqrt hu_nn] at hpow
    exact hpow

lemma ss_mul_left_le' {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    {Y : Matrix α β ℂ} {C : ℝ} (hY : OpBound Y C) (A : Matrix β γ ℂ) :
    ss (Y * A) ≤ C ^ 2 * ss A := by
  unfold ss
  rw [Finset.sum_comm, Finset.sum_comm (f := fun i j => ‖A i j‖ ^ 2), Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using hY.2 (fun i => A i j)

lemma ss_mul_right_le' {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (A : Matrix α β ℂ) {Y : Matrix β γ ℂ} {C : ℝ} (hY : OpBound Y C) :
    ss (A * Y) ≤ C ^ 2 * ss A := by
  have h := ss_mul_left_le' (opBound_conjTranspose hY) Aᴴ
  rw [← Matrix.conjTranspose_mul, ss_conjTranspose, ss_conjTranspose] at h
  exact h

lemma opBound_unitary {α : Type*} [Fintype α] [DecidableEq α]
    {U : Matrix α α ℂ} (hU : U ∈ Matrix.unitaryGroup α ℂ) : OpBound U 1 := by
  refine ⟨by norm_num, fun v => ?_⟩
  have h : ((∑ i, ‖(U.mulVec v) i‖ ^ 2 : ℝ) : ℂ) = ((∑ j, ‖v j‖ ^ 2 : ℝ) : ℂ) := by
    rw [vec_norm_sq_eq_dot, vec_norm_sq_eq_dot]
    have hs : star (U.mulVec v) = star v ᵥ* Uᴴ := by
      ext i
      simp [Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply, mul_comm]
    rw [hs, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, ← Matrix.star_eq_conjTranspose,
      Unitary.star_mul_self_of_mem hU, Matrix.vecMul_one]
  have hr := congrArg Complex.re h
  simp only [Complex.ofReal_re] at hr
  rw [hr]; ring_nf; exact le_rfl

lemma ss_unitary_mul' {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    {U : Matrix α α ℂ} (hU : U ∈ Matrix.unitaryGroup α ℂ) (A : Matrix α β ℂ) :
    ss (U * A) = ss A := by
  apply le_antisymm
  · simpa using ss_mul_left_le' (opBound_unitary hU) A
  · calc ss A = ss (star U * (U * A)) := by
          rw [← Matrix.mul_assoc, Unitary.star_mul_self_of_mem hU, Matrix.one_mul]
      _ ≤ 1 ^ 2 * ss (U * A) := ss_mul_left_le' (opBound_unitary (Unitary.star_mem hU)) _
      _ = ss (U * A) := by ring

lemma ss_mul_unitary' {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    {U : Matrix β β ℂ} (hU : U ∈ Matrix.unitaryGroup β ℂ) (A : Matrix α β ℂ) :
    ss (A * U) = ss A := by
  rw [← ss_conjTranspose, Matrix.conjTranspose_mul, ← Matrix.star_eq_conjTranspose,
    ss_unitary_mul' (Unitary.star_mem hU), ss_conjTranspose]



lemma opBound_of_conjTranspose_mul_le {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    {M : Matrix α β ℂ} {C : ℝ} (hC : 0 ≤ C)
    (h : ((C ^ 2 : ℂ) • (1 : Matrix β β ℂ) - Mᴴ * M).PosSemidef) : OpBound M C := by
  refine ⟨hC, fun v => ?_⟩
  have h1 := (Matrix.posSemidef_iff_dotProduct_mulVec.1 h).2 v
  have hre : 0 ≤ (star v ⬝ᵥ (((C ^ 2 : ℂ) • (1 : Matrix β β ℂ) - Mᴴ * M).mulVec v)).re :=
    (Complex.le_def.1 h1).1
  have hcalc : star v ⬝ᵥ (((C ^ 2 : ℂ) • (1 : Matrix β β ℂ) - Mᴴ * M).mulVec v) =
      ((C ^ 2 * ∑ j, ‖v j‖ ^ 2 - ∑ i, ‖(M.mulVec v) i‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec]
    have hs : star v ⬝ᵥ (Mᴴ.mulVec (M.mulVec v)) = star (M.mulVec v) ⬝ᵥ (M.mulVec v) := by
      rw [Matrix.dotProduct_mulVec]
      have hvm : star v ᵥ* Mᴴ = star (M.mulVec v) := by
        ext i; simp [Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply, mul_comm]
      rw [hvm]
    rw [hs, ← vec_norm_sq_eq_dot, ← vec_norm_sq_eq_dot]
    push_cast; ring
  rw [hcalc, Complex.ofReal_re] at hre
  linarith

/- Functional calculus on Hermitian matrices -/

noncomputable def hermFn {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) (hA : A.IsHermitian) (f : ℝ → ℝ) : Matrix α α ℂ :=
  (hA.eigenvectorUnitary : Matrix α α ℂ) *
    Matrix.diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) *
    star (hA.eigenvectorUnitary : Matrix α α ℂ)

lemma hermFn_eq_of_eq {α : Type*} [Fintype α] [DecidableEq α]
    {A B : Matrix α α ℂ} (hAB : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) (f : ℝ → ℝ) :
    hermFn A hA f = hermFn B hB f := by
  subst hAB; rfl

lemma hermFn_isHermitian {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (hermFn A hA f).IsHermitian := by
  change (hermFn A hA f)ᴴ = hermFn A hA f
  rw [← Matrix.star_eq_conjTranspose]
  unfold hermFn
  rw [star_mul, star_mul, star_star, Matrix.mul_assoc]
  congr 2
  ext i j
  by_cases h : i = j
  · subst h; simp [Matrix.star_apply]
  · simp [Matrix.star_apply, h, Ne.symm h]

lemma hermFn_id {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) (hA : A.IsHermitian) : hermFn A hA id = A := by
  have h := hA.spectral_theorem
  simpa [hermFn, Unitary.conjStarAlgAut_apply, Function.comp_def, RCLike.ofReal_real_eq_id] using h.symm

lemma hermFn_const {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) (hA : A.IsHermitian) (c : ℝ) :
    hermFn A hA (fun _ => c) = (c : ℂ) • (1 : Matrix α α ℂ) := by
  unfold hermFn
  have hd : Matrix.diagonal (fun _ : α => (c : ℂ)) = (c : ℂ) • (1 : Matrix α α ℂ) := by
    ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
  rw [hd, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    Unitary.mul_star_self_of_mem hA.eigenvectorUnitary.2]

lemma hermFn_one {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) (hA : A.IsHermitian) :
    hermFn A hA (fun _ => 1) = (1 : Matrix α α ℂ) := by
  simpa using hermFn_const A hA 1

lemma hermFn_mul {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    hermFn A hA f * hermFn A hA g = hermFn A hA (fun t => f t * g t) := by
  unfold hermFn
  let U := (hA.eigenvectorUnitary : Matrix α α ℂ)
  have hUU : star U * U = 1 := Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.2
  calc U * diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) * star U *
        (U * diagonal (fun i => (g (hA.eigenvalues i) : ℂ)) * star U)
      = U * diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) * (star U * U) *
        diagonal (fun i => (g (hA.eigenvalues i) : ℂ)) * star U := by simp only [Matrix.mul_assoc]
    _ = U * (diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) *
        diagonal (fun i => (g (hA.eigenvalues i) : ℂ))) * star U := by
        rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = U * diagonal (fun i => ((f (hA.eigenvalues i) * g (hA.eigenvalues i) : ℝ) : ℂ)) * star U := by
        rw [Matrix.diagonal_mul_diagonal]
        congr 2; ext i; push_cast; rfl

lemma hermFn_add {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    hermFn A hA f + hermFn A hA g = hermFn A hA (fun t => f t + g t) := by
  unfold hermFn
  rw [← add_mul, ← mul_add]
  congr 2
  ext i j; simp [Matrix.diagonal_apply]; split_ifs <;> simp

lemma hermFn_sub {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    hermFn A hA f - hermFn A hA g = hermFn A hA (fun t => f t - g t) := by
  unfold hermFn
  rw [← sub_mul, ← mul_sub]
  congr 2
  ext i j; simp [Matrix.diagonal_apply]; split_ifs <;> simp

lemma hermFn_smul {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) (hA : A.IsHermitian) (c : ℝ) (f : ℝ → ℝ) :
    (c : ℂ) • hermFn A hA f = hermFn A hA (fun t => c * f t) := by
  unfold hermFn
  rw [← Matrix.smul_mul, ← Matrix.mul_smul]
  congr 2
  ext i j; simp [Matrix.diagonal_apply]

lemma hermFn_congr {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) (hA : A.IsHermitian) {f g : ℝ → ℝ}
    (h : ∀ i, f (hA.eigenvalues i) = g (hA.eigenvalues i)) :
    hermFn A hA f = hermFn A hA g := by
  unfold hermFn
  congr 2
  ext i j; simp [Matrix.diagonal_apply, h]

lemma hermFn_trace {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (hermFn A hA f).trace = ∑ i, (f (hA.eigenvalues i) : ℂ) := by
  unfold hermFn
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.2, Matrix.one_mul, Matrix.trace_diagonal]

lemma hermFn_re_trace {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) (hA : A.IsHermitian) (f : ℝ → ℝ) :
    ((hermFn A hA f).trace).re = ∑ i, f (hA.eigenvalues i) := by
  rw [hermFn_trace, ← Complex.ofReal_sum, Complex.ofReal_re]

lemma hermFn_ss {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) (hA : A.IsHermitian) (f : ℝ → ℝ) :
    ss (hermFn A hA f) = ∑ i, f (hA.eigenvalues i) ^ 2 := by
  rw [← re_trace_conjTranspose_mul_self, (hermFn_isHermitian A hA f).eq, hermFn_mul, hermFn_re_trace]
  refine Finset.sum_congr rfl fun i _ => by ring

lemma hermFn_posSemidef_of_nonneg {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) (hA : A.IsHermitian) (f : ℝ → ℝ)
    (hf : ∀ i, 0 ≤ f (hA.eigenvalues i)) : (hermFn A hA f).PosSemidef := by
  unfold hermFn
  have hd : (Matrix.diagonal (fun i => (f (hA.eigenvalues i) : ℂ))).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    exact Complex.le_def.2 ⟨hf i, rfl⟩
  have h1 := hd.conjTranspose_mul_mul_same (star (hA.eigenvectorUnitary : Matrix α α ℂ))
  rwa [← Matrix.star_eq_conjTranspose, star_star] at h1

lemma hermFn_opBound {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) (hA : A.IsHermitian) (f : ℝ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ i, |f (hA.eigenvalues i)| ≤ C) : OpBound (hermFn A hA f) C := by
  refine opBound_of_conjTranspose_mul_le hC ?_
  rw [(hermFn_isHermitian A hA f).eq, hermFn_mul, ← Complex.ofReal_pow, ← hermFn_const A hA (C ^ 2),
    hermFn_sub]
  refine hermFn_posSemidef_of_nonneg A hA _ fun i => ?_
  have hi := hf i
  nlinarith [sq_abs (f (hA.eigenvalues i)), abs_nonneg (f (hA.eigenvalues i))]

/-- Crucial spectral uniqueness: intertwining two diagonalizable Hermitian matrices transfers
to arbitrary functions `f : ℝ → ℝ`! -/
lemma diag_intertwine_fn {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {μ : α → ℝ} {ν : β → ℝ} {Q : Matrix α β ℂ}
    (hQ : Matrix.diagonal (fun i => (μ i : ℂ)) * Q = Q * Matrix.diagonal (fun j => (ν j : ℂ)))
    (f : ℝ → ℝ) :
    Matrix.diagonal (fun i => (f (μ i) : ℂ)) * Q = Q * Matrix.diagonal (fun j => (f (ν j) : ℂ)) := by
  ext i j
  have hij := congrFun (congrFun hQ i) j
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hij ⊢
  by_cases h0 : Q i j = 0
  · simp [h0]
  · have heq : (μ i : ℂ) = (ν j : ℂ) := by
      have : ((μ i : ℂ) - (ν j : ℂ)) * Q i j = 0 := by linear_combination hij
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right h0)
    have hre : μ i = ν j := Complex.ofReal_injective heq
    rw [hre, mul_comm]

lemma hermFn_intertwine {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {A : Matrix α α ℂ} (hA : A.IsHermitian) {B : Matrix β β ℂ} (hB : B.IsHermitian)
    {X : Matrix α β ℂ} (hX : A * X = X * B) (f : ℝ → ℝ) :
    hermFn A hA f * X = X * hermFn B hB f := by
  let UA := (hA.eigenvectorUnitary : Matrix α α ℂ)
  let UB := (hB.eigenvectorUnitary : Matrix β β ℂ)
  let Q := star UA * X * UB
  have hUA1 : star UA * UA = 1 := Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.2
  have hUA2 : UA * star UA = 1 := Unitary.mul_star_self_of_mem hA.eigenvectorUnitary.2
  have hUB1 : star UB * UB = 1 := Unitary.star_mul_self_of_mem hB.eigenvectorUnitary.2
  have hUB2 : UB * star UB = 1 := Unitary.mul_star_self_of_mem hB.eigenvectorUnitary.2
  have hQ : Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) * Q =
      Q * Matrix.diagonal (fun j => (hB.eigenvalues j : ℂ)) := by
    have hAeq : A = UA * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) * star UA :=
      (hermFn_id A hA).symm
    have hBeq : B = UB * Matrix.diagonal (fun j => (hB.eigenvalues j : ℂ)) * star UB :=
      (hermFn_id B hB).symm
    have h1 : star UA * (A * X) * UB = star UA * (X * B) * UB := congrArg (fun M => star UA * M * UB) hX
    rw [hAeq, hBeq] at h1
    have lhs_eq : star UA * (UA * diagonal (fun i => (hA.eigenvalues i : ℂ)) * star UA * X) * UB =
        diagonal (fun i => (hA.eigenvalues i : ℂ)) * Q := by
      simp only [Q, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (star UA) UA, hUA1, Matrix.one_mul]
    have rhs_eq : star UA * (X * (UB * diagonal (fun j => (hB.eigenvalues j : ℂ)) * star UB)) * UB =
        Q * diagonal (fun j => (hB.eigenvalues j : ℂ)) := by
      simp only [Q, Matrix.mul_assoc, hUB1, Matrix.mul_one]
    rw [lhs_eq, rhs_eq] at h1
    exact h1
  have hQf := diag_intertwine_fn hQ f
  have h2 : UA * (diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) * Q) * star UB =
      UA * (Q * diagonal (fun j => (f (hB.eigenvalues j) : ℂ))) * star UB :=
    congrArg (fun M => UA * M * star UB) hQf
  have lhs2 : UA * (diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) * Q) * star UB =
      hermFn A hA f * X := by
    unfold hermFn
    simp only [Q, UA, UB, Matrix.mul_assoc, hUB2, Matrix.mul_one]
  have rhs2 : UA * (Q * diagonal (fun j => (f (hB.eigenvalues j) : ℂ))) * star UB =
      X * hermFn B hB f := by
    unfold hermFn
    simp only [Q, UA, UB, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc UA (star UA), hUA2, Matrix.one_mul]
  rw [lhs2, rhs2] at h2
  exact h2

lemma hermFn_comm_of_comm {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hA : A.IsHermitian) {X : Matrix α α ℂ} (hX : A * X = X * A) (f : ℝ → ℝ) :
    hermFn A hA f * X = X * hermFn A hA f :=
  hermFn_intertwine hA hA hX f

lemma hermFn_indep_diag {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hA : A.IsHermitian)
    {U : Matrix α α ℂ} (hU : U ∈ Matrix.unitaryGroup α ℂ) (μ : α → ℝ)
    (hdiag : A = U * Matrix.diagonal (fun i => (μ i : ℂ)) * star U) (f : ℝ → ℝ) :
    hermFn A hA f = U * Matrix.diagonal (fun i => (f (μ i) : ℂ)) * star U := by
  let D : Matrix α α ℂ := Matrix.diagonal (fun i => (μ i : ℂ))
  have hD : D.IsHermitian := by
    change Dᴴ = D; ext i j
    by_cases h : i = j
    · subst h; simp [D, Matrix.conjTranspose_apply]
    · simp [D, Matrix.conjTranspose_apply, h, Ne.symm h]
  have hUA : A * U = U * D := by
    rw [hdiag, Matrix.mul_assoc, Matrix.mul_assoc, Unitary.star_mul_self_of_mem hU, Matrix.mul_one]
  have hinter := hermFn_intertwine hA hD hUA f
  have hDf : hermFn D hD f = Matrix.diagonal (fun i => (f (μ i) : ℂ)) := by
    let UD := (hD.eigenvectorUnitary : Matrix α α ℂ)
    have hUD1 : star UD * UD = 1 := Unitary.star_mul_self_of_mem hD.eigenvectorUnitary.2
    have hUD2 : UD * star UD = 1 := Unitary.mul_star_self_of_mem hD.eigenvectorUnitary.2
    have hQ : D * UD = UD * Matrix.diagonal (fun i => (hD.eigenvalues i : ℂ)) := by
      have h1 : D = UD * Matrix.diagonal (fun i => (hD.eigenvalues i : ℂ)) * star UD :=
        (hermFn_id D hD).symm
      calc D * UD = UD * diagonal (fun i => (hD.eigenvalues i : ℂ)) * (star UD * UD) := by
            conv_lhs => rw [h1]
            simp only [Matrix.mul_assoc]
        _ = UD * diagonal (fun i => (hD.eigenvalues i : ℂ)) := by rw [hUD1, Matrix.mul_one]
    have hQf := diag_intertwine_fn hQ f
    calc hermFn D hD f = UD * diagonal (fun i => (f (hD.eigenvalues i) : ℂ)) * star UD := rfl
      _ = diagonal (fun i => (f (μ i) : ℂ)) * UD * star UD := by rw [← hQf]
      _ = diagonal (fun i => (f (μ i) : ℂ)) := by rw [Matrix.mul_assoc, hUD2, Matrix.mul_one]
  rw [hDf] at hinter
  calc hermFn A hA f = hermFn A hA f * U * star U := by
        rw [Matrix.mul_assoc, Unitary.mul_star_self_of_mem hU, Matrix.mul_one]
    _ = U * diagonal (fun i => (f (μ i) : ℂ)) * star U := by rw [hinter]

lemma hermFn_conj_unitary {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hA : A.IsHermitian) {V : Matrix α α ℂ}
    (hV : V ∈ Matrix.unitaryGroup α ℂ) (f : ℝ → ℝ) :
    have hB : (V * A * star V).IsHermitian := by
      change (V * A * star V)ᴴ = V * A * star V
      rw [← Matrix.star_eq_conjTranspose, star_mul, star_mul, star_star,
        Matrix.star_eq_conjTranspose, hA.eq, Matrix.mul_assoc]
    hermFn (V * A * star V) hB f = V * hermFn A hA f * star V := by
  intro hB
  have hVU : V * (hA.eigenvectorUnitary : Matrix α α ℂ) ∈ Matrix.unitaryGroup α ℂ :=
    Submonoid.mul_mem _ hV hA.eigenvectorUnitary.2
  have hdiag : V * A * star V =
      (V * (hA.eigenvectorUnitary : Matrix α α ℂ)) *
        Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *
        star (V * (hA.eigenvectorUnitary : Matrix α α ℂ)) := by
    have hAeq : A = (hA.eigenvectorUnitary : Matrix α α ℂ) *
        Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *
        star (hA.eigenvectorUnitary : Matrix α α ℂ) := (hermFn_id A hA).symm
    conv_lhs => rw [hAeq]
    rw [star_mul]; simp only [Matrix.mul_assoc]
  rw [hermFn_indep_diag hB hVU hA.eigenvalues hdiag f]
  unfold hermFn
  rw [star_mul]; simp only [Matrix.mul_assoc]


lemma hermFn_eig_bounds_of_posSemidef {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hA : A.IsHermitian) {a : ℝ}
    (h : (A - (a : ℂ) • (1 : Matrix α α ℂ)).PosSemidef) (i : α) :
    a ≤ hA.eigenvalues i := by
  have hsub : A - (a : ℂ) • (1 : Matrix α α ℂ) = hermFn A hA (fun t => t - a) := by
    rw [← hermFn_sub, hermFn_const, show hermFn A hA (fun t => t) = A from hermFn_id A hA]
  let U := (hA.eigenvectorUnitary : Matrix α α ℂ)
  have hU1 : star U * U = 1 := Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.2
  have hd : (Matrix.diagonal (fun j => ((hA.eigenvalues j - a : ℝ) : ℂ))).PosSemidef := by
    have h1 := h.conjTranspose_mul_mul_same U
    have heq : Uᴴ * (A - (a : ℂ) • 1) * U =
        Matrix.diagonal (fun j => ((hA.eigenvalues j - a : ℝ) : ℂ)) := by
      rw [hsub, ← Matrix.star_eq_conjTranspose]
      unfold hermFn
      simp only [U, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (star U) U, hU1, Matrix.one_mul, Matrix.mul_one]
    rwa [heq] at h1
  have hi := (Matrix.posSemidef_diagonal_iff.1 hd) i
  have hre := (Complex.le_def.1 hi).1
  simp only [Complex.ofReal_re, Complex.zero_re] at hre
  linarith

lemma hermFn_eig_upper_of_posSemidef {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hA : A.IsHermitian) {b : ℝ}
    (h : ((b : ℂ) • (1 : Matrix α α ℂ) - A).PosSemidef) (i : α) :
    hA.eigenvalues i ≤ b := by
  have hsub : (b : ℂ) • (1 : Matrix α α ℂ) - A = hermFn A hA (fun t => b - t) := by
    rw [← hermFn_sub, hermFn_const, show hermFn A hA (fun t => t) = A from hermFn_id A hA]
  let U := (hA.eigenvectorUnitary : Matrix α α ℂ)
  have hU1 : star U * U = 1 := Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.2
  have hd : (Matrix.diagonal (fun j => ((b - hA.eigenvalues j : ℝ) : ℂ))).PosSemidef := by
    have h2 := h.conjTranspose_mul_mul_same U
    have heq : Uᴴ * ((b : ℂ) • 1 - A) * U =
        Matrix.diagonal (fun j => ((b - hA.eigenvalues j : ℝ) : ℂ)) := by
      rw [hsub, ← Matrix.star_eq_conjTranspose]
      unfold hermFn
      simp only [U, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (star U) U, hU1, Matrix.one_mul, Matrix.mul_one]
    rwa [heq] at h2
  have hi := (Matrix.posSemidef_diagonal_iff.1 hd) i
  have hre := (Complex.le_def.1 hi).1
  simp only [Complex.ofReal_re, Complex.zero_re] at hre
  linarith

lemma posSemidef_re_trace_nonneg {α : Type*} [Fintype α] {A : Matrix α α ℂ}
    (hA : A.PosSemidef) : 0 ≤ (A.trace).re :=
  (Complex.le_def.1 hA.trace_nonneg).1

lemma posSemidef_trace_mul_nonneg {α : Type*} [Fintype α] [DecidableEq α]
    {A B : Matrix α α ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ ((A * B).trace).re := by
  have hAeig : ∀ i, 0 ≤ hA.isHermitian.eigenvalues i :=
    hA.isHermitian.posSemidef_iff_eigenvalues_nonneg.1 hA
  let S := hermFn A hA.isHermitian Real.sqrt
  have hSsa : Sᴴ = S := (hermFn_isHermitian A hA.isHermitian Real.sqrt).eq
  have hSsq : S * S = A := by
    rw [hermFn_mul]
    calc hermFn A hA.isHermitian (fun t => Real.sqrt t * Real.sqrt t)
        = hermFn A hA.isHermitian id :=
          hermFn_congr A hA.isHermitian fun i => Real.mul_self_sqrt (hAeig i)
      _ = A := hermFn_id A hA.isHermitian
  have htr : (A * B).trace = (Sᴴ * B * S).trace := by
    rw [hSsa, Matrix.trace_mul_comm (S * B) S, ← Matrix.mul_assoc, hSsq]
  rw [htr]
  exact posSemidef_re_trace_nonneg (hB.conjTranspose_mul_mul_same S)

lemma posSemidef_trace_mul_le {α : Type*} [Fintype α] [DecidableEq α]
    {A B C : Matrix α α ℂ} (hA : A.PosSemidef) (hBC : (C - B).PosSemidef) :
    ((A * B).trace).re ≤ ((A * C).trace).re := by
  have h := posSemidef_trace_mul_nonneg hA hBC
  rw [mul_sub, Matrix.trace_sub, Complex.sub_re] at h
  linarith

lemma posSemidef_conjTranspose_mul_self {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (A : Matrix α β ℂ) : (Aᴴ * A).PosSemidef := by
  have h1 := (Matrix.PosSemidef.one (n := α) (R := ℂ)).conjTranspose_mul_mul_same A
  simpa using h1

lemma posSemidef_mul_conjTranspose_self {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (A : Matrix α β ℂ) : (A * Aᴴ).PosSemidef := by
  simpa [Matrix.conjTranspose_conjTranspose] using posSemidef_conjTranspose_mul_self Aᴴ

/-- Hilbert-Schmidt Lipschitz inequality for scalar functions on Hermitian matrices. -/
theorem hs_lipschitz {α : Type*} [Fintype α] [DecidableEq α]
    {A B : Matrix α α ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {g : ℝ → ℝ} {L : ℝ} (_hL : 0 ≤ L) (hg : ∀ x y, |g x - g y| ≤ L * |x - y|) :
    ss (hermFn A hA g - hermFn B hB g) ≤ L ^ 2 * ss (A - B) := by
  let UA := (hA.eigenvectorUnitary : Matrix α α ℂ)
  let UB := (hB.eigenvectorUnitary : Matrix α α ℂ)
  let Q := star UA * UB
  have hUA1 : star UA * UA = 1 := Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.2
  have hUB1 : star UB * UB = 1 := Unitary.star_mul_self_of_mem hB.eigenvectorUnitary.2
  have hss_gen : ∀ (f : ℝ → ℝ),
      ss (hermFn A hA f - hermFn B hB f) =
        ∑ i, ∑ j, ‖Q i j‖ ^ 2 * (f (hA.eigenvalues i) - f (hB.eigenvalues j)) ^ 2 := fun f => by
    have hconj : star UA * (hermFn A hA f - hermFn B hB f) * UB =
        Matrix.diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) * Q -
          Q * Matrix.diagonal (fun j => (f (hB.eigenvalues j) : ℂ)) := by
      rw [mul_sub, sub_mul]
      congr 1
      · unfold hermFn
        simp only [Q, UA, UB, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (star UA) UA, hUA1, Matrix.one_mul]
      · unfold hermFn
        simp only [Q, UA, UB, Matrix.mul_assoc, hUB1, Matrix.mul_one]
    rw [← ss_unitary_mul' (Unitary.star_mem hA.eigenvectorUnitary.2),
      ← ss_mul_unitary' hB.eigenvectorUnitary.2, hconj]
    unfold ss
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
    have hfac : (f (hA.eigenvalues i) : ℂ) * Q i j - Q i j * (f (hB.eigenvalues j) : ℂ) =
        Q i j * ((f (hA.eigenvalues i) - f (hB.eigenvalues j) : ℝ) : ℂ) := by push_cast; ring
    rw [hfac, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hss_gen g]
  have hid : ss (A - B) = ss (hermFn A hA id - hermFn B hB id) := by
    rw [hermFn_id A hA, hermFn_id B hB]
  rw [hid, hss_gen id, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have h1 := hg (hA.eigenvalues i) (hB.eigenvalues j)
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [sq_abs, mul_pow, sq_abs] at h2
  calc ‖Q i j‖ ^ 2 * (g (hA.eigenvalues i) - g (hB.eigenvalues j)) ^ 2
      ≤ ‖Q i j‖ ^ 2 * (L ^ 2 * (hA.eigenvalues i - hB.eigenvalues j) ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = L ^ 2 * (‖Q i j‖ ^ 2 * (id (hA.eigenvalues i) - id (hB.eigenvalues j)) ^ 2) := by
        dsimp only [id]; ring

/- Orthogonal projections, rank, join, and partial order -/

def IsProj {α : Type*} [Fintype α] [DecidableEq α] (P : Matrix α α ℂ) : Prop :=
  star P = P ∧ P * P = P

lemma IsProj.isHermitian {α : Type*} [Fintype α] [DecidableEq α] {P : Matrix α α ℂ}
    (hP : IsProj P) : P.IsHermitian := hP.1

lemma IsProj.conjTranspose_eq {α : Type*} [Fintype α] [DecidableEq α] {P : Matrix α α ℂ}
    (hP : IsProj P) : Pᴴ = P := hP.1

lemma IsProj.posSemidef {α : Type*} [Fintype α] [DecidableEq α] {P : Matrix α α ℂ}
    (hP : IsProj P) : P.PosSemidef := by
  have h := posSemidef_conjTranspose_mul_self P
  rwa [hP.conjTranspose_eq, hP.2] at h

lemma IsProj.zero {α : Type*} [Fintype α] [DecidableEq α] : IsProj (0 : Matrix α α ℂ) :=
  ⟨star_zero _, zero_mul _⟩

lemma IsProj.one {α : Type*} [Fintype α] [DecidableEq α] : IsProj (1 : Matrix α α ℂ) :=
  ⟨star_one _, one_mul _⟩

lemma IsProj.one_sub {α : Type*} [Fintype α] [DecidableEq α] {P : Matrix α α ℂ}
    (hP : IsProj P) : IsProj (1 - P) := by
  refine ⟨by rw [star_sub, star_one, hP.1], ?_⟩
  rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, hP.2]
  abel

lemma IsProj.opBound {α : Type*} [Fintype α] [DecidableEq α] {P : Matrix α α ℂ}
    (hP : IsProj P) : OpBound P 1 := by
  refine opBound_of_conjTranspose_mul_le (by norm_num) ?_
  rw [hP.conjTranspose_eq, hP.2]
  have h1 : ((1 : ℝ) : ℂ) ^ 2 • (1 : Matrix α α ℂ) - P = 1 - P := by simp
  rw [h1]; exact hP.one_sub.posSemidef

lemma IsProj.ss_eq_re_trace {α : Type*} [Fintype α] [DecidableEq α] {P : Matrix α α ℂ}
    (hP : IsProj P) : ss P = (P.trace).re := by
  rw [← re_trace_conjTranspose_mul_self, hP.conjTranspose_eq, hP.2]

lemma IsProj.trace_real {α : Type*} [Fintype α] [DecidableEq α] {P : Matrix α α ℂ}
    (hP : IsProj P) : P.trace = ((P.trace).re : ℂ) := by
  have h := trace_conjTranspose_mul_self_eq P
  rw [hP.conjTranspose_eq, hP.2, hP.ss_eq_re_trace] at h
  exact h

lemma IsProj.eigenvalues_zero_or_one {α : Type*} [Fintype α] [DecidableEq α] {P : Matrix α α ℂ}
    (hP : IsProj P) (i : α) : hP.isHermitian.eigenvalues i = 0 ∨ hP.isHermitian.eigenvalues i = 1 := by
  have hsq : hermFn P hP.isHermitian (fun t => t * t) = hermFn P hP.isHermitian id := by
    rw [← hermFn_mul, show hermFn P hP.isHermitian (fun t => t) = P from hermFn_id P hP.isHermitian,
      hermFn_id, hP.2]
  have hdiff : ss (hermFn P hP.isHermitian (fun t => t * t - t)) = 0 := by
    rw [← hermFn_sub, hsq, show hermFn P hP.isHermitian (fun t => t) = hermFn P hP.isHermitian id from rfl,
      sub_self, ss_zero]
  rw [hermFn_ss] at hdiff
  have hi : (hP.isHermitian.eigenvalues i * hP.isHermitian.eigenvalues i -
      hP.isHermitian.eigenvalues i) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 hdiff i (Finset.mem_univ _)
  have h0 : hP.isHermitian.eigenvalues i * (hP.isHermitian.eigenvalues i - 1) = 0 := by
    have := sq_eq_zero_iff.1 hi; linarith
  rcases mul_eq_zero.1 h0 with h | h
  · exact Or.inl h
  · exact Or.inr (sub_eq_zero.1 h)

noncomputable def projRank {α : Type*} [Fintype α] [DecidableEq α]
    (P : Matrix α α ℂ) (hP : IsProj P) : ℕ :=
  (Finset.univ.filter (fun i => hP.isHermitian.eigenvalues i = 1)).card

lemma projRank_cast {α : Type*} [Fintype α] [DecidableEq α] {P : Matrix α α ℂ} (hP : IsProj P) :
    (projRank P hP : ℝ) = (P.trace).re := by
  have htr := hermFn_re_trace P hP.isHermitian id
  rw [hermFn_id] at htr
  rw [htr, projRank, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases hP.eigenvalues_zero_or_one i with h0 | h1
  · simp [h0]
  · simp [h1]


lemma projRank_le_card {α : Type*} [Fintype α] [DecidableEq α] {P : Matrix α α ℂ}
    (hP : IsProj P) : projRank P hP ≤ Fintype.card α :=
  Finset.card_le_univ _

lemma IsProj.hermFn_indicator {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) (hA : A.IsHermitian) (p : ℝ → Prop) [DecidablePred p] :
    IsProj (hermFn A hA (fun t => if p t then 1 else 0)) := by
  refine ⟨hermFn_isHermitian _ _ _, ?_⟩
  rw [hermFn_mul]
  refine hermFn_congr A hA fun i => ?_
  split_ifs <;> ring









lemma proj_finrank_range {α : Type*} [Fintype α] [DecidableEq α] {R : Matrix α α ℂ} (hR : IsProj R) :
    Module.finrank ℂ (LinearMap.range (Matrix.mulVecLin R)) = projRank R hR := by
  let U := (hR.isHermitian.eigenvectorUnitary : Matrix α α ℂ)
  let D := Matrix.diagonal (fun i => (hR.isHermitian.eigenvalues i : ℂ))
  have hU1 : U * star U = 1 := Unitary.mul_star_self_of_mem hR.isHermitian.eigenvectorUnitary.2
  have hU2 : star U * U = 1 := Unitary.star_mul_self_of_mem hR.isHermitian.eigenvectorUnitary.2
  let eU : (α → ℂ) ≃ₗ[ℂ] (α → ℂ) := LinearEquiv.ofLinearMap (Matrix.mulVecLin U)
    (Matrix.mulVecLin (star U))
    (LinearMap.ext fun v => by
      ext i
      change (U.mulVec ((star U).mulVec v)) i = v i
      rw [Matrix.mulVec_mulVec, hU1, Matrix.one_mulVec])
    (LinearMap.ext fun v => by
      ext i
      change ((star U).mulVec (U.mulVec v)) i = v i
      rw [Matrix.mulVec_mulVec, hU2, Matrix.one_mulVec])
  have hR_eq : Matrix.mulVecLin R =
      eU.toLinearMap.comp ((Matrix.mulVecLin D).comp eU.symm.toLinearMap) := by
    ext v i
    have hspec : R = U * D * star U := (hermFn_id R hR.isHermitian).symm
    simp [eU, hspec, Matrix.mulVec_mulVec]
  have hran_eq : Module.finrank ℂ (LinearMap.range (Matrix.mulVecLin R)) =
      Module.finrank ℂ (LinearMap.range (Matrix.mulVecLin D)) := by
    rw [hR_eq, LinearMap.range_comp, LinearMap.range_comp,
      LinearEquiv.range, Submodule.map_top, LinearEquiv.finrank_map_eq]
  rw [hran_eq]
  let Tset : Finset α := Finset.univ.filter (fun i => hR.isHermitian.eigenvalues i = 1)
  have hD_ran : LinearMap.range (Matrix.mulVecLin D) =
      Submodule.span ℂ ((fun i : α => Pi.single (M := fun _ : α => ℂ) i (1 : ℂ)) '' (Tset : Set α)) := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      have hv : Matrix.mulVecLin D v =
          ∑ i ∈ Tset, (v i) • Pi.single (M := fun _ : α => ℂ) i (1 : ℂ) := by
        ext j
        simp only [Matrix.mulVecLin_apply, D, Matrix.mulVec_diagonal, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero, Tset]
        rcases hR.eigenvalues_zero_or_one j with h0 | h1
        · simp [h0]
        · simp [h1]
      rw [hv]
      exact Submodule.sum_mem _ fun i hi =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩
      have hi1 : hR.isHermitian.eigenvalues i = 1 := (Finset.mem_filter.1 hi).2
      refine ⟨Pi.single (M := fun _ : α => ℂ) i (1 : ℂ), ?_⟩
      ext j
      simp only [Matrix.mulVecLin_apply, D, Matrix.mulVec_diagonal, Pi.single_apply]
      split_ifs with hji
      · subst hji; simp [hi1]
      · simp
  rw [hD_ran, projRank]
  have hli : LinearIndependent ℂ (fun i : Tset => Pi.single (M := fun _ : α => ℂ) (i : α) (1 : ℂ)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h1 := congrFun hg (i : α)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite,
      mul_one, mul_zero, Pi.zero_apply] at h1
    have h2 : ∑ x : Tset, (if (i : α) = (x : α) then g x else 0) = g i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hbi; simp [Subtype.coe_ne_coe.2 hbi.symm]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    rw [h2] at h1; exact h1
  have himg : ((fun i : α => Pi.single (M := fun _ : α => ℂ) i (1 : ℂ)) '' (Tset : Set α)) =
      Set.range (fun i : Tset => Pi.single (M := fun _ : α => ℂ) (i : α) (1 : ℂ)) := by
    ext x; simp
  rw [himg, finrank_span_eq_card hli, Fintype.card_coe]


lemma hermFn_posPart_trace_le {α : Type*} [Fintype α] [DecidableEq α]
    {A B : Matrix α α ℂ} (hA : A.IsHermitian) (hB : B.PosSemidef)
    (hAB : (B - A).PosSemidef) :
    ((hermFn A hA (fun t => max t 0)).trace).re ≤ (B.trace).re := by
  let P := hermFn A hA (fun t => if 0 < t then 1 else 0)
  have hP : IsProj P := IsProj.hermFn_indicator A hA (fun t => 0 < t)
  have hPA : P * A = hermFn A hA (fun t => max t 0) := by
    dsimp only [P]
    conv_lhs => arg 2; rw [← hermFn_id A hA]
    rw [hermFn_mul]
    refine hermFn_congr A hA fun i => ?_
    by_cases hi : 0 < hA.eigenvalues i
    · simp [hi, max_eq_left hi.le]
    · simp [hi, max_eq_right (not_lt.1 hi)]
  calc ((hermFn A hA (fun t => max t 0)).trace).re
      = ((P * A).trace).re := by rw [hPA]
    _ ≤ ((P * B).trace).re := posSemidef_trace_mul_le hP.posSemidef hAB
    _ ≤ ((1 * B).trace).re := by
        rw [Matrix.trace_mul_comm P B, Matrix.trace_mul_comm 1 B]
        exact posSemidef_trace_mul_le hB hP.one_sub.posSemidef
    _ = (B.trace).re := by rw [one_mul]


/- ### Section 2: Boundary energy, discrete spectral coarea, polar coarea, and quantum Cheeger -/

noncomputable def energy {α ι : Type*} [Fintype α] [Fintype ι]
    (u : ι → Matrix α α ℂ) (x : Matrix α α ℂ) : ℝ :=
  (1 / (4 * (Fintype.card ι : ℝ) * (Fintype.card α : ℝ))) *
    ∑ a : ι, ss (u a * x - x * u a)


noncomputable def ntrace {α : Type*} [Fintype α] (A : Matrix α α ℂ) : ℝ :=
  ((A.trace).re) / (Fintype.card α : ℝ)

lemma energy_nonneg {α ι : Type*} [Fintype α] [Fintype ι]
    (u : ι → Matrix α α ℂ) (x : Matrix α α ℂ) : 0 ≤ energy u x := by
  unfold energy
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => ss_nonneg _)







lemma energy_hermFn_formula {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq α]
    {u : ι → Matrix α α ℂ} (_hu : ∀ a, u a ∈ Matrix.unitaryGroup α ℂ)
    {A : Matrix α α ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    let U := (hA.eigenvectorUnitary : Matrix α α ℂ)
    let c : α → α → ℝ := fun i j =>
      (1 / (4 * (Fintype.card ι : ℝ) * (Fintype.card α : ℝ))) *
        ∑ a : ι, ‖(star U * u a * U) i j‖ ^ 2
    energy u (hermFn A hA f) = ∑ i, ∑ j, c i j * (f (hA.eigenvalues i) - f (hA.eigenvalues j)) ^ 2 := by
  intro U c
  have hU1 : star U * U = 1 := Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.2
  have hU2 : U * star U = 1 := Unitary.mul_star_self_of_mem hA.eigenvectorUnitary.2
  unfold energy
  have hterm : ∀ a : ι, ss (u a * hermFn A hA f - hermFn A hA f * u a) =
      ∑ i, ∑ j, ‖(star U * u a * U) i j‖ ^ 2 * (f (hA.eigenvalues i) - f (hA.eigenvalues j)) ^ 2 := by
    intro a
    let W := star U * u a * U
    have hconj : star U * (u a * hermFn A hA f - hermFn A hA f * u a) * U =
        W * Matrix.diagonal (fun j => (f (hA.eigenvalues j) : ℂ)) -
          Matrix.diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) * W := by
      rw [mul_sub, sub_mul]
      congr 1
      · unfold hermFn
        simp only [W, U, Matrix.mul_assoc, hU1, Matrix.mul_one]
      · unfold hermFn
        simp only [W, U, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (star U) U, hU1, Matrix.one_mul]
    rw [← ss_unitary_mul' (Unitary.star_mem hA.eigenvectorUnitary.2),
      ← ss_mul_unitary' hA.eigenvectorUnitary.2, hconj]
    unfold ss
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
    have hfac : W i j * (f (hA.eigenvalues j) : ℂ) - (f (hA.eigenvalues i) : ℂ) * W i j =
        -(W i j * ((f (hA.eigenvalues i) - f (hA.eigenvalues j) : ℝ) : ℂ)) := by push_cast; ring
    rw [hfac, norm_neg, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset ι)) (t := (Finset.univ : Finset α))]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only [c]
  rw [← Finset.sum_mul, ← mul_assoc]

lemma energy_weights_sums {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq α]
    [Nonempty ι] [Nonempty α]
    {u : ι → Matrix α α ℂ} (hu : ∀ a, u a ∈ Matrix.unitaryGroup α ℂ)
    {U : Matrix α α ℂ} (hU : U ∈ Matrix.unitaryGroup α ℂ) :
    let c : α → α → ℝ := fun i j =>
      (1 / (4 * (Fintype.card ι : ℝ) * (Fintype.card α : ℝ))) *
        ∑ a : ι, ‖(star U * u a * U) i j‖ ^ 2
    (∀ i j, 0 ≤ c i j) ∧
    (∀ i, ∑ j, c i j = 1 / (4 * (Fintype.card α : ℝ))) ∧
    (∀ j, ∑ i, c i j = 1 / (4 * (Fintype.card α : ℝ))) ∧
    (∑ i, ∑ j, c i j = 1 / 4) := by
  intro c
  have hι : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have hα : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have hW_unit : ∀ a, star U * u a * U ∈ Matrix.unitaryGroup α ℂ := fun a =>
    Submonoid.mul_mem _ (Submonoid.mul_mem _ (Unitary.star_mem hU) (hu a)) hU
  have hrow : ∀ a (i : α), ∑ j, ‖(star U * u a * U) i j‖ ^ 2 = 1 := by
    intro a i
    let W := star U * u a * U
    have hWW : W * star W = 1 := Unitary.mul_star_self_of_mem (hW_unit a)
    have hii := congrFun (congrFun hWW i) i
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] at hii
    have hre := congrArg Complex.re hii
    have hlhs : (∑ j, W i j * star (W i j)).re = ∑ j, ‖W i j‖ ^ 2 := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hlhs, Complex.one_re] at hre
    exact hre
  have hcol : ∀ a (j : α), ∑ i, ‖(star U * u a * U) i j‖ ^ 2 = 1 := by
    intro a j
    let W := star U * u a * U
    have hWW : star W * W = 1 := Unitary.star_mul_self_of_mem (hW_unit a)
    have hjj := congrFun (congrFun hWW j) j
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] at hjj
    have hre := congrArg Complex.re hjj
    have hlhs : (∑ i, star (W i j) * W i j).re = ∑ i, ‖W i j‖ ^ 2 := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hlhs, Complex.one_re] at hre
    exact hre
  have h1 : ∀ i j, 0 ≤ c i j := fun i j =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have h2 : ∀ i, ∑ j, c i j = 1 / (4 * (Fintype.card α : ℝ)) := fun i => by
    dsimp only [c]
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    field_simp [hι.ne', hα.ne']
  have h3 : ∀ j, ∑ i, c i j = 1 / (4 * (Fintype.card α : ℝ)) := fun j => by
    dsimp only [c]
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp_rw [hcol, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    field_simp [hι.ne', hα.ne']
  have h4 : ∑ i, ∑ j, c i j = 1 / 4 := by
    simp_rw [h2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hα.ne']
  exact ⟨h1, h2, h3, h4⟩

/-- Discrete coarea grid on `[a, b]` avoiding a finite breakpoint set `S`:
produces midpoints `s k ∈ (a, b) \ S` and positive weights `w k` summing to `b - a`
such that for all `x, y ∈ S`, `∑ k, w k * (if (s k ≤ x) ≠ (s k ≤ y) then 1 else 0) ≤ |x - y|`,
and for all `x ∈ S ∩ [a, b]`, `∑ k, w k * (if s k ≤ x then 1 else 0) = x - a`. -/
lemma discrete_coarea_grid {a b : ℝ} (hab : a < b) (S : Finset ℝ) :
    ∃ (m : ℕ) (_hm : 0 < m) (s : Fin m → ℝ) (w : Fin m → ℝ),
      (∀ k, a < s k ∧ s k < b ∧ s k ∉ S) ∧
      (∀ k, 0 < w k) ∧
      (∑ k, w k = b - a) ∧
      (∀ x ∈ S, ∀ y ∈ S,
        ∑ k, w k * (if (s k ≤ x) ≠ (s k ≤ y) then (1 : ℝ) else 0) ≤ |x - y|) ∧
      (∀ x ∈ S, a ≤ x → x ≤ b →
        ∑ k, w k * (if s k ≤ x then (1 : ℝ) else 0) = x - a) := by
  classical
  let T : Finset ℝ := insert a (insert b (S.filter (fun z => a < z ∧ z < b)))
  let L : List ℝ := T.sort (· ≤ ·)
  have haT : a ∈ T := Finset.mem_insert_self _ _
  have hbT : b ∈ T := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hL_nodup : L.Nodup := Finset.sort_nodup _ _
  have hL_sorted_le : L.Pairwise (· ≤ ·) := Finset.pairwise_sort T (· ≤ ·)
  have hL_sorted_lt : L.Pairwise (· < ·) :=
    List.pairwise_iff_getElem.2 fun i j hi hj hij =>
      lt_of_le_of_ne (List.pairwise_iff_getElem.1 hL_sorted_le i j hi hj hij)
        (fun heq => ne_of_lt hij (by
          have hfin : (⟨i, hi⟩ : Fin L.length) = ⟨j, hj⟩ :=
            List.nodup_iff_injective_getElem.1 hL_nodup heq
          exact congrArg Fin.val hfin))
  have hL_mem : ∀ z, z ∈ L ↔ z ∈ T := fun z => Finset.mem_sort _
  have hT_bounds : ∀ z ∈ T, a ≤ z ∧ z ≤ b := by
    intro z hz
    simp only [T, Finset.mem_insert, Finset.mem_filter] at hz
    rcases hz with rfl | rfl | ⟨_, h1, h2⟩
    · exact ⟨le_rfl, hab.le⟩
    · exact ⟨hab.le, le_rfl⟩
    · exact ⟨h1.le, h2.le⟩
  have hL_len : 2 ≤ L.length := by
    have hcard : 2 ≤ T.card := by
      have hsub : ({a, b} : Finset ℝ) ⊆ T := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl; exact haT; exact hbT
      have h2 : ({a, b} : Finset ℝ).card = 2 := Finset.card_pair (ne_of_lt hab)
      exact h2 ▸ Finset.card_le_card hsub
    simpa [L, Finset.length_sort] using hcard
  let m := L.length - 1
  have hm : 0 < m := by omega
  have hm1 : m + 1 = L.length := by omega
  let t : Fin (m + 1) → ℝ := fun r => L[r.1]'(by omega)
  have ht_strict : StrictMono t := fun r1 r2 h =>
    List.pairwise_iff_getElem.1 hL_sorted_lt r1.1 r2.1 (by omega) (by omega) h
  have ht0 : t ⟨0, by omega⟩ = a := by
    have hmem0 : t ⟨0, by omega⟩ ∈ T := (hL_mem _).1 (List.getElem_mem _)
    have hge : a ≤ t ⟨0, by omega⟩ := (hT_bounds _ hmem0).1
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.1 ((hL_mem a).2 haT)
    have hle : t ⟨0, by omega⟩ ≤ a := by
      have h1 : t ⟨0, by omega⟩ ≤ t ⟨idx, by omega⟩ :=
        ht_strict.monotone (show (⟨0, by omega⟩ : Fin (m + 1)) ≤ ⟨idx, by omega⟩ from Nat.zero_le idx)
      exact h1.trans (le_of_eq hidx_eq)
    exact le_antisymm hle hge
  have htm : t ⟨m, by omega⟩ = b := by
    have hmemm : t ⟨m, by omega⟩ ∈ T := (hL_mem _).1 (List.getElem_mem _)
    have hle : t ⟨m, by omega⟩ ≤ b := (hT_bounds _ hmemm).2
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.1 ((hL_mem b).2 hbT)
    have hge : b ≤ t ⟨m, by omega⟩ := by
      have h1 : t ⟨idx, by omega⟩ ≤ t ⟨m, by omega⟩ :=
        ht_strict.monotone (show (⟨idx, by omega⟩ : Fin (m + 1)) ≤ ⟨m, by omega⟩ by change idx ≤ m; omega)
      exact (le_of_eq hidx_eq.symm).trans h1
    exact le_antisymm hle hge
  have ht_no_between : ∀ (k : Fin m) (z : ℝ), z ∈ T → ¬ (t ⟨k.1, by omega⟩ < z ∧ z < t ⟨k.1 + 1, by omega⟩) := by
    intro k z hz hbt
    obtain ⟨h1, h2⟩ := hbt
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.1 ((hL_mem z).2 hz)
    have hk1 : k.1 < idx := by
      by_contra hle; push Not at hle
      have hle' : t ⟨idx, by omega⟩ ≤ t ⟨k.1, by omega⟩ :=
        ht_strict.monotone (show (⟨idx, by omega⟩ : Fin (m + 1)) ≤ ⟨k.1, by omega⟩ from hle)
      have hze : z ≤ t ⟨k.1, by omega⟩ := (le_of_eq hidx_eq.symm).trans hle'
      linarith
    have hk2 : idx < k.1 + 1 := by
      by_contra hle; push Not at hle
      have hle' : t ⟨k.1 + 1, by omega⟩ ≤ t ⟨idx, by omega⟩ :=
        ht_strict.monotone (show (⟨k.1 + 1, by omega⟩ : Fin (m + 1)) ≤ ⟨idx, by omega⟩ from hle)
      have hze : t ⟨k.1 + 1, by omega⟩ ≤ z := hle'.trans (le_of_eq hidx_eq)
      linarith
    omega
  let s : Fin m → ℝ := fun k => (t ⟨k.1, by omega⟩ + t ⟨k.1 + 1, by omega⟩) / 2
  let w : Fin m → ℝ := fun k => t ⟨k.1 + 1, by omega⟩ - t ⟨k.1, by omega⟩
  have htk_lt : ∀ k : Fin m, t ⟨k.1, by omega⟩ < t ⟨k.1 + 1, by omega⟩ := fun k =>
    ht_strict (by simp [Fin.lt_def])
  have hs_between : ∀ k : Fin m, t ⟨k.1, by omega⟩ < s k ∧ s k < t ⟨k.1 + 1, by omega⟩ := fun k => by
    have h := htk_lt k; dsimp only [s]; constructor <;> linarith
  have hs_props : ∀ k : Fin m, a < s k ∧ s k < b ∧ s k ∉ S := by
    intro k
    have h0 : a ≤ t ⟨k.1, by omega⟩ :=
      (le_of_eq ht0.symm).trans (ht_strict.monotone (show (⟨0, by omega⟩ : Fin (m + 1)) ≤ ⟨k.1, by omega⟩ from Nat.zero_le _))
    have hb' : t ⟨k.1 + 1, by omega⟩ ≤ b :=
      (ht_strict.monotone (show (⟨k.1 + 1, by omega⟩ : Fin (m + 1)) ≤ ⟨m, by omega⟩ from k.2)).trans (le_of_eq htm)
    have ha_lt : a < s k := lt_of_le_of_lt h0 (hs_between k).1
    have hb_lt : s k < b := lt_of_lt_of_le (hs_between k).2 hb'
    refine ⟨ha_lt, hb_lt, fun hmem => ?_⟩
    have hT : s k ∈ T := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_filter.2 ⟨hmem, ha_lt, hb_lt⟩))
    exact ht_no_between k (s k) hT (hs_between k)
  have hw_pos : ∀ k : Fin m, 0 < w k := fun k => sub_pos.2 (htk_lt k)
  have htelescope : ∀ (c : Fin (m + 1) → ℝ),
      ∑ k : Fin m, (c ⟨k.1 + 1, by omega⟩ - c ⟨k.1, by omega⟩) = c ⟨m, by omega⟩ - c ⟨0, by omega⟩ := by
    intro c
    let f : ℕ → ℝ := fun n => if h : n < m + 1 then c ⟨n, h⟩ else 0
    have h1 : ∑ k : Fin m, (c ⟨k.1 + 1, by omega⟩ - c ⟨k.1, by omega⟩) =
        ∑ k ∈ Finset.range m, (f (k + 1) - f k) := by
      rw [← Fin.sum_univ_eq_sum_range (fun k => f (k + 1) - f k) m]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [f, dif_pos (show k.1 + 1 < m + 1 by omega), dif_pos (show k.1 < m + 1 by omega)]
    rw [h1, Finset.sum_range_sub f m]
    simp [f]
  have hw_sum : ∑ k : Fin m, w k = b - a := by
    rw [show ∑ k : Fin m, w k = ∑ k : Fin m, (t ⟨k.1 + 1, by omega⟩ - t ⟨k.1, by omega⟩) from rfl,
      htelescope t, htm, ht0]
  have hs_le_iff : ∀ z ∈ S, ∀ k : Fin m, s k ≤ z ↔ t ⟨k.1 + 1, by omega⟩ ≤ z := by
    intro z hz k
    constructor
    · intro hle
      by_contra hlt; push Not at hlt
      have hlt_a : a < z := lt_of_lt_of_le (hs_props k).1 hle
      have hlt_b : z < b := lt_of_lt_of_le hlt
        ((ht_strict.monotone (show (⟨k.1 + 1, by omega⟩ : Fin (m + 1)) ≤ ⟨m, by omega⟩ from k.2)).trans (le_of_eq htm))
      have hzT : z ∈ T := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_filter.2 ⟨hz, hlt_a, hlt_b⟩))
      exact ht_no_between k z hzT ⟨lt_of_lt_of_le (hs_between k).1 hle, hlt⟩
    · intro hle; exact (hs_between k).2.le.trans hle
  have hnot_le_iff : ∀ z ∈ S, ∀ k : Fin m, ¬ (s k ≤ z) ↔ z ≤ t ⟨k.1, by omega⟩ := by
    intro z hz k
    rw [not_le]
    constructor
    · intro hlt
      by_contra hgt; push Not at hgt
      have hlt_a : a < z := lt_of_le_of_lt
        ((le_of_eq ht0.symm).trans (ht_strict.monotone (show (⟨0, by omega⟩ : Fin (m + 1)) ≤ ⟨k.1, by omega⟩ from Nat.zero_le _))) hgt
      have hlt_b : z < b := lt_trans hlt (hs_props k).2.1
      have hzT : z ∈ T := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_filter.2 ⟨hz, hlt_a, hlt_b⟩))
      exact ht_no_between k z hzT ⟨hgt, lt_trans hlt (hs_between k).2⟩
    · intro hle; exact lt_of_le_of_lt hle (hs_between k).1
  have hpair_le : ∀ x ∈ S, ∀ y ∈ S, x ≤ y →
      ∑ k : Fin m, w k * (if (s k ≤ x) ≠ (s k ≤ y) then (1 : ℝ) else 0) ≤ y - x := by
    intro x hx y hy hxy
    let c : Fin (m + 1) → ℝ := fun r => max x (min y (t r))
    have hc_mono : ∀ k : Fin m, c ⟨k.1, by omega⟩ ≤ c ⟨k.1 + 1, by omega⟩ := fun k =>
      max_le_max_left x (min_le_min_left y (htk_lt k).le)
    have hterm : ∀ k : Fin m,
        w k * (if (s k ≤ x) ≠ (s k ≤ y) then (1 : ℝ) else 0) ≤
          c ⟨k.1 + 1, by omega⟩ - c ⟨k.1, by omega⟩ := by
      intro k
      by_cases hne : (s k ≤ x) ≠ (s k ≤ y)
      · rw [if_pos hne, mul_one]
        have h1 : ¬ (s k ≤ x) := by
          intro hx'; exact hne (propext ⟨fun _ => hx'.trans hxy, fun _ => hx'⟩)
        have h2 : s k ≤ y := by
          by_contra hy'; exact hne (propext ⟨fun hx' => (h1 hx').elim, fun hy'' => (hy' hy'').elim⟩)
        have hxt : x ≤ t ⟨k.1, by omega⟩ := (hnot_le_iff x hx k).1 h1
        have hty : t ⟨k.1 + 1, by omega⟩ ≤ y := (hs_le_iff y hy k).1 h2
        have hc1 : c ⟨k.1, by omega⟩ = t ⟨k.1, by omega⟩ := by
          dsimp only [c]; rw [min_eq_right ((htk_lt k).le.trans hty), max_eq_right hxt]
        have hc2 : c ⟨k.1 + 1, by omega⟩ = t ⟨k.1 + 1, by omega⟩ := by
          dsimp only [c]; rw [min_eq_right hty, max_eq_right (hxt.trans (htk_lt k).le)]
        rw [hc1, hc2]
      · rw [if_neg hne, mul_zero]; linarith [hc_mono k]
    calc ∑ k : Fin m, w k * (if (s k ≤ x) ≠ (s k ≤ y) then (1 : ℝ) else 0)
        ≤ ∑ k : Fin m, (c ⟨k.1 + 1, by omega⟩ - c ⟨k.1, by omega⟩) :=
          Finset.sum_le_sum fun k _ => hterm k
      _ = c ⟨m, by omega⟩ - c ⟨0, by omega⟩ := htelescope c
      _ ≤ y - x := by
          have hcm : c ⟨m, by omega⟩ ≤ y := max_le hxy (min_le_left _ _)
          have hc0 : x ≤ c ⟨0, by omega⟩ := le_max_left _ _
          linarith
  have hpair : ∀ x ∈ S, ∀ y ∈ S,
      ∑ k : Fin m, w k * (if (s k ≤ x) ≠ (s k ≤ y) then (1 : ℝ) else 0) ≤ |x - y| := by
    intro x hx y hy
    rcases le_total x y with hxy | hyx
    · rw [abs_of_nonpos (sub_nonpos.2 hxy), neg_sub]
      exact hpair_le x hx y hy hxy
    · rw [abs_of_nonneg (sub_nonneg.2 hyx)]
      have heq : ∀ k : Fin m, ((s k ≤ x) ≠ (s k ≤ y)) ↔ ((s k ≤ y) ≠ (s k ≤ x)) :=
        fun _ => ne_comm
      simpa only [heq] using hpair_le y hy x hx hyx
  have hexact : ∀ x ∈ S, a ≤ x → x ≤ b →
      ∑ k : Fin m, w k * (if s k ≤ x then (1 : ℝ) else 0) = x - a := by
    intro x hx hax hxb
    let c : Fin (m + 1) → ℝ := fun r => min x (t r)
    have hterm : ∀ k : Fin m,
        w k * (if s k ≤ x then (1 : ℝ) else 0) = c ⟨k.1 + 1, by omega⟩ - c ⟨k.1, by omega⟩ := by
      intro k
      by_cases hsx : s k ≤ x
      · rw [if_pos hsx, mul_one]
        have htx : t ⟨k.1 + 1, by omega⟩ ≤ x := (hs_le_iff x hx k).1 hsx
        have hc1 : c ⟨k.1, by omega⟩ = t ⟨k.1, by omega⟩ := min_eq_right ((htk_lt k).le.trans htx)
        have hc2 : c ⟨k.1 + 1, by omega⟩ = t ⟨k.1 + 1, by omega⟩ := min_eq_right htx
        rw [hc1, hc2]
      · rw [if_neg hsx, mul_zero]
        have hxt : x ≤ t ⟨k.1, by omega⟩ := (hnot_le_iff x hx k).1 hsx
        have hc1 : c ⟨k.1, by omega⟩ = x := min_eq_left hxt
        have hc2 : c ⟨k.1 + 1, by omega⟩ = x := min_eq_left (hxt.trans (htk_lt k).le)
        rw [hc1, hc2, sub_self]
    simp_rw [hterm]
    rw [htelescope c]
    dsimp only [c]
    rw [htm, ht0, min_eq_left hxb, min_eq_right hax]
  exact ⟨m, hm, s, w, hs_props, hw_pos, hw_sum, hpair, hexact⟩

lemma spectral_coarea_family {α ι γ : Type*} [Fintype α] [Fintype ι] [Fintype γ]
    [DecidableEq α] [Nonempty ι] [Nonempty α]
    {u : ι → Matrix α α ℂ} (hu : ∀ r, u r ∈ Matrix.unitaryGroup α ℂ)
    (x : γ → Matrix α α ℂ) (hx_psd : ∀ g, (x g).PosSemidef)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ s ∈ Set.Ioo a b, (∀ g i, (hx_psd g).isHermitian.eigenvalues i ≠ s) ∧
      ∑ g : γ, energy u (hermFn (x g) (hx_psd g).isHermitian (fun t => if s ≤ t then 1 else 0)) ≤
        (1 / (b - a)) * Real.sqrt (((∑ g : γ, ntrace (x g)) / (2 * a)) * ∑ g : γ, energy u (x g)) := by
  classical
  let S : Finset ℝ := Finset.univ.biUnion fun g : γ =>
    Finset.univ.image (hx_psd g).isHermitian.eigenvalues
  obtain ⟨m, hm, s, w, hs, hw_pos, hw_sum, hpair, _⟩ := discrete_coarea_grid hab S
  have hα : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  let c : γ → α → α → ℝ := fun g i j =>
    (1 / (4 * (Fintype.card ι : ℝ) * (Fintype.card α : ℝ))) *
      ∑ r : ι, ‖(star ((hx_psd g).isHermitian.eigenvectorUnitary : Matrix α α ℂ) * u r *
        ((hx_psd g).isHermitian.eigenvectorUnitary : Matrix α α ℂ)) i j‖ ^ 2
  have hc_props : ∀ g, (∀ i j, 0 ≤ c g i j) ∧
      (∀ i, ∑ j, c g i j = 1 / (4 * (Fintype.card α : ℝ))) ∧
      (∀ j, ∑ i, c g i j = 1 / (4 * (Fintype.card α : ℝ))) := fun g =>
    let h := energy_weights_sums hu (hx_psd g).isHermitian.eigenvectorUnitary.2
    ⟨h.1, h.2.1, h.2.2.1⟩
  let lam : γ → α → ℝ := fun g i => (hx_psd g).isHermitian.eigenvalues i
  have hlam_nn : ∀ g i, 0 ≤ lam g i := fun g i =>
    (hx_psd g).isHermitian.posSemidef_iff_eigenvalues_nonneg.1 (hx_psd g) i
  let act : γ → α → α → Prop := fun g i j => a ≤ lam g i ∨ a ≤ lam g j
  have hact_sum : ∑ g : γ, ∑ i : α, ∑ j : α, (if act g i j then c g i j else 0) ≤
      (∑ g : γ, ntrace (x g)) / (2 * a) := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun g _ => ?_
    have hsplit : ∑ i : α, ∑ j : α, (if act g i j then c g i j else 0) ≤
        (∑ i : α, if a ≤ lam g i then ∑ j : α, c g i j else 0) +
        (∑ j : α, if a ≤ lam g j then ∑ i : α, c g i j else 0) := by
      have h1 : ∀ i j, (if act g i j then c g i j else 0) ≤
          (if a ≤ lam g i then c g i j else 0) + (if a ≤ lam g j then c g i j else 0) := by
        intro i j
        by_cases hi : a ≤ lam g i <;> by_cases hj : a ≤ lam g j <;>
          simp [act, hi, hj, (hc_props g).1 i j]
      calc ∑ i : α, ∑ j : α, (if act g i j then c g i j else 0)
          ≤ ∑ i : α, ∑ j : α, ((if a ≤ lam g i then c g i j else 0) +
              (if a ≤ lam g j then c g i j else 0)) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h1 i j
        _ = (∑ i : α, ∑ j : α, if a ≤ lam g i then c g i j else 0) +
            (∑ j : α, ∑ i : α, if a ≤ lam g j then c g i j else 0) := by
            simp_rw [Finset.sum_add_distrib]; rw [Finset.sum_comm (f := fun i j => if a ≤ lam g j then c g i j else 0)]
        _ = _ := by
            congr 1
            · refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
            · refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
    have hrow : ∀ i, (if a ≤ lam g i then ∑ j : α, c g i j else 0) ≤
        lam g i / (4 * a * (Fintype.card α : ℝ)) := fun i => by
      split_ifs with hi
      · rw [(hc_props g).2.1 i]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      · exact div_nonneg (hlam_nn g i) (by positivity)
    have hcol : ∀ j, (if a ≤ lam g j then ∑ i : α, c g i j else 0) ≤
        lam g j / (4 * a * (Fintype.card α : ℝ)) := fun j => by
      split_ifs with hj
      · rw [(hc_props g).2.2 j]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      · exact div_nonneg (hlam_nn g j) (by positivity)
    have htr : ntrace (x g) = (∑ i : α, lam g i) / (Fintype.card α : ℝ) := by
      unfold ntrace
      have h1 := hermFn_re_trace (x g) (hx_psd g).isHermitian id
      rw [hermFn_id] at h1; rw [h1]; rfl
    calc ∑ i : α, ∑ j : α, (if act g i j then c g i j else 0)
        ≤ (∑ i : α, lam g i / (4 * a * (Fintype.card α : ℝ))) +
          (∑ j : α, lam g j / (4 * a * (Fintype.card α : ℝ))) :=
          hsplit.trans (add_le_add (Finset.sum_le_sum fun i _ => hrow i)
            (Finset.sum_le_sum fun j _ => hcol j))
      _ = ntrace (x g) / (2 * a) := by
          rw [← Finset.sum_div, htr]
          field_simp [ha.ne', hα.ne']; ring
  have hEg : ∀ g, energy u (x g) = ∑ i, ∑ j, c g i j * (lam g i - lam g j) ^ 2 := fun g => by
    have h := energy_hermFn_formula hu (hx_psd g).isHermitian id
    rwa [hermFn_id] at h
  have hEs : ∀ k : Fin m, ∀ g : γ,
      energy u (hermFn (x g) (hx_psd g).isHermitian (fun t => if s k ≤ t then 1 else 0)) =
        ∑ i, ∑ j, (if act g i j then c g i j else 0) *
          (if (s k ≤ lam g i) ≠ (s k ≤ lam g j) then (1 : ℝ) else 0) := by
    intro k g
    rw [energy_hermFn_formula hu (hx_psd g).isHermitian]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    change c g i j * ((if s k ≤ lam g i then (1 : ℝ) else 0) - (if s k ≤ lam g j then 1 else 0)) ^ 2 = _
    by_cases hact : act g i j
    · rw [if_pos hact]
      congr 1
      by_cases hi : s k ≤ lam g i <;> by_cases hj : s k ≤ lam g j <;> simp [hi, hj]
    · rw [if_neg hact, zero_mul]
      have hi : ¬ (a ≤ lam g i) := fun h => hact (Or.inl h)
      have hj : ¬ (a ≤ lam g j) := fun h => hact (Or.inr h)
      have his : ¬ (s k ≤ lam g i) := fun h => hi ((hs k).1.le.trans h)
      have hjs : ¬ (s k ≤ lam g j) := fun h => hj ((hs k).1.le.trans h)
      simp [his, hjs]
  have havg : ∑ k : Fin m, w k *
        ∑ g : γ, energy u (hermFn (x g) (hx_psd g).isHermitian (fun t => if s k ≤ t then 1 else 0)) ≤
      Real.sqrt (((∑ g : γ, ntrace (x g)) / (2 * a)) * ∑ g : γ, energy u (x g)) := by
    simp_rw [hEs]
    let d_w : γ × α × α → ℝ := fun p => if act p.1 p.2.1 p.2.2 then c p.1 p.2.1 p.2.2 else 0
    have hd_nn : ∀ p, 0 ≤ d_w p := fun p => by
      dsimp only [d_w]; split_ifs; exact (hc_props p.1).1 _ _; exact le_rfl
    have hstep1 : ∑ k : Fin m, w k * ∑ g : γ, ∑ i : α, ∑ j : α,
          (if act g i j then c g i j else 0) *
            (if (s k ≤ lam g i) ≠ (s k ≤ lam g j) then (1 : ℝ) else 0) ≤
        ∑ p : γ × α × α, d_w p * |lam p.1 p.2.1 - lam p.1 p.2.2| := by
      have hrew : ∑ k : Fin m, w k * ∑ g : γ, ∑ i : α, ∑ j : α,
            (if act g i j then c g i j else 0) *
              (if (s k ≤ lam g i) ≠ (s k ≤ lam g j) then (1 : ℝ) else 0) =
          ∑ p : γ × α × α, d_w p * ∑ k : Fin m, w k *
            (if (s k ≤ lam p.1 p.2.1) ≠ (s k ≤ lam p.1 p.2.2) then (1 : ℝ) else 0) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Finset.sum_comm, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        refine Finset.sum_congr rfl fun k _ => by dsimp only [d_w]; ring
      rw [hrew]
      refine Finset.sum_le_sum fun p _ => ?_
      have hmi : lam p.1 p.2.1 ∈ S := Finset.mem_biUnion.2
        ⟨p.1, Finset.mem_univ _, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      have hmj : lam p.1 p.2.2 ∈ S := Finset.mem_biUnion.2
        ⟨p.1, Finset.mem_univ _, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      exact mul_le_mul_of_nonneg_left (hpair _ hmi _ hmj) (hd_nn p)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (γ × α × α))
      (fun p => Real.sqrt (d_w p))
      (fun p => Real.sqrt (d_w p) * |lam p.1 p.2.1 - lam p.1 p.2.2|)
    have hlhs : (∑ p : γ × α × α, Real.sqrt (d_w p) *
        (Real.sqrt (d_w p) * |lam p.1 p.2.1 - lam p.1 p.2.2|)) =
        ∑ p : γ × α × α, d_w p * |lam p.1 p.2.1 - lam p.1 p.2.2| :=
      Finset.sum_congr rfl fun p _ => by rw [← mul_assoc, Real.mul_self_sqrt (hd_nn p)]
    have hr1 : ∑ p : γ × α × α, Real.sqrt (d_w p) ^ 2 ≤ (∑ g : γ, ntrace (x g)) / (2 * a) := by
      have heq : ∑ p : γ × α × α, Real.sqrt (d_w p) ^ 2 =
          ∑ g : γ, ∑ i : α, ∑ j : α, if act g i j then c g i j else 0 := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Real.sq_sqrt (hd_nn (g, i, j))
      rw [heq]; exact hact_sum
    have hr2 : ∑ p : γ × α × α, (Real.sqrt (d_w p) * |lam p.1 p.2.1 - lam p.1 p.2.2|) ^ 2 ≤
        ∑ g : γ, energy u (x g) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_le_sum fun g _ => ?_
      rw [hEg g, Fintype.sum_prod_type]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      rw [mul_pow, Real.sq_sqrt (hd_nn (g, i, j)), sq_abs]
      dsimp only [d_w]
      split_ifs
      · exact le_rfl
      · rw [zero_mul]; exact mul_nonneg ((hc_props g).1 i j) (sq_nonneg _)
    rw [hlhs] at hcs
    have hnn1 : 0 ≤ ∑ p : γ × α × α, Real.sqrt (d_w p) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hnn2 : 0 ≤ ∑ p : γ × α × α, (Real.sqrt (d_w p) * |lam p.1 p.2.1 - lam p.1 p.2.2|) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hnn_sum : 0 ≤ ∑ p : γ × α × α, d_w p * |lam p.1 p.2.1 - lam p.1 p.2.2| :=
      Finset.sum_nonneg fun p _ => mul_nonneg (hd_nn p) (abs_nonneg _)
    have hprod : (∑ p : γ × α × α, d_w p * |lam p.1 p.2.1 - lam p.1 p.2.2|) ^ 2 ≤
        ((∑ g : γ, ntrace (x g)) / (2 * a)) * ∑ g : γ, energy u (x g) :=
      hcs.trans (mul_le_mul hr1 hr2 hnn2 (hnn1.trans hr1))
    have hsq := Real.sqrt_le_sqrt hprod
    rw [Real.sqrt_sq hnn_sum] at hsq
    exact hstep1.trans hsq
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  obtain ⟨k0, _, hk0⟩ := Finset.exists_min_image Finset.univ
    (fun k : Fin m => ∑ g : γ, energy u (hermFn (x g) (hx_psd g).isHermitian
      (fun t => if s k ≤ t then 1 else 0))) hne
  refine ⟨s k0, ⟨(hs k0).1, (hs k0).2.1⟩, fun g i hi => (hs k0).2.2 (Finset.mem_biUnion.2
    ⟨g, Finset.mem_univ _, hi ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩), ?_⟩
  have hba : 0 < b - a := sub_pos.2 hab
  have hmin : (b - a) * ∑ g : γ, energy u (hermFn (x g) (hx_psd g).isHermitian
        (fun t => if s k0 ≤ t then 1 else 0)) ≤
      Real.sqrt (((∑ g : γ, ntrace (x g)) / (2 * a)) * ∑ g : γ, energy u (x g)) := by
    calc (b - a) * _ = ∑ k : Fin m, w k * ∑ g : γ, energy u (hermFn (x g) (hx_psd g).isHermitian
            (fun t => if s k0 ≤ t then 1 else 0)) := by rw [← Finset.sum_mul, hw_sum]
      _ ≤ ∑ k : Fin m, w k * ∑ g : γ, energy u (hermFn (x g) (hx_psd g).isHermitian
            (fun t => if s k ≤ t then 1 else 0)) :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hk0 k (Finset.mem_univ k)) (hw_pos k).le
      _ ≤ _ := havg
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hba]
  linarith

/- ### Section 3: Proof of H2 (Alekseev-Liu-Thom Lemma 3.2 `phy:resolvents` + Lemma 3.3 `phy:covariance`) -/

/-- Inverse of a strictly positive Hermitian matrix `A ≥ c • 1` (`c > 0`) via spectral calculus. -/
noncomputable def posInv {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) (hA : A.IsHermitian) : Matrix α α ℂ :=
  hermFn A hA (fun t => t⁻¹)

lemma posInv_props {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hA : A.IsHermitian) {c : ℝ} (hc : 0 < c)
    (hA_ge : (A - ((c : ℝ) : ℂ) • (1 : Matrix α α ℂ)).PosSemidef) :
    (posInv A hA).IsHermitian ∧ (posInv A hA).PosSemidef ∧
    posInv A hA * A = 1 ∧ A * posInv A hA = 1 ∧ OpBound (posInv A hA) c⁻¹ := by
  have heig : ∀ i, c ≤ hA.eigenvalues i := hermFn_eig_bounds_of_posSemidef hA hA_ge
  refine ⟨hermFn_isHermitian _ _ _, hermFn_posSemidef_of_nonneg A hA _ fun i => inv_nonneg.2 (le_trans hc.le (heig i)), ?_, ?_, ?_⟩
  · dsimp only [posInv]
    conv_lhs => arg 2; rw [← hermFn_id A hA]
    rw [hermFn_mul]
    calc hermFn A hA (fun t => t⁻¹ * id t) = hermFn A hA (fun _ => 1) :=
          hermFn_congr A hA fun i => inv_mul_cancel₀ (lt_of_lt_of_le hc (heig i)).ne'
      _ = 1 := hermFn_one A hA
  · dsimp only [posInv]
    conv_lhs => arg 1; rw [← hermFn_id A hA]
    rw [hermFn_mul]
    calc hermFn A hA (fun t => id t * t⁻¹) = hermFn A hA (fun _ => 1) :=
          hermFn_congr A hA fun i => mul_inv_cancel₀ (lt_of_lt_of_le hc (heig i)).ne'
      _ = 1 := hermFn_one A hA
  · refine hermFn_opBound A hA _ (inv_nonneg.2 hc.le) fun i => ?_
    have hi : 0 < hA.eigenvalues i := lt_of_lt_of_le hc (heig i)
    rw [abs_of_pos (inv_pos.2 hi)]
    exact inv_anti₀ hc (heig i)

/-- Operator anti-monotonicity of inverse: `0 < c • 1 ≤ M ≤ N` implies `N⁻¹ ≤ M⁻¹`. -/
lemma posInv_anti {α : Type*} [Fintype α] [DecidableEq α]
    {M N : Matrix α α ℂ} {c : ℝ} (hc : 0 < c)
    (hM_ge : (M - ((c : ℝ) : ℂ) • (1 : Matrix α α ℂ)).PosSemidef)
    (hMN : (N - M).PosSemidef) :
    ∀ (hMh : M.IsHermitian) (hNh : N.IsHermitian), (posInv M hMh - posInv N hNh).PosSemidef := by
  intro hMh hNh
  have hN_ge : (N - ((c : ℝ) : ℂ) • (1 : Matrix α α ℂ)).PosSemidef := by
    have : N - ((c : ℝ) : ℂ) • 1 = (N - M) + (M - ((c : ℝ) : ℂ) • 1) := by abel
    rw [this]; exact hMN.add hM_ge
  have hMp := posInv_props hMh hc hM_ge
  have hNp := posInv_props hNh hc hN_ge
  let DM := posInv M hMh
  let DN := posInv N hNh
  have hDM_sa : DM.IsHermitian := hMp.1
  have hDN_sa : DN.IsHermitian := hNp.1
  have hDM_M : DM * M = 1 := hMp.2.2.1
  have hM_DM : M * DM = 1 := hMp.2.2.2.1
  have hDN_N : DN * N = 1 := hNp.2.2.1
  have hN_DN : N * DN = 1 := hNp.2.2.2.1
  have hDM_psd : DM.PosSemidef := hMp.2.1
  have hDN_psd : DN.PosSemidef := hNp.2.1
  -- X := M^{-1/2} N M^{-1/2} ≥ 1, so X^{-1} ≤ 1, hence DN = M^{-1/2} X^{-1} M^{-1/2} ≤ DM
  have hM_eig : ∀ i, c ≤ hMh.eigenvalues i := hermFn_eig_bounds_of_posSemidef hMh hM_ge
  let Mh := hermFn M hMh Real.sqrt
  let Mi := hermFn M hMh (fun t => (Real.sqrt t)⁻¹)
  have hMh_sa : Mh.IsHermitian := hermFn_isHermitian _ _ _
  have hMi_sa : Mi.IsHermitian := hermFn_isHermitian _ _ _
  have hMi_sq : Mi * Mi = DM := by
    dsimp only [Mi, DM, posInv]; rw [hermFn_mul]
    refine hermFn_congr M hMh fun i => ?_
    have hi : 0 < hMh.eigenvalues i := lt_of_lt_of_le hc (hM_eig i)
    rw [← mul_inv, Real.mul_self_sqrt hi.le]
  have hMh_sq : Mh * Mh = M := by
    dsimp only [Mh]; rw [hermFn_mul]
    conv_rhs => rw [← hermFn_id M hMh]
    exact hermFn_congr M hMh fun i => Real.mul_self_sqrt (le_trans hc.le (hM_eig i))
  have hMi_Mh : Mi * Mh = 1 := by
    dsimp only [Mi, Mh]; rw [hermFn_mul]
    calc hermFn M hMh (fun t => (Real.sqrt t)⁻¹ * Real.sqrt t) = hermFn M hMh (fun _ => 1) :=
          hermFn_congr M hMh fun i => inv_mul_cancel₀ (Real.sqrt_pos.2 (lt_of_lt_of_le hc (hM_eig i))).ne'
      _ = 1 := hermFn_one M hMh
  have hMh_Mi : Mh * Mi = 1 := by
    dsimp only [Mi, Mh]; rw [hermFn_mul]
    calc hermFn M hMh (fun t => Real.sqrt t * (Real.sqrt t)⁻¹) = hermFn M hMh (fun _ => 1) :=
          hermFn_congr M hMh fun i => mul_inv_cancel₀ (Real.sqrt_pos.2 (lt_of_lt_of_le hc (hM_eig i))).ne'
      _ = 1 := hermFn_one M hMh
  let X := Mi * N * Mi
  have hX_ge1 : (X - 1).PosSemidef := by
    have h1 := hMN.conjTranspose_mul_mul_same Mi
    rw [hMi_sa.eq, Matrix.mul_sub, Matrix.sub_mul] at h1
    have hMiMMi : Mi * M * Mi = 1 := by
      calc Mi * M * Mi = Mi * (Mh * Mh) * Mi := by rw [hMh_sq]
        _ = (Mi * Mh) * (Mh * Mi) := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hMi_Mh, hMh_Mi, mul_one]
    rwa [hMiMMi] at h1
  have hX_herm : X.IsHermitian := by
    have : X = (X - 1) + 1 := by abel
    rw [this]; exact hX_ge1.isHermitian.add Matrix.isHermitian_one
  have hX_props := posInv_props hX_herm (by norm_num : (0 : ℝ) < 1) (by simpa using hX_ge1)
  have hX_eig : ∀ i, 1 ≤ hX_herm.eigenvalues i := hermFn_eig_bounds_of_posSemidef hX_herm (by simpa using hX_ge1)
  have h1_sub_Xinv : (1 - posInv X hX_herm).PosSemidef := by
    dsimp only [posInv]; rw [← hermFn_one X hX_herm, hermFn_sub]
    refine hermFn_posSemidef_of_nonneg X hX_herm _ fun i => ?_
    have h1 := inv_le_one_of_one_le₀ (hX_eig i); linarith
  have hXinv_eq : posInv X hX_herm = Mh * DN * Mh := by
    have hprod : (Mh * DN * Mh) * X = 1 := by
      dsimp only [X]
      calc Mh * DN * Mh * (Mi * N * Mi) = Mh * DN * (Mh * Mi) * N * Mi := by simp only [Matrix.mul_assoc]
        _ = Mh * (DN * N) * Mi := by rw [hMh_Mi, mul_one]; simp only [Matrix.mul_assoc]
        _ = Mh * Mi := by rw [hDN_N, mul_one]
        _ = 1 := hMh_Mi
    have hX_inv : X * posInv X hX_herm = 1 := hX_props.2.2.2.1
    calc posInv X hX_herm = 1 * posInv X hX_herm := (one_mul _).symm
      _ = ((Mh * DN * Mh) * X) * posInv X hX_herm := by rw [hprod]
      _ = (Mh * DN * Mh) * (X * posInv X hX_herm) := by rw [Matrix.mul_assoc]
      _ = Mh * DN * Mh := by rw [hX_inv, mul_one]
  have hconj := h1_sub_Xinv.conjTranspose_mul_mul_same Mi
  rw [hMi_sa.eq, Matrix.mul_sub, Matrix.sub_mul, mul_one, hMi_sq, hXinv_eq] at hconj
  have hsimp : Mi * (Mh * DN * Mh) * Mi = DN := by
    calc Mi * (Mh * DN * Mh) * Mi = (Mi * Mh) * DN * (Mh * Mi) := by simp only [Matrix.mul_assoc]
      _ = DN := by rw [hMi_Mh, hMh_Mi, one_mul, mul_one]
  rwa [hsimp] at hconj

set_option maxHeartbeats 600000 in
/-- Lemma 3.2 (`phy:resolvents`) for a self-adjoint unitary (`uᴴ = u`, `u * u = 1`), zero-calculus proof. -/
lemma lemma_resolvents_sa {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ}
    {u : Matrix α α ℂ} (hu_sa : uᴴ = u) (hu_sq : u * u = 1)
    (f : Fin m → Matrix α α ℂ) (hf : ∀ i, IsProj (f i))
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    let S : Fin m → Matrix α α ℂ := fun i => ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.1 < i.1), f j
    let D : Fin m → Matrix α α ℂ := fun i =>
      posInv (((lam : ℝ) : ℂ) • 1 + S i) (by
        have hS : (S i).PosSemidef := by
          have : ∀ s : Finset (Fin m), (∑ j ∈ s, f j).PosSemidef := fun s => by
            classical induction s using Finset.induction_on with
            | empty => simp [Matrix.PosSemidef.zero]
            | insert a t ha ih => rw [Finset.sum_insert ha]; exact (hf a).posSemidef.add ih
          exact this _
        have hlam_h : (((lam : ℝ) : ℂ) • (1 : Matrix α α ℂ)).IsHermitian := by
          change (((lam : ℝ) : ℂ) • (1 : Matrix α α ℂ))ᴴ = _
          rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal]
        exact hlam_h.add hS.isHermitian)
    ∑ i : Fin m, ss ((u * D i - D i * u) * f i) ≤ 74 * lam⁻¹ ^ 3 * ∑ i : Fin m, ss (u * f i - f i * u) := by
  classical
  intro S D
  have hu_mem : u ∈ Matrix.unitaryGroup α ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']; change uᴴ * u = 1; rw [hu_sa, hu_sq]
  have hS_psd : ∀ s : Finset (Fin m), (∑ j ∈ s, f j).PosSemidef := fun s => by
    induction s using Finset.induction_on with
    | empty => simp [Matrix.PosSemidef.zero]
    | insert a t ha ih => rw [Finset.sum_insert ha]; exact (hf a).posSemidef.add ih
  have hpos_ge : ∀ (A : Matrix α α ℂ), A.PosSemidef →
      ((((lam : ℝ) : ℂ) • (1 : Matrix α α ℂ) + A) - ((lam : ℝ) : ℂ) • 1).PosSemidef := fun A hA => by
    simpa using hA
  have hpos_herm : ∀ (A : Matrix α α ℂ), A.PosSemidef → (((lam : ℝ) : ℂ) • (1 : Matrix α α ℂ) + A).IsHermitian := fun A hA => by
    have hlam_h : (((lam : ℝ) : ℂ) • (1 : Matrix α α ℂ)).IsHermitian := by
      change (((lam : ℝ) : ℂ) • (1 : Matrix α α ℂ))ᴴ = _
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal]
    exact hlam_h.add hA.isHermitian
  -- Nonnegativity of H(A) := Re tr(A u A⁻¹ u) - |α|
  have hH_nn : ∀ (A : Matrix α α ℂ) (hA_psd : A.PosSemidef),
      let M := ((lam : ℝ) : ℂ) • (1 : Matrix α α ℂ) + A
      let hM := hpos_herm A hA_psd
      (Fintype.card α : ℝ) ≤ ((M * u * posInv M hM * u).trace).re := fun A hA_psd => by
    intro M hM
    have hMp := posInv_props hM hlam0 (hpos_ge A hA_psd)
    have hM_eig : ∀ i, lam ≤ hM.eigenvalues i := hermFn_eig_bounds_of_posSemidef hM (hpos_ge A hA_psd)
    let Mh := hermFn M hM Real.sqrt
    let Mi := hermFn M hM (fun t => (Real.sqrt t)⁻¹)
    have hMh_sa : Mh.IsHermitian := hermFn_isHermitian _ _ _
    have hMi_sa : Mi.IsHermitian := hermFn_isHermitian _ _ _
    have hMh_sq : Mh * Mh = M := by
      dsimp only [Mh]; rw [hermFn_mul]; conv_rhs => rw [← hermFn_id M hM]
      exact hermFn_congr M hM fun i => Real.mul_self_sqrt (le_trans hlam0.le (hM_eig i))
    have hMi_sq : Mi * Mi = posInv M hM := by
      dsimp only [Mi, posInv]; rw [hermFn_mul]
      exact hermFn_congr M hM fun i => by rw [← mul_inv, Real.mul_self_sqrt (le_trans hlam0.le (hM_eig i))]
    have hMi_Mh : Mi * Mh = 1 := by
      dsimp only [Mi, Mh]; rw [hermFn_mul]
      calc hermFn M hM (fun t => (Real.sqrt t)⁻¹ * Real.sqrt t) = hermFn M hM (fun _ => 1) :=
            hermFn_congr M hM fun i => inv_mul_cancel₀ (Real.sqrt_pos.2 (lt_of_lt_of_le hlam0 (hM_eig i))).ne'
        _ = 1 := hermFn_one M hM
    let Z := Mi * (u * M - M * u) * Mi
    have hssZ : 0 ≤ ss Z := ss_nonneg Z
    have hZ_tr : ss Z = 2 * (((M * u * posInv M hM * u).trace).re - (Fintype.card α : ℝ)) := by
      rw [← re_trace_conjTranspose_mul_self]
      have hZ_eq : Z = Mi * u * Mh - Mh * u * Mi := by
        dsimp only [Z]; rw [mul_sub, sub_mul]
        have h1 : Mi * (u * M) * Mi = Mi * u * Mh := by
          calc Mi * (u * M) * Mi = Mi * u * (Mh * Mh) * Mi := by rw [hMh_sq]; simp only [Matrix.mul_assoc]
            _ = Mi * u * Mh * (Mh * Mi) := by simp only [Matrix.mul_assoc]
            _ = Mi * u * Mh := by
                have hMhMi : Mh * Mi = 1 := by
                  have := congrArg Matrix.conjTranspose hMi_Mh
                  rwa [Matrix.conjTranspose_mul, hMh_sa.eq, hMi_sa.eq, Matrix.conjTranspose_one] at this
                rw [hMhMi, mul_one]
        have h2 : Mi * (M * u) * Mi = Mh * u * Mi := by
          calc Mi * (M * u) * Mi = Mi * ((Mh * Mh) * u) * Mi := by rw [hMh_sq]
            _ = (Mi * Mh) * Mh * u * Mi := by simp only [Matrix.mul_assoc]
            _ = Mh * u * Mi := by rw [hMi_Mh, one_mul]
        rw [h1, h2]
      have hZ_sk : Zᴴ = -Z := by
        rw [hZ_eq, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hMh_sa.eq, hMi_sa.eq, hu_sa]
        simp only [Matrix.mul_assoc]; abel
      have hZZ : (Zᴴ * Z).trace = 2 * (M * u * posInv M hM * u).trace - 2 * ((Fintype.card α : ℝ) : ℂ) := by
        rw [hZ_sk, neg_mul, Matrix.trace_neg, hZ_eq, sub_mul, mul_sub, mul_sub,
          Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub]
        have hMhMi : Mh * Mi = 1 := by
          have := congrArg Matrix.conjTranspose hMi_Mh
          rwa [Matrix.conjTranspose_mul, hMh_sa.eq, hMi_sa.eq, Matrix.conjTranspose_one] at this
        have ht1 : (Mi * u * Mh * (Mi * u * Mh)).trace = ((Fintype.card α : ℝ) : ℂ) := by
          calc (Mi * u * Mh * (Mi * u * Mh)).trace = (Mi * u * (Mh * Mi) * u * Mh).trace := by simp only [Matrix.mul_assoc]
            _ = (Mi * (u * u) * Mh).trace := by rw [hMhMi, mul_one]; simp only [Matrix.mul_assoc]
            _ = (Mi * Mh).trace := by rw [hu_sq, mul_one]
            _ = (1 : Matrix α α ℂ).trace := by rw [hMi_Mh]
            _ = ((Fintype.card α : ℝ) : ℂ) := by simp [Matrix.trace_one]
        have ht4 : (Mh * u * Mi * (Mh * u * Mi)).trace = ((Fintype.card α : ℝ) : ℂ) := by
          calc (Mh * u * Mi * (Mh * u * Mi)).trace = (Mh * u * (Mi * Mh) * u * Mi).trace := by simp only [Matrix.mul_assoc]
            _ = (Mh * (u * u) * Mi).trace := by rw [hMi_Mh, mul_one]; simp only [Matrix.mul_assoc]
            _ = (Mh * Mi).trace := by rw [hu_sq, mul_one]
            _ = (1 : Matrix α α ℂ).trace := by rw [hMhMi]
            _ = ((Fintype.card α : ℝ) : ℂ) := by simp [Matrix.trace_one]
        have ht2 : (Mi * u * Mh * (Mh * u * Mi)).trace = (M * u * posInv M hM * u).trace := by
          calc (Mi * u * Mh * (Mh * u * Mi)).trace = (Mi * (u * (Mh * Mh) * u * Mi)).trace := by simp only [Matrix.mul_assoc]
            _ = (u * M * u * (Mi * Mi)).trace := by rw [hMh_sq, Matrix.trace_mul_comm Mi]; simp only [Matrix.mul_assoc]
            _ = (u * (M * u * posInv M hM)).trace := by rw [hMi_sq]; simp only [Matrix.mul_assoc]
            _ = (M * u * posInv M hM * u).trace := Matrix.trace_mul_comm u _
        have ht3 : (Mh * u * Mi * (Mi * u * Mh)).trace = (M * u * posInv M hM * u).trace := by
          calc (Mh * u * Mi * (Mi * u * Mh)).trace = (Mh * (u * (Mi * Mi) * u * Mh)).trace := by simp only [Matrix.mul_assoc]
            _ = (u * posInv M hM * u * (Mh * Mh)).trace := by rw [hMi_sq, Matrix.trace_mul_comm Mh]; simp only [Matrix.mul_assoc]
            _ = (M * (u * posInv M hM * u)).trace := by rw [hMh_sq, Matrix.trace_mul_comm]
            _ = (M * u * posInv M hM * u).trace := by simp only [Matrix.mul_assoc]
        rw [ht1, ht2, ht3, ht4]; ring
      rw [hZZ, Complex.sub_re, show (2 : ℂ) = ((2 : ℝ) : ℂ) from rfl, Complex.re_ofReal_mul,
        Complex.re_ofReal_mul, Complex.ofReal_re]
      ring
    linarith
  -- One finite step bound for A(t) = lam • 1 + S_i + t • f_i, t' = t + h
  have hstep : ∀ (i : Fin m) (t h : ℝ) (ht : 0 ≤ t) (hh : 0 < h) (_hth : t + h ≤ 1),
      let A := ((lam : ℝ) : ℂ) • (1 : Matrix α α ℂ) + (S i + ((t : ℝ) : ℂ) • f i)
      let A' := ((lam : ℝ) : ℂ) • (1 : Matrix α α ℂ) + (S i + (((t + h : ℝ) : ℂ) • f i))
      have hAp : (S i + ((t : ℝ) : ℂ) • f i).PosSemidef :=
        (hS_psd _).add ((hf i).posSemidef.smul (Complex.le_def.2 ⟨by simp [ht], by simp⟩))
      have hA'p : (S i + (((t + h : ℝ) : ℂ) • f i)).PosSemidef :=
        (hS_psd _).add ((hf i).posSemidef.smul (Complex.le_def.2 ⟨by simp; linarith, by simp⟩))
      let Dt := posInv A (hpos_herm _ hAp)
      let Dt' := posInv A' (hpos_herm _ hA'p)
      ((A' * u * Dt' * u).trace).re - ((A * u * Dt * u).trace).re ≤
        h * (lam⁻¹ * ss (u * f i - f i * u) - (lam / 2) * ss ((u * Dt - Dt * u) * f i)) +
        h ^ 2 * ((Fintype.card α : ℝ) * (lam⁻¹ ^ 2 + (1 + (m : ℝ) + 1) * lam⁻¹ ^ 3)) := by
    intro i t h ht hh hth A A' hAp hA'p Dt Dt'
    have hDp := posInv_props (hpos_herm _ hAp) hlam0 (hpos_ge _ hAp)
    have hD'p := posInv_props (hpos_herm _ hA'p) hlam0 (hpos_ge _ hA'p)
    have hDt_sa : Dt.IsHermitian := hermFn_isHermitian _ _ _
    have hDt'_sa : Dt'.IsHermitian := hermFn_isHermitian _ _ _
    have hDt_A : Dt * A = 1 := hDp.2.2.1
    have hA_Dt : A * Dt = 1 := hDp.2.2.2.1
    have hDt'_A' : Dt' * A' = 1 := hD'p.2.2.1
    have hA'_Dt' : A' * Dt' = 1 := hD'p.2.2.2.1
    have hDt_op : OpBound Dt lam⁻¹ := hDp.2.2.2.2
    have hDt'_op : OpBound Dt' lam⁻¹ := hD'p.2.2.2.2
    let B := u * A * u
    let B' := u * A' * u
    let Bi := u * Dt * u
    let Bi' := u * Dt' * u
    have hA'_diff : A' - A = ((h : ℝ) : ℂ) • f i := by
      dsimp only [A, A']; ext r c; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      push_cast; ring
    have hres : Dt' - Dt = -(((h : ℝ) : ℂ) • (Dt' * f i * Dt)) := by
      calc Dt' - Dt = Dt' * 1 - 1 * Dt := by rw [mul_one, one_mul]
        _ = Dt' * (A * Dt) - (Dt' * A') * Dt := by rw [hA_Dt, hDt'_A']
        _ = -(Dt' * (A' - A) * Dt) := by rw [mul_sub, sub_mul]; simp only [Matrix.mul_assoc]; abel
        _ = -(((h : ℝ) : ℂ) • (Dt' * f i * Dt)) := by rw [hA'_diff, Matrix.mul_smul, Matrix.smul_mul]
    have hB_tr : (A' * u * Dt' * u).trace - (A * u * Dt * u).trace =
        ((h : ℝ) : ℂ) * ((f i * Bi).trace - (f i * (Dt * B * Dt)).trace) +
        ((h : ℝ) : ℂ) ^ 2 * ((f i * (Dt * B * Dt' * f i * Dt)).trace - (f i * (u * Dt' * f i * Dt * u)).trace) := by
      have h1 : (A' * u * Dt' * u).trace = (B' * Dt').trace := by
        dsimp only [B']
        calc (A' * u * Dt' * u).trace = (u * (A' * u * Dt')).trace := Matrix.trace_mul_comm _ u
          _ = ((u * A' * u) * Dt').trace := congrArg Matrix.trace (by simp only [Matrix.mul_assoc])
      have h2 : (A * u * Dt * u).trace = (B * Dt).trace := by
        dsimp only [B]
        calc (A * u * Dt * u).trace = (u * (A * u * Dt)).trace := Matrix.trace_mul_comm _ u
          _ = ((u * A * u) * Dt).trace := congrArg Matrix.trace (by simp only [Matrix.mul_assoc])
      have hB'_eq : B' = B + ((h : ℝ) : ℂ) • (u * f i * u) := by
        dsimp only [B, B']
        have : A' = A + ((h : ℝ) : ℂ) • f i := by rw [← hA'_diff]; abel
        rw [this, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul]
      have hsplit : (B' * Dt').trace - (B * Dt).trace =
          ((h : ℝ) : ℂ) * (f i * Bi').trace + (B * (Dt' - Dt)).trace := by
        rw [hB'_eq, add_mul, Matrix.trace_add, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
          mul_sub, Matrix.trace_sub]
        have hfu : (u * f i * u * Dt').trace = (f i * Bi').trace := by
          dsimp only [Bi']; rw [Matrix.mul_assoc (u * f i) u Dt', Matrix.trace_mul_comm (u * f i),
            ← Matrix.mul_assoc (u * Dt') u (f i), Matrix.trace_mul_comm _ (f i)]
        rw [hfu]; ring
      rw [h1, h2, hsplit, hres, mul_neg, Matrix.mul_smul, Matrix.trace_neg, Matrix.trace_smul, smul_eq_mul]
      have hBi'_diff : Bi' = Bi - ((h : ℝ) : ℂ) • (u * Dt' * f i * Dt * u) := by
        dsimp only [Bi, Bi']
        have hDt'_eq : Dt' = Dt - ((h : ℝ) : ℂ) • (Dt' * f i * Dt) := by
          have := hres; rw [sub_eq_iff_eq_add] at this
          calc Dt' = -(((h : ℝ) : ℂ) • (Dt' * f i * Dt)) + Dt := this
            _ = Dt - ((h : ℝ) : ℂ) • (Dt' * f i * Dt) := by abel
        conv_lhs => rw [hDt'_eq]
        rw [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul]; simp only [Matrix.mul_assoc]
      have hDt'_sub : (B * (Dt' * f i * Dt)).trace =
          (f i * (Dt * B * Dt)).trace - ((h : ℝ) : ℂ) * (f i * (Dt * B * Dt' * f i * Dt)).trace := by
        have hDt'_eq : Dt' = Dt - ((h : ℝ) : ℂ) • (Dt' * f i * Dt) := by
          have := hres; rw [sub_eq_iff_eq_add] at this
          calc Dt' = -(((h : ℝ) : ℂ) • (Dt' * f i * Dt)) + Dt := this
            _ = Dt - ((h : ℝ) : ℂ) • (Dt' * f i * Dt) := by abel
        calc (B * (Dt' * f i * Dt)).trace = ((Dt' * f i * Dt) * B).trace := Matrix.trace_mul_comm _ _
          _ = ((Dt' * f i) * (Dt * B)).trace := congrArg Matrix.trace (Matrix.mul_assoc (Dt' * f i) Dt B)
          _ = ((Dt * B) * (Dt' * f i)).trace := Matrix.trace_mul_comm _ _
          _ = ((Dt * B * Dt') * f i).trace := congrArg Matrix.trace (Matrix.mul_assoc (Dt * B) Dt' (f i)).symm
          _ = (f i * (Dt * B * Dt')).trace := Matrix.trace_mul_comm _ (f i)
          _ = (f i * (Dt * B * (Dt - ((h : ℝ) : ℂ) • (Dt' * f i * Dt)))).trace := by conv_lhs => arg 1; arg 2; arg 2; rw [hDt'_eq]
          _ = (f i * (Dt * B * Dt)).trace - ((h : ℝ) : ℂ) * (f i * (Dt * B * Dt' * f i * Dt)).trace := by
              rw [mul_sub, mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
              simp only [Matrix.mul_assoc]
      rw [hBi'_diff, mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, hDt'_sub]
      ring
    -- Evaluate main derivative term: Re tr(f Bi - f Dt B Dt) ≤ lam⁻¹ ss([u, f]) - (lam/2) ss([u, Dt] f)
    let K := Dt - Bi
    have hK_eq : K = u * (u * Dt - Dt * u) := by
      dsimp only [K, Bi]; rw [mul_sub, ← Matrix.mul_assoc u u Dt, hu_sq, one_mul, Matrix.mul_assoc]
    have hDtBDt : Dt * B * Dt = Bi + K + K + K * B * K := by
      have hBiB : Bi * B = 1 := by
        dsimp only [Bi, B]
        calc u * Dt * u * (u * A * u) = u * Dt * (u * u) * A * u := by simp only [Matrix.mul_assoc]
          _ = u * (Dt * A) * u := by rw [hu_sq, mul_one]; simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hDt_A, mul_one, hu_sq]
      have hBBi : B * Bi = 1 := by
        dsimp only [Bi, B]
        calc u * A * u * (u * Dt * u) = u * A * (u * u) * Dt * u := by simp only [Matrix.mul_assoc]
          _ = u * (A * Dt) * u := by rw [hu_sq, mul_one]; simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hA_Dt, mul_one, hu_sq]
      have hDt_eq : Dt = Bi + K := by dsimp only [K]; abel
      calc Dt * B * Dt = (Bi + K) * B * (Bi + K) := by rw [hDt_eq]
        _ = Bi * B * Bi + Bi * B * K + K * B * Bi + K * B * K := by
            rw [add_mul, mul_add, add_mul, add_mul]; abel
        _ = Bi + K + K + K * B * K := by
            rw [hBiB, one_mul, one_mul, Matrix.mul_assoc K B Bi, hBBi, mul_one]
    have h2fK : 2 * (f i * K).trace = ((u * f i - f i * u)ᴴ * (u * Dt - Dt * u)).trace := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hu_sa, (hf i).conjTranspose_eq]
      have h1 : (f i * u - u * f i) * (u * Dt - Dt * u) =
          f i * (u * u) * Dt - f i * u * Dt * u - u * f i * u * Dt + u * f i * Dt * u := by
        rw [sub_mul, mul_sub, mul_sub]; simp only [Matrix.mul_assoc]; abel
      rw [h1, hu_sq, mul_one, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub]
      have ht2 : (f i * u * Dt * u).trace = (f i * Bi).trace := by
        dsimp only [Bi]; exact congrArg Matrix.trace (by simp only [Matrix.mul_assoc])
      have ht3 : (u * f i * u * Dt).trace = (f i * Bi).trace := by
        dsimp only [Bi]; rw [Matrix.mul_assoc (u * f i) u Dt, Matrix.trace_mul_comm (u * f i),
          ← Matrix.mul_assoc (u * Dt) u (f i), Matrix.trace_mul_comm _ (f i)]
      have ht4 : (u * f i * Dt * u).trace = (f i * Dt).trace := by
        rw [Matrix.mul_assoc (u * f i) Dt u, Matrix.trace_mul_comm (u * f i),
          ← Matrix.mul_assoc (Dt * u) u (f i), Matrix.mul_assoc Dt u u, hu_sq, mul_one, Matrix.trace_mul_comm]
      have htrK : (f i * K).trace = (f i * Dt).trace - (f i * Bi).trace := by
        dsimp only [K]; rw [mul_sub, Matrix.trace_sub]
      rw [ht2, ht3, ht4, htrK]; ring
    have hK_sa : Kᴴ = K := by
      dsimp only [K, Bi]; rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        hu_sa, hDt_sa.eq, Matrix.mul_assoc]
    have hB_ge : (B - ((lam : ℝ) : ℂ) • (1 : Matrix α α ℂ)).PosSemidef := by
      have h1 := (hpos_ge _ hAp).conjTranspose_mul_mul_same u
      rwa [hu_sa, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, hu_sq] at h1
    have hKBK_ge : lam * ss ((u * Dt - Dt * u) * f i) ≤ ((f i * (K * B * K)).trace).re := by
      have h1 := hB_ge.conjTranspose_mul_mul_same (K * f i)
      have hKf : (K * f i)ᴴ = f i * K := by rw [Matrix.conjTranspose_mul, hK_sa, (hf i).conjTranspose_eq]
      rw [hKf, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one] at h1
      have htr := posSemidef_re_trace_nonneg h1
      rw [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul] at htr
      have hA : (f i * K * B * (K * f i)).trace = (f i * (K * B * K)).trace := by
        rw [← Matrix.mul_assoc (f i * K * B) K (f i), Matrix.trace_mul_comm _ (f i),
          ← Matrix.mul_assoc (f i) (f i * K * B) K, ← Matrix.mul_assoc (f i) (f i * K) B,
          ← Matrix.mul_assoc (f i) (f i) K, (hf i).2]; simp only [Matrix.mul_assoc]
      have hB' : (f i * K * (K * f i)).trace = ((K * f i)ᴴ * (K * f i)).trace := by rw [hKf]
      have hss_Kf : ss (K * f i) = ss ((u * Dt - Dt * u) * f i) := by
        rw [hK_eq, Matrix.mul_assoc, ss_unitary_mul' hu_mem]
      rw [hA, hB', re_trace_conjTranspose_mul_self, hss_Kf] at htr
      linarith
    have hcross_bd : |(((u * f i - f i * u)ᴴ * (u * Dt - Dt * u)).trace).re| ≤
        lam⁻¹ * ss (u * f i - f i * u) + (lam / 2) * ss ((u * Dt - Dt * u) * f i) := by
      let C := u * Dt - Dt * u
      have hC_sk : Cᴴ = -C := by
        dsimp only [C]; rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          hu_sa, hDt_sa.eq]; abel
      have huf_off : u * f i - f i * u = (1 - f i) * (u * f i - f i * u) * f i + f i * (u * f i - f i * u) * (1 - f i) := by
        have h1 : (1 - f i) * (u * f i - f i * u) * f i = (1 - f i) * u * f i := by
          have h1ff : (1 - f i) * f i = 0 := by rw [sub_mul, one_mul, (hf i).2, sub_self]
          calc (1 - f i) * (u * f i - f i * u) * f i
              = (1 - f i) * u * (f i * f i) - ((1 - f i) * f i) * u * f i := by
                  rw [mul_sub (1 - f i), sub_mul]; simp only [Matrix.mul_assoc]
            _ = (1 - f i) * u * f i := by rw [(hf i).2, h1ff, zero_mul, zero_mul, sub_zero]
        have h2 : f i * (u * f i - f i * u) * (1 - f i) = -(f i * u * (1 - f i)) := by
          have hf1f : f i * (1 - f i) = 0 := by rw [mul_sub, mul_one, (hf i).2, sub_self]
          calc f i * (u * f i - f i * u) * (1 - f i)
              = f i * u * (f i * (1 - f i)) - (f i * f i) * u * (1 - f i) := by
                  rw [mul_sub (f i), sub_mul]; simp only [Matrix.mul_assoc]
            _ = -(f i * u * (1 - f i)) := by rw [hf1f, (hf i).2, mul_zero, zero_sub]
        rw [h1, h2, sub_mul, one_mul, sub_mul, mul_sub, mul_one]; abel
      let C_off := (1 - f i) * C * f i + f i * C * (1 - f i)
      have htr_off : ((u * f i - f i * u)ᴴ * C).trace = ((u * f i - f i * u)ᴴ * C_off).trace := by
        have hdiag : ((u * f i - f i * u)ᴴ * (f i * C * f i + (1 - f i) * C * (1 - f i))).trace = 0 := by
          rw [huf_off, Matrix.conjTranspose_add, add_mul, mul_add, mul_add, Matrix.trace_add,
            Matrix.trace_add, Matrix.trace_add]
          have hf1f : f i * (1 - f i) = 0 := by rw [mul_sub, mul_one, (hf i).2, sub_self]
          have h1ff : (1 - f i) * f i = 0 := by rw [sub_mul, one_mul, (hf i).2, sub_self]
          have ht1 : (((1 - f i) * (u * f i - f i * u) * f i)ᴴ * (f i * C * f i)).trace = 0 := by
            rw [Matrix.trace_mul_comm, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, (hf i).one_sub.conjTranspose_eq]
            have : f i * C * f i * ((f i)ᴴ * ((u * f i - f i * u)ᴴ * (1 - f i))) =
                (f i * C * f i * (f i)ᴴ * (u * f i - f i * u)ᴴ) * (1 - f i) := by simp only [Matrix.mul_assoc]
            rw [this, Matrix.trace_mul_comm _ (1 - f i)]
            have : (1 - f i) * (f i * C * f i * (f i)ᴴ * (u * f i - f i * u)ᴴ) =
                ((1 - f i) * f i) * (C * f i * (f i)ᴴ * (u * f i - f i * u)ᴴ) := by simp only [Matrix.mul_assoc]
            rw [this, h1ff, zero_mul, Matrix.trace_zero]
          have ht2 : (((1 - f i) * (u * f i - f i * u) * f i)ᴴ * ((1 - f i) * C * (1 - f i))).trace = 0 := by
            rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, (hf i).conjTranspose_eq]
            have : f i * ((u * f i - f i * u)ᴴ * (1 - f i)ᴴ) * ((1 - f i) * C * (1 - f i)) =
                f i * ((u * f i - f i * u)ᴴ * (1 - f i)ᴴ * (1 - f i) * C * (1 - f i)) := by simp only [Matrix.mul_assoc]
            rw [this, Matrix.trace_mul_comm (f i)]
            have : (u * f i - f i * u)ᴴ * (1 - f i)ᴴ * (1 - f i) * C * (1 - f i) * f i =
                ((u * f i - f i * u)ᴴ * (1 - f i)ᴴ * (1 - f i) * C) * ((1 - f i) * f i) := by simp only [Matrix.mul_assoc]
            rw [this, h1ff, mul_zero, Matrix.trace_zero]
          have ht3 : ((f i * (u * f i - f i * u) * (1 - f i))ᴴ * (f i * C * f i)).trace = 0 := by
            rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, (hf i).one_sub.conjTranspose_eq]
            have : (1 - f i) * ((u * f i - f i * u)ᴴ * (f i)ᴴ) * (f i * C * f i) =
                (1 - f i) * ((u * f i - f i * u)ᴴ * (f i)ᴴ * f i * C * f i) := by simp only [Matrix.mul_assoc]
            rw [this, Matrix.trace_mul_comm (1 - f i)]
            have : (u * f i - f i * u)ᴴ * (f i)ᴴ * f i * C * f i * (1 - f i) =
                ((u * f i - f i * u)ᴴ * (f i)ᴴ * f i * C) * (f i * (1 - f i)) := by simp only [Matrix.mul_assoc]
            rw [this, hf1f, mul_zero, Matrix.trace_zero]
          have ht4 : ((f i * (u * f i - f i * u) * (1 - f i))ᴴ * ((1 - f i) * C * (1 - f i))).trace = 0 := by
            rw [Matrix.trace_mul_comm, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, (hf i).conjTranspose_eq]
            have : (1 - f i) * C * (1 - f i) * ((1 - f i)ᴴ * ((u * f i - f i * u)ᴴ * f i)) =
                ((1 - f i) * C * (1 - f i) * (1 - f i)ᴴ * (u * f i - f i * u)ᴴ) * f i := by simp only [Matrix.mul_assoc]
            rw [this, Matrix.trace_mul_comm _ (f i)]
            have : f i * ((1 - f i) * C * (1 - f i) * (1 - f i)ᴴ * (u * f i - f i * u)ᴴ) =
                (f i * (1 - f i)) * (C * (1 - f i) * (1 - f i)ᴴ * (u * f i - f i * u)ᴴ) := by simp only [Matrix.mul_assoc]
            rw [this, hf1f, zero_mul, Matrix.trace_zero]
          rw [ht1, ht2, ht3, ht4]; simp
        have hC_sp : C = C_off + (f i * C * f i + (1 - f i) * C * (1 - f i)) := by
          dsimp only [C_off]
          rw [sub_mul (1 : Matrix α α ℂ) (f i) C, one_mul, sub_mul C (f i * C) (f i),
            mul_sub (f i * C) (1 : Matrix α α ℂ) (f i), mul_one,
            mul_sub (C - f i * C) (1 : Matrix α α ℂ) (f i), mul_one, sub_mul C (f i * C) (f i)]
          abel
        conv_lhs => rw [hC_sp]
        rw [mul_add, Matrix.trace_add, hdiag, add_zero]
      have hss_Coff : ss C_off ≤ 2 * ss (C * f i) := by
        have horth : (((1 - f i) * C * f i)ᴴ * (f i * C * (1 - f i))).trace = 0 := by
          rw [Matrix.trace_mul_comm, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
            (hf i).conjTranspose_eq, (hf i).one_sub.conjTranspose_eq]
          have : f i * C * (1 - f i) * (f i * (Cᴴ * (1 - f i))) = f i * C * ((1 - f i) * f i) * Cᴴ * (1 - f i) := by
            simp only [Matrix.mul_assoc]
          rw [this, show (1 - f i) * f i = 0 by rw [sub_mul, one_mul, (hf i).2, sub_self]]; simp
        have hsym : ss (f i * C * (1 - f i)) = ss ((1 - f i) * C * f i) := by
          rw [← ss_conjTranspose (f i * C * (1 - f i)), Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
            (hf i).conjTranspose_eq, (hf i).one_sub.conjTranspose_eq, hC_sk, neg_mul, mul_neg, ss_neg, ← Matrix.mul_assoc]
        have hle1 : ss ((1 - f i) * C * f i) ≤ ss (C * f i) := by
          rw [Matrix.mul_assoc]; have := ss_mul_left_le' (hf i).one_sub.opBound (C * f i); simpa using this
        dsimp only [C_off]; rw [ss_add_eq', horth, Complex.zero_re, mul_zero, add_zero, hsym]; linarith
      have hcs := abs_re_trace_conjTranspose_mul_le (u * f i - f i * u) C_off
      rw [← htr_off] at hcs
      have h1 : Real.sqrt (ss C_off) ≤ Real.sqrt 2 * Real.sqrt (ss (C * f i)) := by
        rw [← Real.sqrt_mul (by norm_num)]; exact Real.sqrt_le_sqrt hss_Coff
      have h2 : |(((u * f i - f i * u)ᴴ * C).trace).re| ≤
          Real.sqrt (2 * lam⁻¹ * ss (u * f i - f i * u)) * Real.sqrt (lam * ss (C * f i)) := by
        have hprod : Real.sqrt (ss (u * f i - f i * u)) * (Real.sqrt 2 * Real.sqrt (ss (C * f i))) =
            Real.sqrt (2 * lam⁻¹ * ss (u * f i - f i * u)) * Real.sqrt (lam * ss (C * f i)) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num), Real.sqrt_mul hlam0.le,
            Real.sqrt_inv]
          have hrt : (Real.sqrt lam)⁻¹ * Real.sqrt lam = 1 := inv_mul_cancel₀ (Real.sqrt_pos.2 hlam0).ne'
          calc _ = Real.sqrt (ss (u * f i - f i * u)) * Real.sqrt 2 * ((Real.sqrt lam)⁻¹ * Real.sqrt lam) * Real.sqrt (ss (C * f i)) := by
                rw [hrt, mul_one]; ring
            _ = _ := by ring
        calc _ ≤ Real.sqrt (ss (u * f i - f i * u)) * Real.sqrt (ss C_off) := hcs
          _ ≤ Real.sqrt (ss (u * f i - f i * u)) * (Real.sqrt 2 * Real.sqrt (ss (C * f i))) :=
              mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
          _ = _ := hprod
      have ham : 2 * (Real.sqrt (2 * lam⁻¹ * ss (u * f i - f i * u)) * Real.sqrt (lam * ss (C * f i))) ≤
          2 * lam⁻¹ * ss (u * f i - f i * u) + lam * ss (C * f i) := by
        have hsq : 0 ≤ (Real.sqrt (2 * lam⁻¹ * ss (u * f i - f i * u)) - Real.sqrt (lam * ss (C * f i))) ^ 2 := sq_nonneg _
        rw [sub_sq, Real.sq_sqrt (by have := ss_nonneg (u * f i - f i * u); positivity),
          Real.sq_sqrt (by have := ss_nonneg (C * f i); positivity)] at hsq
        linarith
      linarith
    have hmain : ((f i * Bi).trace - (f i * (Dt * B * Dt)).trace).re ≤
        lam⁻¹ * ss (u * f i - f i * u) - (lam / 2) * ss ((u * Dt - Dt * u) * f i) := by
      have heq : (f i * Bi).trace - (f i * (Dt * B * Dt)).trace =
          -(((u * f i - f i * u)ᴴ * (u * Dt - Dt * u)).trace) - (f i * (K * B * K)).trace := by
        rw [hDtBDt, mul_add, mul_add, mul_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, ← h2fK]
        ring
      rw [heq, Complex.sub_re, Complex.neg_re]
      have h1 := neg_le_abs (((u * f i - f i * u)ᴴ * (u * Dt - Dt * u)).trace).re
      linarith
    -- Bound O(h^2) remainder crudely by (card α) * (lam⁻¹^2 + (m + 2) lam⁻¹^3)
    have hB_op : OpBound B (1 + (m : ℝ) + 1) := by
      have hS_op : ∀ s : Finset (Fin m), OpBound (∑ j ∈ s, f j) (s.card : ℝ) := fun s => by
        induction s using Finset.induction_on with
        | empty => simpa using opBound_zero
        | insert a t ha ih =>
          rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
          exact opBound_mono (opBound_add (hf a).opBound ih) (by linarith)
      have hSi_op : OpBound (S i) (m : ℝ) :=
        opBound_mono (hS_op _) (by
          have hle := Finset.card_le_univ (Finset.univ.filter (fun j : Fin m => j.1 < i.1))
          rw [Fintype.card_fin] at hle; exact_mod_cast hle)
      have htf_op : OpBound (((t : ℝ) : ℂ) • f i) 1 := by
        have h1 := opBound_smul ((t : ℝ) : ℂ) (hf i).opBound
        rw [Complex.norm_real, Real.norm_of_nonneg ht, mul_one] at h1
        exact opBound_mono h1 (by linarith)
      have hlam_op : OpBound (((lam : ℝ) : ℂ) • (1 : Matrix α α ℂ)) 1 := by
        have h1 := opBound_smul ((lam : ℝ) : ℂ) (opBound_one (α := α))
        rw [Complex.norm_real, Real.norm_of_nonneg hlam0.le, mul_one] at h1
        exact opBound_mono h1 hlam1
      have hA_op : OpBound A (1 + (m : ℝ) + 1) := by
        dsimp only [A]; rw [← add_assoc]; exact opBound_add (opBound_add hlam_op hSi_op) htf_op
      have h1 := opBound_mul (opBound_mul (opBound_unitary hu_mem) hA_op) (opBound_unitary hu_mem)
      simpa [B] using h1
    have hrem1 : ((f i * (Dt * B * Dt' * f i * Dt)).trace).re ≤ (Fintype.card α : ℝ) * ((1 + (m : ℝ) + 1) * lam⁻¹ ^ 3) := by
      have hcs := abs_re_trace_conjTranspose_mul_le (f i) (Dt * B * Dt' * f i * Dt)
      rw [(hf i).conjTranspose_eq] at hcs
      have hX_op : OpBound (Dt * B * Dt' * f i * Dt) ((1 + (m : ℝ) + 1) * lam⁻¹ ^ 3) := by
        have h1 := opBound_mul (opBound_mul (opBound_mul (opBound_mul hDt_op hB_op) hDt'_op) (hf i).opBound) hDt_op
        exact opBound_mono h1 (by ring_nf; rfl)
      have hss_f : ss (f i) ≤ (Fintype.card α : ℝ) := by
        rw [(hf i).ss_eq_re_trace, ← projRank_cast (hf i)]; exact_mod_cast projRank_le_card (hf i)
      have hss_X : ss (Dt * B * Dt' * f i * Dt) ≤ ((1 + (m : ℝ) + 1) * lam⁻¹ ^ 3) ^ 2 * (Fintype.card α : ℝ) := by
        have h1 := ss_mul_left_le' hX_op (1 : Matrix α α ℂ)
        rw [mul_one, show ss (1 : Matrix α α ℂ) = (Fintype.card α : ℝ) by
          rw [IsProj.one.ss_eq_re_trace, Matrix.trace_one]; simp] at h1
        exact h1
      have hrt := mul_le_mul (Real.sqrt_le_sqrt hss_f) (Real.sqrt_le_sqrt hss_X) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)] at hrt
      have hsq : Real.sqrt (Fintype.card α : ℝ) * (((1 + (m : ℝ) + 1) * lam⁻¹ ^ 3) * Real.sqrt (Fintype.card α : ℝ)) =
          (Fintype.card α : ℝ) * ((1 + (m : ℝ) + 1) * lam⁻¹ ^ 3) := by
        calc _ = ((1 + (m : ℝ) + 1) * lam⁻¹ ^ 3) * (Real.sqrt (Fintype.card α : ℝ) * Real.sqrt (Fintype.card α : ℝ)) := by ring
          _ = _ := by rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]; ring
      exact (le_abs_self _).trans (hcs.trans (hrt.trans (le_of_eq hsq)))
    have hrem2 : -((f i * (u * Dt' * f i * Dt * u)).trace).re ≤ (Fintype.card α : ℝ) * lam⁻¹ ^ 2 := by
      have hcs := abs_re_trace_conjTranspose_mul_le (f i) (u * Dt' * f i * Dt * u)
      rw [(hf i).conjTranspose_eq] at hcs
      have hX_op : OpBound (u * Dt' * f i * Dt * u) (lam⁻¹ ^ 2) := by
        have h1 := opBound_mul (opBound_mul (opBound_mul (opBound_mul (opBound_unitary hu_mem) hDt'_op) (hf i).opBound) hDt_op) (opBound_unitary hu_mem)
        exact opBound_mono h1 (by ring_nf; rfl)
      have hss_f : ss (f i) ≤ (Fintype.card α : ℝ) := by
        rw [(hf i).ss_eq_re_trace, ← projRank_cast (hf i)]; exact_mod_cast projRank_le_card (hf i)
      have hss_X : ss (u * Dt' * f i * Dt * u) ≤ (lam⁻¹ ^ 2) ^ 2 * (Fintype.card α : ℝ) := by
        have h1 := ss_mul_left_le' hX_op (1 : Matrix α α ℂ)
        rw [mul_one, show ss (1 : Matrix α α ℂ) = (Fintype.card α : ℝ) by
          rw [IsProj.one.ss_eq_re_trace, Matrix.trace_one]; simp] at h1
        exact h1
      have hrt := mul_le_mul (Real.sqrt_le_sqrt hss_f) (Real.sqrt_le_sqrt hss_X) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)] at hrt
      have hsq : Real.sqrt (Fintype.card α : ℝ) * (lam⁻¹ ^ 2 * Real.sqrt (Fintype.card α : ℝ)) =
          (Fintype.card α : ℝ) * lam⁻¹ ^ 2 := by
        calc _ = lam⁻¹ ^ 2 * (Real.sqrt (Fintype.card α : ℝ) * Real.sqrt (Fintype.card α : ℝ)) := by ring
          _ = _ := by rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]; ring
      exact (neg_le_abs _).trans (hcs.trans (hrt.trans (le_of_eq hsq)))
    have hre := congrArg Complex.re hB_tr
    rw [Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul, ← Complex.ofReal_pow, Complex.re_ofReal_mul] at hre
    rw [hre]
    have h1 := mul_le_mul_of_nonneg_left hmain hh.le
    have h2 : h ^ 2 * ((f i * (Dt * B * Dt' * f i * Dt)).trace - (f i * (u * Dt' * f i * Dt * u)).trace).re ≤
        h ^ 2 * ((Fintype.card α : ℝ) * (lam⁻¹ ^ 2 + (1 + (m : ℝ) + 1) * lam⁻¹ ^ 3)) := by
      rw [Complex.sub_re]; exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg h)
    linarith
  -- Resolvent comparison for t ≤ lam / 2: ss([u, D_0] f) ≤ 18 ss([u, D_t] f) + 2 lam⁻² ss([u, f])
  have hcomp : ∀ (i : Fin m) (t : ℝ) (ht : 0 ≤ t) (_htle : t ≤ lam / 2),
      have hAp : (S i + ((t : ℝ) : ℂ) • f i).PosSemidef :=
        (hS_psd _).add ((hf i).posSemidef.smul (Complex.le_def.2 ⟨by simp [ht], by simp⟩))
      let Dt := posInv (((lam : ℝ) : ℂ) • (1 : Matrix α α ℂ) + (S i + ((t : ℝ) : ℂ) • f i)) (hpos_herm _ hAp)
      ss ((u * D i - D i * u) * f i) ≤ 18 * ss ((u * Dt - Dt * u) * f i) + 2 * lam⁻¹ ^ 2 * ss (u * f i - f i * u) := by
    intro i t ht htle hAp Dt
    let A0 := ((lam : ℝ) : ℂ) • (1 : Matrix α α ℂ) + S i
    let At := ((lam : ℝ) : ℂ) • (1 : Matrix α α ℂ) + (S i + ((t : ℝ) : ℂ) • f i)
    have hD0p := posInv_props (hpos_herm (S i) (hS_psd _)) hlam0 (hpos_ge (S i) (hS_psd _))
    have hDtp := posInv_props (hpos_herm _ hAp) hlam0 (hpos_ge _ hAp)
    have hD0_op : OpBound (D i) lam⁻¹ := hD0p.2.2.2.2
    have hDt_op : OpBound Dt lam⁻¹ := hDtp.2.2.2.2
    have hres : D i = Dt + ((t : ℝ) : ℂ) • (D i * f i * Dt) := by
      have hD0A0 : D i * A0 = 1 := hD0p.2.2.1
      have hAtDt : At * Dt = 1 := hDtp.2.2.2.1
      have hdiff : At - A0 = ((t : ℝ) : ℂ) • f i := by dsimp only [A0, At]; abel
      calc D i = Dt + (D i * (At * Dt) - (D i * A0) * Dt) := by rw [hAtDt, hD0A0, mul_one, one_mul]; abel
        _ = Dt + D i * (At - A0) * Dt := by rw [mul_sub, sub_mul]; simp only [Matrix.mul_assoc]
        _ = Dt + ((t : ℝ) : ℂ) • (D i * f i * Dt) := by rw [hdiff, Matrix.mul_smul, Matrix.smul_mul]
    have hcomm_res : (u * D i - D i * u) * f i =
        (u * Dt - Dt * u) * f i +
        ((t : ℝ) : ℂ) • ((u * D i - D i * u) * f i * (Dt * f i)) +
        ((t : ℝ) : ℂ) • (D i * (u * f i - f i * u) * (Dt * f i)) +
        ((t : ℝ) : ℂ) • ((D i * f i) * ((u * Dt - Dt * u) * f i)) := by
      conv_lhs => rw [hres]
      have hmid : (u * (D i * f i * Dt) - D i * f i * Dt * u) * f i =
          (u * D i - D i * u) * f i * (Dt * f i) +
          D i * (u * f i - f i * u) * (Dt * f i) +
          (D i * f i) * ((u * Dt - Dt * u) * f i) := by
        simp only [sub_mul, mul_sub, Matrix.mul_assoc]; abel
      have hlin : (u * (Dt + ((t : ℝ) : ℂ) • (D i * f i * Dt)) - (Dt + ((t : ℝ) : ℂ) • (D i * f i * Dt)) * u) * f i =
          (u * Dt - Dt * u) * f i + ((t : ℝ) : ℂ) • ((u * (D i * f i * Dt) - D i * f i * Dt * u) * f i) := by
        simp only [mul_add, add_mul, sub_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub]; abel
      rw [hlin, hmid, smul_add, smul_add]; abel
    have hz0 := sqrt_ss_add_le' ((u * Dt - Dt * u) * f i + ((t : ℝ) : ℂ) • ((u * D i - D i * u) * f i * (Dt * f i)) +
        ((t : ℝ) : ℂ) • (D i * (u * f i - f i * u) * (Dt * f i)))
      (((t : ℝ) : ℂ) • ((D i * f i) * ((u * Dt - Dt * u) * f i)))
    have hz1 := sqrt_ss_add_le' ((u * Dt - Dt * u) * f i + ((t : ℝ) : ℂ) • ((u * D i - D i * u) * f i * (Dt * f i)))
      (((t : ℝ) : ℂ) • (D i * (u * f i - f i * u) * (Dt * f i)))
    have hz2 := sqrt_ss_add_le' ((u * Dt - Dt * u) * f i)
      (((t : ℝ) : ℂ) • ((u * D i - D i * u) * f i * (Dt * f i)))
    have hnorm_t : ‖((t : ℝ) : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg ht]
    have hT1 : Real.sqrt (ss (((t : ℝ) : ℂ) • ((u * D i - D i * u) * f i * (Dt * f i)))) ≤
        (t * lam⁻¹) * Real.sqrt (ss ((u * D i - D i * u) * f i)) := by
      rw [ss_smul, hnorm_t]
      have h1 := ss_mul_right_le' ((u * D i - D i * u) * f i) (opBound_mul hDt_op (hf i).opBound)
      rw [mul_one] at h1
      have h3 : t ^ 2 * ss ((u * D i - D i * u) * f i * (Dt * f i)) ≤
          (t * lam⁻¹) ^ 2 * ss ((u * D i - D i * u) * f i) := by
        have := mul_le_mul_of_nonneg_left h1 (sq_nonneg t); linarith [show t ^ 2 * (lam⁻¹ ^ 2 * ss ((u * D i - D i * u) * f i)) = (t * lam⁻¹) ^ 2 * ss ((u * D i - D i * u) * f i) by ring]
      calc Real.sqrt (t ^ 2 * ss ((u * D i - D i * u) * f i * (Dt * f i)))
          ≤ Real.sqrt ((t * lam⁻¹) ^ 2 * ss ((u * D i - D i * u) * f i)) := Real.sqrt_le_sqrt h3
        _ = (t * lam⁻¹) * Real.sqrt (ss ((u * D i - D i * u) * f i)) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have hT2 : Real.sqrt (ss (((t : ℝ) : ℂ) • (D i * (u * f i - f i * u) * (Dt * f i)))) ≤
        (t * lam⁻¹ ^ 2) * Real.sqrt (ss (u * f i - f i * u)) := by
      rw [ss_smul, hnorm_t]
      have h1 := ss_mul_right_le' (D i * (u * f i - f i * u)) (opBound_mul hDt_op (hf i).opBound)
      have h2 := ss_mul_left_le' hD0_op (u * f i - f i * u)
      rw [mul_one] at h1
      have h3 : t ^ 2 * ss (D i * (u * f i - f i * u) * (Dt * f i)) ≤ (t * lam⁻¹ ^ 2) ^ 2 * ss (u * f i - f i * u) := by
        have := h1.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg lam⁻¹))
        have heq : t ^ 2 * (lam⁻¹ ^ 2 * (lam⁻¹ ^ 2 * ss (u * f i - f i * u))) = (t * lam⁻¹ ^ 2) ^ 2 * ss (u * f i - f i * u) := by ring
        have := mul_le_mul_of_nonneg_left this (sq_nonneg t); linarith
      calc Real.sqrt (t ^ 2 * ss (D i * (u * f i - f i * u) * (Dt * f i)))
          ≤ Real.sqrt ((t * lam⁻¹ ^ 2) ^ 2 * ss (u * f i - f i * u)) := Real.sqrt_le_sqrt h3
        _ = (t * lam⁻¹ ^ 2) * Real.sqrt (ss (u * f i - f i * u)) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have hT3 : Real.sqrt (ss (((t : ℝ) : ℂ) • ((D i * f i) * ((u * Dt - Dt * u) * f i)))) ≤
        (t * lam⁻¹) * Real.sqrt (ss ((u * Dt - Dt * u) * f i)) := by
      rw [ss_smul, hnorm_t]
      have h1 := ss_mul_left_le' (opBound_mul hD0_op (hf i).opBound) ((u * Dt - Dt * u) * f i)
      rw [mul_one] at h1
      have h3 : t ^ 2 * ss (D i * f i * ((u * Dt - Dt * u) * f i)) ≤
          (t * lam⁻¹) ^ 2 * ss ((u * Dt - Dt * u) * f i) := by
        have := mul_le_mul_of_nonneg_left h1 (sq_nonneg t); linarith [show t ^ 2 * (lam⁻¹ ^ 2 * ss ((u * Dt - Dt * u) * f i)) = (t * lam⁻¹) ^ 2 * ss ((u * Dt - Dt * u) * f i) by ring]
      calc Real.sqrt (t ^ 2 * ss (D i * f i * ((u * Dt - Dt * u) * f i)))
          ≤ Real.sqrt ((t * lam⁻¹) ^ 2 * ss ((u * Dt - Dt * u) * f i)) := Real.sqrt_le_sqrt h3
        _ = (t * lam⁻¹) * Real.sqrt (ss ((u * Dt - Dt * u) * f i)) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have ht_lam : t * lam⁻¹ ≤ 1 / 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hlam0]; linarith
    have ht_lam2 : t * lam⁻¹ ^ 2 ≤ (1 / 2) * lam⁻¹ := by
      have : t * lam⁻¹ ^ 2 = (t * lam⁻¹) * lam⁻¹ := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right ht_lam (inv_nonneg.2 hlam0.le)
    have hrt_le : Real.sqrt (ss ((u * D i - D i * u) * f i)) ≤
        3 * Real.sqrt (ss ((u * Dt - Dt * u) * f i)) + lam⁻¹ * Real.sqrt (ss (u * f i - f i * u)) := by
      have hcomb : Real.sqrt (ss ((u * D i - D i * u) * f i)) ≤
          (1 + t * lam⁻¹) * Real.sqrt (ss ((u * Dt - Dt * u) * f i)) +
          (t * lam⁻¹) * Real.sqrt (ss ((u * D i - D i * u) * f i)) +
          (t * lam⁻¹ ^ 2) * Real.sqrt (ss (u * f i - f i * u)) := by
        conv_lhs => rw [hcomm_res]
        linarith
      have ha : (1 + t * lam⁻¹) * Real.sqrt (ss ((u * Dt - Dt * u) * f i)) ≤
          (3 / 2) * Real.sqrt (ss ((u * Dt - Dt * u) * f i)) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
      have hb : (t * lam⁻¹) * Real.sqrt (ss ((u * D i - D i * u) * f i)) ≤
          (1 / 2) * Real.sqrt (ss ((u * D i - D i * u) * f i)) :=
        mul_le_mul_of_nonneg_right ht_lam (Real.sqrt_nonneg _)
      have hc : (t * lam⁻¹ ^ 2) * Real.sqrt (ss (u * f i - f i * u)) ≤
          ((1 / 2) * lam⁻¹) * Real.sqrt (ss (u * f i - f i * u)) :=
        mul_le_mul_of_nonneg_right ht_lam2 (Real.sqrt_nonneg _)
      linarith
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hrt_le 2
    rw [Real.sq_sqrt (ss_nonneg _)] at hsq
    have h2ab : (3 * Real.sqrt (ss ((u * Dt - Dt * u) * f i)) + lam⁻¹ * Real.sqrt (ss (u * f i - f i * u))) ^ 2 ≤
        2 * (3 * Real.sqrt (ss ((u * Dt - Dt * u) * f i))) ^ 2 + 2 * (lam⁻¹ * Real.sqrt (ss (u * f i - f i * u))) ^ 2 := by
      have : 0 ≤ (3 * Real.sqrt (ss ((u * Dt - Dt * u) * f i)) - lam⁻¹ * Real.sqrt (ss (u * f i - f i * u))) ^ 2 := sq_nonneg _
      linarith
    rw [mul_pow, mul_pow, Real.sq_sqrt (ss_nonneg _), Real.sq_sqrt (ss_nonneg _)] at h2ab
    linarith
  -- Now average over N grid steps and let N -> ∞ via le_of_forall_pos_le_add!
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  let M0 : ℝ := (Fintype.card α : ℝ) * (lam⁻¹ ^ 2 + (1 + (m : ℝ) + 1) * lam⁻¹ ^ 3)
  have hM0_nn : 0 ≤ M0 := by dsimp only [M0]; positivity
  let E_tot : ℝ := ∑ i : Fin m, ss (u * f i - f i * u)
  have hEtot_nn : 0 ≤ E_tot := Finset.sum_nonneg fun _ _ => ss_nonneg _
  -- Choose N large enough that K = ⌊N * lam / 2⌋ ≥ 1 and discretization error ≤ δ
  let B_err : ℝ := 288 * lam⁻¹ ^ 4 * E_tot + 144 * (m : ℝ) * M0 * lam⁻¹ ^ 2 + 1
  obtain ⟨N0, hN0⟩ := exists_nat_gt (max (4 * lam⁻¹) (B_err / δ))
  let N := max N0 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  let K := Nat.floor ((N : ℝ) * lam / 2)
  have hN_gt4 : 4 * lam⁻¹ < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hN0 (by exact_mod_cast le_max_left N0 1))
  have hK_ge1 : 1 ≤ K := by
    have h2 : (2 : ℝ) ≤ (N : ℝ) * lam / 2 := by
      have h1 := mul_lt_mul_of_pos_right hN_gt4 hlam0
      rw [mul_assoc, inv_mul_cancel₀ hlam0.ne', mul_one] at h1; linarith
    exact Nat.le_floor (by linarith)
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_ge1
  have hK_leN : K ≤ N := by
    have h1 : (K : ℝ) ≤ (N : ℝ) * lam / 2 := Nat.floor_le (by positivity)
    have h2 : (N : ℝ) * lam / 2 ≤ (N : ℝ) := by nlinarith
    exact_mod_cast h1.trans h2
  have hK_lo : (N : ℝ) * lam / 2 - 1 ≤ (K : ℝ) := by linarith [Nat.lt_floor_add_one ((N : ℝ) * lam / 2)]
  -- Telescope H_unnorm across all i : Fin m and all k : Fin N
  let Dt_ik : Fin m → Fin N → Matrix α α ℂ := fun i k =>
    posInv (((lam : ℝ) : ℂ) • (1 : Matrix α α ℂ) + (S i + (((k.1 : ℝ) / (N : ℝ) : ℝ) : ℂ) • f i))
      (hpos_herm _ ((hS_psd _).add ((hf i).posSemidef.smul (Complex.le_def.2 ⟨by simp; positivity, by simp⟩))))
  have htelesc : (lam / 2) * (1 / (N : ℝ)) * ∑ i : Fin m, ∑ k : Fin N, ss ((u * Dt_ik i k - Dt_ik i k * u) * f i) ≤
      lam⁻¹ * E_tot + (m : ℝ) * M0 / (N : ℝ) := by
    let Hval : ℕ → ℝ := fun r =>
      let Sr := ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.1 < r), f j
      let Mr := ((lam : ℝ) : ℂ) • (1 : Matrix α α ℂ) + Sr
      ((Mr * u * posInv Mr (hpos_herm Sr (hS_psd _)) * u).trace).re
    have hH0 : Hval 0 = (Fintype.card α : ℝ) := by
      have hS0 : ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.1 < 0), f j = 0 := by simp
      dsimp only [Hval]
      let M0_mat := ((lam : ℝ) : ℂ) • (1 : Matrix α α ℂ) + ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.1 < 0), f j
      have hM0_eq : M0_mat = ((lam : ℝ) : ℂ) • (1 : Matrix α α ℂ) := by dsimp only [M0_mat]; rw [hS0, add_zero]
      have hM0_h : M0_mat.IsHermitian := hpos_herm _ (hS_psd (Finset.univ.filter (fun j : Fin m => j.1 < 0)))
      have hP := posInv_props hM0_h hlam0 (hpos_ge _ (hS_psd (Finset.univ.filter (fun j : Fin m => j.1 < 0))))
      have hinv : posInv M0_mat hM0_h = ((lam⁻¹ : ℝ) : ℂ) • (1 : Matrix α α ℂ) := by
        have h1 : M0_mat * (((lam⁻¹ : ℝ) : ℂ) • (1 : Matrix α α ℂ)) = 1 := by
          rw [hM0_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_one, ← Complex.ofReal_mul,
            mul_inv_cancel₀ hlam0.ne', Complex.ofReal_one, one_smul]
        calc posInv M0_mat hM0_h = posInv M0_mat hM0_h * 1 := (mul_one _).symm
          _ = posInv M0_mat hM0_h * (M0_mat * (((lam⁻¹ : ℝ) : ℂ) • (1 : Matrix α α ℂ))) := by rw [h1]
          _ = (posInv M0_mat hM0_h * M0_mat) * (((lam⁻¹ : ℝ) : ℂ) • (1 : Matrix α α ℂ)) := by rw [← Matrix.mul_assoc]
          _ = ((lam⁻¹ : ℝ) : ℂ) • (1 : Matrix α α ℂ) := by rw [hP.2.2.1, one_mul]
      change ((M0_mat * u * posInv M0_mat hM0_h * u).trace).re = (Fintype.card α : ℝ)
      rw [hinv, hM0_eq]
      have hprod : ((lam : ℝ) : ℂ) • (1 : Matrix α α ℂ) * u * (((lam⁻¹ : ℝ) : ℂ) • (1 : Matrix α α ℂ)) * u =
          (((lam⁻¹ * lam : ℝ) : ℂ)) • (u * u) := by
        simp only [Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, smul_smul, ← Complex.ofReal_mul]
      rw [hprod, inv_mul_cancel₀ hlam0.ne', Complex.ofReal_one, one_smul, hu_sq, Matrix.trace_one]; simp
    have hHm : (Fintype.card α : ℝ) ≤ Hval m := hH_nn _ (hS_psd _)
    have hblock : ∀ i : Fin m, Hval (i.1 + 1) - Hval i.1 ≤
        lam⁻¹ * ss (u * f i - f i * u) - (lam / 2) * (1 / (N : ℝ)) * ∑ k : Fin N, ss ((u * Dt_ik i k - Dt_ik i k * u) * f i) +
        M0 / (N : ℝ) := fun i => by
      have htr_eq : ∀ (X Y : Matrix α α ℂ) (hX : X.PosSemidef) (hY : Y.PosSemidef), X = Y →
          ((((lam : ℝ) : ℂ) • 1 + X) * u * posInv (((lam : ℝ) : ℂ) • 1 + X) (hpos_herm X hX) * u).trace.re =
          ((((lam : ℝ) : ℂ) • 1 + Y) * u * posInv (((lam : ℝ) : ℂ) • 1 + Y) (hpos_herm Y hY) * u).trace.re := by
        rintro X _ hX hY rfl; rfl
      let G : ℕ → ℝ := fun k =>
        if hk : k ≤ N then
          let Ak := ((lam : ℝ) : ℂ) • (1 : Matrix α α ℂ) + (S i + (((k : ℝ) / (N : ℝ) : ℝ) : ℂ) • f i)
          have hAkp : (S i + (((k : ℝ) / (N : ℝ) : ℝ) : ℂ) • f i).PosSemidef :=
            (hS_psd _).add ((hf i).posSemidef.smul (Complex.le_def.2 ⟨by simp; positivity, by simp⟩))
          ((Ak * u * posInv Ak (hpos_herm _ hAkp) * u).trace).re
        else 0
      have hG0 : G 0 = Hval i.1 := by
        dsimp only [G, Hval, S]; rw [dif_pos (Nat.zero_le N)]
        exact htr_eq _ _
          ((hS_psd _).add ((hf i).posSemidef.smul (Complex.le_def.2 ⟨by simp, by simp⟩)))
          (hS_psd _) (by simp)
      have hGN : G N = Hval (i.1 + 1) := by
        dsimp only [G, Hval, S]; rw [dif_pos le_rfl]
        have hSsucc : (∑ j ∈ Finset.univ.filter (fun j : Fin m => j.1 < i.1), f j) + (((N : ℝ) / (N : ℝ) : ℝ) : ℂ) • f i =
            ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.1 < i.1 + 1), f j := by
          rw [div_self hN_pos.ne', Complex.ofReal_one, one_smul]
          have hfilt : Finset.univ.filter (fun j : Fin m => j.1 < i.1 + 1) =
              insert i (Finset.univ.filter (fun j : Fin m => j.1 < i.1)) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            constructor
            · intro h; by_cases heq : j = i
              · exact Or.inl heq
              · right; have : j.1 ≠ i.1 := fun h1 => heq (Fin.ext h1); omega
            · rintro (rfl | h) <;> omega
          rw [hfilt, Finset.sum_insert (by simp), add_comm]
        exact htr_eq _ _
          ((hS_psd _).add ((hf i).posSemidef.smul (Complex.le_def.2 ⟨by simp; positivity, by simp⟩)))
          (hS_psd _) hSsucc
      have htel_G : G N - G 0 = ∑ k : Fin N, (G (k.1 + 1) - G k.1) := by
        have : ∀ n : ℕ, G n - G 0 = ∑ k ∈ Finset.range n, (G (k + 1) - G k) := fun n => by
          induction n with
          | zero => simp
          | succ n ih => rw [Finset.sum_range_succ]; linarith
        rw [this N, ← Fin.sum_univ_eq_sum_range]
      rw [← hGN, ← hG0, htel_G]
      have hterm_k : ∀ k : Fin N, G (k.1 + 1) - G k.1 ≤
          (1 / (N : ℝ)) * (lam⁻¹ * ss (u * f i - f i * u) - (lam / 2) * ss ((u * Dt_ik i k - Dt_ik i k * u) * f i)) +
          (1 / (N : ℝ)) ^ 2 * M0 := fun k => by
        have hk1 : k.1 + 1 ≤ N := k.2
        have hk0 : k.1 ≤ N := k.2.le
        have hsum_t : (k.1 : ℝ) / (N : ℝ) + 1 / (N : ℝ) = ((k.1 + 1 : ℕ) : ℝ) / (N : ℝ) := by
          push_cast; rw [add_div]
        have hle1 : (k.1 : ℝ) / (N : ℝ) + 1 / (N : ℝ) ≤ 1 := by
          rw [hsum_t, div_le_one hN_pos]; exact_mod_cast hk1
        have hst := hstep i ((k.1 : ℝ) / (N : ℝ)) (1 / (N : ℝ)) (by positivity) (by positivity) hle1
        dsimp only [G]; rw [dif_pos hk1, dif_pos hk0]
        have heq1 := htr_eq _ _
          ((hS_psd _).add ((hf i).posSemidef.smul (Complex.le_def.2 ⟨by simp; positivity, by simp⟩)))
          ((hS_psd _).add ((hf i).posSemidef.smul (Complex.le_def.2 ⟨by simp; positivity, by simp⟩)))
          (show S i + ((((k.1 + 1 : ℕ) : ℝ) / (N : ℝ) : ℝ) : ℂ) • f i =
                S i + (((((k.1 : ℝ) / (N : ℝ) + 1 / (N : ℝ) : ℝ) : ℂ)) • f i) by rw [hsum_t])
        have heq2 := htr_eq _ _
          ((hS_psd _).add ((hf i).posSemidef.smul (Complex.le_def.2 ⟨by simp; positivity, by simp⟩)))
          ((hS_psd _).add ((hf i).posSemidef.smul (Complex.le_def.2 ⟨by simp; positivity, by simp⟩)))
          (rfl : S i + (((k.1 : ℝ) / (N : ℝ) : ℝ) : ℂ) • f i = S i + (((k.1 : ℝ) / (N : ℝ) : ℝ) : ℂ) • f i)
        rw [heq1, heq2]; exact hst
      calc ∑ k : Fin N, (G (k.1 + 1) - G k.1)
          ≤ ∑ k : Fin N, ((1 / (N : ℝ)) * (lam⁻¹ * ss (u * f i - f i * u) - (lam / 2) * ss ((u * Dt_ik i k - Dt_ik i k * u) * f i)) +
              (1 / (N : ℝ)) ^ 2 * M0) := Finset.sum_le_sum fun k _ => hterm_k k
        _ = lam⁻¹ * ss (u * f i - f i * u) - (lam / 2) * (1 / (N : ℝ)) * ∑ k : Fin N, ss ((u * Dt_ik i k - Dt_ik i k * u) * f i) +
            M0 / (N : ℝ) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul, ← Finset.mul_sum]
            field_simp [hN_pos.ne']
    have htel_H : Hval m - Hval 0 = ∑ i : Fin m, (Hval (i.1 + 1) - Hval i.1) := by
      have : ∀ n : ℕ, Hval n - Hval 0 = ∑ k ∈ Finset.range n, (Hval (k + 1) - Hval k) := fun n => by
        induction n with
        | zero => simp
        | succ n ih => rw [Finset.sum_range_succ]; linarith
      rw [this m, ← Fin.sum_univ_eq_sum_range]
    have hsum_H : Hval m - Hval 0 ≤
        lam⁻¹ * E_tot - (lam / 2) * (1 / (N : ℝ)) * ∑ i : Fin m, ∑ k : Fin N, ss ((u * Dt_ik i k - Dt_ik i k * u) * f i) +
        (m : ℝ) * M0 / (N : ℝ) := by
      rw [htel_H]
      calc ∑ i : Fin m, (Hval (i.1 + 1) - Hval i.1)
          ≤ ∑ i : Fin m, (lam⁻¹ * ss (u * f i - f i * u) -
              (lam / 2) * (1 / (N : ℝ)) * ∑ k : Fin N, ss ((u * Dt_ik i k - Dt_ik i k * u) * f i) +
              M0 / (N : ℝ)) := Finset.sum_le_sum fun i _ => hblock i
        _ = _ := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
              Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    linarith
  -- Average hcomp over k < K
  have havg_K : (K : ℝ) * ∑ i : Fin m, ss ((u * D i - D i * u) * f i) ≤
      18 * (∑ i : Fin m, ∑ k : Fin N, ss ((u * Dt_ik i k - Dt_ik i k * u) * f i)) +
      (K : ℝ) * (2 * lam⁻¹ ^ 2 * E_tot) := by
    let S_K : Finset (Fin N) := Finset.univ.filter (fun k : Fin N => k.1 < K)
    have hSK_card : S_K.card = K := by
      have : S_K = Finset.univ.image (fun j : Fin K => (⟨j.1, lt_of_lt_of_le j.2 hK_leN⟩ : Fin N)) := by
        ext k; simp only [S_K, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hk; exact ⟨⟨k.1, hk⟩, rfl⟩
        · rintro ⟨j, rfl⟩; exact j.2
      have hinj : Function.Injective (fun j : Fin K => (⟨j.1, lt_of_lt_of_le j.2 hK_leN⟩ : Fin N)) :=
        fun a b h => Fin.ext (by simpa using congrArg Fin.val h)
      rw [this, Finset.card_image_of_injective Finset.univ hinj, Finset.card_univ, Fintype.card_fin]
    have hstep_i : ∀ i : Fin m, (K : ℝ) * ss ((u * D i - D i * u) * f i) ≤
        18 * (∑ k : Fin N, ss ((u * Dt_ik i k - Dt_ik i k * u) * f i)) +
        (K : ℝ) * (2 * lam⁻¹ ^ 2 * ss (u * f i - f i * u)) := fun i => by
      have h1 : ∑ k ∈ S_K, ss ((u * D i - D i * u) * f i) ≤
          ∑ k ∈ S_K, (18 * ss ((u * Dt_ik i k - Dt_ik i k * u) * f i) + 2 * lam⁻¹ ^ 2 * ss (u * f i - f i * u)) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk_lt : k.1 < K := (Finset.mem_filter.1 hk).2
        have htk : (k.1 : ℝ) / (N : ℝ) ≤ lam / 2 := by
          rw [div_le_iff₀ hN_pos]
          have h1 : (k.1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk_lt.le
          have h2 : (K : ℝ) ≤ (N : ℝ) * lam / 2 := Nat.floor_le (by positivity)
          linarith
        exact hcomp i ((k.1 : ℝ) / (N : ℝ)) (by positivity) htk
      rw [Finset.sum_const, hSK_card, nsmul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_const, hSK_card, nsmul_eq_mul] at h1
      have hsub : ∑ k ∈ S_K, ss ((u * Dt_ik i k - Dt_ik i k * u) * f i) ≤
          ∑ k : Fin N, ss ((u * Dt_ik i k - Dt_ik i k * u) * f i) :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => ss_nonneg _
      linarith
    calc (K : ℝ) * ∑ i : Fin m, ss ((u * D i - D i * u) * f i)
        = ∑ i : Fin m, (K : ℝ) * ss ((u * D i - D i * u) * f i) := Finset.mul_sum _ _ _
      _ ≤ ∑ i : Fin m, (18 * (∑ k : Fin N, ss ((u * Dt_ik i k - Dt_ik i k * u) * f i)) +
            (K : ℝ) * (2 * lam⁻¹ ^ 2 * ss (u * f i - f i * u))) := Finset.sum_le_sum fun i _ => hstep_i i
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  -- Combine htelesc and havg_K
  have hsum_bd : ∑ i : Fin m, ∑ k : Fin N, ss ((u * Dt_ik i k - Dt_ik i k * u) * f i) ≤
      (N : ℝ) * (2 * lam⁻¹ ^ 2 * E_tot + 2 * (m : ℝ) * M0 * lam⁻¹ / (N : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left htelesc (by positivity : (0 : ℝ) ≤ 2 * (N : ℝ) * lam⁻¹)
    have hL : (2 * (N : ℝ) * lam⁻¹) * ((lam / 2) * (1 / (N : ℝ)) * ∑ i : Fin m, ∑ k : Fin N, ss ((u * Dt_ik i k - Dt_ik i k * u) * f i)) =
        ∑ i : Fin m, ∑ k : Fin N, ss ((u * Dt_ik i k - Dt_ik i k * u) * f i) := by
      field_simp [hN_pos.ne', hlam0.ne']
    have hR : (2 * (N : ℝ) * lam⁻¹) * (lam⁻¹ * E_tot + (m : ℝ) * M0 / (N : ℝ)) =
        (N : ℝ) * (2 * lam⁻¹ ^ 2 * E_tot + 2 * (m : ℝ) * M0 * lam⁻¹ / (N : ℝ)) := by
      field_simp [hN_pos.ne', hlam0.ne']
    linarith
  have hdiv_K : ∑ i : Fin m, ss ((u * D i - D i * u) * f i) ≤
      18 * ((N : ℝ) / (K : ℝ)) * (2 * lam⁻¹ ^ 2 * E_tot + 2 * (m : ℝ) * M0 * lam⁻¹ / (N : ℝ)) +
      2 * lam⁻¹ ^ 2 * E_tot := by
    have h1 : (K : ℝ) * ∑ i : Fin m, ss ((u * D i - D i * u) * f i) ≤
        18 * ((N : ℝ) * (2 * lam⁻¹ ^ 2 * E_tot + 2 * (m : ℝ) * M0 * lam⁻¹ / (N : ℝ))) +
        (K : ℝ) * (2 * lam⁻¹ ^ 2 * E_tot) := by linarith
    have h2 := div_le_div_of_nonneg_right h1 hK_pos.le
    rw [mul_div_cancel_left₀ _ hK_pos.ne', add_div, mul_div_cancel_left₀ _ hK_pos.ne'] at h2
    have h3 : 18 * ((N : ℝ) * (2 * lam⁻¹ ^ 2 * E_tot + 2 * (m : ℝ) * M0 * lam⁻¹ / (N : ℝ))) / (K : ℝ) =
        18 * ((N : ℝ) / (K : ℝ)) * (2 * lam⁻¹ ^ 2 * E_tot + 2 * (m : ℝ) * M0 * lam⁻¹ / (N : ℝ)) := by ring
    linarith
  have hNK_le : (N : ℝ) / (K : ℝ) ≤ 2 * lam⁻¹ + 8 * lam⁻¹ ^ 2 / (N : ℝ) := by
    have hK_half : (N : ℝ) * lam / 4 ≤ (K : ℝ) := by
      have h1 := mul_lt_mul_of_pos_right hN_gt4 hlam0
      rw [mul_assoc, inv_mul_cancel₀ hlam0.ne', mul_one] at h1; linarith
    rw [div_le_iff₀ hK_pos]
    have h1 : (N : ℝ) - 2 * lam⁻¹ ≤ (2 * lam⁻¹) * (K : ℝ) := by
      have := mul_le_mul_of_nonneg_left hK_lo (by positivity : (0 : ℝ) ≤ 2 * lam⁻¹)
      have heq : 2 * lam⁻¹ * ((N : ℝ) * lam / 2 - 1) = (N : ℝ) - 2 * lam⁻¹ := by field_simp [hlam0.ne']
      linarith
    have h2 : 2 * lam⁻¹ ≤ (8 * lam⁻¹ ^ 2 / (N : ℝ)) * (K : ℝ) := by
      have := mul_le_mul_of_nonneg_left hK_half (by positivity : (0 : ℝ) ≤ 8 * lam⁻¹ ^ 2 / (N : ℝ))
      have heq : 8 * lam⁻¹ ^ 2 / (N : ℝ) * ((N : ℝ) * lam / 4) = 2 * lam⁻¹ := by field_simp [hN_pos.ne', hlam0.ne']; ring
      linarith
    linarith
  have hNK_4 : (N : ℝ) / (K : ℝ) ≤ 4 * lam⁻¹ := by
    have h1 : 8 * lam⁻¹ ^ 2 / (N : ℝ) ≤ 2 * lam⁻¹ := by
      rw [div_le_iff₀ hN_pos]
      have h2 := mul_le_mul_of_nonneg_left hN_gt4.le (by positivity : (0 : ℝ) ≤ 2 * lam⁻¹)
      have heq : 2 * lam⁻¹ * (4 * lam⁻¹) = 8 * lam⁻¹ ^ 2 := by ring
      linarith
    linarith
  have hterm1 : 18 * ((N : ℝ) / (K : ℝ)) * (2 * lam⁻¹ ^ 2 * E_tot) ≤
      72 * lam⁻¹ ^ 3 * E_tot + 288 * lam⁻¹ ^ 4 * E_tot / (N : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hNK_le (by positivity : (0 : ℝ) ≤ 18 * (2 * lam⁻¹ ^ 2 * E_tot))
    have heqL : (N : ℝ) / (K : ℝ) * (18 * (2 * lam⁻¹ ^ 2 * E_tot)) =
        18 * ((N : ℝ) / (K : ℝ)) * (2 * lam⁻¹ ^ 2 * E_tot) := by ring
    have heqR : (2 * lam⁻¹ + 8 * lam⁻¹ ^ 2 / (N : ℝ)) * (18 * (2 * lam⁻¹ ^ 2 * E_tot)) =
        72 * lam⁻¹ ^ 3 * E_tot + 288 * lam⁻¹ ^ 4 * E_tot / (N : ℝ) := by ring
    linarith
  have hterm2 : 18 * ((N : ℝ) / (K : ℝ)) * (2 * (m : ℝ) * M0 * lam⁻¹ / (N : ℝ)) ≤
      144 * (m : ℝ) * M0 * lam⁻¹ ^ 2 / (N : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hNK_4 (by positivity : (0 : ℝ) ≤ 18 * (2 * (m : ℝ) * M0 * lam⁻¹ / (N : ℝ)))
    have heqL : (N : ℝ) / (K : ℝ) * (18 * (2 * (m : ℝ) * M0 * lam⁻¹ / (N : ℝ))) =
        18 * ((N : ℝ) / (K : ℝ)) * (2 * (m : ℝ) * M0 * lam⁻¹ / (N : ℝ)) := by ring
    have heqR : 4 * lam⁻¹ * (18 * (2 * (m : ℝ) * M0 * lam⁻¹ / (N : ℝ))) =
        144 * (m : ℝ) * M0 * lam⁻¹ ^ 2 / (N : ℝ) := by ring
    linarith
  have hlam_inv_ge1 : 1 ≤ lam⁻¹ := by
    rw [one_le_inv₀ hlam0]; exact hlam1
  have hlam23 : 2 * lam⁻¹ ^ 2 * E_tot ≤ 2 * lam⁻¹ ^ 3 * E_tot := by
    have h1 : lam⁻¹ ^ 2 ≤ lam⁻¹ ^ 3 := by
      calc lam⁻¹ ^ 2 = lam⁻¹ ^ 2 * 1 := (mul_one _).symm
        _ ≤ lam⁻¹ ^ 2 * lam⁻¹ := mul_le_mul_of_nonneg_left hlam_inv_ge1 (sq_nonneg _)
        _ = lam⁻¹ ^ 3 := by ring
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) hEtot_nn
  have hBerr_lt : B_err / (N : ℝ) ≤ δ := by
    have hN_gtB : B_err / δ < (N : ℝ) :=
      lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hN0 (by exact_mod_cast le_max_left N0 1))
    rw [div_le_iff₀ hN_pos]
    have h1 := (div_lt_iff₀ hδ).1 hN_gtB
    linarith
  have hdiv_split : 18 * ((N : ℝ) / (K : ℝ)) * (2 * lam⁻¹ ^ 2 * E_tot + 2 * (m : ℝ) * M0 * lam⁻¹ / (N : ℝ)) =
      18 * ((N : ℝ) / (K : ℝ)) * (2 * lam⁻¹ ^ 2 * E_tot) +
      18 * ((N : ℝ) / (K : ℝ)) * (2 * (m : ℝ) * M0 * lam⁻¹ / (N : ℝ)) := by ring
  have herr_le : 288 * lam⁻¹ ^ 4 * E_tot / (N : ℝ) + 144 * (m : ℝ) * M0 * lam⁻¹ ^ 2 / (N : ℝ) ≤ B_err / (N : ℝ) := by
    dsimp only [B_err]; rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) hN_pos.le
  linarith

/-- Lemma 3.2 (`phy:resolvents`) for a general unitary `u`, via `2d × 2d` self-adjoint dilation. -/
lemma lemma_resolvents {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ}
    {u : Matrix α α ℂ} (hu : u ∈ Matrix.unitaryGroup α ℂ)
    (f : Fin m → Matrix α α ℂ) (hf : ∀ i, IsProj (f i))
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    let S : Fin m → Matrix α α ℂ := fun i => ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.1 < i.1), f j
    let D : Fin m → Matrix α α ℂ := fun i =>
      posInv (((lam : ℝ) : ℂ) • 1 + S i) (by
        have hS : (S i).PosSemidef := by
          have : ∀ s : Finset (Fin m), (∑ j ∈ s, f j).PosSemidef := fun s => by
            classical induction s using Finset.induction_on with
            | empty => simp [Matrix.PosSemidef.zero]
            | insert a t ha ih => rw [Finset.sum_insert ha]; exact (hf a).posSemidef.add ih
          exact this _
        have hlam_h : (((lam : ℝ) : ℂ) • (1 : Matrix α α ℂ)).IsHermitian := by
          change (((lam : ℝ) : ℂ) • (1 : Matrix α α ℂ))ᴴ = _
          rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal]
        exact hlam_h.add hS.isHermitian)
    ∑ i : Fin m, ss ((u * D i - D i * u) * f i) ≤ 148 * lam⁻¹ ^ 3 * ∑ i : Fin m, ss (u * f i - f i * u) := by
  classical
  intro S D
  have hu1 : uᴴ * u = 1 := Unitary.star_mul_self_of_mem hu
  have hu2 : u * uᴴ = 1 := Unitary.mul_star_self_of_mem hu
  let uDil : Matrix (Bool × α) (Bool × α) ℂ := Matrix.of fun p q =>
    match p.1, q.1 with
    | false, true => u p.2 q.2
    | true, false => uᴴ p.2 q.2
    | _, _ => 0
  let diag2 : Matrix α α ℂ → Matrix (Bool × α) (Bool × α) ℂ := fun A =>
    Matrix.of fun p q => if p.1 = q.1 then A p.2 q.2 else 0
  have hdiag2_mul : ∀ A B : Matrix α α ℂ, diag2 A * diag2 B = diag2 (A * B) := fun A B => by
    ext ⟨b1, r⟩ ⟨b2, c⟩
    simp only [diag2, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, Fintype.sum_bool]
    cases b1 <;> cases b2 <;> simp
  have hdiag2_add : ∀ A B : Matrix α α ℂ, diag2 A + diag2 B = diag2 (A + B) := fun A B => by
    ext ⟨b1, r⟩ ⟨b2, c⟩
    simp only [diag2, Matrix.add_apply, Matrix.of_apply]; split_ifs <;> simp
  have hdiag2_smul : ∀ (c : ℂ) (A : Matrix α α ℂ), c • diag2 A = diag2 (c • A) := fun c A => by
    ext ⟨b1, r⟩ ⟨b2, c1⟩
    simp only [diag2, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]; split_ifs <;> simp
  have hdiag2_one : diag2 (1 : Matrix α α ℂ) = 1 := by
    ext ⟨b1, r⟩ ⟨b2, c⟩
    simp only [diag2, Matrix.one_apply, Matrix.of_apply, Prod.mk.injEq]
    by_cases hb : b1 = b2 <;> simp [hb]
  have hdiag2_sum : ∀ (s : Finset (Fin m)) (g : Fin m → Matrix α α ℂ),
      ∑ j ∈ s, diag2 (g j) = diag2 (∑ j ∈ s, g j) := fun s g => by
    induction s using Finset.induction_on with
    | empty =>
      ext ⟨b1, r⟩ ⟨b2, c⟩; simp [diag2]
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, hdiag2_add]
  have hdiag2_star : ∀ A : Matrix α α ℂ, (diag2 A)ᴴ = diag2 (Aᴴ) := fun A => by
    ext ⟨b1, r⟩ ⟨b2, c⟩
    simp only [diag2, Matrix.conjTranspose_apply, Matrix.of_apply]
    by_cases hb : b1 = b2
    · subst hb; simp
    · have hb' : b2 ≠ b1 := Ne.symm hb
      simp [hb, hb']
  have huDil_sa : uDilᴴ = uDil := by
    ext ⟨b1, r⟩ ⟨b2, c⟩
    cases b1 <;> cases b2 <;> simp [uDil, Matrix.conjTranspose_apply]
  have huDil_sq : uDil * uDil = 1 := by
    ext ⟨b1, r⟩ ⟨b2, c⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool, uDil, Matrix.of_apply,
      Matrix.one_apply, Prod.mk.injEq]
    cases b1 <;> cases b2
    · simp only [mul_zero, true_and]
      have := congrFun (congrFun hu2 r) c
      simpa [Matrix.mul_apply, Matrix.one_apply] using this
    · simp
    · simp
    · simp only [mul_zero, true_and]
      have := congrFun (congrFun hu1 r) c
      simpa [Matrix.mul_apply, Matrix.one_apply] using this
  let fDil : Fin m → Matrix (Bool × α) (Bool × α) ℂ := fun i => diag2 (f i)
  have hfDil : ∀ i, IsProj (fDil i) := fun i => by
    refine ⟨?_, ?_⟩
    · change (diag2 (f i))ᴴ = diag2 (f i); rw [hdiag2_star, (hf i).conjTranspose_eq]
    · dsimp only [fDil]; rw [hdiag2_mul, (hf i).2]
  have hcomm_dil : ∀ A : Matrix α α ℂ, uDil * diag2 A - diag2 A * uDil =
      Matrix.of fun p q =>
        match p.1, q.1 with
        | false, true => (u * A - A * u) p.2 q.2
        | true, false => (uᴴ * A - A * uᴴ) p.2 q.2
        | _, _ => 0 := fun A => by
    ext ⟨b1, r⟩ ⟨b2, c⟩
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool,
      uDil, diag2, Matrix.of_apply]
    cases b1 <;> cases b2 <;> simp
  have hss_comm_dil : ∀ A B : Matrix α α ℂ,
      ss ((uDil * diag2 A - diag2 A * uDil) * diag2 B) =
        ss ((u * A - A * u) * B) + ss ((uᴴ * A - A * uᴴ) * B) := fun A B => by
    have hprod : (uDil * diag2 A - diag2 A * uDil) * diag2 B =
        Matrix.of fun p q =>
          match p.1, q.1 with
          | false, true => ((u * A - A * u) * B) p.2 q.2
          | true, false => ((uᴴ * A - A * uᴴ) * B) p.2 q.2
          | _, _ => 0 := by
      rw [hcomm_dil A]
      ext ⟨b1, r⟩ ⟨b2, c⟩
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool, diag2, Matrix.of_apply]
      cases b1 <;> cases b2 <;> simp
    rw [hprod]
    dsimp only [ss]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, Matrix.of_apply, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero, zero_add, add_zero]
    ring
  have hmain := lemma_resolvents_sa huDil_sa huDil_sq fDil hfDil hlam0 hlam1
  dsimp only at hmain
  have hS_psd : ∀ i : Fin m, (S i).PosSemidef := fun i => by
    have : ∀ s : Finset (Fin m), (∑ j ∈ s, f j).PosSemidef := fun s => by
      induction s using Finset.induction_on with
      | empty => simp [Matrix.PosSemidef.zero]
      | insert a t ha ih => rw [Finset.sum_insert ha]; exact (hf a).posSemidef.add ih
    exact this _
  have hD_dil : ∀ i : Fin m,
      posInv (((lam : ℝ) : ℂ) • (1 : Matrix (Bool × α) (Bool × α) ℂ) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.1 < i.1), fDil j)
        (by
          have hS : (∑ j ∈ Finset.univ.filter (fun j : Fin m => j.1 < i.1), fDil j).PosSemidef := by
            have : ∀ s : Finset (Fin m), (∑ j ∈ s, fDil j).PosSemidef := fun s => by
              induction s using Finset.induction_on with
              | empty => simp [Matrix.PosSemidef.zero]
              | insert a t ha ih => rw [Finset.sum_insert ha]; exact (hfDil a).posSemidef.add ih
            exact this _
          have hlam_h : (((lam : ℝ) : ℂ) • (1 : Matrix (Bool × α) (Bool × α) ℂ)).IsHermitian := by
            change (((lam : ℝ) : ℂ) • (1 : Matrix (Bool × α) (Bool × α) ℂ))ᴴ = _
            rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal]
          exact hlam_h.add hS.isHermitian) =
      diag2 (D i) := fun i => by
    let A_dil := ((lam : ℝ) : ℂ) • (1 : Matrix (Bool × α) (Bool × α) ℂ) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.1 < i.1), fDil j
    have hSD_psd : (∑ j ∈ Finset.univ.filter (fun j : Fin m => j.1 < i.1), fDil j).PosSemidef := by
      have : ∀ s : Finset (Fin m), (∑ j ∈ s, fDil j).PosSemidef := fun s => by
        induction s using Finset.induction_on with
        | empty => simp [Matrix.PosSemidef.zero]
        | insert a t ha ih => rw [Finset.sum_insert ha]; exact (hfDil a).posSemidef.add ih
      exact this _
    have hAp := posInv_props (by
        have hlam_h : (((lam : ℝ) : ℂ) • (1 : Matrix α α ℂ)).IsHermitian := by
          change (((lam : ℝ) : ℂ) • (1 : Matrix α α ℂ))ᴴ = _
          rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal]
        exact hlam_h.add (hS_psd i).isHermitian) hlam0 (by simpa using hS_psd i :
      ((((lam : ℝ) : ℂ) • (1 : Matrix α α ℂ) + S i) - ((lam : ℝ) : ℂ) • 1).PosSemidef)
    have hA_dil_h : A_dil.IsHermitian := by
      have hlam_h : (((lam : ℝ) : ℂ) • (1 : Matrix (Bool × α) (Bool × α) ℂ)).IsHermitian := by
        change (((lam : ℝ) : ℂ) • (1 : Matrix (Bool × α) (Bool × α) ℂ))ᴴ = _
        rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal]
      exact hlam_h.add hSD_psd.isHermitian
    have hADp := posInv_props hA_dil_h hlam0 (by dsimp only [A_dil]; simpa using hSD_psd :
      (A_dil - ((lam : ℝ) : ℂ) • 1).PosSemidef)
    have hA_eq : A_dil = diag2 (((lam : ℝ) : ℂ) • 1 + S i) := by
      dsimp only [A_dil, fDil, S]; rw [hdiag2_sum, ← hdiag2_one, hdiag2_smul, hdiag2_add]
    have hAD : (((lam : ℝ) : ℂ) • 1 + S i) * D i = 1 := hAp.2.2.2.1
    have hprod : A_dil * diag2 (D i) = 1 := by
      rw [hA_eq, hdiag2_mul, hAD, hdiag2_one]
    have hleft : posInv A_dil hA_dil_h * A_dil = 1 := hADp.2.2.1
    change posInv A_dil hA_dil_h = diag2 (D i)
    calc posInv A_dil hA_dil_h = posInv A_dil hA_dil_h * 1 := (mul_one _).symm
      _ = posInv A_dil hA_dil_h * (A_dil * diag2 (D i)) := by rw [hprod]
      _ = (posInv A_dil hA_dil_h * A_dil) * diag2 (D i) := by rw [← Matrix.mul_assoc]
      _ = diag2 (D i) := by rw [hleft, one_mul]
  have hLHS : ∑ i : Fin m, ss ((u * D i - D i * u) * f i) ≤
      ∑ i : Fin m, ss ((uDil * diag2 (D i) - diag2 (D i) * uDil) * fDil i) := by
    refine Finset.sum_le_sum fun i _ => ?_
    dsimp only [fDil]; rw [hss_comm_dil (D i) (f i)]
    linarith [ss_nonneg ((uᴴ * D i - D i * uᴴ) * f i)]
  have hRHS : ∀ i : Fin m, ss (uDil * fDil i - fDil i * uDil) = 2 * ss (u * f i - f i * u) := fun i => by
    have h1 := hss_comm_dil (f i) 1
    rw [hdiag2_one, mul_one, mul_one, mul_one] at h1
    have h2 : ss (uᴴ * f i - f i * uᴴ) = ss (u * f i - f i * u) := by
      rw [← ss_conjTranspose (uᴴ * f i - f i * uᴴ), Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, (hf i).conjTranspose_eq]
      rw [← ss_neg, neg_sub]
    dsimp only [fDil]; linarith
  have hmain' : ∑ i : Fin m, ss ((uDil * diag2 (D i) - diag2 (D i) * uDil) * fDil i) ≤
      74 * lam⁻¹ ^ 3 * ∑ i : Fin m, (2 * ss (u * f i - f i * u)) := by
    have heqL : ∑ i : Fin m, ss ((uDil * diag2 (D i) - diag2 (D i) * uDil) * fDil i) =
        ∑ i : Fin m, ss ((uDil * posInv (((lam : ℝ) : ℂ) • 1 + ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.1 < i.1), fDil j) _ -
          posInv (((lam : ℝ) : ℂ) • 1 + ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.1 < i.1), fDil j) _ * uDil) * fDil i) :=
      Finset.sum_congr rfl fun i _ => by rw [hD_dil i]
    have heqR : ∑ i : Fin m, ss (uDil * fDil i - fDil i * uDil) =
        ∑ i : Fin m, (2 * ss (u * f i - f i * u)) :=
      Finset.sum_congr rfl fun i _ => hRHS i
    rw [heqL, ← heqR]; exact hmain
  rw [← Finset.mul_sum] at hmain'
  linarith

/-- `(Real.sqrt (max t 1))⁻¹` is `(1 / 2)`-Lipschitz on `ℝ`. -/
lemma inv_sqrt_max_one_lipschitz (x y : ℝ) :
    |(Real.sqrt (max x 1))⁻¹ - (Real.sqrt (max y 1))⁻¹| ≤ (1 / 2 : ℝ) * |x - y| := by
  have hmono : ∀ a b : ℝ, 1 ≤ a → a ≤ b →
      (Real.sqrt a)⁻¹ - (Real.sqrt b)⁻¹ ≤ (1 / 2 : ℝ) * (b - a) := fun a b ha hab => by
    have ha0 : 0 < a := by linarith
    have hb0 : 0 < b := by linarith
    have hra : 1 ≤ Real.sqrt a := by
      have := Real.sqrt_le_sqrt ha; rwa [Real.sqrt_one] at this
    have hrb : 1 ≤ Real.sqrt b := by
      have := Real.sqrt_le_sqrt (ha.trans hab); rwa [Real.sqrt_one] at this
    have hdiff : (Real.sqrt a)⁻¹ - (Real.sqrt b)⁻¹ =
        (b - a) / (Real.sqrt a * Real.sqrt b * (Real.sqrt a + Real.sqrt b)) := by
      have hsq : (Real.sqrt b - Real.sqrt a) * (Real.sqrt a + Real.sqrt b) = b - a := by
        have := Real.mul_self_sqrt ha0.le
        have := Real.mul_self_sqrt hb0.le
        nlinarith
      field_simp [(Real.sqrt_pos.2 ha0).ne', (Real.sqrt_pos.2 hb0).ne', (by linarith : (0 : ℝ) < Real.sqrt a + Real.sqrt b).ne']
      linarith
    rw [hdiff]
    have hden : 2 ≤ Real.sqrt a * Real.sqrt b * (Real.sqrt a + Real.sqrt b) := by
      have h1 : 1 ≤ Real.sqrt a * Real.sqrt b := by nlinarith
      nlinarith
    have h1 : (b - a) / (Real.sqrt a * Real.sqrt b * (Real.sqrt a + Real.sqrt b)) ≤ (b - a) / 2 :=
      div_le_div_of_nonneg_left (by linarith) (by norm_num) hden
    linarith
  have hmax_lip : |max x 1 - max y 1| ≤ |x - y| := by
    rw [abs_le]
    have h1 := (abs_le.1 (le_refl |x - y|)).1
    have h2 := (abs_le.1 (le_refl |x - y|)).2
    constructor
    · have : max y 1 ≤ max x 1 + |x - y| := max_le (by linarith [le_max_left x 1]) (by linarith [le_max_right x 1, abs_nonneg (x - y)])
      linarith
    · have : max x 1 ≤ max y 1 + |x - y| := max_le (by linarith [le_max_left y 1]) (by linarith [le_max_right y 1, abs_nonneg (x - y)])
      linarith
  rcases le_total (max x 1) (max y 1) with hxy | hyx
  · have hpos : 0 ≤ (Real.sqrt (max x 1))⁻¹ - (Real.sqrt (max y 1))⁻¹ := by
      have h1 : Real.sqrt (max x 1) ≤ Real.sqrt (max y 1) := Real.sqrt_le_sqrt hxy
      have h2 : 0 < Real.sqrt (max x 1) := Real.sqrt_pos.2 (lt_of_lt_of_le zero_lt_one (le_max_right x 1))
      linarith [inv_anti₀ h2 h1]
    rw [abs_of_nonneg hpos]
    have h1 := hmono (max x 1) (max y 1) (le_max_right x 1) hxy
    have h2 : max y 1 - max x 1 ≤ |max x 1 - max y 1| := by
      rw [abs_sub_comm]; exact le_abs_self _
    linarith
  · have hpos : 0 ≤ (Real.sqrt (max y 1))⁻¹ - (Real.sqrt (max x 1))⁻¹ := by
      have h1 : Real.sqrt (max y 1) ≤ Real.sqrt (max x 1) := Real.sqrt_le_sqrt hyx
      have h2 : 0 < Real.sqrt (max y 1) := Real.sqrt_pos.2 (lt_of_lt_of_le zero_lt_one (le_max_right y 1))
      linarith [inv_anti₀ h2 h1]
    rw [abs_sub_comm, abs_of_nonneg hpos]
    have h1 := hmono (max y 1) (max x 1) (le_max_right y 1) hyx
    have h2 : max x 1 - max y 1 ≤ |max x 1 - max y 1| := le_abs_self _
    linarith

/-- If a projection `P` factors through a projection `F` (`P = A * F * B`), then `Re tr(P) ≤ Re tr(F)`. -/
lemma proj_re_trace_le_of_factor {α : Type*} [Fintype α] [DecidableEq α]
    {P F A B : Matrix α α ℂ} (hP : IsProj P) (hF : IsProj F) (hfac : P = A * F * B) :
    (P.trace).re ≤ (F.trace).re := by
  have hsub : LinearMap.range P.mulVecLin ≤ Submodule.map A.mulVecLin (LinearMap.range F.mulVecLin) := by
    rintro y ⟨v, rfl⟩
    refine ⟨F.mulVec (B.mulVec v), ⟨B.mulVec v, rfl⟩, ?_⟩
    change A.mulVec (F.mulVec (B.mulVec v)) = P.mulVec v
    rw [hfac, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have hle : Module.finrank ℂ (LinearMap.range P.mulVecLin) ≤ Module.finrank ℂ (LinearMap.range F.mulVecLin) :=
    (Submodule.finrank_mono hsub).trans (Submodule.finrank_map_le A.mulVecLin (LinearMap.range F.mulVecLin))
  rw [proj_finrank_range hP, proj_finrank_range hF] at hle
  rw [← projRank_cast hP, ← projRank_cast hF]
  exact_mod_cast hle

set_option maxHeartbeats 1200000 in
theorem proof_H2 :
    OMA.R_Green100_green_100_parts_ii_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
  classical
  refine ⟨37, by norm_num, ?_⟩
  intro d m hd ι _ _ u e f pLow γ hγ0 hγ1 he_raw hf_raw hpLow_raw E S Sm htr_le hE_le hSm_ge
  have hd' : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 hd
  have hι' : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have he : IsProj e := he_raw
  have hf : ∀ i, IsProj (f i) := hf_raw
  have hpLow : IsProj pLow := hpLow_raw
  let lam : ℝ := γ ^ 2
  have hlam0 : 0 < lam := by dsimp only [lam]; positivity
  have hlam1 : lam ≤ 1 := by dsimp only [lam]; nlinarith
  have hlam_inv_ge1 : 1 ≤ lam⁻¹ := by rw [one_le_inv₀ hlam0]; exact hlam1
  -- Cumulative sums S_seq r = (1 - e) + ∑_{j < r} f j and resolvents R_seq r = (lam • 1 + S_seq r)⁻¹
  let S_seq : ℕ → Matrix (Fin d) (Fin d) ℂ := fun r =>
    (1 - e) + ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.1 < r), f j
  have hS_seq_psd : ∀ r, (S_seq r).PosSemidef := fun r => by
    have hsum : ∀ s : Finset (Fin m), (∑ j ∈ s, f j).PosSemidef := fun s => by
      induction s using Finset.induction_on with
      | empty => simp [Matrix.PosSemidef.zero]
      | insert a t ha ih => rw [Finset.sum_insert ha]; exact (hf a).posSemidef.add ih
    exact he.one_sub.posSemidef.add (hsum _)
  have hM_ge : ∀ r, ((((lam : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + S_seq r) - ((lam : ℝ) : ℂ) • 1).PosSemidef :=
    fun r => by simpa using hS_seq_psd r
  have hM_herm : ∀ r, (((lam : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + S_seq r).IsHermitian := fun r => by
    have hlam_h : (((lam : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).IsHermitian := by
      change (((lam : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))ᴴ = _
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal]
    exact hlam_h.add (hS_seq_psd r).isHermitian
  let R_seq : ℕ → Matrix (Fin d) (Fin d) ℂ := fun r =>
    posInv (((lam : ℝ) : ℂ) • 1 + S_seq r) (hM_herm r)
  have hR_props : ∀ r, (R_seq r).IsHermitian ∧ (R_seq r).PosSemidef ∧
      R_seq r * (((lam : ℝ) : ℂ) • 1 + S_seq r) = 1 ∧
      (((lam : ℝ) : ℂ) • 1 + S_seq r) * R_seq r = 1 ∧ OpBound (R_seq r) lam⁻¹ := fun r =>
    posInv_props (hM_herm r) hlam0 (hM_ge r)
  have hS_seq_0 : S_seq 0 = 1 - e := by simp [S_seq]
  have hS_seq_m : S_seq m = Sm := by
    dsimp only [S_seq, Sm]; congr 1
    have hfilt : Finset.univ.filter (fun j : Fin m => j.1 < m) = Finset.univ := by
      ext j; simp
    rw [hfilt]
  have hS_seq_succ : ∀ i : Fin m, S_seq (i.1 + 1) = S_seq i.1 + f i := fun i => by
    dsimp only [S_seq]
    have hfilt : Finset.univ.filter (fun j : Fin m => j.1 < i.1 + 1) =
        insert i (Finset.univ.filter (fun j : Fin m => j.1 < i.1)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro h; by_cases heq : j = i
        · exact Or.inl heq
        · right; have : j.1 ≠ i.1 := fun h1 => heq (Fin.ext h1); omega
      · rintro (rfl | h) <;> omega
    rw [hfilt, Finset.sum_insert (by simp)]; abel
  -- Woodbury factorization: H i = 1 + f i * R_seq i * f i, X i = √lam • (R_seq i * f i * H_i^{-1/2}), D i = X i * X iᴴ
  let H : Fin m → Matrix (Fin d) (Fin d) ℂ := fun i => 1 + f i * R_seq i.1 * f i
  have hH_ge1 : ∀ i, (H i - ((1 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).PosSemidef := fun i => by
    have heq : H i - ((1 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) = (f i)ᴴ * R_seq i.1 * f i := by
      dsimp only [H]; rw [(hf i).conjTranspose_eq, Complex.ofReal_one, one_smul]; abel
    rw [heq]; exact (hR_props i.1).2.1.conjTranspose_mul_mul_same (f i)
  have hH_herm : ∀ i, (H i).IsHermitian := fun i => by
    have : H i = (H i - ((1 : ℝ) : ℂ) • 1) + 1 := by dsimp only [H]; rw [Complex.ofReal_one, one_smul]; abel
    rw [this]; exact (hH_ge1 i).isHermitian.add Matrix.isHermitian_one
  have hH_eig : ∀ i j, 1 ≤ (hH_herm i).eigenvalues j := fun i =>
    hermFn_eig_bounds_of_posSemidef (hH_herm i) (hH_ge1 i)
  let Hinv : Fin m → Matrix (Fin d) (Fin d) ℂ := fun i => posInv (H i) (hH_herm i)
  let Hnh : Fin m → Matrix (Fin d) (Fin d) ℂ := fun i =>
    hermFn (H i) (hH_herm i) (fun t => (Real.sqrt (max t 1))⁻¹)
  have hHinv_props : ∀ i, (Hinv i).IsHermitian ∧ (Hinv i).PosSemidef ∧
      Hinv i * H i = 1 ∧ H i * Hinv i = 1 ∧ OpBound (Hinv i) 1 := fun i => by
    have h := posInv_props (hH_herm i) (by norm_num : (0 : ℝ) < 1) (hH_ge1 i)
    simpa only [inv_one] using h
  have hHnh_sa : ∀ i, (Hnh i).IsHermitian := fun i => hermFn_isHermitian _ _ _
  have hHnh_sq : ∀ i, Hnh i * Hnh i = Hinv i := fun i => by
    dsimp only [Hnh, Hinv, posInv]; rw [hermFn_mul]
    refine hermFn_congr (H i) (hH_herm i) fun j => ?_
    have hj : 1 ≤ (hH_herm i).eigenvalues j := hH_eig i j
    rw [max_eq_left hj, ← mul_inv, Real.mul_self_sqrt (by linarith)]
  have hHnh_op : ∀ i, OpBound (Hnh i) 1 := fun i => by
    refine hermFn_opBound (H i) (hH_herm i) _ (by norm_num) fun j => ?_
    have h1 : 1 ≤ Real.sqrt (max ((hH_herm i).eigenvalues j) 1) := by
      have := Real.sqrt_le_sqrt (le_max_right ((hH_herm i).eigenvalues j) 1)
      rwa [Real.sqrt_one] at this
    rw [abs_of_nonneg (inv_nonneg.2 (by linarith))]
    exact inv_le_one_of_one_le₀ h1
  have hf_H_comm : ∀ i, H i * f i = f i * H i := fun i => by
    dsimp only [H]; rw [add_mul, mul_add, one_mul, mul_one, Matrix.mul_assoc (f i * R_seq i.1) (f i) (f i),
      (hf i).2, ← Matrix.mul_assoc (f i) (f i * R_seq i.1) (f i), ← Matrix.mul_assoc (f i) (f i) (R_seq i.1), (hf i).2]
  have hf_Hnh_comm : ∀ i, Hnh i * f i = f i * Hnh i := fun i =>
    hermFn_comm_of_comm (hH_herm i) (hf_H_comm i) _
  let X : Fin m → Matrix (Fin d) (Fin d) ℂ := fun i =>
    ((Real.sqrt lam : ℝ) : ℂ) • (R_seq i.1 * f i * Hnh i)
  let D : Fin m → Matrix (Fin d) (Fin d) ℂ := fun i => X i * (X i)ᴴ
  have hD_eq : ∀ i : Fin m, D i = ((lam : ℝ) : ℂ) • (R_seq i.1 - R_seq (i.1 + 1)) := fun i => by
    have hwood : R_seq i.1 - R_seq (i.1 + 1) = R_seq i.1 * f i * Hinv i * f i * R_seq i.1 := by
      have hA1 : (((lam : ℝ) : ℂ) • 1 + S_seq (i.1 + 1)) = (((lam : ℝ) : ℂ) • 1 + S_seq i.1) + f i := by
        rw [hS_seq_succ i]; abel
      have hHf : H i * f i = f i + f i * R_seq i.1 * f i := by
        dsimp only [H]; rw [add_mul, one_mul, Matrix.mul_assoc (f i * R_seq i.1), (hf i).2]
      have hleft : (R_seq i.1 - R_seq i.1 * f i * Hinv i * f i * R_seq i.1) * (((lam : ℝ) : ℂ) • 1 + S_seq (i.1 + 1)) = 1 := by
        rw [hA1, mul_add, sub_mul, sub_mul, (hR_props i.1).2.2.1,
          Matrix.mul_assoc (R_seq i.1 * f i * Hinv i * f i) (R_seq i.1) _, (hR_props i.1).2.2.1, mul_one]
        have hcomb : R_seq i.1 * f i * Hinv i * f i + R_seq i.1 * f i * Hinv i * f i * R_seq i.1 * f i = R_seq i.1 * f i := by
          calc R_seq i.1 * f i * Hinv i * f i + R_seq i.1 * f i * Hinv i * f i * R_seq i.1 * f i
              = (R_seq i.1 * f i * Hinv i) * (f i + f i * R_seq i.1 * f i) := by
                rw [mul_add]; simp only [Matrix.mul_assoc]
            _ = (R_seq i.1 * f i * Hinv i) * (H i * f i) := by rw [← hHf]
            _ = R_seq i.1 * f i * (Hinv i * H i) * f i := by simp only [Matrix.mul_assoc]
            _ = R_seq i.1 * (f i * f i) := by rw [(hHinv_props i).2.2.1, mul_one, Matrix.mul_assoc]
            _ = R_seq i.1 * f i := by rw [(hf i).2]
        calc 1 - R_seq i.1 * f i * Hinv i * f i + (R_seq i.1 * f i - R_seq i.1 * f i * Hinv i * f i * R_seq i.1 * f i)
            = 1 + R_seq i.1 * f i - (R_seq i.1 * f i * Hinv i * f i + R_seq i.1 * f i * Hinv i * f i * R_seq i.1 * f i) := by abel
          _ = 1 := by rw [hcomb]; abel
      have hRsucc : R_seq (i.1 + 1) = R_seq i.1 - R_seq i.1 * f i * Hinv i * f i * R_seq i.1 := by
        calc R_seq (i.1 + 1) = 1 * R_seq (i.1 + 1) := (one_mul _).symm
          _ = ((R_seq i.1 - R_seq i.1 * f i * Hinv i * f i * R_seq i.1) *
                (((lam : ℝ) : ℂ) • 1 + S_seq (i.1 + 1))) * R_seq (i.1 + 1) := by rw [hleft]
          _ = (R_seq i.1 - R_seq i.1 * f i * Hinv i * f i * R_seq i.1) *
                ((((lam : ℝ) : ℂ) • 1 + S_seq (i.1 + 1)) * R_seq (i.1 + 1)) := by rw [Matrix.mul_assoc]
          _ = R_seq i.1 - R_seq i.1 * f i * Hinv i * f i * R_seq i.1 := by rw [(hR_props (i.1 + 1)).2.2.2.1, mul_one]
      rw [hRsucc]; abel
    rw [hwood]
    dsimp only [D, X]
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      ← Complex.ofReal_mul, Real.mul_self_sqrt hlam0.le, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      (hHnh_sa i).eq, (hf i).conjTranspose_eq, (hR_props i.1).1.eq]
    refine congrArg (((lam : ℝ) : ℂ) • ·) ?_
    calc R_seq i.1 * f i * Hnh i * (Hnh i * (f i * R_seq i.1))
        = R_seq i.1 * f i * (Hnh i * Hnh i) * f i * R_seq i.1 := by simp only [Matrix.mul_assoc]
      _ = R_seq i.1 * f i * Hinv i * f i * R_seq i.1 := by rw [hHnh_sq i]
  have hD_psd : ∀ i, (D i).PosSemidef := fun i => posSemidef_mul_conjTranspose_self (X i)
  have hX_op : ∀ i, OpBound (X i) 1 := fun i => by
    refine opBound_of_conjTranspose_mul_le (by norm_num) ?_
    have hXX : (X i)ᴴ * X i = Hnh i * (f i * (((lam : ℝ) : ℂ) • (R_seq i.1 * R_seq i.1)) * f i) * Hnh i := by
      dsimp only [X]
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        ← Complex.ofReal_mul, Real.mul_self_sqrt hlam0.le, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        (hHnh_sa i).eq, (hf i).conjTranspose_eq, (hR_props i.1).1.eq]
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    have hR2_le : (R_seq i.1 - ((lam : ℝ) : ℂ) • (R_seq i.1 * R_seq i.1)).PosSemidef := by
      have hM_eig : ∀ k, lam ≤ (hM_herm i.1).eigenvalues k := hermFn_eig_bounds_of_posSemidef (hM_herm i.1) (hM_ge i.1)
      have hsub : R_seq i.1 - ((lam : ℝ) : ℂ) • (R_seq i.1 * R_seq i.1) =
          hermFn (((lam : ℝ) : ℂ) • 1 + S_seq i.1) (hM_herm i.1) (fun t => t⁻¹ - lam * (t⁻¹ * t⁻¹)) := by
        dsimp only [R_seq, posInv]; rw [← hermFn_sub, ← hermFn_smul, ← hermFn_mul]
      rw [hsub]
      refine hermFn_posSemidef_of_nonneg _ (hM_herm i.1) _ fun k => ?_
      have hk := hM_eig k
      have hk_pos : 0 < (hM_herm i.1).eigenvalues k := lt_of_lt_of_le hlam0 hk
      have h1 : lam * ((hM_herm i.1).eigenvalues k)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one hk_pos]; exact hk
      have h2 : 0 ≤ ((hM_herm i.1).eigenvalues k)⁻¹ * (1 - lam * ((hM_herm i.1).eigenvalues k)⁻¹) :=
        mul_nonneg (inv_nonneg.2 hk_pos.le) (sub_nonneg.2 h1)
      linarith only [h2]
    have hconj1 : (f i * R_seq i.1 * f i - f i * (((lam : ℝ) : ℂ) • (R_seq i.1 * R_seq i.1)) * f i).PosSemidef := by
      have h1 := hR2_le.conjTranspose_mul_mul_same (f i)
      rwa [(hf i).conjTranspose_eq, Matrix.mul_sub, Matrix.sub_mul] at h1
    have hleH : (H i - f i * (((lam : ℝ) : ℂ) • (R_seq i.1 * R_seq i.1)) * f i).PosSemidef := by
      have : H i - f i * (((lam : ℝ) : ℂ) • (R_seq i.1 * R_seq i.1)) * f i =
          1 + (f i * R_seq i.1 * f i - f i * (((lam : ℝ) : ℂ) • (R_seq i.1 * R_seq i.1)) * f i) := by
        dsimp only [H]; abel
      rw [this]; exact Matrix.PosSemidef.one.add hconj1
    have hconj2 := hleH.conjTranspose_mul_mul_same (Hnh i)
    rw [(hHnh_sa i).eq, Matrix.mul_sub, Matrix.sub_mul, ← hXX] at hconj2
    have hHnhH : Hnh i * H i * Hnh i = 1 := by
      have h1 : Hnh i * H i * Hnh i = (Hnh i * Hnh i) * H i := by
        have hcomm : H i * Hnh i = Hnh i * H i :=
          (hermFn_comm_of_comm (hH_herm i) (rfl : H i * H i = H i * H i) _).symm
        calc Hnh i * H i * Hnh i = Hnh i * (H i * Hnh i) := by rw [Matrix.mul_assoc]
          _ = Hnh i * (Hnh i * H i) := by rw [hcomm]
          _ = (Hnh i * Hnh i) * H i := by rw [← Matrix.mul_assoc]
      rw [h1, hHnh_sq i, (hHinv_props i).2.2.1]
    rw [hHnhH] at hconj2
    simpa using hconj2
  have hXh_op : ∀ i, OpBound (X i)ᴴ 1 := fun i => opBound_conjTranspose (hX_op i)
  -- Energy bound on ∑ D i via lemma_resolvents (prepended with g 0 = 1 - e, g (i+1) = f i)
  let g : Fin (m + 1) → Matrix (Fin d) (Fin d) ℂ := Fin.cases (1 - e) f
  have hg : ∀ k, IsProj (g k) := Fin.cases he.one_sub hf
  have hres_unit : ∀ (U : Matrix (Fin d) (Fin d) ℂ), U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      ∑ i : Fin m, ss ((U * R_seq i.1 - R_seq i.1 * U) * f i) ≤
        148 * lam⁻¹ ^ 3 * (ss (U * (1 - e) - (1 - e) * U) + ∑ i : Fin m, ss (U * f i - f i * U)) := fun U hU => by
    have hres := lemma_resolvents hU g hg hlam0 hlam1
    dsimp only at hres
    have hSg : ∀ i : Fin m,
        ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => j.1 < i.succ.1), g j = S_seq i.1 := fun i => by
      have hfilt : Finset.univ.filter (fun j : Fin (m + 1) => j.1 < i.succ.1) =
          insert 0 ((Finset.univ.filter (fun j : Fin m => j.1 < i.1)).image Fin.succ) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_image]
        refine Fin.cases ?_ ?_ k
        · simp
        · intro j; simp [Fin.succ_ne_zero]
      rw [hfilt, Finset.sum_insert (by simp [Fin.succ_ne_zero]), Finset.sum_image (fun a _ b _ h => Fin.succ_injective _ h)]
      rfl
    have hRHS_eq : ∑ k : Fin (m + 1), ss (U * g k - g k * U) =
        ss (U * (1 - e) - (1 - e) * U) + ∑ i : Fin m, ss (U * f i - f i * U) := by
      rw [Fin.sum_univ_succ]; rfl
    have hM_g : ∀ k : Fin (m + 1), (((lam : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => j.1 < k.1), g j).IsHermitian := fun k => by
      have hpsd : (∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => j.1 < k.1), g j).PosSemidef := by
        have : ∀ s : Finset (Fin (m + 1)), (∑ j ∈ s, g j).PosSemidef := fun s => by
          induction s using Finset.induction_on with
          | empty => simp [Matrix.PosSemidef.zero]
          | insert a t ha ih => rw [Finset.sum_insert ha]; exact (hg a).posSemidef.add ih
        exact this _
      exact ((Matrix.PosSemidef.one.smul (Complex.le_def.2 ⟨by simp [hlam0.le], by simp⟩)).add hpsd).isHermitian
    have hLHS_le : ∑ i : Fin m, ss ((U * R_seq i.1 - R_seq i.1 * U) * f i) ≤
        ∑ k : Fin (m + 1), ss ((U * posInv (((lam : ℝ) : ℂ) • 1 + ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => j.1 < k.1), g j) (hM_g k) -
          posInv (((lam : ℝ) : ℂ) • 1 + ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => j.1 < k.1), g j) (hM_g k) * U) * g k) := by
      rw [Fin.sum_univ_succ]
      have h0nn : 0 ≤ ss ((U * posInv (((lam : ℝ) : ℂ) • 1 + ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => j.1 < (0 : Fin (m + 1)).1), g j) (hM_g 0) -
          posInv (((lam : ℝ) : ℂ) • 1 + ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => j.1 < (0 : Fin (m + 1)).1), g j) (hM_g 0) * U) * g 0) :=
        ss_nonneg _
      have heq_tail : ∑ i : Fin m, ss ((U * R_seq i.1 - R_seq i.1 * U) * f i) =
          ∑ i : Fin m, ss ((U * posInv (((lam : ℝ) : ℂ) • 1 + ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => j.1 < i.succ.1), g j) (hM_g i.succ) -
            posInv (((lam : ℝ) : ℂ) • 1 + ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => j.1 < i.succ.1), g j) (hM_g i.succ) * U) * g i.succ) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hpi : R_seq i.1 = posInv (((lam : ℝ) : ℂ) • 1 + ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => j.1 < i.succ.1), g j) (hM_g i.succ) := by
          dsimp only [R_seq]; exact hermFn_eq_of_eq (by rw [hSg i]) (hM_herm i.1) (hM_g i.succ) _
        rw [hpi]; rfl
      linarith
    rw [hRHS_eq] at hres; exact hLHS_le.trans hres
  have hX_comm_unit : ∀ (U : Matrix (Fin d) (Fin d) ℂ), U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      ∑ i : Fin m, ss (U * X i - X i * U) ≤
        675 * lam⁻¹ ^ 4 * (ss (U * (1 - e) - (1 - e) * U) + ∑ i : Fin m, ss (U * f i - f i * U)) := fun U hU => by
    have hpt : ∀ i : Fin m, ss (U * X i - X i * U) ≤
        (9 / 2 : ℝ) * lam⁻¹ * ss ((U * R_seq i.1 - R_seq i.1 * U) * f i) +
        9 * lam⁻¹ ^ 3 * ss (U * f i - f i * U) := fun i => by
      have hdecomp : U * (R_seq i.1 * f i * Hnh i) - (R_seq i.1 * f i * Hnh i) * U =
          ((U * R_seq i.1 - R_seq i.1 * U) * f i) * Hnh i +
          R_seq i.1 * (U * f i - f i * U) * Hnh i +
          (R_seq i.1 * f i) * (U * Hnh i - Hnh i * U) := by
        rw [sub_mul, sub_mul, mul_sub, mul_sub, sub_mul]; simp only [Matrix.mul_assoc]; abel
      have h3 : ∀ A B C : Matrix (Fin d) (Fin d) ℂ, ss (A + B + C) ≤ 3 * ss A + 3 * ss B + 3 * ss C := fun A B C => by
        have h1 := sqrt_ss_add_le' (A + B) C
        have h2 := sqrt_ss_add_le' A B
        have hsum : Real.sqrt (ss (A + B + C)) ≤ Real.sqrt (ss A) + Real.sqrt (ss B) + Real.sqrt (ss C) := by linarith
        have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsum 2
        rw [Real.sq_sqrt (ss_nonneg _)] at hsq
        have halg : (Real.sqrt (ss A) + Real.sqrt (ss B) + Real.sqrt (ss C)) ^ 2 ≤
            3 * Real.sqrt (ss A) ^ 2 + 3 * Real.sqrt (ss B) ^ 2 + 3 * Real.sqrt (ss C) ^ 2 := by
          have : 0 ≤ (Real.sqrt (ss A) - Real.sqrt (ss B)) ^ 2 + (Real.sqrt (ss B) - Real.sqrt (ss C)) ^ 2 +
              (Real.sqrt (ss C) - Real.sqrt (ss A)) ^ 2 := by positivity
          linarith
        rw [Real.sq_sqrt (ss_nonneg A), Real.sq_sqrt (ss_nonneg B), Real.sq_sqrt (ss_nonneg C)] at halg
        linarith
      have hT1 : ss (((U * R_seq i.1 - R_seq i.1 * U) * f i) * Hnh i) ≤ ss ((U * R_seq i.1 - R_seq i.1 * U) * f i) := by
        simpa using ss_mul_right_le' ((U * R_seq i.1 - R_seq i.1 * U) * f i) (hHnh_op i)
      have hT2 : ss (R_seq i.1 * (U * f i - f i * U) * Hnh i) ≤ lam⁻¹ ^ 2 * ss (U * f i - f i * U) := by
        have h1 := ss_mul_right_le' (R_seq i.1 * (U * f i - f i * U)) (hHnh_op i)
        have h2 := ss_mul_left_le' (hR_props i.1).2.2.2.2 (U * f i - f i * U)
        rw [one_pow, one_mul] at h1; exact h1.trans h2
      have hH_lip : ss (U * Hnh i - Hnh i * U) ≤ (1 / 4 : ℝ) * ss (U * H i - H i * U) := by
        have h1 : ss (U * Hnh i - Hnh i * U) = ss (U * Hnh i * star U - Hnh i) := by
          rw [← ss_mul_unitary' (Unitary.star_mem hU), sub_mul, Matrix.mul_assoc (Hnh i) U (star U),
            Unitary.mul_star_self_of_mem hU, mul_one]
        have h2 : ss (U * H i - H i * U) = ss (U * H i * star U - H i) := by
          rw [← ss_mul_unitary' (Unitary.star_mem hU), sub_mul, Matrix.mul_assoc (H i) U (star U),
            Unitary.mul_star_self_of_mem hU, mul_one]
        rw [h1, h2]
        have hconj := hermFn_conj_unitary (hH_herm i) hU (fun t => (Real.sqrt (max t 1))⁻¹)
        dsimp only at hconj
        rw [← hconj]
        have hlip := hs_lipschitz (by
          change (U * H i * star U)ᴴ = U * H i * star U
          rw [← Matrix.star_eq_conjTranspose, star_mul, star_mul, star_star, Matrix.star_eq_conjTranspose,
            (hH_herm i).eq, Matrix.mul_assoc]) (hH_herm i) (by norm_num : (0 : ℝ) ≤ 1 / 2) inv_sqrt_max_one_lipschitz
        norm_num at hlip; exact hlip
      have hH_comm : ss (U * H i - H i * U) ≤
          8 * lam⁻¹ ^ 2 * ss (U * f i - f i * U) + 2 * ss ((U * R_seq i.1 - R_seq i.1 * U) * f i) := by
        have hsp : U * H i - H i * U =
            ((U * f i - f i * U) * R_seq i.1 * f i + f i * R_seq i.1 * (U * f i - f i * U)) +
            f i * ((U * R_seq i.1 - R_seq i.1 * U) * f i) := by
          dsimp only [H]
          simp only [mul_add, add_mul, mul_one, one_mul, sub_mul, mul_sub, Matrix.mul_assoc]; abel
        rw [hsp]
        have ha := ss_add_le' ((U * f i - f i * U) * R_seq i.1 * f i + f i * R_seq i.1 * (U * f i - f i * U))
          (f i * ((U * R_seq i.1 - R_seq i.1 * U) * f i))
        have hb := ss_add_le' ((U * f i - f i * U) * R_seq i.1 * f i) (f i * R_seq i.1 * (U * f i - f i * U))
        have hc1 : ss ((U * f i - f i * U) * R_seq i.1 * f i) ≤ lam⁻¹ ^ 2 * ss (U * f i - f i * U) := by
          have h1 := ss_mul_right_le' ((U * f i - f i * U) * R_seq i.1) (hf i).opBound
          have h2 := ss_mul_right_le' (U * f i - f i * U) (hR_props i.1).2.2.2.2
          rw [one_pow, one_mul] at h1; exact h1.trans h2
        have hc2 : ss (f i * R_seq i.1 * (U * f i - f i * U)) ≤ lam⁻¹ ^ 2 * ss (U * f i - f i * U) := by
          rw [Matrix.mul_assoc]
          have h1 := ss_mul_left_le' (hf i).opBound (R_seq i.1 * (U * f i - f i * U))
          have h2 := ss_mul_left_le' (hR_props i.1).2.2.2.2 (U * f i - f i * U)
          rw [one_pow, one_mul] at h1; exact h1.trans h2
        have hc3 : ss (f i * ((U * R_seq i.1 - R_seq i.1 * U) * f i)) ≤ ss ((U * R_seq i.1 - R_seq i.1 * U) * f i) := by
          simpa using ss_mul_left_le' (hf i).opBound ((U * R_seq i.1 - R_seq i.1 * U) * f i)
        linarith
      have hT3 : ss ((R_seq i.1 * f i) * (U * Hnh i - Hnh i * U)) ≤
          2 * lam⁻¹ ^ 4 * ss (U * f i - f i * U) + (1 / 2 : ℝ) * lam⁻¹ ^ 2 * ss ((U * R_seq i.1 - R_seq i.1 * U) * f i) := by
        have h1 := ss_mul_left_le' (opBound_mul (hR_props i.1).2.2.2.2 (hf i).opBound) (U * Hnh i - Hnh i * U)
        rw [mul_one] at h1
        have h2 : lam⁻¹ ^ 2 * ss (U * Hnh i - Hnh i * U) ≤
            lam⁻¹ ^ 2 * ((1 / 4 : ℝ) * (8 * lam⁻¹ ^ 2 * ss (U * f i - f i * U) +
              2 * ss ((U * R_seq i.1 - R_seq i.1 * U) * f i))) :=
          mul_le_mul_of_nonneg_left (hH_lip.trans (mul_le_mul_of_nonneg_left hH_comm (by norm_num))) (sq_nonneg _)
        have h3 : lam⁻¹ ^ 2 * ((1 / 4 : ℝ) * (8 * lam⁻¹ ^ 2 * ss (U * f i - f i * U) +
            2 * ss ((U * R_seq i.1 - R_seq i.1 * U) * f i))) =
            2 * lam⁻¹ ^ 4 * ss (U * f i - f i * U) + (1 / 2 : ℝ) * lam⁻¹ ^ 2 * ss ((U * R_seq i.1 - R_seq i.1 * U) * f i) := by
          ring
        linarith
      have hX_ss : ss (U * X i - X i * U) = lam * ss (U * (R_seq i.1 * f i * Hnh i) - (R_seq i.1 * f i * Hnh i) * U) := by
        dsimp only [X]; rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, ss_smul, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hlam0.le]
      rw [hX_ss, hdecomp]
      have hcomb := mul_le_mul_of_nonneg_left (h3 (((U * R_seq i.1 - R_seq i.1 * U) * f i) * Hnh i)
        (R_seq i.1 * (U * f i - f i * U) * Hnh i) ((R_seq i.1 * f i) * (U * Hnh i - Hnh i * U))) hlam0.le
      have hmul_le : lam * (3 * ss (((U * R_seq i.1 - R_seq i.1 * U) * f i) * Hnh i) +
            3 * ss (R_seq i.1 * (U * f i - f i * U) * Hnh i) +
            3 * ss ((R_seq i.1 * f i) * (U * Hnh i - Hnh i * U))) ≤
          lam * (3 * ss ((U * R_seq i.1 - R_seq i.1 * U) * f i) +
            3 * (lam⁻¹ ^ 2 * ss (U * f i - f i * U)) +
            3 * (2 * lam⁻¹ ^ 4 * ss (U * f i - f i * U) + (1 / 2 : ℝ) * lam⁻¹ ^ 2 * ss ((U * R_seq i.1 - R_seq i.1 * U) * f i))) :=
        mul_le_mul_of_nonneg_left (by linarith) hlam0.le
      have hsimp : lam * (3 * ss ((U * R_seq i.1 - R_seq i.1 * U) * f i) +
            3 * (lam⁻¹ ^ 2 * ss (U * f i - f i * U)) +
            3 * (2 * lam⁻¹ ^ 4 * ss (U * f i - f i * U) + (1 / 2 : ℝ) * lam⁻¹ ^ 2 * ss ((U * R_seq i.1 - R_seq i.1 * U) * f i))) =
          (3 * lam + (3 / 2 : ℝ) * lam⁻¹) * ss ((U * R_seq i.1 - R_seq i.1 * U) * f i) +
          (3 * lam⁻¹ + 6 * lam⁻¹ ^ 3) * ss (U * f i - f i * U) := by
        field_simp [hlam0.ne']; ring
      have hlam_le_inv : lam ≤ lam⁻¹ := hlam1.trans hlam_inv_ge1
      have hinv_le_inv3 : lam⁻¹ ≤ lam⁻¹ ^ 3 := by
        have h1 : 1 ≤ lam⁻¹ ^ 2 := by nlinarith
        calc lam⁻¹ = lam⁻¹ * 1 := (mul_one _).symm
          _ ≤ lam⁻¹ * lam⁻¹ ^ 2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hlam0.le)
          _ = lam⁻¹ ^ 3 := by ring
      have hcA : (3 * lam + (3 / 2 : ℝ) * lam⁻¹) * ss ((U * R_seq i.1 - R_seq i.1 * U) * f i) ≤
          (9 / 2 : ℝ) * lam⁻¹ * ss ((U * R_seq i.1 - R_seq i.1 * U) * f i) :=
        mul_le_mul_of_nonneg_right (by linarith) (ss_nonneg _)
      have hcB : (3 * lam⁻¹ + 6 * lam⁻¹ ^ 3) * ss (U * f i - f i * U) ≤
          9 * lam⁻¹ ^ 3 * ss (U * f i - f i * U) :=
        mul_le_mul_of_nonneg_right (by linarith) (ss_nonneg _)
      linarith
    have hsum_pt : ∑ i : Fin m, ss (U * X i - X i * U) ≤
        (9 / 2 : ℝ) * lam⁻¹ * (∑ i : Fin m, ss ((U * R_seq i.1 - R_seq i.1 * U) * f i)) +
        9 * lam⁻¹ ^ 3 * (∑ i : Fin m, ss (U * f i - f i * U)) := by
      calc ∑ i : Fin m, ss (U * X i - X i * U)
          ≤ ∑ i : Fin m, ((9 / 2 : ℝ) * lam⁻¹ * ss ((U * R_seq i.1 - R_seq i.1 * U) * f i) +
              9 * lam⁻¹ ^ 3 * ss (U * f i - f i * U)) := Finset.sum_le_sum fun i _ => hpt i
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hres := hres_unit U hU
    have h1 := mul_le_mul_of_nonneg_left hres (by positivity : (0 : ℝ) ≤ (9 / 2 : ℝ) * lam⁻¹)
    have h2 : (9 / 2 : ℝ) * lam⁻¹ * (148 * lam⁻¹ ^ 3 * (ss (U * (1 - e) - (1 - e) * U) + ∑ i : Fin m, ss (U * f i - f i * U))) =
        666 * lam⁻¹ ^ 4 * (ss (U * (1 - e) - (1 - e) * U) + ∑ i : Fin m, ss (U * f i - f i * U)) := by ring
    have h3 : 9 * lam⁻¹ ^ 3 * (∑ i : Fin m, ss (U * f i - f i * U)) ≤
        9 * lam⁻¹ ^ 4 * (ss (U * (1 - e) - (1 - e) * U) + ∑ i : Fin m, ss (U * f i - f i * U)) := by
      have ha : lam⁻¹ ^ 3 ≤ lam⁻¹ ^ 4 := by
        calc lam⁻¹ ^ 3 = lam⁻¹ ^ 3 * 1 := (mul_one _).symm
          _ ≤ lam⁻¹ ^ 3 * lam⁻¹ := mul_le_mul_of_nonneg_left hlam_inv_ge1 (by positivity)
          _ = lam⁻¹ ^ 4 := by ring
      have hb : ∑ i : Fin m, ss (U * f i - f i * U) ≤
          ss (U * (1 - e) - (1 - e) * U) + ∑ i : Fin m, ss (U * f i - f i * U) := by
        linarith [ss_nonneg (U * (1 - e) - (1 - e) * U)]
      exact mul_le_mul (by linarith) hb (Finset.sum_nonneg fun _ _ => ss_nonneg _) (by positivity)
    linarith
  have hD_E : ∑ i : Fin m, energy (fun a => (u a : Matrix (Fin d) (Fin d) ℂ)) (D i) ≤ 2700 * γ ^ 8 := by
    have hE_eq : ∀ y : Matrix (Fin d) (Fin d) ℂ, energy (fun a => (u a : Matrix (Fin d) (Fin d) ℂ)) y = E y := fun y => by
      dsimp only [energy, E, ss]; simp only [Fintype.card_fin]
    have hD_a : ∀ a : ι, ∑ i : Fin m, ss ((u a : Matrix (Fin d) (Fin d) ℂ) * D i - D i * (u a : Matrix (Fin d) (Fin d) ℂ)) ≤
        2700 * lam⁻¹ ^ 4 * (ss ((u a : Matrix (Fin d) (Fin d) ℂ) * (1 - e) - (1 - e) * (u a : Matrix (Fin d) (Fin d) ℂ)) +
          ∑ i : Fin m, ss ((u a : Matrix (Fin d) (Fin d) ℂ) * f i - f i * (u a : Matrix (Fin d) (Fin d) ℂ))) := fun a => by
      let U := (u a : Matrix (Fin d) (Fin d) ℂ)
      have hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ := (u a).2
      have hUh : Uᴴ ∈ Matrix.unitaryGroup (Fin d) ℂ := Unitary.star_mem hU
      have hpt : ∀ i : Fin m, ss (U * D i - D i * U) ≤
          2 * ss (U * X i - X i * U) + 2 * ss (Uᴴ * X i - X i * Uᴴ) := fun i => by
        have hsp : U * D i - D i * U = (U * X i - X i * U) * (X i)ᴴ + X i * (U * (X i)ᴴ - (X i)ᴴ * U) := by
          dsimp only [D]; rw [sub_mul, mul_sub]; simp only [Matrix.mul_assoc]; abel
        rw [hsp]
        have h1 := ss_add_le' ((U * X i - X i * U) * (X i)ᴴ) (X i * (U * (X i)ᴴ - (X i)ᴴ * U))
        have h2 := ss_mul_right_le' (U * X i - X i * U) (hXh_op i)
        have h3 := ss_mul_left_le' (hX_op i) (U * (X i)ᴴ - (X i)ᴴ * U)
        rw [one_pow, one_mul] at h2 h3
        have h4 : ss (U * (X i)ᴴ - (X i)ᴴ * U) = ss (Uᴴ * X i - X i * Uᴴ) := by
          rw [← ss_conjTranspose (U * (X i)ᴴ - (X i)ᴴ * U), Matrix.conjTranspose_sub,
            Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            ← ss_neg, neg_sub]
        linarith
      have hsum_pt : ∑ i : Fin m, ss (U * D i - D i * U) ≤
          2 * (∑ i : Fin m, ss (U * X i - X i * U)) + 2 * (∑ i : Fin m, ss (Uᴴ * X i - X i * Uᴴ)) := by
        calc ∑ i : Fin m, ss (U * D i - D i * U)
            ≤ ∑ i : Fin m, (2 * ss (U * X i - X i * U) + 2 * ss (Uᴴ * X i - X i * Uᴴ)) :=
              Finset.sum_le_sum fun i _ => hpt i
          _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have h1 := hX_comm_unit U hU
      have h2 := hX_comm_unit Uᴴ hUh
      have hsym_p : ∀ P : Matrix (Fin d) (Fin d) ℂ, IsProj P → ss (Uᴴ * P - P * Uᴴ) = ss (U * P - P * U) := fun P hP => by
        rw [← ss_conjTranspose (Uᴴ * P - P * Uᴴ), Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hP.conjTranspose_eq, ← ss_neg, neg_sub]
      rw [hsym_p (1 - e) he.one_sub] at h2
      have hsym_sum : ∑ i : Fin m, ss (Uᴴ * f i - f i * Uᴴ) = ∑ i : Fin m, ss (U * f i - f i * U) :=
        Finset.sum_congr rfl fun i _ => hsym_p (f i) (hf i)
      rw [hsym_sum] at h2
      linarith
    have hsum_a : ∑ i : Fin m, energy (fun a => (u a : Matrix (Fin d) (Fin d) ℂ)) (D i) ≤
        2700 * lam⁻¹ ^ 4 * (E (1 - e) + ∑ i : Fin m, E (f i)) := by
      simp_rw [hE_eq]; dsimp only [E]
      have hswap : ∑ i : Fin m, (1 / (4 * (Fintype.card ι : ℝ) * (d : ℝ))) *
            ∑ a : ι, ss ((u a : Matrix (Fin d) (Fin d) ℂ) * D i - D i * (u a : Matrix (Fin d) (Fin d) ℂ)) =
          (1 / (4 * (Fintype.card ι : ℝ) * (d : ℝ))) *
            ∑ a : ι, ∑ i : Fin m, ss ((u a : Matrix (Fin d) (Fin d) ℂ) * D i - D i * (u a : Matrix (Fin d) (Fin d) ℂ)) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
      have hswapR : (1 / (4 * (Fintype.card ι : ℝ) * (d : ℝ))) *
            ∑ a : ι, (ss ((u a : Matrix (Fin d) (Fin d) ℂ) * (1 - e) - (1 - e) * (u a : Matrix (Fin d) (Fin d) ℂ)) +
              ∑ i : Fin m, ss ((u a : Matrix (Fin d) (Fin d) ℂ) * f i - f i * (u a : Matrix (Fin d) (Fin d) ℂ))) =
          (1 / (4 * (Fintype.card ι : ℝ) * (d : ℝ))) *
            ∑ a : ι, ss ((u a : Matrix (Fin d) (Fin d) ℂ) * (1 - e) - (1 - e) * (u a : Matrix (Fin d) (Fin d) ℂ)) +
          ∑ i : Fin m, (1 / (4 * (Fintype.card ι : ℝ) * (d : ℝ))) *
            ∑ a : ι, ss ((u a : Matrix (Fin d) (Fin d) ℂ) * f i - f i * (u a : Matrix (Fin d) (Fin d) ℂ)) := by
        rw [Finset.sum_add_distrib, mul_add]
        conv_lhs => arg 2; rw [Finset.sum_comm, Finset.mul_sum]
      change ∑ i : Fin m, (1 / (4 * (Fintype.card ι : ℝ) * (d : ℝ))) *
            ∑ a : ι, ss ((u a : Matrix (Fin d) (Fin d) ℂ) * D i - D i * (u a : Matrix (Fin d) (Fin d) ℂ)) ≤ _
      rw [hswap]
      have h1 := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hD_a a
      rw [← Finset.mul_sum] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 / (4 * (Fintype.card ι : ℝ) * (d : ℝ)))
      have h3 : (1 / (4 * (Fintype.card ι : ℝ) * (d : ℝ))) *
            (2700 * lam⁻¹ ^ 4 * ∑ a : ι, (ss ((u a : Matrix (Fin d) (Fin d) ℂ) * (1 - e) - (1 - e) * (u a : Matrix (Fin d) (Fin d) ℂ)) +
              ∑ i : Fin m, ss ((u a : Matrix (Fin d) (Fin d) ℂ) * f i - f i * (u a : Matrix (Fin d) (Fin d) ℂ)))) =
          2700 * lam⁻¹ ^ 4 * ((1 / (4 * (Fintype.card ι : ℝ) * (d : ℝ))) *
            ∑ a : ι, (ss ((u a : Matrix (Fin d) (Fin d) ℂ) * (1 - e) - (1 - e) * (u a : Matrix (Fin d) (Fin d) ℂ)) +
              ∑ i : Fin m, ss ((u a : Matrix (Fin d) (Fin d) ℂ) * f i - f i * (u a : Matrix (Fin d) (Fin d) ℂ)))) := by ring
      rw [h3, hswapR] at h2
      exact h2
    have hpow : 2700 * lam⁻¹ ^ 4 * (E (1 - e) + ∑ i : Fin m, E (f i)) ≤ 2700 * γ ^ 8 := by
      have h1 := mul_le_mul_of_nonneg_left hE_le (by positivity : (0 : ℝ) ≤ 2700 * lam⁻¹ ^ 4)
      have h2 : 2700 * lam⁻¹ ^ 4 * γ ^ 16 = 2700 * γ ^ 8 := by
        dsimp only [lam]; field_simp [hγ0.ne']
      linarith
    exact hsum_a.trans hpow
  -- Telescoping sum ∑ D i = lam • (R_seq 0 - R_seq m)
  have hsum_D : ∑ i : Fin m, D i = ((lam : ℝ) : ℂ) • (R_seq 0 - R_seq m) := by
    have htel : ∀ n : ℕ, ∑ k ∈ Finset.range n, (R_seq k - R_seq (k + 1)) = R_seq 0 - R_seq n := fun n => by
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih]; abel
    calc ∑ i : Fin m, D i = ∑ i : Fin m, ((lam : ℝ) : ℂ) • (R_seq i.1 - R_seq (i.1 + 1)) :=
          Finset.sum_congr rfl fun i _ => hD_eq i
      _ = ((lam : ℝ) : ℂ) • ∑ i : Fin m, (R_seq i.1 - R_seq (i.1 + 1)) := (Finset.smul_sum).symm
      _ = ((lam : ℝ) : ℂ) • ∑ k ∈ Finset.range m, (R_seq k - R_seq (k + 1)) :=
          congrArg (((lam : ℝ) : ℂ) • ·) (Fin.sum_univ_eq_sum_range (fun k => R_seq k - R_seq (k + 1)) m)
      _ = ((lam : ℝ) : ℂ) • (R_seq 0 - R_seq m) := by rw [htel m]
  -- Exact formula for 1 - lam • R_seq 0 = (1 / (lam + 1)) • (1 - e)
  have h1_sub_lamR0 : (1 : Matrix (Fin d) (Fin d) ℂ) - ((lam : ℝ) : ℂ) • R_seq 0 =
      (((1 / (lam + 1) : ℝ) : ℂ)) • (1 - e) := by
    let F0 := (1 : Matrix (Fin d) (Fin d) ℂ) - e
    have hF0 : IsProj F0 := he.one_sub
    have hinv0 : R_seq 0 = ((lam⁻¹ : ℝ) : ℂ) • (1 - F0) + (((lam + 1)⁻¹ : ℝ) : ℂ) • F0 := by
      have hprod : (((lam : ℝ) : ℂ) • 1 + S_seq 0) * (((lam⁻¹ : ℝ) : ℂ) • (1 - F0) + (((lam + 1)⁻¹ : ℝ) : ℂ) • F0) = 1 := by
        rw [hS_seq_0]
        change (((lam : ℝ) : ℂ) • 1 + F0) * (((lam⁻¹ : ℝ) : ℂ) • (1 - F0) + (((lam + 1)⁻¹ : ℝ) : ℂ) • F0) = 1
        have hF0_1F0 : F0 * (1 - F0) = 0 := by rw [mul_sub, mul_one, hF0.2, sub_self]
        simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul,
          hF0_1F0, smul_zero, add_zero, hF0.2]
        rw [← Complex.ofReal_mul, inv_mul_cancel₀ hlam0.ne', Complex.ofReal_one, one_smul, ← add_smul,
          ← Complex.ofReal_mul, ← Complex.ofReal_add]
        have h1 : (lam + 1)⁻¹ * lam + (lam + 1)⁻¹ = 1 := by field_simp [(by linarith : (0 : ℝ) < lam + 1).ne']
        rw [h1, Complex.ofReal_one, one_smul]; abel
      calc R_seq 0 = R_seq 0 * 1 := (mul_one _).symm
        _ = R_seq 0 * ((((lam : ℝ) : ℂ) • 1 + S_seq 0) * (((lam⁻¹ : ℝ) : ℂ) • (1 - F0) + (((lam + 1)⁻¹ : ℝ) : ℂ) • F0)) := by
            rw [hprod]
        _ = (R_seq 0 * (((lam : ℝ) : ℂ) • 1 + S_seq 0)) * (((lam⁻¹ : ℝ) : ℂ) • (1 - F0) + (((lam + 1)⁻¹ : ℝ) : ℂ) • F0) := by
            rw [← Matrix.mul_assoc]
        _ = ((lam⁻¹ : ℝ) : ℂ) • (1 - F0) + (((lam + 1)⁻¹ : ℝ) : ℂ) • F0 := by rw [(hR_props 0).2.2.1, one_mul]
    rw [hinv0, smul_add, smul_smul, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hlam0.ne',
      Complex.ofReal_one, one_smul, ← Complex.ofReal_mul]
    have hcoeff : (1 : ℂ) - ((lam * (lam + 1)⁻¹ : ℝ) : ℂ) = (((1 / (lam + 1) : ℝ) : ℂ)) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub]; congr 1
      field_simp [(by linarith : (0 : ℝ) < lam + 1).ne']; ring
    calc (1 : Matrix (Fin d) (Fin d) ℂ) - (1 - F0 + ((lam * (lam + 1)⁻¹ : ℝ) : ℂ) • F0)
        = (1 : ℂ) • F0 - ((lam * (lam + 1)⁻¹ : ℝ) : ℂ) • F0 := by rw [one_smul]; abel
      _ = ((1 : ℂ) - ((lam * (lam + 1)⁻¹ : ℝ) : ℂ)) • F0 := (sub_smul _ _ _).symm
      _ = (((1 / (lam + 1) : ℝ) : ℂ)) • F0 := by rw [hcoeff]
  have hsum_D_ntrace : ∑ i : Fin m, ntrace (D i) ≤ 1 := by
    have h1 : (1 - ∑ i : Fin m, D i).PosSemidef := by
      rw [hsum_D, smul_sub]
      have hsp : (1 : Matrix (Fin d) (Fin d) ℂ) - (((lam : ℝ) : ℂ) • R_seq 0 - ((lam : ℝ) : ℂ) • R_seq m) =
          (1 - ((lam : ℝ) : ℂ) • R_seq 0) + ((lam : ℝ) : ℂ) • R_seq m := by abel
      rw [hsp, h1_sub_lamR0]
      exact (he.one_sub.posSemidef.smul (Complex.le_def.2 ⟨by rw [Complex.zero_re, Complex.ofReal_re]; positivity, by simp⟩)).add
        ((hR_props m).2.1.smul (Complex.le_def.2 ⟨by simp [hlam0.le], by simp⟩))
    have htr := posSemidef_re_trace_nonneg h1
    rw [Matrix.trace_sub, Matrix.trace_one, Matrix.trace_sum, Complex.sub_re, Complex.re_sum] at htr
    simp only [Fintype.card_fin, Complex.natCast_re] at htr
    dsimp only [ntrace]; simp only [Fintype.card_fin]
    rw [← Finset.sum_div, div_le_one hd']; linarith
  -- Spectral coarea on [γ, 2γ]
  obtain ⟨s, ⟨hs_lo, hs_hi⟩, _, hs_E⟩ :=
    spectral_coarea_family (u := fun a => (u a : Matrix (Fin d) (Fin d) ℂ))
      (fun a => (u a).2) D hD_psd hγ0 (by linarith : γ < 2 * γ)
  let q : Fin m → Matrix (Fin d) (Fin d) ℂ := fun i =>
    hermFn (D i) (hD_psd i).isHermitian (fun t => if s ≤ t then 1 else 0)
  have hq : ∀ i, IsProj (q i) := fun i => IsProj.hermFn_indicator (D i) (hD_psd i).isHermitian (fun t => s ≤ t)
  -- (1) Rank bound: (q i).trace.re ≤ (f i).trace.re (and same for support projection of D i)
  have hq_tr_le : ∀ i, ((q i).trace).re ≤ ((f i).trace).re := fun i => by
    let M := hermFn (D i) (hD_psd i).isHermitian (fun t => if s ≤ t then t⁻¹ else 0)
    have hq_fac : q i = D i * M := by
      dsimp only [q, M]
      conv_rhs => arg 1; rw [← hermFn_id (D i) (hD_psd i).isHermitian]
      rw [hermFn_mul]
      refine hermFn_congr (D i) (hD_psd i).isHermitian fun j => ?_
      dsimp only [id]; split_ifs with h
      · exact (mul_inv_cancel₀ (lt_of_lt_of_le (lt_trans hγ0 hs_lo) h).ne').symm
      · simp
    have hX_f : X i * f i = X i := by
      dsimp only [X]; rw [Matrix.smul_mul, Matrix.mul_assoc (R_seq i.1 * f i) (Hnh i) (f i),
        hf_Hnh_comm i, ← Matrix.mul_assoc (R_seq i.1 * f i) (f i) (Hnh i), Matrix.mul_assoc (R_seq i.1) (f i) (f i), (hf i).2]
    have hfac : q i = X i * f i * ((X i)ᴴ * M) := by
      rw [hX_f, ← Matrix.mul_assoc (X i) (X i)ᴴ M]; exact hq_fac
    exact proj_re_trace_le_of_factor (hq i) (hf i) hfac
  -- (2) Energy bound: ∑ E(q i) ≤ 37 * γ ^ 2
  have hq_E : ∑ i : Fin m, E (q i) ≤ 37 * γ ^ 2 := by
    have hE_eq : ∀ y : Matrix (Fin d) (Fin d) ℂ, energy (fun a => (u a : Matrix (Fin d) (Fin d) ℂ)) y = E y := fun y => by
      dsimp only [energy, E, ss]; simp only [Fintype.card_fin]
    have hsum_q : ∑ i : Fin m, E (q i) ≤ (1 / (2 * γ - γ)) * Real.sqrt (((∑ i : Fin m, ntrace (D i)) / (2 * γ)) * ∑ i : Fin m, energy (fun a => (u a : Matrix (Fin d) (Fin d) ℂ)) (D i)) := by
      simp_rw [← hE_eq]; exact hs_E
    have hrad : ((∑ i : Fin m, ntrace (D i)) / (2 * γ)) * ∑ i : Fin m, energy (fun a => (u a : Matrix (Fin d) (Fin d) ℂ)) (D i) ≤ (37 * γ ^ 3) ^ 2 := by
      have h1 : (∑ i : Fin m, ntrace (D i)) / (2 * γ) ≤ 1 / (2 * γ) :=
        div_le_div_of_nonneg_right hsum_D_ntrace (by positivity)
      have h2 := mul_le_mul h1 hD_E (Finset.sum_nonneg fun _ _ => energy_nonneg _ _) (by positivity)
      have h3 : (1 / (2 * γ)) * (2700 * γ ^ 8) = 1350 * γ ^ 7 := by field_simp [hγ0.ne']; ring
      have h4 : 1350 * γ ^ 7 ≤ (37 * γ ^ 3) ^ 2 := by
        have hγle1 : γ ≤ 1 := by linarith
        have h76 : γ ^ 7 ≤ γ ^ 6 := by
          calc γ ^ 7 = γ ^ 6 * γ := by ring
            _ ≤ γ ^ 6 * 1 := mul_le_mul_of_nonneg_left hγle1 (by positivity)
            _ = γ ^ 6 := mul_one _
        have h1350 : 1350 * γ ^ 7 ≤ 1350 * γ ^ 6 := mul_le_mul_of_nonneg_left h76 (by norm_num)
        have h1369 : (37 * γ ^ 3) ^ 2 = 1369 * γ ^ 6 := by ring
        have h6nn : (0 : ℝ) ≤ γ ^ 6 := by positivity
        linarith
      linarith
    have hrt := Real.sqrt_le_sqrt hrad
    rw [Real.sqrt_sq (by positivity)] at hrt
    have hmul := mul_le_mul_of_nonneg_left hrt (div_nonneg zero_le_one (by linarith : (0 : ℝ) ≤ 2 * γ - γ))
    have hsimp : (1 / (2 * γ - γ)) * (37 * γ ^ 3) = 37 * γ ^ 2 := by
      have : 2 * γ - γ = γ := by ring
      rw [this]; field_simp [hγ0.ne']
    linarith
  -- (3) Past-overlap moment: ∑ Re tr(S i * S i * q i) / d ≤ 3 * γ
  have hS2_q : ∑ i : Fin m, ((S i * S i * q i).trace).re / (d : ℝ) ≤ 3 * γ := by
    have hterm : ∀ i : Fin m, ((S i * S i * q i).trace).re ≤ γ * ((f i).trace).re := fun i => by
      have hSi_eq : S i = S_seq i.1 := rfl
      have hSi_psd : (S i).PosSemidef := hS_seq_psd i.1
      have hSi_sa : (S i).IsHermitian := hSi_psd.isHermitian
      have hS2_psd : (S i * S i).PosSemidef := by
        have := posSemidef_conjTranspose_mul_self (S i); rwa [hSi_sa.eq] at this
      have hq_le_D : (D i - ((γ : ℝ) : ℂ) • q i).PosSemidef := by
        dsimp only [q]
        conv => arg 1; arg 1; rw [← hermFn_id (D i) (hD_psd i).isHermitian]
        rw [hermFn_smul, hermFn_sub]
        refine hermFn_posSemidef_of_nonneg (D i) (hD_psd i).isHermitian _ fun j => ?_
        have hj : 0 ≤ (hD_psd i).isHermitian.eigenvalues j :=
          (hD_psd i).isHermitian.posSemidef_iff_eigenvalues_nonneg.1 (hD_psd i) j
        dsimp only [id]; split_ifs with h
        · linarith
        · linarith
      have h1 := posSemidef_trace_mul_le hS2_psd hq_le_D
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul] at h1
      -- Bound Re tr(S i * S i * D i) = ss (S i * X i) ≤ lam * tr(f i)
      have hS2_D : ((S i * S i * D i).trace).re ≤ lam * ((f i).trace).re := by
        have htr_ss : ((S i * S i * D i).trace).re = ss (S i * X i) := by
          rw [← re_trace_conjTranspose_mul_self]
          refine congrArg Complex.re ?_
          dsimp only [D]
          calc (S i * S i * (X i * (X i)ᴴ)).trace = ((S i * (S i * X i)) * (X i)ᴴ).trace :=
                congrArg Matrix.trace (by simp only [Matrix.mul_assoc])
            _ = ((X i)ᴴ * (S i * (S i * X i))).trace := Matrix.trace_mul_comm _ _
            _ = ((S i * X i)ᴴ * (S i * X i)).trace :=
                congrArg Matrix.trace (by rw [Matrix.conjTranspose_mul, hSi_sa.eq, Matrix.mul_assoc])
        have hSR_op : OpBound (S i * R_seq i.1) 1 := by
          have hSR_eq : S i * R_seq i.1 = hermFn (S i) hSi_sa (fun t => t * (lam + t)⁻¹) := by
            have hM_f : ((lam : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + S i =
                hermFn (S i) hSi_sa (fun t => lam + t) := by
              have hid_fn : hermFn (S i) hSi_sa (fun t => t) = S i := hermFn_id _ _
              rw [← hermFn_add, hermFn_const, hid_fn]
            have hR_f : R_seq i.1 = hermFn (S i) hSi_sa (fun t => (lam + t)⁻¹) := by
              have hprod : (((lam : ℝ) : ℂ) • 1 + S_seq i.1) * hermFn (S i) hSi_sa (fun t => (lam + t)⁻¹) = 1 := by
                rw [← hSi_eq, hM_f, hermFn_mul]
                calc hermFn (S i) hSi_sa (fun t => (lam + t) * (lam + t)⁻¹) = hermFn (S i) hSi_sa (fun _ => 1) :=
                      hermFn_congr (S i) hSi_sa fun j => mul_inv_cancel₀ (by
                        have hj : 0 ≤ hSi_sa.eigenvalues j := hSi_sa.posSemidef_iff_eigenvalues_nonneg.1 hSi_psd j
                        linarith)
                  _ = 1 := hermFn_one (S i) hSi_sa
              calc R_seq i.1 = R_seq i.1 * 1 := (mul_one _).symm
                _ = R_seq i.1 * ((((lam : ℝ) : ℂ) • 1 + S_seq i.1) * hermFn (S i) hSi_sa (fun t => (lam + t)⁻¹)) := by
                    rw [hprod]
                _ = (R_seq i.1 * (((lam : ℝ) : ℂ) • 1 + S_seq i.1)) * hermFn (S i) hSi_sa (fun t => (lam + t)⁻¹) := by
                    rw [← Matrix.mul_assoc]
                _ = hermFn (S i) hSi_sa (fun t => (lam + t)⁻¹) := by rw [(hR_props i.1).2.2.1, one_mul]
            rw [hR_f]
            conv_lhs => arg 1; rw [← hermFn_id (S i) hSi_sa]
            rw [hermFn_mul]; rfl
          rw [hSR_eq]
          refine hermFn_opBound (S i) hSi_sa _ (by norm_num) fun j => ?_
          have hj : 0 ≤ hSi_sa.eigenvalues j := hSi_sa.posSemidef_iff_eigenvalues_nonneg.1 hSi_psd j
          rw [abs_of_nonneg (mul_nonneg hj (inv_nonneg.2 (by linarith))), ← div_eq_mul_inv, div_le_one (by linarith)]
          linarith
        rw [htr_ss]
        dsimp only [X]
        rw [Matrix.mul_smul, ss_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          Real.sq_sqrt hlam0.le, ← Matrix.mul_assoc (S i) (R_seq i.1 * f i) (Hnh i),
          ← Matrix.mul_assoc (S i) (R_seq i.1) (f i)]
        have h1 := ss_mul_right_le' (S i * R_seq i.1 * f i) (hHnh_op i)
        have h2 := ss_mul_left_le' hSR_op (f i)
        rw [one_pow, one_mul] at h1 h2
        rw [(hf i).ss_eq_re_trace] at h2
        exact mul_le_mul_of_nonneg_left (h1.trans h2) hlam0.le
      have hlam_eq : lam = γ * γ := by dsimp only [lam]; ring
      rw [hlam_eq, mul_assoc γ γ] at hS2_D
      have hcomb : γ * ((S i * S i * q i).trace).re ≤ γ * (γ * ((f i).trace).re) := h1.trans hS2_D
      exact le_of_mul_le_mul_left hcomb hγ0
    rw [← Finset.sum_div]
    calc (∑ i : Fin m, ((S i * S i * q i).trace).re) / (d : ℝ)
        ≤ (∑ i : Fin m, γ * ((f i).trace).re) / (d : ℝ) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => hterm i) hd'.le
      _ = γ * ((∑ i : Fin m, ((f i).trace).re) / (d : ℝ)) := by rw [← Finset.mul_sum, mul_div_assoc]
      _ ≤ γ * 3 := by
          have h1 : (∑ i : Fin m, ((f i).trace).re) / (d : ℝ) ≤ 3 := by
            have h0 : 0 ≤ ((1 - e).trace).re := posSemidef_re_trace_nonneg he.one_sub.posSemidef
            have h2 := div_le_div_of_nonneg_right (by linarith : ∑ i : Fin m, ((f i).trace).re ≤ ((1 - e).trace).re + ∑ i : Fin m, ((f i).trace).re) hd'.le
            exact h2.trans htr_le
          exact mul_le_mul_of_nonneg_left h1 hγ0.le
      _ = 3 * γ := by ring
  -- (4) Positive-part covering defect R := (1 - ∑ q i)_+
  let A_cov := (1 : Matrix (Fin d) (Fin d) ℂ) - ∑ i : Fin m, q i
  have hA_cov_sa : A_cov.IsHermitian := by
    have hsum_sa : (∑ i : Fin m, q i).IsHermitian := by
      change (∑ i : Fin m, q i)ᴴ = _; rw [Matrix.conjTranspose_sum]
      exact Finset.sum_congr rfl fun i _ => (hq i).conjTranspose_eq
    exact Matrix.isHermitian_one.sub hsum_sa
  let R := hermFn A_cov hA_cov_sa (fun t => max t 0)
  have hR_psd : R.PosSemidef := hermFn_posSemidef_of_nonneg A_cov hA_cov_sa _ fun _ => le_max_right _ _
  have hR_ge : (R - A_cov).PosSemidef := by
    dsimp only [R]; conv => arg 1; arg 2; rw [← hermFn_id A_cov hA_cov_sa]
    rw [hermFn_sub]
    exact hermFn_posSemidef_of_nonneg A_cov hA_cov_sa _ fun j => by dsimp only [id]; linarith [le_max_left (hA_cov_sa.eigenvalues j) 0]
  -- Bound R.trace.re / d ≤ ((1 - e).trace.re + pLow.trace.re) / d + 7 * γ
  let T_pos : Fin m → Matrix (Fin d) (Fin d) ℂ := fun i =>
    hermFn (D i) (hD_psd i).isHermitian (fun t => if t < s then t else 0)
  have hT_pos_psd : ∀ i, (T_pos i).PosSemidef := fun i =>
    hermFn_posSemidef_of_nonneg (D i) (hD_psd i).isHermitian _ fun j => by
      split_ifs
      · exact (hD_psd i).isHermitian.posSemidef_iff_eigenvalues_nonneg.1 (hD_psd i) j
      · exact le_rfl
  have hT_pos_ge : ∀ i, (T_pos i - (D i - q i)).PosSemidef := fun i => by
    dsimp only [T_pos, q]
    have hDq : D i - hermFn (D i) (hD_psd i).isHermitian (fun t => if s ≤ t then 1 else 0) =
        hermFn (D i) (hD_psd i).isHermitian (fun t => t - if s ≤ t then 1 else 0) := by
      conv_lhs => arg 1; rw [← hermFn_id (D i) (hD_psd i).isHermitian]
      rw [hermFn_sub]; rfl
    rw [hDq, hermFn_sub]
    have hD_le1 : (1 - D i).PosSemidef := by
      have h2 := hXh_op i
      -- Directly from OpBound (X i)ᴴ 1: (X i * (X i)ᴴ) ≤ 1
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨(Matrix.isHermitian_one).sub (hD_psd i).isHermitian, fun v => ?_⟩
      have hmul : star v ⬝ᵥ ((1 - D i).mulVec v) = star v ⬝ᵥ v - star ((X i)ᴴ.mulVec v) ⬝ᵥ ((X i)ᴴ.mulVec v) := by
        dsimp only [D]
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
      rw [hmul, ← vec_norm_sq_eq_dot, ← vec_norm_sq_eq_dot]
      have hbd := h2.2 v; rw [one_pow, one_mul] at hbd
      exact Complex.le_def.2 ⟨by rw [Complex.zero_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re]; linarith,
        by rw [Complex.zero_im, Complex.sub_im, Complex.ofReal_im, Complex.ofReal_im, sub_self]⟩
    have hD_eig_le1 : ∀ j, (hD_psd i).isHermitian.eigenvalues j ≤ 1 :=
      hermFn_eig_upper_of_posSemidef (hD_psd i).isHermitian (b := 1) (by simpa using hD_le1)
    refine hermFn_posSemidef_of_nonneg (D i) (hD_psd i).isHermitian _ fun j => ?_
    have hj1 := hD_eig_le1 j
    by_cases h : (hD_psd i).isHermitian.eigenvalues j < s
    · have hnot : ¬ s ≤ (hD_psd i).isHermitian.eigenvalues j := not_le.2 h
      simp [h, hnot]
    · have hge : s ≤ (hD_psd i).isHermitian.eigenvalues j := le_of_not_gt h
      simp [h, hge]; linarith
  have hT_pos_tr : ∀ i, ((T_pos i).trace).re ≤ 2 * γ * ((f i).trace).re := fun i => by
    let P_supp := hermFn (D i) (hD_psd i).isHermitian (fun t => if 0 < t then 1 else 0)
    have hPsupp : IsProj P_supp := IsProj.hermFn_indicator (D i) (hD_psd i).isHermitian (fun t => 0 < t)
    have hPsupp_tr : (P_supp.trace).re ≤ ((f i).trace).re := by
      let M := hermFn (D i) (hD_psd i).isHermitian (fun t => if 0 < t then t⁻¹ else 0)
      have hfac1 : P_supp = D i * M := by
        dsimp only [P_supp, M]
        conv_rhs => arg 1; rw [← hermFn_id (D i) (hD_psd i).isHermitian]
        rw [hermFn_mul]
        refine hermFn_congr (D i) (hD_psd i).isHermitian fun j => ?_
        dsimp only [id]; split_ifs with h
        · exact (mul_inv_cancel₀ h.ne').symm
        · simp
      have hX_f : X i * f i = X i := by
        dsimp only [X]; rw [Matrix.smul_mul, Matrix.mul_assoc (R_seq i.1 * f i) (Hnh i) (f i),
          hf_Hnh_comm i, ← Matrix.mul_assoc (R_seq i.1 * f i) (f i) (Hnh i), Matrix.mul_assoc (R_seq i.1) (f i) (f i), (hf i).2]
      exact proj_re_trace_le_of_factor hPsupp (hf i) (by rw [hX_f, ← Matrix.mul_assoc (X i) (X i)ᴴ M]; exact hfac1)
    have hT_le_sP : ((2 * γ : ℝ) : ℂ) • P_supp - T_pos i |>.PosSemidef := by
      dsimp only [P_supp, T_pos]; rw [hermFn_smul, hermFn_sub]
      refine hermFn_posSemidef_of_nonneg (D i) (hD_psd i).isHermitian _ fun j => ?_
      have hj : 0 ≤ (hD_psd i).isHermitian.eigenvalues j :=
        (hD_psd i).isHermitian.posSemidef_iff_eigenvalues_nonneg.1 (hD_psd i) j
      split_ifs with h1 h2 h2
      · linarith
      · linarith
      · have : (hD_psd i).isHermitian.eigenvalues j = 0 := le_antisymm (le_of_not_gt h1) hj
        linarith
      · simp
    have htr_le' := posSemidef_re_trace_nonneg hT_le_sP
    rw [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul] at htr_le'
    have := mul_le_mul_of_nonneg_left hPsupp_tr (by positivity : (0 : ℝ) ≤ 2 * γ)
    linarith
  -- Construct dominating PSD matrix B_dom = (1 - ∑ D i) + ∑ T_pos i ≥ A_cov
  let B_dom := (1 - ∑ i : Fin m, D i) + ∑ i : Fin m, T_pos i
  have h1_sub_sumD_psd : (1 - ∑ i : Fin m, D i).PosSemidef := by
    rw [hsum_D, smul_sub]
    have hsp : (1 : Matrix (Fin d) (Fin d) ℂ) - (((lam : ℝ) : ℂ) • R_seq 0 - ((lam : ℝ) : ℂ) • R_seq m) =
        (1 - ((lam : ℝ) : ℂ) • R_seq 0) + ((lam : ℝ) : ℂ) • R_seq m := by abel
    rw [hsp, h1_sub_lamR0]
    exact (he.one_sub.posSemidef.smul (Complex.le_def.2 ⟨by rw [Complex.zero_re, Complex.ofReal_re]; positivity, by simp⟩)).add
      ((hR_props m).2.1.smul (Complex.le_def.2 ⟨by simp [hlam0.le], by simp⟩))
  have hB_dom_psd : B_dom.PosSemidef := by
    have hsumT : (∑ i : Fin m, T_pos i).PosSemidef := by
      have : ∀ s : Finset (Fin m), (∑ i ∈ s, T_pos i).PosSemidef := fun s => by
        induction s using Finset.induction_on with
        | empty => simp [Matrix.PosSemidef.zero]
        | insert a t ha ih => rw [Finset.sum_insert ha]; exact (hT_pos_psd a).add ih
      exact this _
    exact h1_sub_sumD_psd.add hsumT
  have hB_dom_ge : (B_dom - A_cov).PosSemidef := by
    have hdiff : B_dom - A_cov = ∑ i : Fin m, (T_pos i - (D i - q i)) := by
      dsimp only [B_dom, A_cov]; simp only [Finset.sum_sub_distrib]; abel
    rw [hdiff]
    have : ∀ s : Finset (Fin m), (∑ i ∈ s, (T_pos i - (D i - q i))).PosSemidef := fun s => by
      induction s using Finset.induction_on with
      | empty => simp [Matrix.PosSemidef.zero]
      | insert a t ha ih => rw [Finset.sum_insert ha]; exact (hT_pos_ge a).add ih
    exact this _
  have hR_tr_le_B : (R.trace).re ≤ (B_dom.trace).re :=
    hermFn_posPart_trace_le hA_cov_sa hB_dom_psd hB_dom_ge
  -- Bound Re tr(lam • R_seq m) / d ≤ (pLow.trace.re) / d + γ via posInv_anti
  have hRm_tr : ((((lam : ℝ) : ℂ) • R_seq m).trace).re / (d : ℝ) ≤ (pLow.trace).re / (d : ℝ) + γ := by
    let M_lo := ((lam : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + ((γ : ℝ) : ℂ) • (1 - pLow)
    have hMlo_ge : (M_lo - ((lam : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).PosSemidef := by
      have : M_lo - ((lam : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) = ((γ : ℝ) : ℂ) • (1 - pLow) := by dsimp only [M_lo]; abel
      rw [this]; exact hpLow.one_sub.posSemidef.smul (Complex.le_def.2 ⟨by simp [hγ0.le], by simp⟩)
    have hMlo_herm : M_lo.IsHermitian := by
      have : M_lo = (M_lo - ((lam : ℝ) : ℂ) • 1) + ((lam : ℝ) : ℂ) • 1 := by abel
      rw [this]; exact hMlo_ge.isHermitian.add (by
        change (((lam : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))ᴴ = _
        rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal])
    have hdiff_lo : ((((lam : ℝ) : ℂ) • 1 + S_seq m) - M_lo).PosSemidef := by
      have : (((lam : ℝ) : ℂ) • 1 + S_seq m) - M_lo = Sm - ((γ : ℝ) : ℂ) • (1 - pLow) := by
        rw [hS_seq_m]; dsimp only [M_lo]; abel
      rw [this]; exact hSm_ge
    have hanti := posInv_anti hlam0 hMlo_ge hdiff_lo hMlo_herm (hM_herm m)
    have hMlo_inv : posInv M_lo hMlo_herm = ((lam⁻¹ : ℝ) : ℂ) • pLow + (((lam + γ)⁻¹ : ℝ) : ℂ) • (1 - pLow) := by
      have hprod : M_lo * (((lam⁻¹ : ℝ) : ℂ) • pLow + (((lam + γ)⁻¹ : ℝ) : ℂ) • (1 - pLow)) = 1 := by
        dsimp only [M_lo]
        have h1pp : (1 - pLow) * pLow = 0 := by rw [sub_mul, one_mul, hpLow.2, sub_self]
        simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul,
          h1pp, smul_zero, hpLow.one_sub.2]
        rw [← Complex.ofReal_mul, inv_mul_cancel₀ hlam0.ne', Complex.ofReal_one, one_smul,
          add_assoc, ← add_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
        have h1 : (lam + γ)⁻¹ * lam + (lam + γ)⁻¹ * γ = 1 := by field_simp [(by linarith : (0 : ℝ) < lam + γ).ne']
        rw [h1, Complex.ofReal_one, one_smul]; abel
      have hp := posInv_props hMlo_herm hlam0 hMlo_ge
      calc posInv M_lo hMlo_herm = posInv M_lo hMlo_herm * 1 := (mul_one _).symm
        _ = posInv M_lo hMlo_herm * (M_lo * (((lam⁻¹ : ℝ) : ℂ) • pLow + (((lam + γ)⁻¹ : ℝ) : ℂ) • (1 - pLow))) := by rw [hprod]
        _ = (posInv M_lo hMlo_herm * M_lo) * (((lam⁻¹ : ℝ) : ℂ) • pLow + (((lam + γ)⁻¹ : ℝ) : ℂ) • (1 - pLow)) := by
            rw [← Matrix.mul_assoc]
        _ = ((lam⁻¹ : ℝ) : ℂ) • pLow + (((lam + γ)⁻¹ : ℝ) : ℂ) • (1 - pLow) := by rw [hp.2.2.1, one_mul]
    have htr_anti := posSemidef_re_trace_nonneg hanti
    rw [Matrix.trace_sub, Complex.sub_re, hMlo_inv, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      smul_eq_mul, smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul] at htr_anti
    have hmul_lam := mul_le_mul_of_nonneg_left (by linarith : ((R_seq m).trace).re ≤ lam⁻¹ * (pLow.trace).re + (lam + γ)⁻¹ * ((1 - pLow).trace).re) hlam0.le
    rw [Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    have h1 : lam * (lam⁻¹ * (pLow.trace).re + (lam + γ)⁻¹ * ((1 - pLow).trace).re) =
        (pLow.trace).re + (γ / (γ + 1)) * ((1 - pLow).trace).re := by
      dsimp only [lam]; field_simp [hγ0.ne', (by linarith : (0 : ℝ) < γ + 1).ne', (by positivity : (0 : ℝ) < γ ^ 2 + γ).ne']
    have h2 : (γ / (γ + 1)) * ((1 - pLow).trace).re ≤ γ * (d : ℝ) := by
      have ha : γ / (γ + 1) ≤ γ := by
        rw [div_le_iff₀ (by linarith : (0 : ℝ) < γ + 1)]; nlinarith
      have hb : ((1 - pLow).trace).re ≤ (d : ℝ) := by
        rw [← projRank_cast hpLow.one_sub]
        have := projRank_le_card hpLow.one_sub
        simp only [Fintype.card_fin] at this; exact_mod_cast this
      exact mul_le_mul ha hb (posSemidef_re_trace_nonneg hpLow.one_sub.posSemidef) hγ0.le
    have hdiv := div_le_div_of_nonneg_right (by linarith : lam * ((R_seq m).trace).re ≤ (pLow.trace).re + γ * (d : ℝ)) hd'.le
    rw [add_div, mul_div_cancel_right₀ _ hd'.ne'] at hdiv
    exact hdiv
  have hR_tr_final : (R.trace).re / (d : ℝ) ≤ (((1 - e).trace).re + (pLow.trace).re) / (d : ℝ) + 7 * γ := by
    have hB_tr : (B_dom.trace).re =
        ((1 - ((lam : ℝ) : ℂ) • R_seq 0).trace).re + ((((lam : ℝ) : ℂ) • R_seq m).trace).re +
        ∑ i : Fin m, ((T_pos i).trace).re := by
      dsimp only [B_dom]
      rw [hsum_D, smul_sub]
      have hsp : (1 : Matrix (Fin d) (Fin d) ℂ) - (((lam : ℝ) : ℂ) • R_seq 0 - ((lam : ℝ) : ℂ) • R_seq m) =
          (1 - ((lam : ℝ) : ℂ) • R_seq 0) + ((lam : ℝ) : ℂ) • R_seq m := by abel
      rw [hsp, Matrix.trace_add, Matrix.trace_add, Matrix.trace_sum, Complex.add_re, Complex.add_re, Complex.re_sum]
    have hR0_tr : ((1 - ((lam : ℝ) : ℂ) • R_seq 0).trace).re ≤ ((1 - e).trace).re := by
      rw [h1_sub_lamR0, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
      have hle1 : 1 / (lam + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      have := mul_le_mul_of_nonneg_right hle1 (posSemidef_re_trace_nonneg he.one_sub.posSemidef)
      linarith
    have hsumT_tr : (∑ i : Fin m, ((T_pos i).trace).re) / (d : ℝ) ≤ 6 * γ := by
      calc (∑ i : Fin m, ((T_pos i).trace).re) / (d : ℝ)
          ≤ (∑ i : Fin m, 2 * γ * ((f i).trace).re) / (d : ℝ) :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => hT_pos_tr i) hd'.le
        _ = 2 * γ * ((∑ i : Fin m, ((f i).trace).re) / (d : ℝ)) := by rw [← Finset.mul_sum, mul_div_assoc]
        _ ≤ 2 * γ * 3 := by
            have h1 : (∑ i : Fin m, ((f i).trace).re) / (d : ℝ) ≤ 3 := by
              have h0 : 0 ≤ ((1 - e).trace).re := posSemidef_re_trace_nonneg he.one_sub.posSemidef
              exact (div_le_div_of_nonneg_right (by linarith) hd'.le).trans htr_le
            exact mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 6 * γ := by ring
    have h1 := div_le_div_of_nonneg_right hR_tr_le_B hd'.le
    rw [hB_tr, add_div, add_div] at h1
    have h2 : ((1 - ((lam : ℝ) : ℂ) • R_seq 0).trace).re / (d : ℝ) ≤ ((1 - e).trace).re / (d : ℝ) :=
      div_le_div_of_nonneg_right hR0_tr hd'.le
    rw [add_div]
    linarith
  exact ⟨q, R, fun i => ⟨(hq i).1, (hq i).2⟩, hq_tr_le, hq_E, hS2_q, hR_psd, hR_ge, hR_tr_final⟩

end OMA.Proof_Green100_H3_R1_H1

theorem OMA.solution : OMA.R_Green100_green_100_parts_ii_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := OMA.Proof_Green100_H3_R1_H1.proof_H2
