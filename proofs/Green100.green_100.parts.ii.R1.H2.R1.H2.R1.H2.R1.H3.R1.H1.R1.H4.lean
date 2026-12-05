import OMAReductions.R_Green100_green_100_parts_ii_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
import Mathlib

/-!
Proof of step H4 (Alekseev-Liu-Thom Lemma 4.2, pruning and polar doubling via Quantum Cheeger).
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

lemma ss_eq_zero_iff {α β : Type*} [Fintype α] [Fintype β] (A : Matrix α β ℂ) :
    ss A = 0 ↔ A = 0 := by
  constructor
  · intro h
    ext i j
    have h1 : ∀ a ∈ (Finset.univ : Finset α), (∑ b, ‖A a b‖ ^ 2) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _).1 h
    have h2 : ∀ b ∈ (Finset.univ : Finset β), ‖A i b‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 (h1 i (Finset.mem_univ _))
    simpa using h2 j (Finset.mem_univ _)
  · rintro rfl
    exact ss_zero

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

lemma ss_sub_le' {α β : Type*} [Fintype α] [Fintype β] (A B : Matrix α β ℂ) :
    ss (A - B) ≤ 2 * ss A + 2 * ss B := by
  rw [sub_eq_add_neg, ← ss_neg B]
  exact ss_add_le' A (-B)

def OpBound {α β : Type*} [Fintype α] [Fintype β] (M : Matrix α β ℂ) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ v : β → ℂ, ∑ i, ‖(M.mulVec v) i‖ ^ 2 ≤ C ^ 2 * ∑ j, ‖v j‖ ^ 2

lemma opBound_mul {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    {A : Matrix α β ℂ} {B : Matrix β γ ℂ} {C1 C2 : ℝ}
    (hA : OpBound A C1) (hB : OpBound B C2) : OpBound (A * B) (C1 * C2) := by
  refine ⟨mul_nonneg hA.1 hB.1, fun v => ?_⟩
  rw [← Matrix.mulVec_mulVec, mul_pow, mul_assoc]
  exact (hA.2 (B.mulVec v)).trans (mul_le_mul_of_nonneg_left (hB.2 v) (sq_nonneg C1))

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

lemma opBound_of_ss_le {α β : Type*} [Fintype α] [Fintype β] (M : Matrix α β ℂ) :
    OpBound M (Real.sqrt (ss M)) := by
  refine ⟨Real.sqrt_nonneg _, fun v => ?_⟩
  rw [Real.sq_sqrt (ss_nonneg M)]
  calc ∑ i, ‖(M.mulVec v) i‖ ^ 2
      = ∑ i, ‖∑ j, M i j * v j‖ ^ 2 := rfl
    _ ≤ ∑ i, (∑ j, ‖M i j‖ ^ 2) * (∑ j, ‖v j‖ ^ 2) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset β)
          (fun j => ‖M i j‖) (fun j => ‖v j‖)
        have htri : ‖∑ j, M i j * v j‖ ≤ ∑ j, ‖M i j‖ * ‖v j‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => (norm_mul _ _).le)
        exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hcs
    _ = ss M * ∑ j, ‖v j‖ ^ 2 := by rw [← Finset.sum_mul]; rfl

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

lemma posSemidef_conjTranspose_mul_self {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (A : Matrix α β ℂ) : (Aᴴ * A).PosSemidef := by
  have h1 := (Matrix.PosSemidef.one (n := α) (R := ℂ)).conjTranspose_mul_mul_same A
  simpa using h1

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

lemma projRank_eq_zero_iff {α : Type*} [Fintype α] [DecidableEq α] {P : Matrix α α ℂ}
    (hP : IsProj P) : projRank P hP = 0 ↔ P = 0 := by
  rw [← Nat.cast_eq_zero (R := ℝ), projRank_cast, ← hP.ss_eq_re_trace, ss_eq_zero_iff]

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

lemma proj_le_symm {α : Type*} [Fintype α] [DecidableEq α] {P Q : Matrix α α ℂ}
    (hP : IsProj P) (hQ : IsProj Q) (h : P * Q = P) : Q * P = P := by
  have := congrArg star h; rwa [star_mul, hP.1, hQ.1] at this

lemma proj_sub_isProj {α : Type*} [Fintype α] [DecidableEq α] {P Q : Matrix α α ℂ}
    (hP : IsProj P) (hQ : IsProj Q) (h : P * Q = P) : IsProj (Q - P) := by
  have hQP := proj_le_symm hP hQ h
  exact ⟨by rw [star_sub, hQ.1, hP.1], by rw [sub_mul, mul_sub, mul_sub, hQ.2, hP.2, h, hQP]; abel⟩

lemma proj_orth_add {α : Type*} [Fintype α] [DecidableEq α] {P Q : Matrix α α ℂ}
    (hP : IsProj P) (hQ : IsProj Q) (hPQ : P * Q = 0) : IsProj (P + Q) := by
  have hQP : Q * P = 0 := by
    have := congrArg star hPQ; rwa [star_mul, hP.1, hQ.1, star_zero] at this
  exact ⟨by rw [star_add, hP.1, hQ.1],
    by rw [add_mul, mul_add, mul_add, hP.2, hQ.2, hPQ, hQP, add_zero, zero_add]⟩

lemma proj_finset_sum {α ι : Type*} [Fintype α] [DecidableEq α]
    (s : Finset ι) (P : ι → Matrix α α ℂ)
    (hP : ∀ i ∈ s, IsProj (P i))
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → P i * P j = 0) :
    IsProj (∑ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [IsProj.zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hPa := hP a (Finset.mem_insert_self a s)
    have hPs := ih (fun i hi => hP i (Finset.mem_insert_of_mem hi))
      (fun i hi j hj hij => horth i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)
    refine proj_orth_add hPa hPs ?_
    rw [Finset.mul_sum]
    exact Finset.sum_eq_zero fun i hi =>
      horth a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi) (fun h => ha (h ▸ hi))

/-- Odd functional calculus on `X : Matrix β α ℂ`: applies `f` to singular values. -/
noncomputable def rectOddFn {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (X : Matrix β α ℂ) (f : ℝ → ℝ) : Matrix β α ℂ :=
  X * hermFn (Xᴴ * X) (posSemidef_conjTranspose_mul_self X).isHermitian
    (fun s => if 0 < s then f (Real.sqrt s) / Real.sqrt s else 0)

lemma rectOddFn_conjTranspose_mul_self {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (X : Matrix β α ℂ) (f : ℝ → ℝ) :
    (rectOddFn X f)ᴴ * rectOddFn X f =
      hermFn (Xᴴ * X) (posSemidef_conjTranspose_mul_self X).isHermitian
        (fun s => if 0 < s then f (Real.sqrt s) ^ 2 else 0) := by
  unfold rectOddFn
  let hXX := (posSemidef_conjTranspose_mul_self X).isHermitian
  rw [Matrix.conjTranspose_mul, (hermFn_isHermitian _ _ _).eq, Matrix.mul_assoc,
    ← Matrix.mul_assoc Xᴴ X]
  conv_lhs =>
    arg 2; arg 1; rw [← hermFn_id (Xᴴ * X) hXX]
  rw [hermFn_mul, hermFn_mul]
  refine hermFn_congr _ hXX fun i => ?_
  dsimp only [id]
  split_ifs with hi
  · have hs : Real.sqrt (hXX.eigenvalues i) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hi)
    field_simp [hs]
    rw [Real.sq_sqrt hi.le]
  · ring

/-- Completing the polar part of a contraction `M : P → Q` between equal-rank projections to a
partial isometry `Z` with `Zᴴ Z = P`, `Z Zᴴ = Q`, `Zᴴ M = |M|`, and `ss (Z - M) ≤ ss P - ss M`. -/
lemma isometry_completion_of_eq_rank {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    {P : Matrix α α ℂ} (hP : IsProj P) {Q : Matrix β β ℂ} (hQ : IsProj Q)
    (hrank : projRank P hP = projRank Q hQ)
    (M : Matrix β α ℂ) (hMP : M * P = M) (hQM : Q * M = M) (hM_op : OpBound M 1) :
    ∃ Z : Matrix β α ℂ,
      Zᴴ * Z = P ∧ Z * Zᴴ = Q ∧
      Z * P = Z ∧ Q * Z = Z ∧
      Zᴴ * M = hermFn (Mᴴ * M) (posSemidef_conjTranspose_mul_self M).isHermitian Real.sqrt ∧
      ss (Z - M) ≤ ss P - ss M := by
  let hMM := (posSemidef_conjTranspose_mul_self M).isHermitian
  have hMM_psd := posSemidef_conjTranspose_mul_self M
  have hMM_eig_nn : ∀ i, 0 ≤ hMM.eigenvalues i :=
    hMM.posSemidef_iff_eigenvalues_nonneg.1 hMM_psd
  have hMM_eig_le1 : ∀ i, hMM.eigenvalues i ≤ 1 := by
    have hpsd : (1 - Mᴴ * M).PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨by change (1 - Mᴴ * M)ᴴ = 1 - Mᴴ * M
                 rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
                   Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose], fun v => ?_⟩
      have hv : ∑ i, ‖(M.mulVec v) i‖ ^ 2 ≤ ∑ j, ‖v j‖ ^ 2 := by simpa using hM_op.2 v
      have hcalc : star v ⬝ᵥ ((1 - Mᴴ * M).mulVec v) =
          ((∑ j, ‖v j‖ ^ 2 - ∑ i, ‖(M.mulVec v) i‖ ^ 2 : ℝ) : ℂ) := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec]
        have hs : star v ⬝ᵥ (Mᴴ.mulVec (M.mulVec v)) = star (M.mulVec v) ⬝ᵥ (M.mulVec v) := by
          rw [Matrix.dotProduct_mulVec]
          have hvm : star v ᵥ* Mᴴ = star (M.mulVec v) := by
            ext i; simp [Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply, mul_comm]
          rw [hvm]
        rw [hs, ← vec_norm_sq_eq_dot, ← vec_norm_sq_eq_dot]
        push_cast; ring
      rw [hcalc]
      exact Complex.le_def.2 ⟨sub_nonneg.2 hv, rfl⟩
    exact hermFn_eig_upper_of_posSemidef hMM (by simpa using hpsd)
  let sgn : ℝ → ℝ := fun t => if t = 0 then 0 else if 0 < t then 1 else -1
  let W0 := rectOddFn M sgn
  let P0 := W0ᴴ * W0
  let Q0 := W0 * W0ᴴ
  have hP0_eq : P0 = hermFn (Mᴴ * M) hMM (fun s => if 0 < s then 1 else 0) := by
    dsimp only [P0, W0]
    rw [rectOddFn_conjTranspose_mul_self]
    refine hermFn_congr _ hMM fun i => ?_
    split_ifs with hi
    · have hs : 0 < Real.sqrt (hMM.eigenvalues i) := Real.sqrt_pos.2 hi
      simp [sgn, ne_of_gt hs, hs]
    · rfl
  have hP0 : IsProj P0 := by rw [hP0_eq]; exact IsProj.hermFn_indicator _ _ _
  have hW0_P0 : W0 * P0 = W0 := by
    dsimp only [W0]
    rw [hP0_eq, rectOddFn, Matrix.mul_assoc, hermFn_mul]
    congr 1
    refine hermFn_congr _ hMM fun i => by split_ifs <;> ring
  have hQ0 : IsProj Q0 := by
    refine ⟨by change (W0 * W0ᴴ)ᴴ = W0 * W0ᴴ
               rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose], ?_⟩
    dsimp only [Q0]
    calc W0 * W0ᴴ * (W0 * W0ᴴ) = W0 * P0 * W0ᴴ := by
          dsimp only [P0]; simp only [Matrix.mul_assoc]
      _ = W0 * W0ᴴ := by rw [hW0_P0]
  have hP0_le : P0 * P = P0 := by
    have h0 : (Mᴴ * M) * (1 - P) = 0 := by
      rw [mul_sub, mul_one, Matrix.mul_assoc, hMP, sub_self]
    let Sinv := hermFn (Mᴴ * M) hMM (fun s => if 0 < s then s⁻¹ else 0)
    have hP0_fac : P0 = Sinv * (Mᴴ * M) := by
      rw [hP0_eq]
      conv_rhs => arg 2; rw [← hermFn_id (Mᴴ * M) hMM]
      rw [hermFn_mul]
      refine hermFn_congr _ hMM fun i => ?_
      split_ifs with hi
      · exact (inv_mul_cancel₀ (ne_of_gt hi)).symm
      · simp
    have hmul0 : P0 * (1 - P) = 0 := by rw [hP0_fac, Matrix.mul_assoc, h0, mul_zero]
    rw [mul_sub, mul_one, sub_eq_zero] at hmul0
    exact hmul0.symm
  have hQ0_le : Q0 * Q = Q0 := by
    have hQW0 : Q * W0 = W0 := by dsimp only [W0, rectOddFn]; rw [← Matrix.mul_assoc, hQM]
    have hW0Q : W0ᴴ * Q = W0ᴴ := by
      have := congrArg Matrix.conjTranspose hQW0
      rwa [Matrix.conjTranspose_mul, hQ.conjTranspose_eq] at this
    dsimp only [Q0]; rw [Matrix.mul_assoc, hW0Q]
  let P1 := P - P0
  let Q1 := Q - Q0
  have hP1 : IsProj P1 := proj_sub_isProj hP0 hP hP0_le
  have hQ1 : IsProj Q1 := proj_sub_isProj hQ0 hQ hQ0_le
  have hrank0 : projRank P0 hP0 = projRank Q0 hQ0 := by
    have htr : (P0.trace).re = (Q0.trace).re := by
      dsimp only [P0, Q0]; rw [Matrix.trace_mul_comm]
    have : (projRank P0 hP0 : ℝ) = (projRank Q0 hQ0 : ℝ) := by
      rw [projRank_cast, projRank_cast, htr]
    exact_mod_cast this
  have hrank1 : projRank P1 hP1 = projRank Q1 hQ1 := by
    have htrP : (P1.trace).re = (P.trace).re - (P0.trace).re := by
      dsimp only [P1]; rw [Matrix.trace_sub, Complex.sub_re]
    have htrQ : (Q1.trace).re = (Q.trace).re - (Q0.trace).re := by
      dsimp only [Q1]; rw [Matrix.trace_sub, Complex.sub_re]
    have h1 : (projRank P1 hP1 : ℝ) = (projRank Q1 hQ1 : ℝ) := by
      rw [projRank_cast, projRank_cast, htrP, htrQ, ← projRank_cast hP, ← projRank_cast hQ,
        ← projRank_cast hP0, ← projRank_cast hQ0, hrank, hrank0]
    exact_mod_cast h1
  let SP1 : Finset α := Finset.univ.filter (fun i => hP1.isHermitian.eigenvalues i = 1)
  let SQ1 : Finset β := Finset.univ.filter (fun j => hQ1.isHermitian.eigenvalues j = 1)
  have hcard : SP1.card = SQ1.card := hrank1
  let e1 : SP1 ≃ SQ1 := Fintype.equivOfCardEq (by simp [hcard])
  let UP1 := (hP1.isHermitian.eigenvectorUnitary : Matrix α α ℂ)
  let UQ1 := (hQ1.isHermitian.eigenvectorUnitary : Matrix β β ℂ)
  let J1 : Matrix β α ℂ := Matrix.of fun j i =>
    if hi : i ∈ SP1 then if (e1 ⟨i, hi⟩ : β) = j then 1 else 0 else 0
  let W1 : Matrix β α ℂ := UQ1 * J1 * star UP1
  have hJ1_star_mul : J1ᴴ * J1 = Matrix.diagonal (fun i => (hP1.isHermitian.eigenvalues i : ℂ)) := by
    ext i1 i2
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, J1, Matrix.of_apply, Matrix.diagonal_apply]
    by_cases h1 : i1 ∈ SP1
    · by_cases h2 : i2 ∈ SP1
      · simp only [dif_pos h1, dif_pos h2]
        have hsum : ∑ x : β, star (if (e1 ⟨i1, h1⟩ : β) = x then (1 : ℂ) else 0) *
            (if (e1 ⟨i2, h2⟩ : β) = x then 1 else 0) =
            if e1 ⟨i1, h1⟩ = e1 ⟨i2, h2⟩ then 1 else 0 := by
          rw [Finset.sum_eq_single (e1 ⟨i1, h1⟩ : β)]
          · simp only [↓reduceIte, star_one, one_mul]
            by_cases he : e1 ⟨i1, h1⟩ = e1 ⟨i2, h2⟩
            · simp [he]
            · have hne : (e1 ⟨i2, h2⟩ : β) ≠ (e1 ⟨i1, h1⟩ : β) := fun hv =>
                he (Subtype.ext hv.symm)
              simp [he, hne]
          · intro b _ hb; simp [Ne.symm hb]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        rw [hsum]
        by_cases he : i1 = i2
        · subst he
          have hi1 : hP1.isHermitian.eigenvalues i1 = 1 := (Finset.mem_filter.1 h1).2
          simp [hi1]
        · have hne : e1 ⟨i1, h1⟩ ≠ e1 ⟨i2, h2⟩ := fun h => he (congrArg Subtype.val (e1.injective h))
          simp [he, hne]
      · simp only [dif_pos h1, dif_neg h2, mul_zero, Finset.sum_const_zero]
        by_cases he : i1 = i2
        · exact (h2 (he ▸ h1)).elim
        · simp [he]
    · simp only [dif_neg h1, star_zero, zero_mul, Finset.sum_const_zero]
      by_cases he : i1 = i2
      · subst he
        rcases hP1.eigenvalues_zero_or_one i1 with h0 | h1'
        · simp [h0]
        · exact (h1 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1'⟩)).elim
      · simp [he]
  have hJ1_mul_star : J1 * J1ᴴ = Matrix.diagonal (fun j => (hQ1.isHermitian.eigenvalues j : ℂ)) := by
    ext j1 j2
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, J1, Matrix.of_apply, Matrix.diagonal_apply]
    by_cases h1 : j1 ∈ SQ1
    · by_cases h2 : j2 ∈ SQ1
      · let i1 := e1.symm ⟨j1, h1⟩
        have hsum : ∑ x : α, (if hx : x ∈ SP1 then if (e1 ⟨x, hx⟩ : β) = j1 then (1 : ℂ) else 0 else 0) *
            star (if hx : x ∈ SP1 then if (e1 ⟨x, hx⟩ : β) = j2 then 1 else 0 else 0) =
            if j1 = j2 then 1 else 0 := by
          rw [Finset.sum_eq_single (i1 : α)]
          · have hi1 : (e1 i1 : β) = j1 := by simp [i1]
            simp only [dif_pos i1.2, hi1, ↓reduceIte, one_mul]
            split_ifs with heq <;> simp
          · intro b _ hb
            by_cases hbm : b ∈ SP1
            · rw [dif_pos hbm]
              by_cases heq : (e1 ⟨b, hbm⟩ : β) = j1
              · exfalso; apply hb
                have : (⟨b, hbm⟩ : SP1) = i1 := by
                  apply e1.injective; ext; simpa [i1] using heq
                exact congrArg Subtype.val this
              · simp [heq]
            · simp [dif_neg hbm]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        rw [hsum]
        by_cases he : j1 = j2
        · subst he
          have hj1 : hQ1.isHermitian.eigenvalues j1 = 1 := (Finset.mem_filter.1 h1).2
          simp [hj1]
        · simp [he]
      · have hzero : ∀ x : α, (if hx : x ∈ SP1 then if (e1 ⟨x, hx⟩ : β) = j2 then (1 : ℂ) else 0 else 0) = 0 := by
          intro x
          split_ifs with hx heq
          · exact (h2 (heq ▸ (e1 ⟨x, hx⟩).2)).elim
          · rfl
          · rfl
        simp_rw [hzero, star_zero, mul_zero, Finset.sum_const_zero]
        by_cases he : j1 = j2
        · exact (h2 (he ▸ h1)).elim
        · simp [he]
    · have hzero : ∀ x : α, (if hx : x ∈ SP1 then if (e1 ⟨x, hx⟩ : β) = j1 then (1 : ℂ) else 0 else 0) = 0 := by
        intro x
        split_ifs with hx heq
        · exact (h1 (heq ▸ (e1 ⟨x, hx⟩).2)).elim
        · rfl
        · rfl
      simp_rw [hzero, zero_mul, Finset.sum_const_zero]
      by_cases he : j1 = j2
      · subst he
        rcases hQ1.eigenvalues_zero_or_one j1 with h0 | h1'
        · simp [h0]
        · exact (h1 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1'⟩)).elim
      · simp [he]
  have hW1_P1 : W1ᴴ * W1 = P1 := by
    dsimp only [W1]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, ← Matrix.star_eq_conjTranspose,
      ← Matrix.star_eq_conjTranspose, star_star]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star UQ1) UQ1,
      Unitary.star_mul_self_of_mem hQ1.isHermitian.eigenvectorUnitary.2, Matrix.one_mul,
      ← Matrix.mul_assoc J1ᴴ J1, hJ1_star_mul, ← Matrix.mul_assoc UP1]
    exact hermFn_id P1 hP1.isHermitian
  have hW1_Q1 : W1 * W1ᴴ = Q1 := by
    dsimp only [W1]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, ← Matrix.star_eq_conjTranspose,
      ← Matrix.star_eq_conjTranspose, star_star]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star UP1) UP1,
      Unitary.star_mul_self_of_mem hP1.isHermitian.eigenvectorUnitary.2, Matrix.one_mul,
      ← Matrix.mul_assoc J1 J1ᴴ, hJ1_mul_star, ← Matrix.mul_assoc UQ1]
    exact hermFn_id Q1 hQ1.isHermitian
  have hP0P1 : P0 * P1 = 0 := by dsimp only [P1]; rw [mul_sub, hP0_le, hP0.2, sub_self]
  have hQ0Q1 : Q0 * Q1 = 0 := by dsimp only [Q1]; rw [mul_sub, hQ0_le, hQ0.2, sub_self]
  have hW0_W1_l : W0ᴴ * W1 = 0 := by
    have hss : ss (W0ᴴ * W1) = 0 := by
      rw [← re_trace_conjTranspose_mul_self, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      have : W1ᴴ * W0 * (W0ᴴ * W1) = W1ᴴ * Q0 * W1 := by dsimp only [Q0]; simp only [Matrix.mul_assoc]
      rw [this, Matrix.trace_mul_comm (W1ᴴ * Q0) W1, ← Matrix.mul_assoc, hW1_Q1,
        Matrix.trace_mul_comm Q1 Q0, hQ0Q1, Matrix.trace_zero, Complex.zero_re]
    exact (ss_eq_zero_iff _).1 hss
  have hW1_W0_l : W1ᴴ * W0 = 0 := by
    have := congrArg Matrix.conjTranspose hW0_W1_l
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_zero] at this
  have hW0_W1_r : W0 * W1ᴴ = 0 := by
    have hss : ss (W0 * W1ᴴ) = 0 := by
      rw [← re_trace_conjTranspose_mul_self, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      have : W1 * W0ᴴ * (W0 * W1ᴴ) = W1 * P0 * W1ᴴ := by dsimp only [P0]; simp only [Matrix.mul_assoc]
      rw [this, Matrix.trace_mul_comm (W1 * P0) W1ᴴ, ← Matrix.mul_assoc, hW1_P1,
        Matrix.trace_mul_comm P1 P0, hP0P1, Matrix.trace_zero, Complex.zero_re]
    exact (ss_eq_zero_iff _).1 hss
  have hW1_W0_r : W1 * W0ᴴ = 0 := by
    have := congrArg Matrix.conjTranspose hW0_W1_r
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_zero] at this
  have hZ_star_mul : (W0 + W1)ᴴ * (W0 + W1) = P := by
    rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      hW0_W1_l, hW1_W0_l, hW1_P1]
    change P0 + 0 + (0 + (P - P0)) = P; abel
  have hZ_mul_star : (W0 + W1) * (W0 + W1)ᴴ = Q := by
    rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      hW0_W1_r, hW1_W0_r, hW1_Q1]
    change Q0 + 0 + (0 + (Q - Q0)) = Q; abel
  have hZP : (W0 + W1) * P = W0 + W1 := by
    have hss0 : ss ((W0 + W1) * (1 - P)) = 0 := by
      rw [← re_trace_conjTranspose_mul_self, Matrix.conjTranspose_mul, hP.one_sub.conjTranspose_eq,
        Matrix.mul_assoc, ← Matrix.mul_assoc (W0 + W1)ᴴ (W0 + W1), hZ_star_mul,
        Matrix.trace_mul_comm (1 - P), Matrix.mul_assoc, hP.one_sub.2]
      have : P * (1 - P) = 0 := by rw [mul_sub, mul_one, hP.2, sub_self]
      rw [this, Matrix.trace_zero, Complex.zero_re]
    have h0 := (ss_eq_zero_iff _).1 hss0
    rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at h0; exact h0.symm
  have hQZ : Q * (W0 + W1) = W0 + W1 := by
    have hss0 : ss ((1 - Q) * (W0 + W1)) = 0 := by
      rw [← re_trace_conjTranspose_mul_self, Matrix.conjTranspose_mul, hQ.one_sub.conjTranspose_eq,
        Matrix.mul_assoc, ← Matrix.mul_assoc (1 - Q) (1 - Q), hQ.one_sub.2,
        Matrix.trace_mul_comm (W0 + W1)ᴴ, Matrix.mul_assoc, hZ_mul_star]
      have : (1 - Q) * Q = 0 := by rw [sub_mul, one_mul, hQ.2, sub_self]
      rw [this, Matrix.trace_zero, Complex.zero_re]
    have h0 := (ss_eq_zero_iff _).1 hss0
    rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at h0; exact h0.symm
  have hW0M : W0ᴴ * M = hermFn (Mᴴ * M) hMM Real.sqrt := by
    dsimp only [W0, rectOddFn]
    rw [Matrix.conjTranspose_mul, (hermFn_isHermitian _ _ _).eq, Matrix.mul_assoc]
    conv_lhs => arg 2; rw [← hermFn_id (Mᴴ * M) hMM]
    rw [hermFn_mul]
    refine hermFn_congr _ hMM fun i => ?_
    split_ifs with hi
    · have hs : 0 < Real.sqrt (hMM.eigenvalues i) := Real.sqrt_pos.2 hi
      simp only [sgn, ne_of_gt hs, ↓reduceIte, hs, id]
      rw [one_div, inv_mul_eq_div, div_eq_iff (ne_of_gt hs), Real.mul_self_sqrt hi.le]
    · have h0 : hMM.eigenvalues i = 0 := le_antisymm (not_lt.1 hi) (hMM_eig_nn i)
      simp [h0]
  have hW1M : W1ᴴ * M = 0 := by
    have hss : ss (W1ᴴ * M) = 0 := by
      rw [← re_trace_conjTranspose_mul_self, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      have hM_P0 : M * (1 - P0) = 0 := by
        have h1 : ss (M * (1 - P0)) = 0 := by
          rw [← re_trace_conjTranspose_mul_self, Matrix.conjTranspose_mul, hP0.one_sub.conjTranspose_eq,
            Matrix.mul_assoc, ← Matrix.mul_assoc Mᴴ M, Matrix.trace_mul_comm (1 - P0),
            Matrix.mul_assoc, hP0.one_sub.2]
          have hzero : (Mᴴ * M) * (1 - P0) = 0 := by
            have h1P0 : 1 - P0 = hermFn (Mᴴ * M) hMM (fun s => if 0 < s then 0 else 1) := by
              rw [hP0_eq, ← hermFn_one (Mᴴ * M) hMM, hermFn_sub]
              refine hermFn_congr _ hMM fun i => by split_ifs <;> ring
            rw [h1P0]
            conv_lhs => arg 1; rw [← hermFn_id (Mᴴ * M) hMM]
            rw [hermFn_mul]
            calc hermFn (Mᴴ * M) hMM (fun t => id t * if 0 < t then 0 else 1)
                = hermFn (Mᴴ * M) hMM (fun _ => 0) := by
                  refine hermFn_congr _ hMM fun i => ?_
                  split_ifs with hi
                  · simp
                  · have h0 : hMM.eigenvalues i = 0 := le_antisymm (not_lt.1 hi) (hMM_eig_nn i)
                    simp [h0]
              _ = 0 := by rw [hermFn_const]; simp
          rw [hzero, Matrix.trace_zero, Complex.zero_re]
        exact (ss_eq_zero_iff _).1 h1
      have hMP0 : M * P0 = M := by
        rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at hM_P0; exact hM_P0.symm
      have hQ0M : Q0 * M = M := by
        dsimp only [Q0]
        rw [Matrix.mul_assoc, hW0M]
        dsimp only [W0, rectOddFn]
        rw [Matrix.mul_assoc, hermFn_mul]
        have h3 : hermFn (Mᴴ * M) hMM
            (fun t => (if 0 < t then sgn (Real.sqrt t) / Real.sqrt t else 0) * Real.sqrt t) = P0 := by
          rw [hP0_eq]
          refine hermFn_congr _ hMM fun i => ?_
          split_ifs with hi
          · have hs : 0 < Real.sqrt (hMM.eigenvalues i) := Real.sqrt_pos.2 hi
            simp only [sgn, ne_of_gt hs, ↓reduceIte, hs]
            exact div_mul_cancel₀ 1 (ne_of_gt hs)
          · simp
        rw [h3, hMP0]
      have hQ1M : Q1 * M = 0 := by dsimp only [Q1]; rw [Matrix.sub_mul, hQM, hQ0M, sub_self]
      calc ((Mᴴ * W1 * (W1ᴴ * M)).trace).re
          = ((Mᴴ * (W1 * W1ᴴ) * M).trace).re := by simp only [Matrix.mul_assoc]
        _ = ((Mᴴ * (Q1 * M)).trace).re := by rw [hW1_Q1, Matrix.mul_assoc]
        _ = 0 := by rw [hQ1M, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re]
    exact (ss_eq_zero_iff _).1 hss
  have hZM : (W0 + W1)ᴴ * M = hermFn (Mᴴ * M) hMM Real.sqrt := by
    rw [Matrix.conjTranspose_add, Matrix.add_mul, hW0M, hW1M, add_zero]
  have hssZ : ss (W0 + W1) = ss P := by
    rw [← re_trace_conjTranspose_mul_self, hZ_star_mul, hP.ss_eq_re_trace]
  have htr_ge : ss M ≤ (((W0 + W1)ᴴ * M).trace).re := by
    have htr_M : ss M = ∑ i, hMM.eigenvalues i := by
      rw [← re_trace_conjTranspose_mul_self]
      have h1 := hermFn_re_trace (Mᴴ * M) hMM id
      rwa [hermFn_id] at h1
    rw [hZM, hermFn_re_trace, htr_M]
    refine Finset.sum_le_sum fun i _ => ?_
    have h0 := hMM_eig_nn i
    have h1 := hMM_eig_le1 i
    have hsq : Real.sqrt (hMM.eigenvalues i) ≤ 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt h1
    calc hMM.eigenvalues i = Real.sqrt (hMM.eigenvalues i) * Real.sqrt (hMM.eigenvalues i) :=
          (Real.mul_self_sqrt h0).symm
      _ ≤ Real.sqrt (hMM.eigenvalues i) * 1 :=
          mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)
      _ = Real.sqrt (hMM.eigenvalues i) := mul_one _
  refine ⟨W0 + W1, hZ_star_mul, hZ_mul_star, hZP, hQZ, hZM, ?_⟩
  rw [ss_sub_eq', hssZ]
  linarith

/-- Off-diagonal energy identity for a projection `q` and a unitary `u`. -/
lemma proj_unitary_offdiag_eq {α : Type*} [Fintype α] [DecidableEq α]
    {q : Matrix α α ℂ} (hq : IsProj q) {u : Matrix α α ℂ} (hu : u ∈ Matrix.unitaryGroup α ℂ) :
    ss ((1 - q) * u * q) = ss (q * u * (1 - q)) ∧
    ss (u * q - q * u) = ss ((1 - q) * u * q) + ss (q * u * (1 - q)) ∧
    ss (q * u * q) + ss ((1 - q) * u * q) = ss q := by
  have h1 : ss (q * u * q) + ss ((1 - q) * u * q) = ss q := by
    have hsplit : u * q = q * u * q + (1 - q) * u * q := by
      rw [sub_mul, one_mul, sub_mul, add_sub_cancel]
    have horth : ((q * u * q)ᴴ * ((1 - q) * u * q)).trace = 0 := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hq.conjTranspose_eq]
      have h0 : q * (1 - q) = 0 := by rw [mul_sub, mul_one, hq.2, sub_self]
      have hprod : q * (uᴴ * q) * ((1 - q) * u * q) = q * uᴴ * (q * (1 - q)) * u * q := by
        simp only [Matrix.mul_assoc]
      rw [hprod, h0]; simp
    have hss := congrArg ss hsplit
    rw [ss_unitary_mul' hu, ss_add_eq', horth, Complex.zero_re, mul_zero, add_zero] at hss
    exact hss.symm
  have h2 : ss (q * u * q) + ss (q * u * (1 - q)) = ss q := by
    have hsplit : q * u = q * u * q + q * u * (1 - q) := by
      rw [mul_sub, mul_one, add_sub_cancel]
    have horth : ((q * u * q)ᴴ * (q * u * (1 - q))).trace = 0 := by
      rw [Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_mul, hq.conjTranspose_eq, ← Matrix.mul_assoc (1 - q) q]
      have h0 : (1 - q) * q = 0 := by rw [sub_mul, one_mul, hq.2, sub_self]
      rw [h0]; simp
    have hss := congrArg ss hsplit
    rw [ss_mul_unitary' hu, ss_add_eq', horth, Complex.zero_re, mul_zero, add_zero] at hss
    exact hss.symm
  have h3 : ss (u * q - q * u) = ss ((1 - q) * u * q) + ss (q * u * (1 - q)) := by
    have hsplit : u * q - q * u = (1 - q) * u * q - q * u * (1 - q) := by
      rw [sub_mul, one_mul, sub_mul, mul_sub, mul_one]; abel
    have horth : (((1 - q) * u * q)ᴴ * (q * u * (1 - q))).trace = 0 := by
      rw [Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_mul, hq.conjTranspose_eq, hq.one_sub.conjTranspose_eq,
        ← Matrix.mul_assoc (1 - q) q]
      have h0 : (1 - q) * q = 0 := by rw [sub_mul, one_mul, hq.2, sub_self]
      rw [h0]; simp
    rw [hsplit, ss_sub_eq', horth, Complex.zero_re, mul_zero, sub_zero]
  exact ⟨by linarith, h3, h1⟩

noncomputable def energy {α ι : Type*} [Fintype α] [Fintype ι]
    (u : ι → Matrix α α ℂ) (x : Matrix α α ℂ) : ℝ :=
  (1 / (4 * (Fintype.card ι : ℝ) * (Fintype.card α : ℝ))) *
    ∑ a : ι, ss (u a * x - x * u a)

noncomputable def ntrace {α : Type*} [Fintype α] (A : Matrix α α ℂ) : ℝ :=
  ((A.trace).re) / (Fintype.card α : ℝ)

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

/-- Helper: simultaneous spectral representation of a corner projection `e` and a Hermitian
matrix `z` with `e * z * e = z`, shifting `(1 - e)` to eigenvalue `M = 1 + √(ss z)`. -/
lemma corner_herm_spectral_shift {α : Type*} [Fintype α] [DecidableEq α]
    {e z : Matrix α α ℂ} (he : IsProj e) (hz : z.IsHermitian) (hz_corner : e * z * e = z) :
    let M : ℝ := 1 + Real.sqrt (ss z)
    let A : Matrix α α ℂ := z + (M : ℂ) • (1 - e)
    ∃ hA : A.IsHermitian,
      e = hermFn A hA (fun t => if t < M then 1 else 0) ∧
      z = hermFn A hA (fun t => if t < M then t else 0) := by
  intro M A
  have hz_e : z * e = z := by rw [← hz_corner, Matrix.mul_assoc, he.2]
  have he_z : e * z = z := by rw [← hz_corner]; simp only [← Matrix.mul_assoc, he.2]
  have hA : A.IsHermitian := by
    change star A = A; dsimp only [A]
    rw [star_add, star_smul, Complex.star_def, Complex.conj_ofReal, he.one_sub.1,
      Matrix.star_eq_conjTranspose, hz.eq]
  have hA_mul_e : A * e = z := by
    dsimp only [A]; rw [add_mul, smul_mul_assoc, sub_mul, one_mul, he.2, sub_self, smul_zero, add_zero, hz_e]
  have hA_mul_1e : A * (1 - e) = (M : ℂ) • (1 - e) := by
    dsimp only [A]
    rw [add_mul, smul_mul_assoc, he.one_sub.2]
    have h0 : z * (1 - e) = 0 := by rw [mul_sub, mul_one, hz_e, sub_self]
    rw [h0, zero_add]
  have hA_comm_e : A * e = e * A := by
    rw [hA_mul_e]
    dsimp only [A]; rw [mul_add, mul_smul_comm, mul_sub, mul_one, he.2, sub_self, smul_zero, add_zero, he_z]
  let e' := hermFn A hA (fun t => if t < M then 1 else 0)
  have he'_proj : IsProj e' := IsProj.hermFn_indicator A hA (fun t => t < M)
  have h1e' : 1 - e' = hermFn A hA (fun t => if t < M then 0 else 1) := by
    dsimp only [e']; rw [← hermFn_one A hA, hermFn_sub]
    refine hermFn_congr A hA fun i => by split_ifs <;> ring
  have hA_lt_on_e : (1 - e') * e = 0 := by
    have hX_eq : A * ((1 - e') * e) = z * ((1 - e') * e) := by
      have hcomm : (1 - e') * e = e * (1 - e') := by
        have := hermFn_comm_of_comm hA hA_comm_e (fun t => if t < M then 1 else 0)
        rw [sub_mul, one_mul, mul_sub, mul_one, this]
      calc A * ((1 - e') * e) = A * (e * (1 - e')) := by rw [hcomm]
        _ = (A * e) * (1 - e') := (Matrix.mul_assoc _ _ _).symm
        _ = z * (1 - e') := by rw [hA_mul_e]
        _ = (z * e) * (1 - e') := by rw [hz_e]
        _ = z * (e * (1 - e')) := Matrix.mul_assoc _ _ _
        _ = z * ((1 - e') * e) := by rw [hcomm]
    have hlow : M ^ 2 * ss ((1 - e') * e) ≤ ss (A * ((1 - e') * e)) := by
      let X := (1 - e') * e
      have hpsd : (A * (1 - e') * (A * (1 - e')) - (M ^ 2 : ℂ) • (1 - e')).PosSemidef := by
        have hsq : A * (1 - e') * (A * (1 - e')) - (M ^ 2 : ℂ) • (1 - e') =
            hermFn A hA (fun t => if t < M then 0 else t ^ 2 - M ^ 2) := by
          have h1 : A * (1 - e') = hermFn A hA (fun t => if t < M then 0 else t) := by
            calc A * (1 - e')
                = hermFn A hA id * hermFn A hA (fun t => if t < M then 0 else 1) := by
                  rw [hermFn_id, h1e']
              _ = hermFn A hA (fun t => id t * if t < M then 0 else 1) := hermFn_mul A hA _ _
              _ = hermFn A hA (fun t => if t < M then 0 else t) :=
                  hermFn_congr A hA fun i => by dsimp only [id]; split_ifs <;> ring
          rw [h1, h1e', ← Complex.ofReal_pow, hermFn_smul, hermFn_mul, hermFn_sub]
          refine hermFn_congr A hA fun i => by split_ifs <;> ring
        rw [hsq]
        refine hermFn_posSemidef_of_nonneg A hA _ fun i => ?_
        split_ifs with hi
        · exact le_rfl
        · have hge : M ≤ hA.eigenvalues i := not_lt.1 hi
          have hMnn : 0 ≤ M := by dsimp only [M]; positivity
          nlinarith
      have htr := posSemidef_re_trace_nonneg (hpsd.conjTranspose_mul_mul_same e)
      have hcomm1 : (1 - e') * A = A * (1 - e') := by
        calc (1 - e') * A
            = hermFn A hA (fun t => if t < M then 0 else 1) * hermFn A hA id := by
              rw [h1e', hermFn_id]
          _ = hermFn A hA (fun t => (if t < M then 0 else 1) * id t) := hermFn_mul A hA _ _
          _ = hermFn A hA (fun t => id t * (if t < M then 0 else 1)) :=
              hermFn_congr A hA fun i => mul_comm _ _
          _ = hermFn A hA id * hermFn A hA (fun t => if t < M then 0 else 1) :=
              (hermFn_mul A hA _ _).symm
          _ = A * (1 - e') := by rw [h1e', hermFn_id]
      have hterm1 : (eᴴ * (A * (1 - e') * (A * (1 - e'))) * e).trace.re = ss (A * X) := by
        rw [← re_trace_conjTranspose_mul_self]
        dsimp only [X]
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hA.eq,
          he'_proj.one_sub.conjTranspose_eq, he.conjTranspose_eq]
        congr 2
        calc e * (A * (1 - e') * (A * (1 - e'))) * e
            = e * (((1 - e') * A) * (A * (1 - e'))) * e := by
              congr 2; exact congrArg (· * (A * (1 - e'))) hcomm1.symm
          _ = e * (1 - e') * A * (A * ((1 - e') * e)) := by simp only [Matrix.mul_assoc]
      have hterm2 : (eᴴ * ((M ^ 2 : ℂ) • (1 - e')) * e).trace.re = M ^ 2 * ss X := by
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
          ← Complex.ofReal_pow, Complex.re_ofReal_mul]
        congr 1
        rw [← re_trace_conjTranspose_mul_self]
        dsimp only [X]
        rw [Matrix.conjTranspose_mul, he.conjTranspose_eq, he'_proj.one_sub.conjTranspose_eq]
        congr 2
        calc e * (1 - e') * e = e * ((1 - e') * (1 - e')) * e := by rw [he'_proj.one_sub.2]
          _ = e * (1 - e') * ((1 - e') * e) := by simp only [Matrix.mul_assoc]
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re, hterm1, hterm2] at htr
      linarith
    have hhigh : ss (z * ((1 - e') * e)) ≤ ss z * ss ((1 - e') * e) := by
      have h1 := ss_mul_left_le' (opBound_of_ss_le z) ((1 - e') * e)
      rwa [Real.sq_sqrt (ss_nonneg z)] at h1
    have hss0 : ss ((1 - e') * e) = 0 := by
      rw [hX_eq] at hlow
      have hM_sq : ss z < M ^ 2 := by
        dsimp only [M]
        have hnn : 0 ≤ Real.sqrt (ss z) := Real.sqrt_nonneg _
        nlinarith [Real.sq_sqrt (ss_nonneg z)]
      nlinarith [ss_nonneg ((1 - e') * e)]
    exact (ss_eq_zero_iff _).1 hss0
  have hA_eq_on_1e : e' * (1 - e) = 0 := by
    have hX_eq : A * (e' * (1 - e)) = (M : ℂ) • (e' * (1 - e)) := by
      have hcomm : e' * (1 - e) = (1 - e) * e' := by
        have := hermFn_comm_of_comm hA hA_comm_e (fun t => if t < M then 1 else 0)
        rw [mul_sub, mul_one, sub_mul, one_mul, this]
      rw [hcomm, ← Matrix.mul_assoc, hA_mul_1e, Matrix.smul_mul]
    have hzero : (A - (M : ℂ) • 1) * (e' * (1 - e)) = 0 := by
      rw [sub_mul, hX_eq, smul_mul_assoc, one_mul, sub_self]
    let R := hermFn A hA (fun t => if t < M then (t - M)⁻¹ else 0)
    have hR : R * (A - (M : ℂ) • 1) = e' := by
      dsimp only [R, e']
      have hAM : A - (M : ℂ) • 1 = hermFn A hA (fun t => t - M) := by
        rw [← hermFn_sub, hermFn_const, show hermFn A hA (fun t => t) = A from hermFn_id A hA]
      rw [hAM, hermFn_mul]
      refine hermFn_congr A hA fun i => ?_
      split_ifs with hi
      · exact inv_mul_cancel₀ (sub_ne_zero.2 (ne_of_lt hi))
      · ring
    have h1 : e' * (e' * (1 - e)) = 0 := by
      calc e' * (e' * (1 - e)) = (R * (A - (M : ℂ) • 1)) * (e' * (1 - e)) := by rw [hR]
        _ = R * ((A - (M : ℂ) • 1) * (e' * (1 - e))) := Matrix.mul_assoc _ _ _
        _ = 0 := by rw [hzero, mul_zero]
    rwa [← Matrix.mul_assoc, he'_proj.2] at h1
  have he_eq_e' : e = e' := by
    have h1 : e' * e = e := by rw [sub_mul, one_mul, sub_eq_zero] at hA_lt_on_e; exact hA_lt_on_e.symm
    have h2 : e' * e = e' := by rw [mul_sub, mul_one, sub_eq_zero] at hA_eq_on_1e; exact hA_eq_on_1e.symm
    rw [← h1, h2]
  have hz_eq_fn : z = hermFn A hA (fun t => if t < M then t else 0) := by
    calc z = A * e := hA_mul_e.symm
      _ = hermFn A hA id * hermFn A hA (fun t => if t < M then 1 else 0) := by
          rw [hermFn_id, he_eq_e']
      _ = hermFn A hA (fun t => id t * if t < M then 1 else 0) := hermFn_mul A hA _ _
      _ = hermFn A hA (fun t => if t < M then t else 0) :=
          hermFn_congr A hA fun i => by dsimp only [id]; split_ifs <;> ring
  exact ⟨hA, he_eq_e', hz_eq_fn⟩

/-- Self-adjoint case of the quantum Cheeger inequality on a corner `e`. -/
lemma quantum_cheeger_sa {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq α]
    [Nonempty ι] [Nonempty α]
    {e : Matrix α α ℂ} (he : IsProj e) (he_ne : e ≠ 0)
    {v : Bool → ι → Matrix α α ℂ}
    (hv_unit : ∀ b a, v b a ∈ Matrix.unitaryGroup α ℂ)
    (hv_comm : ∀ b a, v b a * e = e * v b a)
    {φ : ℝ} (hφ : 0 ≤ φ)
    (hcheeg : ∀ q : Matrix α α ℂ, (hq : IsProj q) → q * e = q →
      2 * projRank q hq ≤ projRank e he →
      φ * ntrace q ≤ (1 / (4 * (Fintype.card ι : ℝ) * (Fintype.card α : ℝ))) *
        ∑ b : Bool, ∑ a : ι, ss (v b a * q - q * v b a))
    (z : Matrix α α ℂ) (hz : z.IsHermitian) (hz_corner : e * z * e = z) (hz_tr : z.trace = 0) :
    (φ ^ 2 / 2) * (ss z / (Fintype.card α : ℝ)) ≤
      (1 / (4 * (Fintype.card ι : ℝ) * (Fintype.card α : ℝ))) *
        ∑ b : Bool, ∑ a : ι, ss (v b a * z - z * v b a) := by
  classical
  have hα : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have hι : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  let Ev : Matrix α α ℂ → ℝ := fun y =>
    (1 / (4 * (Fintype.card ι : ℝ) * (Fintype.card α : ℝ))) *
      ∑ b : Bool, ∑ a : ι, ss (v b a * y - y * v b a)
  change (φ ^ 2 / 2) * (ss z / (Fintype.card α : ℝ)) ≤ Ev z
  let M : ℝ := 1 + Real.sqrt (ss z)
  let A : Matrix α α ℂ := z + (M : ℂ) • (1 - e)
  obtain ⟨hA, he_eq_e', hz_eq_fn⟩ := corner_herm_spectral_shift he hz hz_corner
  change e = hermFn A hA (fun t => if t < M then 1 else 0) at he_eq_e'
  change z = hermFn A hA (fun t => if t < M then t else 0) at hz_eq_fn
  let Eidx : Finset α := Finset.univ.filter (fun i => hA.eigenvalues i < M)
  have hEcard : Eidx.card = projRank e he := by
    have htr : (Eidx.card : ℝ) = (e.trace).re := by
      rw [he_eq_e', hermFn_re_trace, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
      simp only [Nat.cast_one]
    rw [← projRank_cast he] at htr
    exact_mod_cast htr
  have hE_ne : 0 < Eidx.card := by
    rw [hEcard]; exact Nat.pos_of_ne_zero (fun h0 => he_ne ((projRank_eq_zero_iff he).1 h0))
  let Elist : List α := Eidx.toList.mergeSort (fun i j => decide (hA.eigenvalues i ≤ hA.eigenvalues j))
  have hElist_len : Elist.length = Eidx.card := by
    dsimp only [Elist]; rw [List.length_mergeSort, Finset.length_toList]
  have hElist_perm : Elist.Perm Eidx.toList := List.mergeSort_perm _ _
  have hElist_sorted : Elist.Pairwise (fun i j => hA.eigenvalues i ≤ hA.eigenvalues j) := by
    have hpw := List.pairwise_mergeSort
      (le := fun i j => decide (hA.eigenvalues i ≤ hA.eigenvalues j))
      (by intro a b c hab hbc; simp only [decide_eq_true_eq] at hab hbc ⊢; exact hab.trans hbc)
      (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _)
      Eidx.toList
    exact hpw.imp (by intro a b h; exact of_decide_eq_true h)
  let mid : ℕ := Eidx.card / 2
  have hmid_lt : mid < Elist.length := by rw [hElist_len]; omega
  let s0 : ℝ := hA.eigenvalues (Elist[mid]'hmid_lt)
  have hpos_count : 2 * (Eidx.filter (fun i => s0 < hA.eigenvalues i)).card ≤ Eidx.card := by
    have hsub : (Eidx.filter (fun i => s0 < hA.eigenvalues i)) ⊆
        (Finset.Ioo mid Elist.length).image (fun k => if hk : k < Elist.length then Elist[k]'hk else Elist[mid]'hmid_lt) := by
      intro i hi
      have hiE : i ∈ Eidx := (Finset.mem_filter.1 hi).1
      have hgt : s0 < hA.eigenvalues i := (Finset.mem_filter.1 hi).2
      have himem : i ∈ Elist := hElist_perm.mem_iff.2 (Finset.mem_toList.2 hiE)
      obtain ⟨k, hk_lt, hk_eq⟩ := List.mem_iff_getElem.1 himem
      have hk_gt : mid < k := by
        by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with rfl | hlt
        · dsimp only [s0] at hgt; rw [hk_eq] at hgt; exact lt_irrefl _ hgt
        · have := List.pairwise_iff_getElem.1 hElist_sorted k mid hk_lt hmid_lt hlt
          rw [hk_eq] at this; linarith
      exact Finset.mem_image.2 ⟨k, Finset.mem_Ioo.2 ⟨hk_gt, hk_lt⟩, by simp [dif_pos hk_lt, hk_eq]⟩
    have hcard_le := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [Nat.card_Ioo, hElist_len] at hcard_le
    omega
  have hneg_count : 2 * (Eidx.filter (fun i => hA.eigenvalues i < s0)).card ≤ Eidx.card := by
    have hsub : (Eidx.filter (fun i => hA.eigenvalues i < s0)) ⊆
        (Finset.range mid).image (fun k => if hk : k < Elist.length then Elist[k]'hk else Elist[mid]'hmid_lt) := by
      intro i hi
      have hiE : i ∈ Eidx := (Finset.mem_filter.1 hi).1
      have hlt : hA.eigenvalues i < s0 := (Finset.mem_filter.1 hi).2
      have himem : i ∈ Elist := hElist_perm.mem_iff.2 (Finset.mem_toList.2 hiE)
      obtain ⟨k, hk_lt, hk_eq⟩ := List.mem_iff_getElem.1 himem
      have hk_lt_mid : k < mid := by
        by_contra hge; push Not at hge
        rcases eq_or_lt_of_le hge with rfl | hgt
        · dsimp only [s0] at hlt; rw [hk_eq] at hlt; exact lt_irrefl _ hlt
        · have := List.pairwise_iff_getElem.1 hElist_sorted mid k hmid_lt hk_lt hgt
          rw [hk_eq] at this; linarith
      exact Finset.mem_image.2 ⟨k, Finset.mem_range.2 hk_lt_mid, by simp [dif_pos hk_lt, hk_eq]⟩
    have hcard_le := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [Finset.card_range] at hcard_le
    omega
  let posFn : ℝ → ℝ := fun t => if t < M then max (t - s0) 0 else 0
  let negFn : ℝ → ℝ := fun t => if t < M then max (s0 - t) 0 else 0
  let UA := (hA.eigenvectorUnitary : Matrix α α ℂ)
  let cv : α → α → ℝ := fun i j =>
    (1 / (4 * (Fintype.card ι : ℝ) * (Fintype.card α : ℝ))) *
      ∑ b : Bool, ∑ a : ι, ‖(star UA * v b a * UA) i j‖ ^ 2
  have hcv_props : (∀ i j, 0 ≤ cv i j) ∧
      (∀ i, ∑ j, cv i j = 1 / (2 * (Fintype.card α : ℝ))) ∧
      (∀ j, ∑ i, cv i j = 1 / (2 * (Fintype.card α : ℝ))) := by
    have h0 := energy_weights_sums (u := fun p : Bool × ι => v p.1 p.2)
      (fun p => hv_unit p.1 p.2) hA.eigenvectorUnitary.2
    have hEq : ∀ i j, cv i j = 2 * ((1 / (4 * (Fintype.card (Bool × ι) : ℝ) * (Fintype.card α : ℝ))) *
        ∑ p : Bool × ι, ‖(star (hA.eigenvectorUnitary : Matrix α α ℂ) * v p.1 p.2 *
          (hA.eigenvectorUnitary : Matrix α α ℂ)) i j‖ ^ 2) := fun i j => by
      dsimp only [cv, UA]; rw [Fintype.sum_prod_type, Fintype.card_prod, Fintype.card_bool]
      push_cast; field_simp [hι.ne', hα.ne']
    refine ⟨fun i j => by rw [hEq]; linarith [h0.1 i j], fun i => ?_, fun j => ?_⟩
    · calc ∑ j, cv i j
          = ∑ j, 2 * ((1 / (4 * (Fintype.card (Bool × ι) : ℝ) * (Fintype.card α : ℝ))) *
              ∑ p : Bool × ι, ‖(star (hA.eigenvectorUnitary : Matrix α α ℂ) * v p.1 p.2 *
                (hA.eigenvectorUnitary : Matrix α α ℂ)) i j‖ ^ 2) :=
            Finset.sum_congr rfl fun j _ => hEq i j
        _ = 2 * ∑ j, ((1 / (4 * (Fintype.card (Bool × ι) : ℝ) * (Fintype.card α : ℝ))) *
              ∑ p : Bool × ι, ‖(star (hA.eigenvectorUnitary : Matrix α α ℂ) * v p.1 p.2 *
                (hA.eigenvectorUnitary : Matrix α α ℂ)) i j‖ ^ 2) := (Finset.mul_sum _ _ _).symm
        _ = 2 * (1 / (4 * (Fintype.card α : ℝ))) := by rw [h0.2.1 i]
        _ = 1 / (2 * (Fintype.card α : ℝ)) := by field_simp [hα.ne']; ring
    · calc ∑ i, cv i j
          = ∑ i, 2 * ((1 / (4 * (Fintype.card (Bool × ι) : ℝ) * (Fintype.card α : ℝ))) *
              ∑ p : Bool × ι, ‖(star (hA.eigenvectorUnitary : Matrix α α ℂ) * v p.1 p.2 *
                (hA.eigenvectorUnitary : Matrix α α ℂ)) i j‖ ^ 2) :=
            Finset.sum_congr rfl fun i _ => hEq i j
        _ = 2 * ∑ i, ((1 / (4 * (Fintype.card (Bool × ι) : ℝ) * (Fintype.card α : ℝ))) *
              ∑ p : Bool × ι, ‖(star (hA.eigenvectorUnitary : Matrix α α ℂ) * v p.1 p.2 *
                (hA.eigenvectorUnitary : Matrix α α ℂ)) i j‖ ^ 2) := (Finset.mul_sum _ _ _).symm
        _ = 2 * (1 / (4 * (Fintype.card α : ℝ))) := by rw [h0.2.2.1 j]
        _ = 1 / (2 * (Fintype.card α : ℝ)) := by field_simp [hα.ne']; ring
  have hEv_fn : ∀ f : ℝ → ℝ, Ev (hermFn A hA f) =
      ∑ i, ∑ j, cv i j * (f (hA.eigenvalues i) - f (hA.eigenvalues j)) ^ 2 := fun f => by
    have h0 := energy_hermFn_formula (u := fun p : Bool × ι => v p.1 p.2)
      (fun p => hv_unit p.1 p.2) hA f
    dsimp only [Ev, energy] at h0 ⊢
    have hcard : (Fintype.card (Bool × ι) : ℝ) = 2 * (Fintype.card ι : ℝ) := by
      rw [Fintype.card_prod, Fintype.card_bool]; push_cast; ring
    have hsum_eq : ∑ p : Bool × ι, ss (v p.1 p.2 * hermFn A hA f - hermFn A hA f * v p.1 p.2) =
        ∑ b : Bool, ∑ a : ι, ss (v b a * hermFn A hA f - hermFn A hA f * v b a) :=
      Fintype.sum_prod_type _
    rw [hcard, hsum_eq] at h0
    have h2 : (1 / (4 * (Fintype.card ι : ℝ) * (Fintype.card α : ℝ))) *
        ∑ b : Bool, ∑ a : ι, ss (v b a * hermFn A hA f - hermFn A hA f * v b a) =
        2 * ((1 / (4 * (2 * (Fintype.card ι : ℝ)) * (Fintype.card α : ℝ))) *
        ∑ b : Bool, ∑ a : ι, ss (v b a * hermFn A hA f - hermFn A hA f * v b a)) := by
      field_simp [hι.ne', hα.ne']
    rw [h2, h0, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [cv]; rw [Fintype.sum_prod_type]; field_simp [hι.ne', hα.ne']; ring
  have hcv_block : ∀ i j, (hA.eigenvalues i < M) ≠ (hA.eigenvalues j < M) → cv i j = 0 := by
    intro i j hne
    have hEe : Ev e = 0 := by
      dsimp only [Ev]
      have hz_sum : ∑ b : Bool, ∑ a : ι, ss (v b a * e - e * v b a) = 0 :=
        Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun a _ => by
          rw [hv_comm b a, sub_self, ss_zero]
      rw [hz_sum, mul_zero]
    rw [he_eq_e', hEv_fn] at hEe
    have hterm0 : cv i j * ((if hA.eigenvalues i < M then (1 : ℝ) else 0) -
        (if hA.eigenvalues j < M then 1 else 0)) ^ 2 = 0 := by
      have h1 : ∀ i' ∈ (Finset.univ : Finset α),
          ∑ j' : α, cv i' j' * ((if hA.eigenvalues i' < M then (1 : ℝ) else 0) -
            (if hA.eigenvalues j' < M then 1 else 0)) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i' _ => Finset.sum_nonneg fun j' _ =>
          mul_nonneg (hcv_props.1 i' j') (sq_nonneg _)).1 hEe
      exact (Finset.sum_eq_zero_iff_of_nonneg fun j' _ =>
        mul_nonneg (hcv_props.1 i j') (sq_nonneg _)).1 (h1 i (Finset.mem_univ _)) j (Finset.mem_univ _)
    by_cases hi : hA.eigenvalues i < M <;> by_cases hj : hA.eigenvalues j < M
    · exact (hne (propext ⟨fun _ => hj, fun _ => hi⟩)).elim
    · rw [if_pos hi, if_neg hj] at hterm0; norm_num at hterm0; exact hterm0
    · rw [if_neg hi, if_pos hj] at hterm0; norm_num at hterm0; exact hterm0
    · exact (hne (propext ⟨fun h => (hi h).elim, fun h => (hj h).elim⟩)).elim
  have hcheeg_nonneg : ∀ g : ℝ → ℝ, (∀ i, 0 ≤ g (hA.eigenvalues i)) →
      (∀ i, ¬ (hA.eigenvalues i < M) → g (hA.eigenvalues i) = 0) →
      2 * (Finset.univ.filter (fun i => 0 < g (hA.eigenvalues i))).card ≤ Eidx.card →
      (φ ^ 2 / 2) * ((∑ i, g (hA.eigenvalues i) ^ 2) / (Fintype.card α : ℝ)) ≤
        Ev (hermFn A hA g) := by
    intro g hg_nn hg_supp hg_card
    let B : ℝ := 1 + ∑ i : α, g (hA.eigenvalues i) ^ 2
    have hB : 0 < B := by dsimp only [B]; positivity
    let S : Finset ℝ := Finset.univ.image (fun i => g (hA.eigenvalues i) ^ 2)
    obtain ⟨m, _, s, w, hs, hw_pos, _, hpair, hexact⟩ := discrete_coarea_grid hB S
    have hbound_k : ∀ k : Fin m,
        φ * (∑ i : α, (if s k ≤ g (hA.eigenvalues i) ^ 2 then (1 : ℝ) else 0)) / (Fintype.card α : ℝ) ≤
        ∑ i, ∑ j, cv i j * (if (s k ≤ g (hA.eigenvalues i) ^ 2) ≠ (s k ≤ g (hA.eigenvalues j) ^ 2)
          then (1 : ℝ) else 0) := by
      intro k
      let qk := hermFn A hA (fun t => if s k ≤ g t ^ 2 then 1 else 0)
      have hqk : IsProj qk := IsProj.hermFn_indicator A hA _
      have hqk_le : qk * e = qk := by
        rw [he_eq_e']; dsimp only [qk]
        rw [hermFn_mul]; refine hermFn_congr A hA fun i => ?_
        by_cases hlt : hA.eigenvalues i < M
        · rw [if_pos hlt, mul_one]
        · have hg0 : g (hA.eigenvalues i) = 0 := hg_supp i hlt
          have hns : ¬ (s k ≤ g (hA.eigenvalues i) ^ 2) := by
            rw [hg0, zero_pow (by norm_num)]; linarith [(hs k).1]
          rw [if_neg hlt, if_neg hns, mul_zero]
      have hqk_rank : 2 * projRank qk hqk ≤ projRank e he := by
        rw [← hEcard]
        have hsub : (Finset.univ.filter (fun i => s k ≤ g (hA.eigenvalues i) ^ 2)) ⊆
            Finset.univ.filter (fun i => 0 < g (hA.eigenvalues i)) := by
          intro i hi
          have h1 : s k ≤ g (hA.eigenvalues i) ^ 2 := (Finset.mem_filter.1 hi).2
          have hpos_sq : 0 < g (hA.eigenvalues i) ^ 2 := lt_of_lt_of_le (hs k).1 h1
          have hpos : 0 < g (hA.eigenvalues i) := by
            rcases lt_or_eq_of_le (hg_nn i) with h | h
            · exact h
            · rw [← h, zero_pow (by norm_num)] at hpos_sq; linarith
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hpos⟩
        have hrank_eq : projRank qk hqk = (Finset.univ.filter (fun i => s k ≤ g (hA.eigenvalues i) ^ 2)).card := by
          have h1 : (projRank qk hqk : ℝ) = ((Finset.univ.filter (fun i => s k ≤ g (hA.eigenvalues i) ^ 2)).card : ℝ) := by
            rw [projRank_cast hqk, hermFn_re_trace, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
            simp only [Nat.cast_one]
          exact_mod_cast h1
        rw [hrank_eq]
        exact (Nat.mul_le_mul_left 2 (Finset.card_le_card hsub)).trans hg_card
      have hch := hcheeg qk hqk hqk_le hqk_rank
      have hnt : ntrace qk = (∑ i : α, (if s k ≤ g (hA.eigenvalues i) ^ 2 then (1 : ℝ) else 0)) / (Fintype.card α : ℝ) := by
        unfold ntrace; rw [hermFn_re_trace]
      have hEqk : Ev qk = ∑ i, ∑ j, cv i j *
          (if (s k ≤ g (hA.eigenvalues i) ^ 2) ≠ (s k ≤ g (hA.eigenvalues j) ^ 2) then (1 : ℝ) else 0) := by
        rw [hEv_fn]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        congr 1
        by_cases hi : s k ≤ g (hA.eigenvalues i) ^ 2 <;> by_cases hj : s k ≤ g (hA.eigenvalues j) ^ 2
        · have heq : ¬ ((s k ≤ g (hA.eigenvalues i) ^ 2) ≠ (s k ≤ g (hA.eigenvalues j) ^ 2)) :=
            not_not.2 (propext ⟨fun _ => hj, fun _ => hi⟩)
          rw [if_pos hi, if_pos hj, if_neg heq]; norm_num
        · have hne : (s k ≤ g (hA.eigenvalues i) ^ 2) ≠ (s k ≤ g (hA.eigenvalues j) ^ 2) :=
            fun h => hj (h ▸ hi)
          rw [if_pos hi, if_neg hj, if_pos hne]; norm_num
        · have hne : (s k ≤ g (hA.eigenvalues i) ^ 2) ≠ (s k ≤ g (hA.eigenvalues j) ^ 2) :=
            fun h => hi (h.symm ▸ hj)
          rw [if_neg hi, if_pos hj, if_pos hne]; norm_num
        · have heq : ¬ ((s k ≤ g (hA.eigenvalues i) ^ 2) ≠ (s k ≤ g (hA.eigenvalues j) ^ 2)) :=
            not_not.2 (propext ⟨fun h => (hi h).elim, fun h => (hj h).elim⟩)
          rw [if_neg hi, if_neg hj, if_neg heq]; norm_num
      rw [hnt] at hch
      change φ * _ ≤ Ev qk at hch
      rw [hEqk, ← mul_div_assoc] at hch
      exact hch
    have hLHS : ∑ k : Fin m, w k * (φ * (∑ i : α, (if s k ≤ g (hA.eigenvalues i) ^ 2 then (1 : ℝ) else 0)) / (Fintype.card α : ℝ)) =
        φ * ((∑ i : α, g (hA.eigenvalues i) ^ 2) / (Fintype.card α : ℝ)) := by
      have h1 : ∑ k : Fin m, w k * ∑ i : α, (if s k ≤ g (hA.eigenvalues i) ^ 2 then (1 : ℝ) else 0) =
          ∑ i : α, g (hA.eigenvalues i) ^ 2 := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hiS : g (hA.eigenvalues i) ^ 2 ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ i)
        have hleB : g (hA.eigenvalues i) ^ 2 ≤ B := by
          have hle := Finset.single_le_sum (fun j _ => sq_nonneg (g (hA.eigenvalues j))) (Finset.mem_univ i)
          dsimp only [B]; linarith
        simpa using hexact _ hiS (sq_nonneg _) hleB
      calc ∑ k : Fin m, w k * (φ * (∑ i : α, (if s k ≤ g (hA.eigenvalues i) ^ 2 then (1 : ℝ) else 0)) / (Fintype.card α : ℝ))
          = (φ / (Fintype.card α : ℝ)) * ∑ k : Fin m, w k *
              ∑ i : α, (if s k ≤ g (hA.eigenvalues i) ^ 2 then (1 : ℝ) else 0) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
        _ = φ * ((∑ i : α, g (hA.eigenvalues i) ^ 2) / (Fintype.card α : ℝ)) := by rw [h1]; ring
    have hRHS : ∑ k : Fin m, w k * ∑ i, ∑ j, cv i j *
          (if (s k ≤ g (hA.eigenvalues i) ^ 2) ≠ (s k ≤ g (hA.eigenvalues j) ^ 2) then (1 : ℝ) else 0) ≤
        Real.sqrt (Ev (hermFn A hA g)) *
          Real.sqrt (2 * ((∑ i, g (hA.eigenvalues i) ^ 2) / (Fintype.card α : ℝ))) := by
      have hstep1 : ∑ k : Fin m, w k * ∑ i, ∑ j, cv i j *
            (if (s k ≤ g (hA.eigenvalues i) ^ 2) ≠ (s k ≤ g (hA.eigenvalues j) ^ 2) then (1 : ℝ) else 0) ≤
          ∑ i, ∑ j, cv i j * |g (hA.eigenvalues i) - g (hA.eigenvalues j)| *
            (g (hA.eigenvalues i) + g (hA.eigenvalues j)) := by
        have hrew : ∑ k : Fin m, w k * ∑ i, ∑ j, cv i j *
              (if (s k ≤ g (hA.eigenvalues i) ^ 2) ≠ (s k ≤ g (hA.eigenvalues j) ^ 2) then (1 : ℝ) else 0) =
            ∑ i, ∑ j, cv i j * ∑ k : Fin m, w k *
              (if (s k ≤ g (hA.eigenvalues i) ^ 2) ≠ (s k ≤ g (hA.eigenvalues j) ^ 2) then (1 : ℝ) else 0) := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
        rw [hrew]
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        have hfac : |g (hA.eigenvalues i) ^ 2 - g (hA.eigenvalues j) ^ 2| =
            |g (hA.eigenvalues i) - g (hA.eigenvalues j)| * (g (hA.eigenvalues i) + g (hA.eigenvalues j)) := by
          rw [show g (hA.eigenvalues i) ^ 2 - g (hA.eigenvalues j) ^ 2 =
              (g (hA.eigenvalues i) - g (hA.eigenvalues j)) *
              (g (hA.eigenvalues i) + g (hA.eigenvalues j)) by ring,
            abs_mul, abs_of_nonneg (add_nonneg (hg_nn i) (hg_nn j))]
        calc cv i j * ∑ k : Fin m, w k *
              (if (s k ≤ g (hA.eigenvalues i) ^ 2) ≠ (s k ≤ g (hA.eigenvalues j) ^ 2) then (1 : ℝ) else 0)
            ≤ cv i j * |g (hA.eigenvalues i) ^ 2 - g (hA.eigenvalues j) ^ 2| :=
              mul_le_mul_of_nonneg_left
                (hpair _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
                       _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
                (hcv_props.1 i j)
          _ = cv i j * |g (hA.eigenvalues i) - g (hA.eigenvalues j)| *
              (g (hA.eigenvalues i) + g (hA.eigenvalues j)) := by rw [hfac]; ring
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (α × α))
        (fun p => Real.sqrt (cv p.1 p.2) * |g (hA.eigenvalues p.1) - g (hA.eigenvalues p.2)|)
        (fun p => Real.sqrt (cv p.1 p.2) * (g (hA.eigenvalues p.1) + g (hA.eigenvalues p.2)))
      have hlhs_cs : (∑ p : α × α, (Real.sqrt (cv p.1 p.2) * |g (hA.eigenvalues p.1) - g (hA.eigenvalues p.2)|) *
          (Real.sqrt (cv p.1 p.2) * (g (hA.eigenvalues p.1) + g (hA.eigenvalues p.2)))) =
          ∑ i, ∑ j, cv i j * |g (hA.eigenvalues i) - g (hA.eigenvalues j)| *
            (g (hA.eigenvalues i) + g (hA.eigenvalues j)) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have hs := Real.mul_self_sqrt (hcv_props.1 i j)
        calc (Real.sqrt (cv i j) * |g (hA.eigenvalues i) - g (hA.eigenvalues j)|) *
              (Real.sqrt (cv i j) * (g (hA.eigenvalues i) + g (hA.eigenvalues j)))
            = (Real.sqrt (cv i j) * Real.sqrt (cv i j)) *
              |g (hA.eigenvalues i) - g (hA.eigenvalues j)| *
              (g (hA.eigenvalues i) + g (hA.eigenvalues j)) := by ring
          _ = _ := by rw [hs]
      have hr1 : (∑ p : α × α, (Real.sqrt (cv p.1 p.2) * |g (hA.eigenvalues p.1) - g (hA.eigenvalues p.2)|) ^ 2) =
          Ev (hermFn A hA g) := by
        rw [hEv_fn, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
          rw [mul_pow, Real.sq_sqrt (hcv_props.1 i j), sq_abs]
      have hr2 : (∑ p : α × α, (Real.sqrt (cv p.1 p.2) * (g (hA.eigenvalues p.1) + g (hA.eigenvalues p.2))) ^ 2) ≤
          2 * ((∑ i, g (hA.eigenvalues i) ^ 2) / (Fintype.card α : ℝ)) := by
        rw [Fintype.sum_prod_type]
        calc ∑ i, ∑ j, (Real.sqrt (cv i j) * (g (hA.eigenvalues i) + g (hA.eigenvalues j))) ^ 2
            = ∑ i, ∑ j, cv i j * (g (hA.eigenvalues i) + g (hA.eigenvalues j)) ^ 2 :=
              Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
                rw [mul_pow, Real.sq_sqrt (hcv_props.1 i j)]
          _ ≤ ∑ i, ∑ j, (2 * cv i j * g (hA.eigenvalues i) ^ 2 + 2 * cv i j * g (hA.eigenvalues j) ^ 2) := by
              refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
              have h2 : (g (hA.eigenvalues i) + g (hA.eigenvalues j)) ^ 2 ≤
                  2 * g (hA.eigenvalues i) ^ 2 + 2 * g (hA.eigenvalues j) ^ 2 := by
                nlinarith [sq_nonneg (g (hA.eigenvalues i) - g (hA.eigenvalues j))]
              have := mul_le_mul_of_nonneg_left h2 (hcv_props.1 i j)
              linarith
          _ = (∑ i, 2 * (∑ j, cv i j) * g (hA.eigenvalues i) ^ 2) +
              (∑ j, 2 * (∑ i, cv i j) * g (hA.eigenvalues j) ^ 2) := by
              simp_rw [Finset.sum_add_distrib]
              congr 1
              · refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum, Finset.sum_mul]
              · rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum, Finset.sum_mul]
          _ = 2 * ((∑ i, g (hA.eigenvalues i) ^ 2) / (Fintype.card α : ℝ)) := by
              simp_rw [hcv_props.2.1, hcv_props.2.2]
              have h1 : ∀ i, 2 * (1 / (2 * (Fintype.card α : ℝ))) * g (hA.eigenvalues i) ^ 2 =
                  g (hA.eigenvalues i) ^ 2 / (Fintype.card α : ℝ) := fun i => by
                field_simp [hα.ne']
              simp_rw [h1, ← Finset.sum_div]; ring
      rw [hlhs_cs, hr1] at hcs
      have hEv_nn : 0 ≤ Ev (hermFn A hA g) := by
        rw [hEv_fn]; exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
          mul_nonneg (hcv_props.1 i j) (sq_nonneg _)
      have hnn_sum : 0 ≤ ∑ i, ∑ j, cv i j * |g (hA.eigenvalues i) - g (hA.eigenvalues j)| *
          (g (hA.eigenvalues i) + g (hA.eigenvalues j)) :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
          mul_nonneg (mul_nonneg (hcv_props.1 i j) (abs_nonneg _)) (add_nonneg (hg_nn i) (hg_nn j))
      have hsq := Real.sqrt_le_sqrt (hcs.trans (mul_le_mul_of_nonneg_left hr2 hEv_nn))
      rw [Real.sqrt_sq hnn_sum, Real.sqrt_mul hEv_nn] at hsq
      exact hstep1.trans hsq
    have hcomb : φ * ((∑ i, g (hA.eigenvalues i) ^ 2) / (Fintype.card α : ℝ)) ≤
        Real.sqrt (Ev (hermFn A hA g)) *
          Real.sqrt (2 * ((∑ i, g (hA.eigenvalues i) ^ 2) / (Fintype.card α : ℝ))) := by
      calc _ = ∑ k : Fin m, w k * (φ * (∑ i : α, (if s k ≤ g (hA.eigenvalues i) ^ 2 then (1 : ℝ) else 0)) / (Fintype.card α : ℝ)) := hLHS.symm
        _ ≤ ∑ k : Fin m, w k * ∑ i, ∑ j, cv i j *
              (if (s k ≤ g (hA.eigenvalues i) ^ 2) ≠ (s k ≤ g (hA.eigenvalues j) ^ 2) then (1 : ℝ) else 0) :=
            Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hbound_k k) (hw_pos k).le
        _ ≤ _ := hRHS
    set G := (∑ i, g (hA.eigenvalues i) ^ 2) / (Fintype.card α : ℝ)
    have hG_nn : 0 ≤ G := div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hα.le
    have hEv_nn : 0 ≤ Ev (hermFn A hA g) := by
      rw [hEv_fn]; exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        mul_nonneg (hcv_props.1 i j) (sq_nonneg _)
    by_cases hG0 : G = 0
    · rw [hG0, mul_zero]; exact hEv_nn
    · have hG_pos : 0 < G := lt_of_le_of_ne hG_nn (Ne.symm hG0)
      have hsq := pow_le_pow_left₀ (mul_nonneg hφ hG_nn) hcomb 2
      rw [mul_pow, mul_pow, Real.sq_sqrt hEv_nn, Real.sq_sqrt (by linarith)] at hsq
      nlinarith
  have hpos_bound := hcheeg_nonneg posFn
    (fun i => by dsimp only [posFn]; split_ifs; exact le_max_right _ _; exact le_rfl)
    (fun i h => by dsimp only [posFn]; rw [if_neg h])
    (by
      have hsub : Finset.univ.filter (fun i => 0 < posFn (hA.eigenvalues i)) ⊆
          Eidx.filter (fun i => s0 < hA.eigenvalues i) := by
        intro i hi
        have h1 := (Finset.mem_filter.1 hi).2
        dsimp only [posFn] at h1
        split_ifs at h1 with hlt
        · have hgt : s0 < hA.eigenvalues i := by
            rcases lt_or_ge 0 (hA.eigenvalues i - s0) with h | h
            · linarith
            · rw [max_eq_right h] at h1; linarith
          exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩, hgt⟩
        · linarith
      exact (Nat.mul_le_mul_left 2 (Finset.card_le_card hsub)).trans hpos_count)
  have hneg_bound := hcheeg_nonneg negFn
    (fun i => by dsimp only [negFn]; split_ifs; exact le_max_right _ _; exact le_rfl)
    (fun i h => by dsimp only [negFn]; rw [if_neg h])
    (by
      have hsub : Finset.univ.filter (fun i => 0 < negFn (hA.eigenvalues i)) ⊆
          Eidx.filter (fun i => hA.eigenvalues i < s0) := by
        intro i hi
        have h1 := (Finset.mem_filter.1 hi).2
        dsimp only [negFn] at h1
        split_ifs at h1 with hlt
        · have hgt : hA.eigenvalues i < s0 := by
            rcases lt_or_ge 0 (s0 - hA.eigenvalues i) with h | h
            · linarith
            · rw [max_eq_right h] at h1; linarith
          exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩, hgt⟩
        · linarith
      exact (Nat.mul_le_mul_left 2 (Finset.card_le_card hsub)).trans hneg_count)
  have hEv_sum_le : Ev (hermFn A hA posFn) + Ev (hermFn A hA negFn) ≤ Ev z := by
    rw [hz_eq_fn, hEv_fn, hEv_fn, hEv_fn, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hi : hA.eigenvalues i < M <;> by_cases hj : hA.eigenvalues j < M
    · simp only [posFn, negFn, if_pos hi, if_pos hj]
      have hscalar : (max (hA.eigenvalues i - s0) 0 - max (hA.eigenvalues j - s0) 0) ^ 2 +
          (max (s0 - hA.eigenvalues i) 0 - max (s0 - hA.eigenvalues j) 0) ^ 2 ≤
          (hA.eigenvalues i - hA.eigenvalues j) ^ 2 := by
        rcases le_total (hA.eigenvalues i) s0 with hi0 | hi0 <;>
        rcases le_total (hA.eigenvalues j) s0 with hj0 | hj0
        · rw [max_eq_right (by linarith), max_eq_right (by linarith),
              max_eq_left (by linarith), max_eq_left (by linarith)]; nlinarith
        · rw [max_eq_right (by linarith), max_eq_left (by linarith),
              max_eq_left (by linarith), max_eq_right (by linarith)]; nlinarith
        · rw [max_eq_left (by linarith), max_eq_right (by linarith),
              max_eq_right (by linarith), max_eq_left (by linarith)]; nlinarith
        · rw [max_eq_left (by linarith), max_eq_left (by linarith),
              max_eq_right (by linarith), max_eq_right (by linarith)]; nlinarith
      calc cv i j * (max (hA.eigenvalues i - s0) 0 - max (hA.eigenvalues j - s0) 0) ^ 2 +
            cv i j * (max (s0 - hA.eigenvalues i) 0 - max (s0 - hA.eigenvalues j) 0) ^ 2
          = cv i j * ((max (hA.eigenvalues i - s0) 0 - max (hA.eigenvalues j - s0) 0) ^ 2 +
            (max (s0 - hA.eigenvalues i) 0 - max (s0 - hA.eigenvalues j) 0) ^ 2) := (mul_add _ _ _).symm
        _ ≤ cv i j * (hA.eigenvalues i - hA.eigenvalues j) ^ 2 :=
            mul_le_mul_of_nonneg_left hscalar (hcv_props.1 i j)
    · have h0 : cv i j = 0 := hcv_block i j (fun h => hj (h ▸ hi))
      rw [h0]; norm_num
    · have h0 : cv i j = 0 := hcv_block i j (fun h => hi (h.symm ▸ hj))
      rw [h0]; norm_num
    · simp only [posFn, negFn, if_neg hi, if_neg hj]; norm_num
  have hss_le : ss z ≤ (∑ i, posFn (hA.eigenvalues i) ^ 2) + (∑ i, negFn (hA.eigenvalues i) ^ 2) := by
    have hssz : ss z = ∑ i, (if hA.eigenvalues i < M then hA.eigenvalues i ^ 2 else 0) := by
      calc ss z = ss (hermFn A hA (fun t => if t < M then t else 0)) := congrArg ss hz_eq_fn
        _ = ∑ i, (if hA.eigenvalues i < M then hA.eigenvalues i else 0) ^ 2 := hermFn_ss A hA _
        _ = ∑ i, (if hA.eigenvalues i < M then hA.eigenvalues i ^ 2 else 0) :=
            Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
    have htrz : ∑ i, (if hA.eigenvalues i < M then hA.eigenvalues i else 0) = 0 := by
      have h1 := hermFn_re_trace A hA (fun t => if t < M then t else 0)
      rw [← hz_eq_fn, hz_tr, Complex.zero_re] at h1
      exact h1.symm
    have hshift : ∑ i : α, (if hA.eigenvalues i < M then (hA.eigenvalues i - s0) ^ 2 else 0) =
        (∑ i : α, if hA.eigenvalues i < M then hA.eigenvalues i ^ 2 else 0) +
        s0 ^ 2 * ∑ i : α, (if hA.eigenvalues i < M then (1 : ℝ) else 0) := by
      have h1 : ∀ i : α, (if hA.eigenvalues i < M then (hA.eigenvalues i - s0) ^ 2 else 0) =
          (if hA.eigenvalues i < M then hA.eigenvalues i ^ 2 else 0) -
          2 * s0 * (if hA.eigenvalues i < M then hA.eigenvalues i else 0) +
          s0 ^ 2 * (if hA.eigenvalues i < M then (1 : ℝ) else 0) := fun i => by
        split_ifs <;> ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, htrz,
        mul_zero, sub_zero]
    have hpn : ∀ i : α, posFn (hA.eigenvalues i) ^ 2 + negFn (hA.eigenvalues i) ^ 2 =
        if hA.eigenvalues i < M then (hA.eigenvalues i - s0) ^ 2 else 0 := fun i => by
      dsimp only [posFn, negFn]
      split_ifs with hlt
      · rcases le_total (hA.eigenvalues i) s0 with h | h
        · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
        · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
      · ring
    have hsum_eq : (∑ i, posFn (hA.eigenvalues i) ^ 2) + (∑ i, negFn (hA.eigenvalues i) ^ 2) =
        (∑ i : α, if hA.eigenvalues i < M then hA.eigenvalues i ^ 2 else 0) +
        s0 ^ 2 * ∑ i : α, (if hA.eigenvalues i < M then (1 : ℝ) else 0) := by
      rw [← Finset.sum_add_distrib]
      simp_rw [hpn]
      exact hshift
    have hnn : 0 ≤ s0 ^ 2 * ∑ i : α, (if hA.eigenvalues i < M then (1 : ℝ) else 0) :=
      mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
    linarith
  have hcomb := add_le_add hpos_bound hneg_bound
  have hdiv_le : ss z / (Fintype.card α : ℝ) ≤
      (∑ i, posFn (hA.eigenvalues i) ^ 2) / (Fintype.card α : ℝ) +
      (∑ i, negFn (hA.eigenvalues i) ^ 2) / (Fintype.card α : ℝ) := by
    rw [← add_div]; exact div_le_div_of_nonneg_right hss_le hα.le
  have hmul : (φ ^ 2 / 2) * (ss z / (Fintype.card α : ℝ)) ≤
      (φ ^ 2 / 2) * ((∑ i, posFn (hA.eigenvalues i) ^ 2) / (Fintype.card α : ℝ)) +
      (φ ^ 2 / 2) * ((∑ i, negFn (hA.eigenvalues i) ^ 2) / (Fintype.card α : ℝ)) := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left hdiv_le (by positivity)
  linarith

/-- Quantum Cheeger inequality for a unitary-mixture Dirichlet form on a corner `e`. -/
lemma quantum_cheeger_corner {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq α]
    [Nonempty ι] [Nonempty α]
    {e : Matrix α α ℂ} (he : IsProj e) (he_ne : e ≠ 0)
    {v : Bool → ι → Matrix α α ℂ}
    (hv_unit : ∀ b a, v b a ∈ Matrix.unitaryGroup α ℂ)
    (hv_comm : ∀ b a, v b a * e = e * v b a)
    {φ : ℝ} (hφ : 0 ≤ φ)
    (hcheeg : ∀ q : Matrix α α ℂ, (hq : IsProj q) → q * e = q →
      2 * projRank q hq ≤ projRank e he →
      φ * ntrace q ≤ (1 / (4 * (Fintype.card ι : ℝ) * (Fintype.card α : ℝ))) *
        ∑ b : Bool, ∑ a : ι, ss (v b a * q - q * v b a))
    (x : Matrix α α ℂ) (hx : e * x * e = x) :
    (φ ^ 2 / 2) * (ss (x - (x.trace / e.trace) • e) / (Fintype.card α : ℝ)) ≤
      (1 / (4 * (Fintype.card ι : ℝ) * (Fintype.card α : ℝ))) *
        ∑ b : Bool, ∑ a : ι, ss (v b a * x - x * v b a) := by
  let Ev : Matrix α α ℂ → ℝ := fun y =>
    (1 / (4 * (Fintype.card ι : ℝ) * (Fintype.card α : ℝ))) *
      ∑ b : Bool, ∑ a : ι, ss (v b a * y - y * v b a)
  have he_tr_ne : e.trace ≠ 0 := by
    intro h0
    have hss0 : ss e = 0 := by rw [he.ss_eq_re_trace, h0, Complex.zero_re]
    exact he_ne ((ss_eq_zero_iff e).1 hss0)
  let y := x - (x.trace / e.trace) • e
  have hy_corner : e * y * e = y := by
    dsimp only [y]
    rw [mul_sub, sub_mul, hx, mul_smul_comm, smul_mul_assoc, he.2, he.2]
  have hy_tr : y.trace = 0 := by
    dsimp only [y]
    rw [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, div_mul_cancel₀ _ he_tr_ne, sub_self]
  have hEv_y : Ev y = Ev x := by
    dsimp only [Ev, y]
    congr 1; refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
    have hc : v b a * (x - (x.trace / e.trace) • e) - (x - (x.trace / e.trace) • e) * v b a =
        v b a * x - x * v b a := by
      rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, hv_comm b a]; abel
    rw [hc]
  change (φ ^ 2 / 2) * (ss y / (Fintype.card α : ℝ)) ≤ Ev x
  rw [← hEv_y]
  let y1 : Matrix α α ℂ := ((1 / 2 : ℂ)) • (y + star y)
  let y2 : Matrix α α ℂ := (-(Complex.I / 2)) • (y - star y)
  have hy_split : y = y1 + Complex.I • y2 := by
    dsimp only [y1, y2]
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    ring_nf; rw [Complex.I_sq]; ring
  have hy1_herm : y1.IsHermitian := by
    change star y1 = y1; dsimp only [y1]
    rw [star_smul, star_add, star_star, add_comm]
    congr 1; simp
  have hy2_herm : y2.IsHermitian := by
    change star y2 = y2; dsimp only [y2]
    rw [star_smul, star_sub, star_star]
    ext i j; simp; ring
  have hy1_corner : e * y1 * e = y1 := by
    have hsy : e * star y * e = star y := by
      have := congrArg star hy_corner
      rwa [star_mul, star_mul, he.1, ← Matrix.mul_assoc] at this
    dsimp only [y1]
    rw [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, hy_corner, hsy]
  have hy2_corner : e * y2 * e = y2 := by
    have hsy : e * star y * e = star y := by
      have := congrArg star hy_corner
      rwa [star_mul, star_mul, he.1, ← Matrix.mul_assoc] at this
    dsimp only [y2]
    rw [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, hy_corner, hsy]
  have htr_star : (star y).trace = 0 := by
    rw [Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose, hy_tr, star_zero]
  have hy1_tr : y1.trace = 0 := by
    dsimp only [y1]; rw [Matrix.trace_smul, Matrix.trace_add, hy_tr, htr_star, add_zero, smul_zero]
  have hy2_tr : y2.trace = 0 := by
    dsimp only [y2]; rw [Matrix.trace_smul, Matrix.trace_sub, hy_tr, htr_star, sub_zero, smul_zero]
  have hss_split : ss y = ss y1 + ss y2 := by
    have hI : ss (Complex.I • y2) = ss y2 := by
      rw [ss_smul, Complex.norm_I, one_pow, one_mul]
    rw [hy_split, ss_add_eq', hI]
    have hre0 : ((y1ᴴ * (Complex.I • y2)).trace).re = 0 := by
      rw [hy1_herm.eq, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.I_mul_re]
      have hreal : star (y1 * y2).trace = (y1 * y2).trace := by
        rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hy1_herm.eq, hy2_herm.eq,
          Matrix.trace_mul_comm]
      have him := congrArg Complex.im hreal
      simp only [Complex.star_def, Complex.conj_im] at him
      linarith
    rw [hre0, mul_zero, add_zero]
  have hEv_split : Ev y = Ev y1 + Ev y2 := by
    dsimp only [Ev]
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hc : v b a * y - y * v b a = (v b a * y1 - y1 * v b a) + Complex.I • (v b a * y2 - y2 * v b a) := by
      have hm1 : v b a * (Complex.I • y2) = Complex.I • (v b a * y2) := Matrix.mul_smul _ _ _
      have hm2 : (Complex.I • y2) * v b a = Complex.I • (y2 * v b a) := Matrix.smul_mul _ _ _
      rw [hy_split, mul_add, add_mul, hm1, hm2, smul_sub]; abel
    have hI : ss (Complex.I • (v b a * y2 - y2 * v b a)) = ss (v b a * y2 - y2 * v b a) := by
      rw [ss_smul, Complex.norm_I, one_pow, one_mul]
    rw [hc, ss_add_eq', hI]
    have hre0 : (((v b a * y1 - y1 * v b a)ᴴ * (Complex.I • (v b a * y2 - y2 * v b a))).trace).re = 0 := by
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.I_mul_re]
      have hreal : star ((v b a * y1 - y1 * v b a)ᴴ * (v b a * y2 - y2 * v b a)).trace =
          ((v b a * y1 - y1 * v b a)ᴴ * (v b a * y2 - y2 * v b a)).trace := by
        let w := v b a
        have hw1 : wᴴ * w = 1 := Unitary.star_mul_self_of_mem (hv_unit b a)
        have hw2 : w * wᴴ = 1 := Unitary.mul_star_self_of_mem (hv_unit b a)
        have hexp : ∀ z1 z2 : Matrix α α ℂ, z1.IsHermitian → z2.IsHermitian →
            ((w * z1 - z1 * w)ᴴ * (w * z2 - z2 * w)).trace =
              (2 : ℂ) * (z1 * z2).trace - (z1 * wᴴ * z2 * w).trace - (wᴴ * z1 * w * z2).trace := by
          intro z1 z2 hz1 hz2
          have h1 : (w * z1 - z1 * w)ᴴ * (w * z2 - z2 * w) =
              z1 * (wᴴ * w) * z2 - z1 * wᴴ * z2 * w - wᴴ * z1 * w * z2 + wᴴ * z1 * z2 * w := by
            rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
              hz1.eq]
            noncomm_ring
          rw [h1, hw1, Matrix.mul_one, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub]
          have htr4 : (wᴴ * z1 * z2 * w).trace = (z1 * z2).trace := by
            have ha : wᴴ * z1 * z2 * w = wᴴ * (z1 * z2 * w) := by simp only [Matrix.mul_assoc]
            have hb : z1 * z2 * w * wᴴ = z1 * z2 * (w * wᴴ) := by simp only [Matrix.mul_assoc]
            rw [ha, Matrix.trace_mul_comm, hb, hw2, Matrix.mul_one]
          rw [htr4]; ring
        rw [hexp y1 y2 hy1_herm hy2_herm]
        have hc1 : star (y1 * y2).trace = (y1 * y2).trace := by
          rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hy1_herm.eq, hy2_herm.eq,
            Matrix.trace_mul_comm]
        have hc2 : star (y1 * wᴴ * y2 * w).trace = (y1 * wᴴ * y2 * w).trace := by
          rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
            Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hy1_herm.eq, hy2_herm.eq]
          have : wᴴ * (y2 * (w * y1)) = (wᴴ * y2 * w) * y1 := by simp only [Matrix.mul_assoc]
          rw [this, Matrix.trace_mul_comm]
          congr 1; simp only [Matrix.mul_assoc]
        have hc3 : star (wᴴ * y1 * w * y2).trace = (wᴴ * y1 * w * y2).trace := by
          rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
            Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hy1_herm.eq, hy2_herm.eq]
          have : y2 * (wᴴ * (y1 * w)) = y2 * (wᴴ * y1 * w) := by simp only [Matrix.mul_assoc]
          rw [this, Matrix.trace_mul_comm]
        rw [star_sub, star_sub, star_mul', show star (2 : ℂ) = 2 by simp, hc1, hc2, hc3]
      have him := congrArg Complex.im hreal
      simp only [Complex.star_def, Complex.conj_im] at him
      linarith
    rw [hre0, mul_zero, add_zero]
  have h1 := quantum_cheeger_sa he he_ne hv_unit hv_comm hφ hcheeg y1 hy1_herm hy1_corner hy1_tr
  have h2 := quantum_cheeger_sa he he_ne hv_unit hv_comm hφ hcheeg y2 hy2_herm hy2_corner hy2_tr
  rw [hss_split, hEv_split, add_div, mul_add]
  linarith


/- ### Section 3: Proof of H4 (Alekseev-Liu-Thom Lemma 4.2, `phy:pruning`) -/

lemma corner_comm_eq_offdiag {α : Type*} [Fintype α] [DecidableEq α]
    {P F W : Matrix α α ℂ} (hP : IsProj P) (hF : IsProj F) (hFP : F * P = F)
    (hWP : W * P = P * W) :
    let Q := P - F
    ss (W * F - F * W) = ss (Q * W * F) + ss (F * W * Q) ∧
    ss (W * Q - Q * W) = ss (W * F - F * W) := by
  intro Q
  have hPF : P * F = F := proj_le_symm hF hP hFP
  have hQ : IsProj Q := proj_sub_isProj hF hP hFP
  have hQP : Q * P = Q := by dsimp only [Q]; rw [sub_mul, hP.2, hFP]
  have hPQ : P * Q = Q := proj_le_symm hQ hP hQP
  have hQF : Q * F = 0 := by dsimp only [Q]; rw [sub_mul, hPF, hF.2, sub_self]
  have hFQ : F * Q = 0 := by dsimp only [Q]; rw [mul_sub, hFP, hF.2, sub_self]
  have h1PW : (1 - P) * W * F = 0 := by
    have h1P : (1 - P) * P = 0 := by rw [sub_mul, one_mul, hP.2, sub_self]
    calc (1 - P) * W * F = (1 - P) * W * (P * F) := by rw [hPF]
      _ = (1 - P) * (W * P) * F := by simp only [Matrix.mul_assoc]
      _ = (1 - P) * (P * W) * F := by rw [hWP]
      _ = ((1 - P) * P) * W * F := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h1P, zero_mul, zero_mul]
  have hF1P : F * W * (1 - P) = 0 := by
    have hP1 : P * (1 - P) = 0 := by rw [mul_sub, mul_one, hP.2, sub_self]
    calc F * W * (1 - P) = (F * P) * W * (1 - P) := by rw [hFP]
      _ = F * (P * W) * (1 - P) := by simp only [Matrix.mul_assoc]
      _ = F * (W * P) * (1 - P) := by rw [hWP]
      _ = F * W * (P * (1 - P)) := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hP1, mul_zero]
  have hsplit : W * F - F * W = Q * W * F - F * W * Q := by
    have h1 : W * F = (1 - P) * W * F + Q * W * F + F * W * F := by
      have : (1 : Matrix α α ℂ) = (1 - P) + Q + F := by dsimp only [Q]; abel
      calc W * F = (1 : Matrix α α ℂ) * (W * F) := (one_mul _).symm
        _ = ((1 - P) + Q + F) * (W * F) := by rw [← this]
        _ = (1 - P) * W * F + Q * W * F + F * W * F := by rw [add_mul, add_mul]; simp only [Matrix.mul_assoc]
    have h2 : F * W = F * W * (1 - P) + F * W * Q + F * W * F := by
      have : (1 : Matrix α α ℂ) = (1 - P) + Q + F := by dsimp only [Q]; abel
      calc F * W = (F * W) * (1 : Matrix α α ℂ) := (mul_one _).symm
        _ = (F * W) * ((1 - P) + Q + F) := by rw [← this]
        _ = F * W * (1 - P) + F * W * Q + F * W * F := by rw [mul_add, mul_add]
    calc W * F - F * W = ((1 - P) * W * F + Q * W * F + F * W * F) - (F * W * (1 - P) + F * W * Q + F * W * F) :=
          congrArg₂ (· - ·) h1 h2
      _ = Q * W * F - F * W * Q := by rw [h1PW, hF1P]; abel
  have horth : ((Q * W * F)ᴴ * (F * W * Q)).trace = 0 := by
    rw [Matrix.trace_mul_comm, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      hF.conjTranspose_eq, hQ.conjTranspose_eq]
    have hprod : F * W * Q * (F * (Wᴴ * Q)) = F * W * (Q * F) * Wᴴ * Q := by simp only [Matrix.mul_assoc]
    rw [hprod, hQF]; simp
  have hcomm_Q : W * Q - Q * W = -(W * F - F * W) := by
    dsimp only [Q]; rw [mul_sub, sub_mul, hWP]; abel
  refine ⟨?_, ?_⟩
  · rw [hsplit, ss_sub_eq', horth, Complex.zero_re, mul_zero, sub_zero]
  · rw [hcomm_Q, ss_neg]

lemma corner_comm_add_le {α : Type*} [Fintype α] [DecidableEq α]
    {P F p W : Matrix α α ℂ} (hP : IsProj P) (hF : IsProj F) (hFP : F * P = F)
    (hp : IsProj p) (hpQ : p * (P - F) = p) (hWP : W * P = P * W) :
    let Q := P - F
    ss (W * (F + p) - (F + p) * W) ≤
      ss (W * F - F * W) + ss ((Q * W * Q) * p - p * (Q * W * Q)) := by
  intro Q
  have hPF : P * F = F := proj_le_symm hF hP hFP
  have hQ : IsProj Q := proj_sub_isProj hF hP hFP
  have hQp : Q * p = p := proj_le_symm hp hQ hpQ
  have hQP : Q * P = Q := by dsimp only [Q]; rw [sub_mul, hP.2, hFP]
  have hPQ : P * Q = Q := proj_le_symm hQ hP hQP
  have hpP : p * P = p := by rw [← hpQ, Matrix.mul_assoc, hQP]
  have hQF : Q * F = 0 := by dsimp only [Q]; rw [sub_mul, hPF, hF.2, sub_self]
  have hFQ : F * Q = 0 := by dsimp only [Q]; rw [mul_sub, hFP, hF.2, sub_self]
  have hpF : p * F = 0 := by rw [← hpQ, Matrix.mul_assoc, hQF, mul_zero]
  have hFp : F * p = 0 := by rw [← hQp, ← Matrix.mul_assoc, hFQ, zero_mul]
  have hFp_proj : IsProj (F + p) := proj_orth_add hF hp hFp
  have hFp_P : (F + p) * P = F + p := by rw [add_mul, hFP, hpP]
  let Q' := Q - p
  have hQ'_eq : P - (F + p) = Q' := by dsimp only [Q, Q']; abel
  have hQ' : IsProj Q' := proj_sub_isProj hp hQ hpQ
  have hQ'Q : Q' * Q = Q' := by dsimp only [Q']; rw [sub_mul, hQ.2, hpQ]
  have hQQ' : Q * Q' = Q' := proj_le_symm hQ' hQ hQ'Q
  have hQ'p : Q' * p = 0 := by dsimp only [Q']; rw [sub_mul, hQp, hp.2, sub_self]
  have hpQ' : p * Q' = 0 := by dsimp only [Q']; rw [mul_sub, hpQ, hp.2, sub_self]
  have h1 := (corner_comm_eq_offdiag hP hFp_proj hFp_P hWP).1
  have h2 := (corner_comm_eq_offdiag hP hF hFP hWP).1
  rw [hQ'_eq] at h1
  -- Split Q' * W * (F + p) and (F + p) * W * Q' orthogonally
  have hsplitL : ss (Q' * W * (F + p)) = ss (Q' * W * F) + ss (Q' * W * p) := by
    rw [mul_add, ss_add_eq']
    have horth : ((Q' * W * F)ᴴ * (Q' * W * p)).trace = 0 := by
      rw [Matrix.trace_mul_comm, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        hF.conjTranspose_eq]
      have hprod : Q' * W * p * (F * (Wᴴ * Q'ᴴ)) = Q' * W * (p * F) * Wᴴ * Q'ᴴ := by simp only [Matrix.mul_assoc]
      rw [hprod, hpF]; simp
    rw [horth, Complex.zero_re, mul_zero, add_zero]
  have hsplitR : ss ((F + p) * W * Q') = ss (F * W * Q') + ss (p * W * Q') := by
    rw [add_mul, add_mul, ss_add_eq']
    have horth : ((F * W * Q')ᴴ * (p * W * Q')).trace = 0 := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hF.conjTranspose_eq]
      have hprod : Q'ᴴ * (Wᴴ * F) * (p * W * Q') = Q'ᴴ * Wᴴ * (F * p) * W * Q' := by simp only [Matrix.mul_assoc]
      rw [hprod, hFp]; simp
    rw [horth, Complex.zero_re, mul_zero, add_zero]
  have hL_le : ss (Q' * W * F) ≤ ss (Q * W * F) := by
    have heq : Q' * W * F = Q' * (Q * W * F) := by
      calc Q' * W * F = (Q' * Q) * W * F := by rw [hQ'Q]
        _ = Q' * (Q * W * F) := by simp only [Matrix.mul_assoc]
    rw [heq]; have := ss_mul_left_le' hQ'.opBound (Q * W * F); simpa using this
  have hR_le : ss (F * W * Q') ≤ ss (F * W * Q) := by
    have heq : F * W * Q' = (F * W * Q) * Q' := by rw [Matrix.mul_assoc (F * W) Q Q', hQQ']
    rw [heq]; have := ss_mul_right_le' (F * W * Q) hQ'.opBound; simpa using this
  -- Corner commutator [Q W Q, p] = Q' W p - p W Q'
  have hcorner : ss ((Q * W * Q) * p - p * (Q * W * Q)) = ss (Q' * W * p) + ss (p * W * Q') := by
    have hsp : (Q * W * Q) * p - p * (Q * W * Q) = Q' * W * p - p * W * Q' := by
      have hA : (Q * W * Q) * p = Q * W * p := by rw [Matrix.mul_assoc (Q * W) Q p, hQp]
      have hB : p * (Q * W * Q) = p * W * Q := by rw [← Matrix.mul_assoc p (Q * W) Q, ← Matrix.mul_assoc p Q W, hpQ]
      have hQeq : Q = Q' + p := by dsimp only [Q']; abel
      rw [hA, hB]
      conv_lhs => arg 1; arg 1; arg 1; rw [hQeq]
      conv_lhs => arg 2; arg 2; rw [hQeq]
      rw [add_mul, add_mul, mul_add]; abel
    have horth : ((Q' * W * p)ᴴ * (p * W * Q')).trace = 0 := by
      rw [Matrix.trace_mul_comm, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        hp.conjTranspose_eq, hQ'.conjTranspose_eq]
      have hprod : p * W * Q' * (p * (Wᴴ * Q')) = p * W * (Q' * p) * Wᴴ * Q' := by simp only [Matrix.mul_assoc]
      rw [hprod, hQ'p]; simp
    rw [hsp, ss_sub_eq', horth, Complex.zero_re, mul_zero, sub_zero]
  linarith

lemma prune_single_block {d : ℕ} (hd : 0 < d) {ι : Type} [Fintype ι] [Nonempty ι]
    (w : ι → Matrix.unitaryGroup (Fin d) ℂ)
    {P : Matrix (Fin d) (Fin d) ℂ} (hP : IsProj P)
    (hwP : ∀ a, (w a : Matrix (Fin d) (Fin d) ℂ) * P = P * (w a : Matrix (Fin d) (Fin d) ℂ))
    {κ' ξi : ℝ} (hκ' : 0 < κ') (hξi : 0 ≤ ξi)
    (hexp : ∀ p : Matrix (Fin d) (Fin d) ℂ, IsProj p → p * P = p →
      2 * (p.trace).re ≤ (P.trace).re →
      κ' * ntrace p - ξi ≤ energy (fun a => (w a : Matrix (Fin d) (Fin d) ℂ)) p) :
    ∃ e : Matrix (Fin d) (Fin d) ℂ,
      IsProj e ∧ e * P = e ∧
      ntrace (P - e) ≤ 16 * ξi / κ' ∧
      energy (fun a => (w a : Matrix (Fin d) (Fin d) ℂ)) e ≤ ξi / 8 ∧
      ∀ q : Matrix (Fin d) (Fin d) ℂ, IsProj q → q * e = q →
        2 * (q.trace).re ≤ (e.trace).re →
        (κ' / 16) * ntrace q ≤
          (1 / (4 * (Fintype.card ι : ℝ) * (d : ℝ))) *
            ∑ a : ι, ss ((e * (w a : Matrix (Fin d) (Fin d) ℂ) * e) * q -
              q * (e * (w a : Matrix (Fin d) (Fin d) ℂ) * e)) := by
  classical
  have hd' : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 hd
  have hι' : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  let Ew := energy (fun a => (w a : Matrix (Fin d) (Fin d) ℂ))
  let Ec : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ → ℝ := fun Q q =>
    (1 / (4 * (Fintype.card ι : ℝ) * (d : ℝ))) *
      ∑ a : ι, ss ((Q * (w a : Matrix (Fin d) (Fin d) ℂ) * Q) * q -
        q * (Q * (w a : Matrix (Fin d) (Fin d) ℂ) * Q))
  by_cases hdisc : P = 0 ∨ (κ' / 16) * ntrace P < ξi
  · refine ⟨0, IsProj.zero, by simp, ?_, ?_, ?_⟩
    · rw [sub_zero]
      rcases hdisc with rfl | hgt
      · simp only [ntrace, Matrix.trace_zero, Complex.zero_re, zero_div]; positivity
      · rw [le_div_iff₀ hκ']; linarith
    · have hE0 : Ew 0 = 0 := by dsimp only [Ew, energy]; simp [ss_zero]
      change Ew 0 ≤ _; rw [hE0]; positivity
    · intro q hq hq0 _
      rw [mul_zero] at hq0; subst hq0
      simp only [ntrace, Matrix.trace_zero, Complex.zero_re, zero_div, mul_zero]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => ss_nonneg _)
  · push Not at hdisc
    rcases hdisc with ⟨hP_ne, hξ_le⟩
    have hP_pos : 0 < ntrace P := by
      have hnn : 0 ≤ ntrace P := div_nonneg (posSemidef_re_trace_nonneg hP.posSemidef) (by simp [hd'.le])
      rcases hnn.lt_or_eq with hlt | heq
      · exact hlt
      · exfalso
        have htr0 : (P.trace).re = 0 := by
          dsimp only [ntrace] at heq; simp only [Fintype.card_fin] at heq
          exact (div_eq_zero_iff.1 heq.symm).resolve_right hd'.ne'
        exact hP_ne ((ss_eq_zero_iff P).1 (by rw [hP.ss_eq_re_trace, htr0]))
    have hloop : ∀ (k : ℕ) (F : Matrix (Fin d) (Fin d) ℂ) (hF : IsProj F) (hFP : F * P = F),
        ntrace F < ntrace P / 4 → Ew F ≤ (κ' / 16) * ntrace F →
        projRank (P - F) (proj_sub_isProj hF hP hFP) ≤ k →
        ∃ F' : Matrix (Fin d) (Fin d) ℂ, IsProj F' ∧ F' * P = F' ∧
          ntrace F' < ntrace P / 4 ∧ Ew F' ≤ (κ' / 16) * ntrace F' ∧
          ∀ q : Matrix (Fin d) (Fin d) ℂ, IsProj q → q * (P - F') = q →
            2 * (q.trace).re ≤ ((P - F').trace).re → (κ' / 16) * ntrace q ≤ Ec (P - F') q := by
      intro k
      induction k with
      | zero =>
        intro F hF hFP hF_lt hF_E hrank0
        have hQ0 : P - F = 0 := (projRank_eq_zero_iff _).1 (Nat.eq_zero_of_le_zero hrank0)
        have htr : ntrace (P - F) = 0 := by rw [hQ0]; simp [ntrace]
        have hsub : ntrace (P - F) = ntrace P - ntrace F := by
          dsimp only [ntrace]; rw [Matrix.trace_sub, Complex.sub_re, sub_div]
        linarith
      | succ k ih =>
        intro F hF hFP hF_lt hF_E hrank_le
        let Q := P - F
        have hQ : IsProj Q := proj_sub_isProj hF hP hFP
        by_cases hstop : ∀ q : Matrix (Fin d) (Fin d) ℂ, IsProj q → q * Q = q →
            2 * (q.trace).re ≤ (Q.trace).re → (κ' / 16) * ntrace q ≤ Ec Q q
        · exact ⟨F, hF, hFP, hF_lt, hF_E, hstop⟩
        · push Not at hstop
          obtain ⟨p, hp, hpQ, hp_half, hp_E⟩ := hstop
          have hp_ne : p ≠ 0 := by
            intro hp0; subst hp0
            have h0 : ntrace (0 : Matrix (Fin d) (Fin d) ℂ) = 0 := by simp [ntrace]
            have hnn : 0 ≤ Ec Q 0 := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => ss_nonneg _)
            rw [h0, mul_zero] at hp_E; linarith
          have hPF : P * F = F := proj_le_symm hF hP hFP
          have hQP : Q * P = Q := by dsimp only [Q]; rw [sub_mul, hP.2, hFP]
          have hpP : p * P = p := by rw [← hpQ, Matrix.mul_assoc, hQP]
          have hQF : Q * F = 0 := by dsimp only [Q]; rw [sub_mul, hPF, hF.2, sub_self]
          have hFQ : F * Q = 0 := by dsimp only [Q]; rw [mul_sub, hFP, hF.2, sub_self]
          have hpF : p * F = 0 := by rw [← hpQ, Matrix.mul_assoc, hQF, mul_zero]
          have hFp : F * p = 0 := by rw [← proj_le_symm hp hQ hpQ, ← Matrix.mul_assoc, hFQ, zero_mul]
          let F' := F + p
          have hF' : IsProj F' := proj_orth_add hF hp hFp
          have hF'P : F' * P = F' := by dsimp only [F']; rw [add_mul, hFP, hpP]
          have htrF' : ntrace F' = ntrace F + ntrace p := by
            dsimp only [F', ntrace]; rw [Matrix.trace_add, Complex.add_re, add_div]
          have htrQ : ntrace Q = ntrace P - ntrace F := by
            dsimp only [Q, ntrace]; rw [Matrix.trace_sub, Complex.sub_re, sub_div]
          have htrp_le : 2 * ntrace p ≤ ntrace Q := by
            dsimp only [ntrace]; simp only [Fintype.card_fin]
            have := div_le_div_of_nonneg_right hp_half hd'.le
            rwa [mul_div_assoc] at this
          have hEF' : Ew F' ≤ (κ' / 16) * ntrace F' := by
            have hadd : Ew F' ≤ Ew F + Ec Q p := by
              dsimp only [Ew, Ec, energy]; simp only [Fintype.card_fin]
              rw [← mul_add, ← Finset.sum_add_distrib]
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ?_) (by positivity)
              exact corner_comm_add_le hP hF hFP hp hpQ (hwP a)
            rw [htrF']; linarith
          have hF'_lt_58 : ntrace F' < 5 / 8 * ntrace P := by linarith
          have hF'_lt : ntrace F' < ntrace P / 4 := by
            by_contra hge; push Not at hge
            by_cases hhalf : 2 * (F'.trace).re ≤ (P.trace).re
            · have hlow := hexp F' hF' hF'P hhalf
              nlinarith
            · push Not at hhalf
              let Q' := P - F'
              have hQ' : IsProj Q' := proj_sub_isProj hF' hP hF'P
              have hQ'P : Q' * P = Q' := by dsimp only [Q']; rw [sub_mul, hP.2, hF'P]
              have hQ'tr : ntrace Q' = ntrace P - ntrace F' := by
                dsimp only [Q', ntrace]; rw [Matrix.trace_sub, Complex.sub_re, sub_div]
              have hQ'half : 2 * (Q'.trace).re ≤ (P.trace).re := by
                dsimp only [Q']; rw [Matrix.trace_sub, Complex.sub_re]; linarith
              have hEQ' : Ew Q' = Ew F' := by
                dsimp only [Ew, energy]; congr 1
                exact Finset.sum_congr rfl fun a _ => (corner_comm_eq_offdiag hP hF' hF'P (hwP a)).2
              have hlow := hexp Q' hQ' hQ'P hQ'half
              nlinarith
          have hrank_lt : projRank (P - F') (proj_sub_isProj hF' hP hF'P) ≤ k := by
            have hP_sub : (P - F').trace.re = (Q.trace).re - (p.trace).re := by
              have : P - F' = Q - p := by dsimp only [Q, F']; abel
              rw [this, Matrix.trace_sub, Complex.sub_re]
            have hp_rk_pos : 1 ≤ projRank p hp := by
              have hne0 : projRank p hp ≠ 0 := fun h0 => hp_ne ((projRank_eq_zero_iff hp).1 h0)
              omega
            have hcast : (projRank (P - F') (proj_sub_isProj hF' hP hF'P) : ℝ) + (projRank p hp : ℝ) =
                (projRank Q hQ : ℝ) := by
              rw [projRank_cast, projRank_cast, projRank_cast, hP_sub]; ring
            have hnat : projRank (P - F') (proj_sub_isProj hF' hP hF'P) + projRank p hp = projRank Q hQ := by
              exact_mod_cast hcast
            have hQ_rk : projRank Q hQ ≤ k + 1 := hrank_le
            omega
          exact ih F' hF' hF'P hF'_lt hEF' hrank_lt
    obtain ⟨F, hF, hFP, hF_lt, hF_E, hF_stop⟩ :=
      hloop d 0 IsProj.zero (by simp)
        (by have h0 : ntrace (0 : Matrix (Fin d) (Fin d) ℂ) = 0 := by simp [ntrace]
            rw [h0]; linarith)
        (by dsimp only [Ew, energy]; simp [ss_zero, ntrace])
        (by simpa using projRank_le_card (proj_sub_isProj IsProj.zero hP (by simp)))
    let e := P - F
    have he : IsProj e := proj_sub_isProj hF hP hFP
    have heP : e * P = e := by dsimp only [e]; rw [sub_mul, hP.2, hFP]
    have hPme : P - e = F := by dsimp only [e]; abel
    have hF_half : 2 * (F.trace).re ≤ (P.trace).re := by
      have h1 : 2 * ntrace F ≤ ntrace P := by linarith
      dsimp only [ntrace] at h1; simp only [Fintype.card_fin] at h1
      have h2 := mul_le_mul_of_nonneg_right h1 hd'.le
      rwa [mul_assoc, div_mul_cancel₀ _ hd'.ne', div_mul_cancel₀ _ hd'.ne'] at h2
    have hF_low := hexp F hF hFP hF_half
    have hF_tr_bd : ntrace F ≤ (16 / 15) * (ξi / κ') := by
      have h1 : (15 / 16) * κ' * ntrace F ≤ ξi := by linarith
      have h2 := div_le_div_of_nonneg_right h1 hκ'.le
      have h3 : (15 / 16) * κ' * ntrace F / κ' = (15 / 16) * ntrace F := by field_simp [hκ'.ne']
      rw [h3] at h2; linarith
    have hEe : Ew e = Ew F := by
      dsimp only [Ew, energy]; congr 1
      exact Finset.sum_congr rfl fun a _ => (corner_comm_eq_offdiag hP hF hFP (hwP a)).2
    refine ⟨e, he, heP, ?_, ?_, hF_stop⟩
    · rw [hPme]; have h0 : 0 ≤ ξi / κ' := div_nonneg hξi hκ'.le
      have h16 : 16 * ξi / κ' = 16 * (ξi / κ') := by ring
      linarith
    · change Ew e ≤ _; rw [hEe]
      have h1 : (κ' / 16) * ntrace F ≤ (κ' / 16) * ((16 / 15) * (ξi / κ')) :=
        mul_le_mul_of_nonneg_left hF_tr_bd (by positivity)
      have h2 : (κ' / 16) * ((16 / 15) * (ξi / κ')) = ξi / 15 := by field_simp [hκ'.ne']
      linarith

lemma polar_double_corner {α : Type*} [Fintype α] [DecidableEq α]
    {e W : Matrix α α ℂ} (he : IsProj e) (hW : W ∈ Matrix.unitaryGroup α ℂ) :
    ∃ V : Bool → Matrix α α ℂ,
      (∀ b, star (V b) * V b = e ∧ V b * star (V b) = e ∧ V b * e = V b ∧ e * V b = V b) ∧
      (V true + V false = (2 : ℂ) • (e * W * e)) ∧
      (∀ b, ss (V b - e * W * e) = (1 / 2 : ℝ) * ss (W * e - e * W)) := by
  let M := e * W * e
  have hMe : M * e = M := by dsimp only [M]; rw [Matrix.mul_assoc, he.2]
  have heM : e * M = M := by dsimp only [M]; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, he.2]
  have hM_op : OpBound M 1 := by
    have h1 := opBound_mul (opBound_mul he.opBound (opBound_unitary hW)) he.opBound
    simpa [M] using h1
  obtain ⟨Z, hZZ1, hZZ2, hZe, heZ, hZM, _⟩ := isometry_completion_of_eq_rank he he rfl M hMe heM hM_op
  let hMM := (posSemidef_conjTranspose_mul_self M).isHermitian
  let absM := hermFn (Mᴴ * M) hMM Real.sqrt
  have hMM_psd := posSemidef_conjTranspose_mul_self M
  have hMM_eig_nn : ∀ i, 0 ≤ hMM.eigenvalues i := hMM.posSemidef_iff_eigenvalues_nonneg.1 hMM_psd
  have hMM_le_e : (e - Mᴴ * M).PosSemidef := by
    have h1 : (1 - Mᴴ * M).PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨by change (1 - Mᴴ * M)ᴴ = _; simp [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul], fun v => ?_⟩
      have hv : ∑ i, ‖(M.mulVec v) i‖ ^ 2 ≤ ∑ j, ‖v j‖ ^ 2 := by simpa using hM_op.2 v
      have hcalc : star v ⬝ᵥ ((1 - Mᴴ * M).mulVec v) =
          ((∑ j, ‖v j‖ ^ 2 - ∑ i, ‖(M.mulVec v) i‖ ^ 2 : ℝ) : ℂ) := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec]
        have hs : star v ⬝ᵥ (Mᴴ.mulVec (M.mulVec v)) = star (M.mulVec v) ⬝ᵥ (M.mulVec v) := by
          rw [Matrix.dotProduct_mulVec]
          have hvm : star v ᵥ* Mᴴ = star (M.mulVec v) := by
            ext i; simp [Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply, mul_comm]
          rw [hvm]
        rw [hs, ← vec_norm_sq_eq_dot, ← vec_norm_sq_eq_dot]; push_cast; ring
      rw [hcalc]; exact Complex.le_def.2 ⟨sub_nonneg.2 hv, rfl⟩
    have h2 := h1.conjTranspose_mul_mul_same e
    have hMM_e : e * (Mᴴ * M) * e = Mᴴ * M := by
      have h1 : Mᴴ * M * e = Mᴴ * M := by rw [Matrix.mul_assoc, hMe]
      have h2 : e * (Mᴴ * M) = Mᴴ * M := by
        rw [← Matrix.mul_assoc, show e * Mᴴ = Mᴴ from by
          have := congrArg Matrix.conjTranspose hMe; rwa [Matrix.conjTranspose_mul, he.conjTranspose_eq] at this]
      rw [h2, h1]
    rwa [he.conjTranspose_eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, he.2, hMM_e] at h2
  have hD_herm : (e - Mᴴ * M).IsHermitian := hMM_le_e.isHermitian
  have hD_eig_nn : ∀ i, 0 ≤ hD_herm.eigenvalues i := hD_herm.posSemidef_iff_eigenvalues_nonneg.1 hMM_le_e
  let D := hermFn (e - Mᴴ * M) hD_herm Real.sqrt
  have habs_herm : absM.IsHermitian := hermFn_isHermitian _ _ _
  have hD_sa : D.IsHermitian := hermFn_isHermitian _ _ _
  have habs_sq : absM * absM = Mᴴ * M := by
    dsimp only [absM]; rw [hermFn_mul]
    conv_rhs => rw [← hermFn_id (Mᴴ * M) hMM]
    exact hermFn_congr _ hMM fun i => Real.mul_self_sqrt (hMM_eig_nn i)
  have hD_sq : D * D = e - Mᴴ * M := by
    dsimp only [D]; rw [hermFn_mul]
    conv_rhs => rw [← hermFn_id (e - Mᴴ * M) hD_herm]
    exact hermFn_congr _ hD_herm fun i => Real.mul_self_sqrt (hD_eig_nn i)
  have hMM_e_r : Mᴴ * M * e = Mᴴ * M := by rw [Matrix.mul_assoc, hMe]
  have he_MM : e * (Mᴴ * M) = Mᴴ * M := by
    have := congrArg Matrix.conjTranspose hMM_e_r
    rwa [Matrix.conjTranspose_mul, he.conjTranspose_eq, hMM.eq] at this
  have hcomm_MM_D : (Mᴴ * M) * (e - Mᴴ * M) = (e - Mᴴ * M) * (Mᴴ * M) := by
    rw [mul_sub, sub_mul, hMM_e_r, he_MM]
  have habs_D_comm : absM * D = D * absM := by
    have h1 : absM * (e - Mᴴ * M) = (e - Mᴴ * M) * absM :=
      hermFn_intertwine hMM hMM hcomm_MM_D Real.sqrt
    exact (hermFn_intertwine hD_herm hD_herm h1.symm Real.sqrt).symm
  have habs_e : absM * e = absM := by
    have hcomm : (Mᴴ * M) * e = e * (Mᴴ * M) := by rw [hMM_e_r, he_MM]
    have hce : absM * e = e * absM := hermFn_intertwine hMM hMM hcomm Real.sqrt
    have hss0 : ss (absM * (1 - e)) = 0 := by
      rw [← re_trace_conjTranspose_mul_self, Matrix.conjTranspose_mul, habs_herm.eq, he.one_sub.conjTranspose_eq,
        Matrix.mul_assoc, ← Matrix.mul_assoc absM absM, habs_sq]
      have h0 : Mᴴ * M * (1 - e) = 0 := by rw [mul_sub, mul_one, hMM_e_r, sub_self]
      rw [h0, mul_zero, Matrix.trace_zero, Complex.zero_re]
    have h0 := (ss_eq_zero_iff _).1 hss0
    rw [mul_sub, mul_one, sub_eq_zero] at h0; exact h0.symm
  have he_abs : e * absM = absM := by
    have := congrArg Matrix.conjTranspose habs_e
    rwa [Matrix.conjTranspose_mul, he.conjTranspose_eq, habs_herm.eq] at this
  have hD_e : D * e = D := by
    have hcomm : (e - Mᴴ * M) * e = e * (e - Mᴴ * M) := by
      rw [sub_mul, mul_sub, he.2, hMM_e_r, he_MM]
    have hss0 : ss (D * (1 - e)) = 0 := by
      rw [← re_trace_conjTranspose_mul_self, Matrix.conjTranspose_mul, hD_sa.eq, he.one_sub.conjTranspose_eq,
        Matrix.mul_assoc, ← Matrix.mul_assoc D D, hD_sq]
      have h0 : (e - Mᴴ * M) * (1 - e) = 0 := by
        rw [sub_mul, mul_sub, mul_one, he.2, sub_self, zero_sub, mul_sub, mul_one, hMM_e_r, sub_self, neg_zero]
      rw [h0, mul_zero, Matrix.trace_zero, Complex.zero_re]
    have h0 := (ss_eq_zero_iff _).1 hss0
    rw [mul_sub, mul_one, sub_eq_zero] at h0; exact h0.symm
  have he_D : e * D = D := by
    have := congrArg Matrix.conjTranspose hD_e
    rwa [Matrix.conjTranspose_mul, he.conjTranspose_eq, hD_sa.eq] at this
  have hZM' : Z * absM = M := by
    dsimp only [absM]; rw [← hZM, ← Matrix.mul_assoc, hZZ2, heM]
  let V : Bool → Matrix α α ℂ := fun b =>
    if b then Z * (absM + Complex.I • D) else Z * (absM - Complex.I • D)
  refine ⟨V, ?_, ?_, ?_⟩
  · intro b
    cases b
    · -- false: Z * (absM - I • D)
      dsimp only [V]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hst : star (Z * (absM - Complex.I • D)) = (absM + Complex.I • D) * Zᴴ := by
        change (Z * (absM - Complex.I • D))ᴴ = _
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
          habs_herm.eq, hD_sa.eq, Complex.star_def, Complex.conj_I, neg_smul, sub_neg_eq_add]
      have hpm : (absM + Complex.I • D) * (absM - Complex.I • D) = e := by
        have hm1 : absM * (Complex.I • D) = Complex.I • (absM * D) := Matrix.mul_smul _ _ _
        have hm2 : (Complex.I • D) * absM = Complex.I • (D * absM) := Matrix.smul_mul _ _ _
        have hm3 : (Complex.I • D) * (Complex.I • D) = -(D * D) := by
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, neg_one_smul]
        rw [add_mul, mul_sub, mul_sub, hm1, hm2, hm3, habs_D_comm, habs_sq, hD_sq]; abel
      have hmp : (absM - Complex.I • D) * (absM + Complex.I • D) = e := by
        have hm1 : absM * (Complex.I • D) = Complex.I • (absM * D) := Matrix.mul_smul _ _ _
        have hm2 : (Complex.I • D) * absM = Complex.I • (D * absM) := Matrix.smul_mul _ _ _
        have hm3 : (Complex.I • D) * (Complex.I • D) = -(D * D) := by
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, neg_one_smul]
        rw [sub_mul, mul_add, mul_add, hm1, hm2, hm3, habs_D_comm, habs_sq, hD_sq]; abel
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hst, Matrix.mul_assoc, ← Matrix.mul_assoc Zᴴ Z, hZZ1, Matrix.mul_sub, Matrix.mul_smul, he_abs, he_D, hpm]
      · rw [hst, Matrix.mul_assoc Z, ← Matrix.mul_assoc (absM - Complex.I • D), hmp, ← Matrix.mul_assoc, hZe, hZZ2]
      · rw [Matrix.mul_assoc, sub_mul, Matrix.smul_mul, habs_e, hD_e]
      · rw [← Matrix.mul_assoc, heZ]
    · -- true: Z * (absM + I • D)
      dsimp only [V]; simp only [↓reduceIte]
      have hst : star (Z * (absM + Complex.I • D)) = (absM - Complex.I • D) * Zᴴ := by
        change (Z * (absM + Complex.I • D))ᴴ = _
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
          habs_herm.eq, hD_sa.eq, Complex.star_def, Complex.conj_I, neg_smul, ← sub_eq_add_neg]
      have hpm : (absM - Complex.I • D) * (absM + Complex.I • D) = e := by
        have hm1 : absM * (Complex.I • D) = Complex.I • (absM * D) := Matrix.mul_smul _ _ _
        have hm2 : (Complex.I • D) * absM = Complex.I • (D * absM) := Matrix.smul_mul _ _ _
        have hm3 : (Complex.I • D) * (Complex.I • D) = -(D * D) := by
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, neg_one_smul]
        rw [sub_mul, mul_add, mul_add, hm1, hm2, hm3, habs_D_comm, habs_sq, hD_sq]; abel
      have hmp : (absM + Complex.I • D) * (absM - Complex.I • D) = e := by
        have hm1 : absM * (Complex.I • D) = Complex.I • (absM * D) := Matrix.mul_smul _ _ _
        have hm2 : (Complex.I • D) * absM = Complex.I • (D * absM) := Matrix.smul_mul _ _ _
        have hm3 : (Complex.I • D) * (Complex.I • D) = -(D * D) := by
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, neg_one_smul]
        rw [add_mul, mul_sub, mul_sub, hm1, hm2, hm3, habs_D_comm, habs_sq, hD_sq]; abel
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hst, Matrix.mul_assoc, ← Matrix.mul_assoc Zᴴ Z, hZZ1, Matrix.mul_add, Matrix.mul_smul, he_abs, he_D, hpm]
      · rw [hst, Matrix.mul_assoc Z, ← Matrix.mul_assoc (absM + Complex.I • D), hmp, ← Matrix.mul_assoc, hZe, hZZ2]
      · rw [Matrix.mul_assoc, add_mul, Matrix.smul_mul, habs_e, hD_e]
      · rw [← Matrix.mul_assoc, heZ]
  · dsimp only [V]; simp only [↓reduceIte, Bool.false_eq_true]
    rw [mul_add, mul_sub, hZM', two_smul]; abel
  · intro b
    have hZD : ss (Z * D) = (1 / 2 : ℝ) * ss (W * e - e * W) := by
      have h1 : ss (Z * D) = ss e - ss M := by
        rw [← re_trace_conjTranspose_mul_self, Matrix.conjTranspose_mul, Matrix.mul_assoc,
          ← Matrix.mul_assoc Zᴴ Z, hZZ1, he_D, hD_sa.eq, hD_sq, Matrix.trace_sub, Complex.sub_re,
          he.ss_eq_re_trace, re_trace_conjTranspose_mul_self]
      obtain ⟨hoff_eq, hcomm_eq, hdiag_eq⟩ := proj_unitary_offdiag_eq he hW
      dsimp only [M] at h1; linarith
    cases b
    · dsimp only [V]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hdiff : Z * (absM - Complex.I • D) - M = -(Complex.I • (Z * D)) := by
        rw [mul_sub, hZM', Matrix.mul_smul]; abel
      rw [hdiff, ss_neg, ss_smul, Complex.norm_I, one_pow, one_mul, hZD]
    · dsimp only [V]; simp only [↓reduceIte]
      have hdiff : Z * (absM + Complex.I • D) - M = Complex.I • (Z * D) := by
        rw [mul_add, hZM', Matrix.mul_smul]; abel
      rw [hdiff, ss_smul, Complex.norm_I, one_pow, one_mul, hZD]

set_option maxHeartbeats 600000 in
theorem proof_H4 :
    OMA.R_Green100_green_100_parts_ii_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H4 := by
  classical
  intro d m hd ι _ _ w P0 P κ' ξ hκ'_pos hκ'_lt1 hξ_nn hP0 hP hP0P hPP hsum1 hwP0 hwP q Ew hexp
  have hd' : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 hd
  have hι' : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hP0' : IsProj P0 := hP0
  have hP' : ∀ i, IsProj (P i) := hP
  have hEw_eq : ∀ y, Ew y = energy (fun a => (w a : Matrix (Fin d) (Fin d) ℂ)) y := fun y => by
    dsimp only [Ew, q, energy, ss]; simp only [Fintype.card_fin]
    rw [← Finset.sum_div]; field_simp [hι'.ne', hd'.ne']
  -- Prune each block P i
  choose e he heP he_tr he_E he_exp using fun i =>
    prune_single_block hd w (hP' i) (fun a => hwP a i) hκ'_pos (hξ_nn i) (fun p hp hpP hhalf => by
      dsimp only [ntrace]; simp only [Fintype.card_fin]; rw [← hEw_eq]
      exact hexp i p hp.1 hp.2 hpP hhalf)
  -- Orthogonal structure of e i and e0
  have he_orth : ∀ i j, i ≠ j → e i * e j = 0 := fun i j hij => by
    have hPj : P j * e j = e j := proj_le_symm (he j) (hP' j) (heP j)
    calc e i * e j = (e i * P i) * (P j * e j) := by rw [heP i, hPj]
      _ = e i * (P i * P j) * e j := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hPP i j hij, mul_zero, zero_mul]
  let e0 := (1 : Matrix (Fin d) (Fin d) ℂ) - ∑ i, e i
  have he_sum_proj : IsProj (∑ i : Fin m, e i) := proj_finset_sum Finset.univ e (fun i _ => he i) (fun i _ j _ hij => he_orth i j hij)
  have he0 : IsProj e0 := he_sum_proj.one_sub
  have he0_orth : ∀ i, e0 * e i = 0 := fun i => by
    have h1 : (∑ j, e j) * e i = e i := by
      rw [Finset.sum_mul, Finset.sum_eq_single i]
      · exact (he i).2
      · intro j _ hji; exact he_orth j i hji
      · intro hi; exact (hi (Finset.mem_univ _)).elim
    dsimp only [e0]; rw [sub_mul, one_mul, h1, sub_self]
  have hei_e0 : ∀ i, e i * e0 = 0 := fun i => by
    have := congrArg star (he0_orth i); rwa [star_mul, he0.1, (he i).1, star_zero] at this
  have he0_split : e0 = P0 + ∑ i : Fin m, (P i - e i) := by
    dsimp only [e0]; rw [Finset.sum_sub_distrib, ← add_sub_assoc, hsum1]
  -- Construct doubled unitaries v b a = e0 + ∑ i, V_b a i
  choose V hV_props hV_avg hV_dist using fun a i => polar_double_corner (he i) (w a).2
  have hv_ex : ∀ (b : Bool) (a : ι), ∃ U : Matrix.unitaryGroup (Fin d) ℂ,
      (U : Matrix (Fin d) (Fin d) ℂ) = e0 + ∑ i : Fin m, V a i b := fun b a => by
    let U := e0 + ∑ i : Fin m, V a i b
    have hU_mem : U ∈ Matrix.unitaryGroup (Fin d) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff']
      have hstU : star U = e0 + ∑ i : Fin m, star (V a i b) := by
        dsimp only [U]; rw [star_add, he0.1, star_sum]
      have hst_r : ∀ i, star (V a i b) * e i = star (V a i b) := fun i => by
        have := congrArg star (hV_props a i b).2.2.2; rwa [star_mul, (he i).1] at this
      have hst_e0 : ∀ i, star (V a i b) * e0 = 0 := fun i => by
        rw [← hst_r i, Matrix.mul_assoc, hei_e0 i, mul_zero]
      have he0_V : ∀ i, e0 * V a i b = 0 := fun i => by
        rw [← (hV_props a i b).2.2.2, ← Matrix.mul_assoc, he0_orth i, zero_mul]
      have hst_Vj : ∀ i j, i ≠ j → star (V a i b) * V a j b = 0 := fun i j hij => by
        rw [← hst_r i, ← (hV_props a j b).2.2.2, Matrix.mul_assoc (star (V a i b)),
          ← Matrix.mul_assoc (e i) (e j), he_orth i j hij, zero_mul, mul_zero]
      change star U * U = 1
      rw [hstU, add_mul, mul_add e0, he0.2, Finset.mul_sum, Finset.sum_eq_zero fun i _ => he0_V i, add_zero,
        Finset.sum_mul]
      have hterm : ∀ i, star (V a i b) * U = e i := fun i => by
        dsimp only [U]; rw [mul_add, hst_e0 i, zero_add, Finset.mul_sum, Finset.sum_eq_single i]
        · exact (hV_props a i b).1
        · intro j _ hji; exact hst_Vj i j (Ne.symm hji)
        · intro hi; exact (hi (Finset.mem_univ _)).elim
      rw [Finset.sum_congr rfl fun i _ => hterm i]; dsimp only [e0]; abel
    exact ⟨⟨U, hU_mem⟩, rfl⟩
  choose v hv_eq using hv_ex
  have hv_ei : ∀ b a i, (v b a : Matrix (Fin d) (Fin d) ℂ) * e i = V a i b ∧
      e i * (v b a : Matrix (Fin d) (Fin d) ℂ) = V a i b := fun b a i => by
    rw [hv_eq b a]
    refine ⟨?_, ?_⟩
    · rw [add_mul, he0_orth i, zero_add, Finset.sum_mul, Finset.sum_eq_single i]
      · exact (hV_props a i b).2.2.1
      · intro j _ hji
        rw [← (hV_props a j b).2.2.1, Matrix.mul_assoc, he_orth j i hji, mul_zero]
      · intro hi; exact (hi (Finset.mem_univ _)).elim
    · rw [mul_add, hei_e0 i, zero_add, Finset.mul_sum, Finset.sum_eq_single i]
      · exact (hV_props a i b).2.2.2
      · intro j _ hji
        rw [← (hV_props a j b).2.2.2, ← Matrix.mul_assoc, he_orth i j (Ne.symm hji), zero_mul]
      · intro hi; exact (hi (Finset.mem_univ _)).elim
  have hv_e0 : ∀ b a, (v b a : Matrix (Fin d) (Fin d) ℂ) * e0 = e0 := fun b a => by
    rw [hv_eq b a, add_mul, he0.2, Finset.sum_mul, Finset.sum_eq_zero, add_zero]
    intro i _; rw [← (hV_props a i b).2.2.1, Matrix.mul_assoc, hei_e0 i, mul_zero]
  -- Trace bound on e0
  have he0_tr : (e0.trace).re / (d : ℝ) ≤ (P0.trace).re / (d : ℝ) + 16 * (∑ i, ξ i) / κ' := by
    have htr_eq : ntrace e0 = ntrace P0 + ∑ i : Fin m, ntrace (P i - e i) := by
      dsimp only [ntrace]; rw [he0_split, Matrix.trace_add, Complex.add_re, Matrix.trace_sum, Complex.re_sum,
        add_div, Finset.sum_div]
    have hsum_le : ∑ i : Fin m, ntrace (P i - e i) ≤ 16 * (∑ i, ξ i) / κ' := by
      calc ∑ i : Fin m, ntrace (P i - e i) ≤ ∑ i : Fin m, 16 * ξ i / κ' := Finset.sum_le_sum fun i _ => he_tr i
        _ = 16 * (∑ i, ξ i) / κ' := by rw [← Finset.sum_div, ← Finset.mul_sum]
    dsimp only [ntrace] at htr_eq hsum_le; simp only [Fintype.card_fin] at htr_eq hsum_le
    linarith
  -- Energy of e0 equals sum of energies of e i
  have hEe0 : ∀ a : ι, ss ((w a : Matrix (Fin d) (Fin d) ℂ) * e0 - e0 * (w a : Matrix (Fin d) (Fin d) ℂ)) =
      ∑ i : Fin m, ss ((w a : Matrix (Fin d) (Fin d) ℂ) * e i - e i * (w a : Matrix (Fin d) (Fin d) ℂ)) := fun a => by
    let W := (w a : Matrix (Fin d) (Fin d) ℂ)
    have hcomm_e0 : W * e0 - e0 * W = -(∑ i : Fin m, (W * e i - e i * W)) := by
      dsimp only [e0]; rw [mul_sub, sub_mul, mul_one, one_mul, Finset.mul_sum, Finset.sum_mul,
        Finset.sum_sub_distrib]; abel
    have hblock : ∀ i, P i * (W * e i - e i * W) * P i = W * e i - e i * W := fun i => by
      have hPe : P i * e i = e i := proj_le_symm (he i) (hP' i) (heP i)
      rw [mul_sub, sub_mul, ← Matrix.mul_assoc (P i) W (e i), ← hwP a i, Matrix.mul_assoc W (P i) (e i), hPe,
        Matrix.mul_assoc W (e i) (P i), heP i, ← Matrix.mul_assoc (P i) (e i) W, hPe,
        Matrix.mul_assoc (e i) W (P i), hwP a i, ← Matrix.mul_assoc (e i) (P i) W, heP i]
    have horth_sum : ∀ s : Finset (Fin m),
        ss (∑ i ∈ s, (W * e i - e i * W)) = ∑ i ∈ s, ss (W * e i - e i * W) := fun s => by
      induction s using Finset.induction_on with
      | empty => simp [ss_zero]
      | insert i t hi ih =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi, ss_add_eq', ih]
        have h0 : ((W * e i - e i * W)ᴴ * ∑ j ∈ t, (W * e j - e j * W)).trace = 0 := by
          rw [Finset.mul_sum, Matrix.trace_sum]
          refine Finset.sum_eq_zero fun j hj => ?_
          have hij : i ≠ j := fun h => hi (h ▸ hj)
          rw [← hblock i, ← hblock j, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, (hP' i).conjTranspose_eq]
          have hprod : P i * ((W * e i - e i * W)ᴴ * P i) * (P j * (W * e j - e j * W) * P j) =
              P i * (W * e i - e i * W)ᴴ * (P i * P j) * (W * e j - e j * W) * P j := by simp only [Matrix.mul_assoc]
          rw [hprod, hPP i j hij]; simp
        rw [h0, Complex.zero_re, mul_zero, add_zero]
    rw [hcomm_e0, ss_neg, horth_sum]
  -- Edit distance bound for v b a - w a
  have hdist_tot : (∑ b : Bool, ∑ a : ι, q ((v b a : Matrix (Fin d) (Fin d) ℂ) - (w a : Matrix (Fin d) (Fin d) ℂ))) ≤
      2 * (Fintype.card ι : ℝ) * (∑ i, ξ i) + 8 * (Fintype.card ι : ℝ) * ((e0.trace).re / (d : ℝ)) := by
    have hterm : ∀ b a, ss ((v b a : Matrix (Fin d) (Fin d) ℂ) - (w a : Matrix (Fin d) (Fin d) ℂ)) ≤
        (3 / 2 : ℝ) * (∑ i : Fin m, ss ((w a : Matrix (Fin d) (Fin d) ℂ) * e i - e i * (w a : Matrix (Fin d) (Fin d) ℂ))) +
        4 * (e0.trace).re := fun b a => by
      let W := (w a : Matrix (Fin d) (Fin d) ℂ)
      let C := e0 * W * e0 + ∑ i : Fin m, e i * W * e i
      have hV_sub_W : (v b a : Matrix (Fin d) (Fin d) ℂ) - W =
          (C - W) + (e0 - e0 * W * e0) + ∑ i : Fin m, (V a i b - e i * W * e i) := by
        rw [hv_eq b a]; dsimp only [C]; rw [Finset.sum_sub_distrib]; abel
      -- Orthogonal decomposition of (v b a - W) into off-diagonal (C - W), e0-block, and e i-blocks
      have hCW_e0 : e0 * (C - W) * e0 = 0 := by
        rw [mul_sub e0 C W, sub_mul (e0 * C) (e0 * W) e0]
        dsimp only [C]
        rw [mul_add e0 (e0 * W * e0), add_mul (e0 * (e0 * W * e0)) _ e0,
          ← Matrix.mul_assoc e0 (e0 * W) e0, ← Matrix.mul_assoc e0 e0 W,
          he0.2, Matrix.mul_assoc (e0 * W) e0 e0, he0.2, Finset.mul_sum, Finset.sum_mul,
          Finset.sum_eq_zero (fun i _ => by
            rw [← Matrix.mul_assoc e0 (e i * W) (e i), ← Matrix.mul_assoc e0 (e i) W, he0_orth i, zero_mul, zero_mul, zero_mul]),
          add_zero, sub_self]
      have hCW_ei : ∀ i, e i * (C - W) * e i = 0 := fun i => by
        rw [mul_sub (e i) C W, sub_mul (e i * C) (e i * W) (e i)]
        dsimp only [C]
        rw [mul_add (e i) (e0 * W * e0), add_mul (e i * (e0 * W * e0)) _ (e i)]
        have h0 : e i * (e0 * W * e0) * e i = 0 := by
          rw [← Matrix.mul_assoc (e i) (e0 * W) e0, ← Matrix.mul_assoc (e i) e0 W, hei_e0 i, zero_mul, zero_mul, zero_mul]
        rw [h0, zero_add, Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single i]
        · rw [← Matrix.mul_assoc (e i) (e i * W) (e i), ← Matrix.mul_assoc (e i) (e i) W, (he i).2,
            Matrix.mul_assoc (e i * W) (e i) (e i), (he i).2, sub_self]
        · intro j _ hji
          rw [← Matrix.mul_assoc (e i) (e j * W) (e j), ← Matrix.mul_assoc (e i) (e j) W, he_orth i j (Ne.symm hji),
            zero_mul, zero_mul, zero_mul]
        · intro hi; exact (hi (Finset.mem_univ _)).elim
      have hpyth_CW : ss ((v b a : Matrix (Fin d) (Fin d) ℂ) - W) =
          ss (C - W) + ss (e0 - e0 * W * e0) + ∑ i : Fin m, ss (V a i b - e i * W * e i) := by
        let D0 := e0 - e0 * W * e0
        let Di : Fin m → Matrix (Fin d) (Fin d) ℂ := fun i => V a i b - e i * W * e i
        have hD0_blk : e0 * D0 * e0 = D0 := by
          dsimp only [D0]
          rw [mul_sub e0 e0 (e0 * W * e0), sub_mul (e0 * e0) _ e0, he0.2, he0.2,
            ← Matrix.mul_assoc e0 (e0 * W) e0, ← Matrix.mul_assoc e0 e0 W, he0.2,
            Matrix.mul_assoc (e0 * W) e0 e0, he0.2]
        have hDi_blk : ∀ i, e i * Di i * e i = Di i := fun i => by
          dsimp only [Di]; rw [mul_sub, sub_mul, (hV_props a i b).2.2.2, (hV_props a i b).2.2.1,
            ← Matrix.mul_assoc (e i) (e i * W) (e i), ← Matrix.mul_assoc (e i) (e i) W, (he i).2,
            Matrix.mul_assoc (e i * W) (e i) (e i), (he i).2]
        have hsum_Di : ∀ s : Finset (Fin m), ss (∑ i ∈ s, Di i) = ∑ i ∈ s, ss (Di i) := fun s => by
          induction s using Finset.induction_on with
          | empty => simp [ss_zero]
          | insert i t hi ih =>
            rw [Finset.sum_insert hi, Finset.sum_insert hi, ss_add_eq', ih]
            have h0 : ((Di i)ᴴ * ∑ j ∈ t, Di j).trace = 0 := by
              rw [Finset.mul_sum, Matrix.trace_sum]; refine Finset.sum_eq_zero fun j hj => ?_
              have hij : i ≠ j := fun h => hi (h ▸ hj)
              rw [← hDi_blk i, ← hDi_blk j, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, (he i).conjTranspose_eq]
              have hprod : e i * ((Di i)ᴴ * e i) * (e j * Di j * e j) =
                  e i * (Di i)ᴴ * (e i * e j) * Di j * e j := by simp only [Matrix.mul_assoc]
              rw [hprod, he_orth i j hij]; simp
            rw [h0, Complex.zero_re, mul_zero, add_zero]
        have horth_1 : ((C - W)ᴴ * D0).trace = 0 := by
          have h0 : e0 * (C - W)ᴴ * e0 = 0 := by
            have := congrArg Matrix.conjTranspose hCW_e0
            rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, he0.conjTranspose_eq,
              Matrix.conjTranspose_zero, ← Matrix.mul_assoc] at this
          calc ((C - W)ᴴ * D0).trace = ((C - W)ᴴ * (e0 * D0 * e0)).trace := by rw [hD0_blk]
            _ = (e0 * ((C - W)ᴴ * (e0 * D0))).trace := by
                rw [← Matrix.mul_assoc (C - W)ᴴ (e0 * D0) e0, Matrix.trace_mul_comm _ e0]
            _ = ((e0 * (C - W)ᴴ * e0) * D0).trace := by congr 1; simp only [Matrix.mul_assoc]
            _ = 0 := by rw [h0, zero_mul, Matrix.trace_zero]
        have horth_2 : (((C - W) + D0)ᴴ * ∑ i, Di i).trace = 0 := by
          rw [Finset.mul_sum, Matrix.trace_sum]; refine Finset.sum_eq_zero fun i _ => ?_
          rw [Matrix.conjTranspose_add, add_mul, Matrix.trace_add]
          have hA : ((C - W)ᴴ * Di i).trace = 0 := by
            have h0 : e i * (C - W)ᴴ * e i = 0 := by
              have := congrArg Matrix.conjTranspose (hCW_ei i)
              rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, (he i).conjTranspose_eq,
                Matrix.conjTranspose_zero, ← Matrix.mul_assoc] at this
            calc ((C - W)ᴴ * Di i).trace = ((C - W)ᴴ * (e i * Di i * e i)).trace := by rw [hDi_blk i]
              _ = (e i * ((C - W)ᴴ * (e i * Di i))).trace := by
                  rw [← Matrix.mul_assoc (C - W)ᴴ (e i * Di i) (e i), Matrix.trace_mul_comm _ (e i)]
              _ = ((e i * (C - W)ᴴ * e i) * Di i).trace := by congr 1; simp only [Matrix.mul_assoc]
              _ = 0 := by rw [h0, zero_mul, Matrix.trace_zero]
          have hB : (D0ᴴ * Di i).trace = 0 := by
            rw [← hD0_blk, ← hDi_blk i, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, he0.conjTranspose_eq]
            have hprod : e0 * (D0ᴴ * e0) * (e i * Di i * e i) = e0 * D0ᴴ * (e0 * e i) * Di i * e i := by
              simp only [Matrix.mul_assoc]
            rw [hprod, he0_orth i]; simp
          rw [hA, hB, add_zero]
        rw [hV_sub_W, ss_add_eq', horth_2, Complex.zero_re, mul_zero, add_zero,
          ss_add_eq', horth_1, Complex.zero_re, mul_zero, add_zero, hsum_Di]
      -- Compute ss (C - W) = (1/2) (ss [W, e0] + ∑ i, ss [W, e i])
      have hCW_ss : ss (C - W) = (1 / 2 : ℝ) * (ss (W * e0 - e0 * W) + ∑ i, ss (W * e i - e i * W)) := by
        have he_part : e0 + ∑ i, e i = 1 := by dsimp only [e0]; abel
        have hpyth_W : ss (C - W) = ss ((1 - e0) * W * e0) + ∑ i, ss ((1 - e i) * W * e i) := by
          have hcol : ∀ X : Matrix (Fin d) (Fin d) ℂ, ss X = ss (X * e0) + ∑ i, ss (X * e i) := fun X => by
            have h1 : X * Xᴴ = (X * e0) * (X * e0)ᴴ + ∑ i, (X * e i) * (X * e i)ᴴ := by
              have hs : X * (e0 + ∑ i, e i) * Xᴴ = X * e0 * Xᴴ + ∑ i, X * e i * Xᴴ := by
                rw [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
              rw [he_part, mul_one] at hs; rw [hs]; congr 1
              · rw [Matrix.conjTranspose_mul, he0.conjTranspose_eq, ← Matrix.mul_assoc (X * e0) e0,
                  Matrix.mul_assoc X e0 e0, he0.2]
              · refine Finset.sum_congr rfl fun i _ => ?_
                rw [Matrix.conjTranspose_mul, (he i).conjTranspose_eq, ← Matrix.mul_assoc (X * e i) (e i),
                  Matrix.mul_assoc X (e i) (e i), (he i).2]
            have htr := congrArg (fun M => (M.trace).re) h1
            have hss_tr : ∀ Y : Matrix (Fin d) (Fin d) ℂ, ((Y * Yᴴ).trace).re = ss Y := fun Y => by
              rw [Matrix.trace_mul_comm, re_trace_conjTranspose_mul_self]
            rw [hss_tr, Matrix.trace_add, Complex.add_re, hss_tr, Matrix.trace_sum, Complex.re_sum] at htr
            rw [htr]; congr 1; exact Finset.sum_congr rfl fun i _ => hss_tr _
          rw [hcol (C - W)]
          have h0 : (C - W) * e0 = -((1 - e0) * W * e0) := by
            rw [sub_mul C W e0]; dsimp only [C]
            rw [add_mul (e0 * W * e0) _ e0, Matrix.mul_assoc (e0 * W) e0 e0, he0.2, Finset.sum_mul,
              Finset.sum_eq_zero (fun i _ => by rw [Matrix.mul_assoc (e i * W) (e i) e0, hei_e0 i, mul_zero]),
              add_zero, sub_mul 1 e0 W, one_mul, sub_mul W (e0 * W) e0]; abel
          have hi : ∀ i, (C - W) * e i = -((1 - e i) * W * e i) := fun i => by
            dsimp only [C]; rw [sub_mul, add_mul, Matrix.mul_assoc (e0 * W) e0 (e i), he0_orth i, mul_zero,
              zero_add, Finset.sum_mul, Finset.sum_eq_single i]
            · rw [Matrix.mul_assoc (e i * W) (e i) (e i), (he i).2, sub_mul, one_mul, sub_mul]; abel
            · intro j _ hji; rw [Matrix.mul_assoc (e j * W) (e j) (e i), he_orth j i hji, mul_zero]
            · intro h; exact (h (Finset.mem_univ _)).elim
          rw [h0, ss_neg]; congr 1; refine Finset.sum_congr rfl fun i _ => ?_; rw [hi i, ss_neg]
        rw [hpyth_W]
        have h0_eq : ss ((1 - e0) * W * e0) = (1 / 2 : ℝ) * ss (W * e0 - e0 * W) := by
          obtain ⟨h1, h2, _⟩ := proj_unitary_offdiag_eq he0 (w a).2; linarith
        have hi_eq : ∀ i, ss ((1 - e i) * W * e i) = (1 / 2 : ℝ) * ss (W * e i - e i * W) := fun i => by
          obtain ⟨h1, h2, _⟩ := proj_unitary_offdiag_eq (he i) (w a).2; linarith
        rw [h0_eq, Finset.sum_congr rfl fun i _ => hi_eq i, ← Finset.mul_sum]; ring
      have he0_bd : ss (e0 - e0 * W * e0) ≤ 4 * (e0.trace).re := by
        have h1 := ss_sub_le' e0 (e0 * W * e0)
        have h2 : ss (e0 * W * e0) ≤ ss e0 := by
          obtain ⟨_, _, h3⟩ := proj_unitary_offdiag_eq he0 (w a).2
          have := ss_nonneg ((1 - e0) * W * e0); linarith
        rw [he0.ss_eq_re_trace] at h1 h2; linarith
      have hVi_sum : ∑ i, ss (V a i b - e i * W * e i) = (1 / 2 : ℝ) * ∑ i, ss (W * e i - e i * W) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => hV_dist a i b
      rw [hpyth_CW, hCW_ss, hVi_sum, hEe0 a]
      dsimp only [W]; linarith
    have hsum_a : ∀ b : Bool, ∑ a : ι, q ((v b a : Matrix (Fin d) (Fin d) ℂ) - (w a : Matrix (Fin d) (Fin d) ℂ)) ≤
        (Fintype.card ι : ℝ) * (∑ i, ξ i) + 4 * (Fintype.card ι : ℝ) * ((e0.trace).re / (d : ℝ)) := fun b => by
      have h1 : ∑ a : ι, q ((v b a : Matrix (Fin d) (Fin d) ℂ) - (w a : Matrix (Fin d) (Fin d) ℂ)) ≤
          (3 / 2 : ℝ) * (∑ a : ι, ∑ i : Fin m, ss ((w a : Matrix (Fin d) (Fin d) ℂ) * e i - e i * (w a : Matrix (Fin d) (Fin d) ℂ)) / (d : ℝ)) +
          4 * (Fintype.card ι : ℝ) * ((e0.trace).re / (d : ℝ)) := by
        calc ∑ a : ι, q ((v b a : Matrix (Fin d) (Fin d) ℂ) - (w a : Matrix (Fin d) (Fin d) ℂ))
            ≤ ∑ a : ι, ((3 / 2 : ℝ) * (∑ i : Fin m, ss ((w a : Matrix (Fin d) (Fin d) ℂ) * e i - e i * (w a : Matrix (Fin d) (Fin d) ℂ)) / (d : ℝ)) +
                4 * ((e0.trace).re / (d : ℝ))) := by
              refine Finset.sum_le_sum fun a _ => ?_
              dsimp only [q]
              have hdiv := div_le_div_of_nonneg_right (hterm b a) hd'.le
              rwa [add_div, mul_div_assoc, Finset.sum_div, mul_div_assoc] at hdiv
          _ = _ := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      have h2 : (∑ a : ι, ∑ i : Fin m, ss ((w a : Matrix (Fin d) (Fin d) ℂ) * e i - e i * (w a : Matrix (Fin d) (Fin d) ℂ)) / (d : ℝ)) =
          4 * (Fintype.card ι : ℝ) * ∑ i : Fin m, energy (fun a => (w a : Matrix (Fin d) (Fin d) ℂ)) (e i) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [energy]; simp only [Fintype.card_fin]
        rw [← Finset.sum_div]; field_simp [hι'.ne', hd'.ne']
      have h3 : ∑ i : Fin m, energy (fun a => (w a : Matrix (Fin d) (Fin d) ℂ)) (e i) ≤ (∑ i, ξ i) / 8 := by
        rw [Finset.sum_div]; exact Finset.sum_le_sum fun i _ => he_E i
      have h4 : (3 / 2 : ℝ) * (4 * (Fintype.card ι : ℝ) * ((∑ i, ξ i) / 8)) ≤ (Fintype.card ι : ℝ) * (∑ i, ξ i) := by
        have hξs : 0 ≤ ∑ i, ξ i := Finset.sum_nonneg fun i _ => hξ_nn i
        nlinarith
      have h5 : (3 / 2 : ℝ) * (4 * (Fintype.card ι : ℝ) * ∑ i : Fin m, energy (fun a => (w a : Matrix (Fin d) (Fin d) ℂ)) (e i)) ≤
          (3 / 2 : ℝ) * (4 * (Fintype.card ι : ℝ) * ((∑ i, ξ i) / 8)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (by positivity)) (by norm_num)
      linarith
    rw [Fintype.sum_bool]
    linarith [hsum_a true, hsum_a false]
  -- Scalar gap via quantum_cheeger_corner
  refine ⟨e, v, fun i => ⟨(he i).1, (he i).2, heP i⟩,
    fun b a i => by rw [(hv_ei b a i).1, (hv_ei b a i).2],
    hv_e0, he0_tr, hdist_tot, ?_⟩
  intro i hei_ne x hx
  have hcheeg : ∀ r : Matrix (Fin d) (Fin d) ℂ, (hr : IsProj r) → r * e i = r →
      2 * projRank r hr ≤ projRank (e i) (he i) →
      (κ' / 8) * ntrace r ≤ (1 / (4 * (Fintype.card ι : ℝ) * (Fintype.card (Fin d) : ℝ))) *
        ∑ b : Bool, ∑ a : ι, ss ((v b a : Matrix (Fin d) (Fin d) ℂ) * r - r * (v b a : Matrix (Fin d) (Fin d) ℂ)) := by
    intro r hr hre hhalf_rk
    have hhalf_tr : 2 * (r.trace).re ≤ ((e i).trace).re := by
      rw [← projRank_cast hr, ← projRank_cast (he i)]; exact_mod_cast hhalf_rk
    have her : e i * r = r := proj_le_symm hr (he i) hre
    have hlow := he_exp i r hr hre hhalf_tr
    have hpair : ∀ a : ι,
        2 * ss ((e i * (w a : Matrix (Fin d) (Fin d) ℂ) * e i) * r - r * (e i * (w a : Matrix (Fin d) (Fin d) ℂ) * e i)) ≤
        ss ((v true a : Matrix (Fin d) (Fin d) ℂ) * r - r * (v true a : Matrix (Fin d) (Fin d) ℂ)) +
        ss ((v false a : Matrix (Fin d) (Fin d) ℂ) * r - r * (v false a : Matrix (Fin d) (Fin d) ℂ)) := fun a => by
      have hcomm_b : ∀ b : Bool, (v b a : Matrix (Fin d) (Fin d) ℂ) * r - r * (v b a : Matrix (Fin d) (Fin d) ℂ) =
          V a i b * r - r * V a i b := fun b => by
        calc (v b a : Matrix (Fin d) (Fin d) ℂ) * r - r * (v b a : Matrix (Fin d) (Fin d) ℂ)
            = ((v b a : Matrix (Fin d) (Fin d) ℂ) * e i) * r - r * (e i * (v b a : Matrix (Fin d) (Fin d) ℂ)) := by
                rw [Matrix.mul_assoc, her, ← Matrix.mul_assoc, hre]
          _ = V a i b * r - r * V a i b := by rw [(hv_ei b a i).1, (hv_ei b a i).2]
      rw [hcomm_b true, hcomm_b false]
      have hsum_c : (V a i true * r - r * V a i true) + (V a i false * r - r * V a i false) =
          (2 : ℂ) • ((e i * (w a : Matrix (Fin d) (Fin d) ℂ) * e i) * r -
            r * (e i * (w a : Matrix (Fin d) (Fin d) ℂ) * e i)) := by
        have h1 : (V a i true + V a i false) * r - r * (V a i true + V a i false) =
            (V a i true * r - r * V a i true) + (V a i false * r - r * V a i false) := by
          rw [add_mul, mul_add]; abel
        rw [← h1, hV_avg a i, Matrix.smul_mul, Matrix.mul_smul, smul_sub]
      have hle := ss_add_le' (V a i true * r - r * V a i true) (V a i false * r - r * V a i false)
      rw [hsum_c, ss_smul, Complex.norm_ofNat] at hle
      linarith
    have hsum_pair : 2 * ∑ a : ι, ss ((e i * (w a : Matrix (Fin d) (Fin d) ℂ) * e i) * r -
          r * (e i * (w a : Matrix (Fin d) (Fin d) ℂ) * e i)) ≤
        ∑ b : Bool, ∑ a : ι, ss ((v b a : Matrix (Fin d) (Fin d) ℂ) * r - r * (v b a : Matrix (Fin d) (Fin d) ℂ)) := by
      rw [Fintype.sum_bool, ← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_le_sum fun a _ => hpair a
    simp only [Fintype.card_fin]
    have hmul := mul_le_mul_of_nonneg_left hsum_pair (by positivity : (0 : ℝ) ≤ 1 / (4 * (Fintype.card ι : ℝ) * (d : ℝ)))
    linarith
  have hqc := quantum_cheeger_corner (he i) hei_ne
    (fun b a => (v b a).2)
    (fun b a => by rw [(hv_ei b a i).1, (hv_ei b a i).2])
    (by positivity : (0 : ℝ) ≤ κ' / 8) hcheeg x hx
  simp only [Fintype.card_fin] at hqc
  have hR_eq : (1 / (8 * (Fintype.card ι : ℝ))) *
      ∑ b : Bool, ∑ a : ι, q ((v b a : Matrix (Fin d) (Fin d) ℂ) * x - x * (v b a : Matrix (Fin d) (Fin d) ℂ)) =
      (1 / 2) * ((1 / (4 * (Fintype.card ι : ℝ) * (d : ℝ))) *
        ∑ b : Bool, ∑ a : ι, ss ((v b a : Matrix (Fin d) (Fin d) ℂ) * x - x * (v b a : Matrix (Fin d) (Fin d) ℂ))) := by
    dsimp only [q, ss]
    have h1 : ∑ b : Bool, ∑ a : ι, (∑ r1, ∑ c1, ‖((v b a : Matrix (Fin d) (Fin d) ℂ) * x - x * (v b a : Matrix (Fin d) (Fin d) ℂ)) r1 c1‖ ^ 2) / (d : ℝ) =
        (∑ b : Bool, ∑ a : ι, ∑ r1, ∑ c1, ‖((v b a : Matrix (Fin d) (Fin d) ℂ) * x - x * (v b a : Matrix (Fin d) (Fin d) ℂ)) r1 c1‖ ^ 2) / (d : ℝ) := by
      simp_rw [← Finset.sum_div]
    rw [h1]; field_simp [hι'.ne', hd'.ne']; ring
  dsimp only [q]
  rw [hR_eq]
  have hhalf := mul_le_mul_of_nonneg_left hqc (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hL_eq : (1 / 2 : ℝ) * (((κ' / 8) ^ 2 / 2) * (ss (x - (x.trace / (e i).trace) • e i) / (d : ℝ))) =
      (κ' ^ 2 / 256) * ((∑ r1, ∑ c1, ‖(x - (x.trace / (e i).trace) • e i) r1 c1‖ ^ 2) / (d : ℝ)) := by
    dsimp only [ss]; ring
  linarith

end OMA.Proof_Green100_H3_R1_H1

theorem OMA.solution : OMA.R_Green100_green_100_parts_ii_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H4 := OMA.Proof_Green100_H3_R1_H1.proof_H4
