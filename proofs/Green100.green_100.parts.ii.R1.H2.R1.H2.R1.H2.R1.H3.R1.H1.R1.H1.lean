import OMAReductions.R_Green100_green_100_parts_ii_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
import Mathlib
-- Green100.green_100.parts.ii.R1.H2.R1.H2.R1.H2.R1.H3.R1.H1.R1.H1: shorter proof (unused auxiliary lemmas removed)
-- Credit: @yongukpark

/-!
Proof of step H1 (Alekseev-Liu-Thom Proposition 3.2, uniform repair of almost invariant projections).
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

lemma sqrt_ss_sub_le' {α β : Type*} [Fintype α] [Fintype β] (A B : Matrix α β ℂ) :
    Real.sqrt (ss (A - B)) ≤ Real.sqrt (ss A) + Real.sqrt (ss B) := by
  rw [sub_eq_add_neg, ← ss_neg B]
  exact sqrt_ss_add_le' A (-B)

def OpBound {α β : Type*} [Fintype α] [Fintype β] (M : Matrix α β ℂ) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ v : β → ℂ, ∑ i, ‖(M.mulVec v) i‖ ^ 2 ≤ C ^ 2 * ∑ j, ‖v j‖ ^ 2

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

lemma opBound_iff_toEuclideanCLM {k : ℕ} (M : Matrix (Fin k) (Fin k) ℂ) {C : ℝ} (hC : 0 ≤ C) :
    OpBound M C ↔ ‖Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℂ) M‖ ≤ C := by
  constructor
  · intro h
    refine ContinuousLinearMap.opNorm_le_bound _ hC fun v => ?_
    have h1 := h.2 (fun i => v i)
    have h2 : ‖Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℂ) M v‖ ^ 2 ≤ (C * ‖v‖) ^ 2 := by
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact h1
    have hCnn : 0 ≤ C * ‖v‖ := mul_nonneg hC (norm_nonneg v)
    nlinarith [norm_nonneg (Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℂ) M v)]
  · intro h
    refine ⟨hC, fun v => ?_⟩
    let ev : EuclideanSpace ℂ (Fin k) := WithLp.toLp 2 v
    have h1 := (Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℂ) M).le_opNorm ev
    have h2 : ‖Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℂ) M ev‖ ≤ C * ‖ev‖ :=
      h1.trans (mul_le_mul_of_nonneg_right h (norm_nonneg ev))
    have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h3
    exact h3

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

lemma proj_dist_sq {α : Type*} [Fintype α] [DecidableEq α] {P Q : Matrix α α ℂ}
    (hP : IsProj P) (hQ : IsProj Q) :
    ss (P - Q) = (P.trace).re + (Q.trace).re - 2 * ((P * Q).trace).re := by
  rw [ss_sub_eq', hP.ss_eq_re_trace, hQ.ss_eq_re_trace, hP.conjTranspose_eq]; ring

lemma proj_trace_mul_le_left {α : Type*} [Fintype α] [DecidableEq α] {P Q : Matrix α α ℂ}
    (hP : IsProj P) (hQ : IsProj Q) : ((P * Q).trace).re ≤ (P.trace).re := by
  have h := posSemidef_trace_mul_nonneg hP.posSemidef hQ.one_sub.posSemidef
  rw [mul_sub, mul_one, Matrix.trace_sub, Complex.sub_re] at h
  linarith

lemma proj_trace_mul_le_right {α : Type*} [Fintype α] [DecidableEq α] {P Q : Matrix α α ℂ}
    (hP : IsProj P) (hQ : IsProj Q) : ((P * Q).trace).re ≤ (Q.trace).re := by
  rw [Matrix.trace_mul_comm]
  exact proj_trace_mul_le_left hQ hP

lemma proj_abs_trace_sub_le_dist_sq {α : Type*} [Fintype α] [DecidableEq α] {P Q : Matrix α α ℂ}
    (hP : IsProj P) (hQ : IsProj Q) :
    |(P.trace).re - (Q.trace).re| ≤ ss (P - Q) := by
  rw [proj_dist_sq hP hQ, abs_le]
  constructor <;> linarith [proj_trace_mul_le_left hP hQ, proj_trace_mul_le_right hP hQ]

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

/-- Helper: `finrank (range (mulVecLin R)) = projRank R` for any projection `R`. -/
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

/-- Join of two projections `P ∨ Q` via support of `P + Q`, with `tr(P ∨ Q) ≤ tr(P) + tr(Q)`. -/
lemma proj_join_exists {α : Type*} [Fintype α] [DecidableEq α] {P Q : Matrix α α ℂ}
    (hP : IsProj P) (hQ : IsProj Q) :
    ∃ J : Matrix α α ℂ, IsProj J ∧ P * J = P ∧ Q * J = Q ∧
      (J.trace).re ≤ (P.trace).re + (Q.trace).re := by
  let S := P + Q
  have hS_psd : S.PosSemidef := hP.posSemidef.add hQ.posSemidef
  have hS : S.IsHermitian := hS_psd.isHermitian
  have hSeig : ∀ i, 0 ≤ hS.eigenvalues i :=
    hS.posSemidef_iff_eigenvalues_nonneg.1 hS_psd
  let J := hermFn S hS (fun t => if 0 < t then 1 else 0)
  have hJ : IsProj J := IsProj.hermFn_indicator S hS (fun t => 0 < t)
  have hSJ : S * (1 - J) = 0 := by
    have h1 : 1 - J = hermFn S hS (fun t => if 0 < t then 0 else 1) := by
      dsimp only [J]
      rw [← hermFn_one S hS, hermFn_sub]
      refine hermFn_congr S hS fun i => by split_ifs <;> ring
    rw [h1]
    conv_lhs => arg 1; rw [← hermFn_id S hS]
    rw [hermFn_mul]
    have hz : hermFn S hS (fun t => id t * if 0 < t then 0 else 1) = hermFn S hS (fun _ => 0) := by
      refine hermFn_congr S hS fun i => ?_
      split_ifs with hi
      · simp
      · have h0 : hS.eigenvalues i = 0 := le_antisymm (not_lt.1 hi) (hSeig i)
        simp [h0]
    rw [hz, hermFn_const]; simp
  have hsum0 : ((P * (1 - J)).trace).re + ((Q * (1 - J)).trace).re = 0 := by
    rw [← Complex.add_re, ← Matrix.trace_add, ← add_mul, hSJ, Matrix.trace_zero, Complex.zero_re]
  have hP0 : ((P * (1 - J)).trace).re = 0 := by
    have h1 := posSemidef_trace_mul_nonneg hP.posSemidef hJ.one_sub.posSemidef
    have h2 := posSemidef_trace_mul_nonneg hQ.posSemidef hJ.one_sub.posSemidef
    linarith
  have hQ0 : ((Q * (1 - J)).trace).re = 0 := by
    have h1 := posSemidef_trace_mul_nonneg hP.posSemidef hJ.one_sub.posSemidef
    have h2 := posSemidef_trace_mul_nonneg hQ.posSemidef hJ.one_sub.posSemidef
    linarith
  have hle_of : ∀ {R : Matrix α α ℂ}, IsProj R → ((R * (1 - J)).trace).re = 0 → R * J = R := by
    intro R hR htr
    have hss : ss ((1 - J) * R) = 0 := by
      rw [← re_trace_conjTranspose_mul_self, Matrix.conjTranspose_mul, hR.conjTranspose_eq,
        hJ.one_sub.conjTranspose_eq, Matrix.mul_assoc, ← Matrix.mul_assoc (1 - J) (1 - J),
        hJ.one_sub.2, ← Matrix.mul_assoc, Matrix.trace_mul_comm (R * (1 - J)) R, ← Matrix.mul_assoc,
        hR.2, htr]
    have h0 : (1 - J) * R = 0 := (ss_eq_zero_iff _).1 hss
    rw [sub_mul, one_mul, sub_eq_zero] at h0
    have := congrArg star h0.symm; rwa [star_mul, hR.1, hJ.1] at this
  have htr_le : (J.trace).re ≤ (P.trace).re + (Q.trace).re := by
    let fP : (α → ℂ) →ₗ[ℂ] (α → ℂ) := Matrix.mulVecLin P
    let fQ : (α → ℂ) →ₗ[ℂ] (α → ℂ) := Matrix.mulVecLin Q
    let fJ : (α → ℂ) →ₗ[ℂ] (α → ℂ) := Matrix.mulVecLin J
    have hsub_ran : LinearMap.range fJ ≤ LinearMap.range fP ⊔ LinearMap.range fQ := by
      rintro _ ⟨v, rfl⟩
      let Sinv := hermFn S hS (fun t => if 0 < t then t⁻¹ else 0)
      have hJeq : J = S * Sinv := by
        dsimp only [J, Sinv]
        conv_rhs => arg 1; rw [← hermFn_id S hS]
        rw [hermFn_mul]
        refine hermFn_congr S hS fun i => ?_
        split_ifs with hi
        · exact (mul_inv_cancel₀ (ne_of_gt hi)).symm
        · simp
      have h1 : fJ v = fP (Sinv.mulVec v) + fQ (Sinv.mulVec v) := by
        change J.mulVec v = P.mulVec (Sinv.mulVec v) + Q.mulVec (Sinv.mulVec v)
        rw [hJeq, ← Matrix.add_mulVec, Matrix.mulVec_mulVec]
      rw [h1]
      exact Submodule.add_mem_sup (LinearMap.mem_range_self fP _) (LinearMap.mem_range_self fQ _)
    have hsup_le : Module.finrank ℂ (↑(LinearMap.range fP ⊔ LinearMap.range fQ) : Type _) ≤
        Module.finrank ℂ (LinearMap.range fP) + Module.finrank ℂ (LinearMap.range fQ) := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range fP) (LinearMap.range fQ)
      omega
    have hfr : projRank J hJ ≤ projRank P hP + projRank Q hQ := by
      rw [← proj_finrank_range hJ, ← proj_finrank_range hP, ← proj_finrank_range hQ]
      exact (Submodule.finrank_mono hsub_ran).trans hsup_le
    have hfr' : (projRank J hJ : ℝ) ≤ (projRank P hP : ℝ) + (projRank Q hQ : ℝ) := by
      exact_mod_cast hfr
    rwa [projRank_cast hJ, projRank_cast hP, projRank_cast hQ] at hfr'
  exact ⟨J, hJ, hle_of hP hP0, hle_of hQ hQ0, htr_le⟩

/- Positive-part trace subadditivity -/

noncomputable def energy {α ι : Type*} [Fintype α] [Fintype ι]
    (u : ι → Matrix α α ℂ) (x : Matrix α α ℂ) : ℝ :=
  (1 / (4 * (Fintype.card ι : ℝ) * (Fintype.card α : ℝ))) *
    ∑ a : ι, ss (u a * x - x * u a)

noncomputable def interDefect {α β ι : Type*} [Fintype α] [Fintype β] [Fintype ι]
    (u : ι → Matrix α α ℂ) (v : ι → Matrix β β ℂ) (Y : Matrix β α ℂ) : ℝ :=
  (1 / (4 * (Fintype.card ι : ℝ) * (Fintype.card α : ℝ))) *
    ∑ a : ι, ss (v a * Y - Y * u a)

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

/-- Lemma 2.3 (second part): joint spectral coarea on `[a, b] ⊆ (0, 1]` for a family of positive contractions. -/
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

/- ### Section 3: Proof of H1 (Alekseev-Liu-Thom Theorem 2.4, `pre:repair`) -/

lemma rademacher_avg_ss {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ}
    (M : Fin m → Matrix α α ℂ) :
    (∑ ε : Fin m → Bool, ss (∑ i : Fin m, (if ε i then (1 : ℂ) else -1) • M i)) =
      (2 ^ m : ℝ) * ∑ i : Fin m, ss (M i) := by
  let sgn : Bool → ℂ := fun b => if b then 1 else -1
  have hsgn_conj : ∀ b, star (sgn b) = sgn b := fun b => by cases b <;> simp [sgn]
  have hsgn_sq : ∀ b, sgn b * sgn b = 1 := fun b => by cases b <;> simp [sgn]
  have hexp : ∀ ε : Fin m → Bool,
      ss (∑ i : Fin m, sgn (ε i) • M i) =
      ∑ i : Fin m, ∑ j : Fin m, ((sgn (ε i) * sgn (ε j) * ((M i)ᴴ * M j).trace).re) := fun ε => by
    rw [← re_trace_conjTranspose_mul_self, Matrix.conjTranspose_sum, Finset.sum_mul,
      Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.conjTranspose_smul, hsgn_conj, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.trace_smul, smul_eq_mul]
  rw [Finset.sum_congr rfl fun ε _ => hexp ε, Finset.sum_comm]
  have hinner : ∀ i : Fin m,
      ∑ ε : Fin m → Bool, ∑ j : Fin m, ((sgn (ε i) * sgn (ε j) * ((M i)ᴴ * M j).trace).re) =
      (2 ^ m : ℝ) * ss (M i) := fun i => by
    rw [Finset.sum_comm, Finset.sum_eq_single i]
    · have hterm : ∀ ε : Fin m → Bool,
          ((sgn (ε i) * sgn (ε i) * ((M i)ᴴ * M i).trace).re) = ss (M i) := fun ε => by
        rw [hsgn_sq, one_mul, re_trace_conjTranspose_mul_self]
      rw [Finset.sum_congr rfl fun ε _ => hterm ε, Finset.sum_const, Finset.card_univ,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    · intro j _ hji
      let flip : (Fin m → Bool) ≃ (Fin m → Bool) :=
        { toFun := fun ε => Function.update ε i (!(ε i))
          invFun := fun ε => Function.update ε i (!(ε i))
          left_inv := fun ε => by ext k; by_cases hk : k = i <;> simp [hk]
          right_inv := fun ε => by ext k; by_cases hk : k = i <;> simp [hk] }
      have hneg : ∀ ε : Fin m → Bool,
          ((sgn (flip ε i) * sgn (flip ε j) * ((M i)ᴴ * M j).trace).re) =
          -((sgn (ε i) * sgn (ε j) * ((M i)ᴴ * M j).trace).re) := fun ε => by
        have h1 : sgn (flip ε i) = -sgn (ε i) := by
          simp only [flip, Equiv.coe_fn_mk, Function.update_self]; cases ε i <;> simp [sgn]
        have h2 : flip ε j = ε j := by
          simp only [flip, Equiv.coe_fn_mk]; exact Function.update_of_ne hji _ _
        rw [h1, h2, neg_mul, neg_mul, Complex.neg_re]
      have hsum_eq := Fintype.sum_equiv flip
        (fun ε => ((sgn (ε i) * sgn (ε j) * ((M i)ᴴ * M j).trace).re))
        (fun ε => ((sgn (flip ε i) * sgn (flip ε j) * ((M i)ᴴ * M j).trace).re))
        (fun ε => by have hfl : flip (flip ε) = ε := flip.left_inv ε; rw [hfl])
      rw [Finset.sum_congr rfl fun ε _ => hneg ε, Finset.sum_neg_distrib] at hsum_eq
      linarith
    · intro hi; exact (hi (Finset.mem_univ _)).elim
  rw [Finset.sum_congr rfl fun i _ => hinner i, ← Finset.mul_sum]

lemma rademacher_sum_contraction {d m : ℕ} {p : Fin m → Matrix (Fin d) (Fin d) ℂ}
    (hp : ∀ i, IsProj (p i)) (horth : ∀ i j, i ≠ j → p i * p j = 0)
    (ε : Fin m → Bool) :
    ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)
      (∑ i : Fin m, (if ε i then (1 : ℂ) else -1) • p i)‖ ≤ 1 := by
  let sgn : Bool → ℂ := fun b => if b then 1 else -1
  let X := ∑ i : Fin m, sgn (ε i) • p i
  have hXX : Xᴴ * X = ∑ i : Fin m, p i := by
    dsimp only [X]
    rw [Matrix.conjTranspose_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · rw [Matrix.conjTranspose_smul, (hp i).conjTranspose_eq, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, (hp i).2]
      have h1 : star (sgn (ε i)) * sgn (ε i) = 1 := by cases ε i <;> simp [sgn]
      rw [h1, one_smul]
    · intro j _ hji
      rw [Matrix.conjTranspose_smul, (hp i).conjTranspose_eq, Matrix.smul_mul, Matrix.mul_smul,
        horth i j (Ne.symm hji), smul_zero, smul_zero]
    · intro hi; exact (hi (Finset.mem_univ _)).elim
  have hsum_proj : IsProj (∑ i : Fin m, p i) :=
    proj_finset_sum Finset.univ p (fun i _ => hp i) (fun i _ j _ hij => horth i j hij)
  have hOp : OpBound X 1 := opBound_of_conjTranspose_mul_le (by norm_num) (by
    rw [hXX]; simpa using hsum_proj.one_sub.posSemidef)
  exact (opBound_iff_toEuclideanCLM X (by norm_num)).1 hOp

lemma max_orth_bad_family {d : ℕ} (Bad : Matrix (Fin d) (Fin d) ℂ → Prop)
    (hBad : ∀ p, Bad p → IsProj p ∧ p ≠ 0) :
    ∃ (m : ℕ) (p : Fin m → Matrix (Fin d) (Fin d) ℂ),
      (∀ i, Bad (p i)) ∧ (∀ i j, i ≠ j → p i * p j = 0) ∧
      ∀ q : Matrix (Fin d) (Fin d) ℂ, Bad q → q * (1 - ∑ i, p i) = q → False := by
  classical
  let Adm : ℕ → Prop := fun k =>
    ∃ (m : ℕ) (p : Fin m → Matrix (Fin d) (Fin d) ℂ),
      (∀ i, Bad (p i)) ∧ (∀ i j, i ≠ j → p i * p j = 0) ∧
      ∃ (hS : IsProj (∑ i, p i)), projRank (∑ i, p i) hS = k
  let S : Finset ℕ := (Finset.range (d + 1)).filter Adm
  have h0_mem : 0 ∈ S := by
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.succ_pos d, 0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, ?_⟩
    refine ⟨by simpa using IsProj.zero, ?_⟩
    rw [projRank_eq_zero_iff]; simp
  have hS_ne : S.Nonempty := ⟨0, h0_mem⟩
  let kmax := S.max' hS_ne
  have hkmax_mem : kmax ∈ S := Finset.max'_mem S hS_ne
  obtain ⟨m, p, hp_bad, hp_orth, hSp, hSp_rk⟩ := (Finset.mem_filter.1 hkmax_mem).2
  refine ⟨m, p, hp_bad, hp_orth, fun q hq_bad hq_le => ?_⟩
  have hq : IsProj q := (hBad q hq_bad).1
  have hq_ne : q ≠ 0 := (hBad q hq_bad).2
  have hq_S0 : q * (∑ i, p i) = 0 := by
    rw [mul_sub, mul_one, sub_eq_self] at hq_le; exact hq_le
  have hS_q0 : (∑ i, p i) * q = 0 := by
    have := congrArg star hq_S0; rwa [star_mul, hSp.1, hq.1, star_zero] at this
  have hq_pi : ∀ i : Fin m, q * p i = 0 := fun i => by
    have h1 : (∑ j, p j) * p i = p i := by
      rw [Finset.sum_mul, Finset.sum_eq_single i]
      · exact (hBad (p i) (hp_bad i)).1.2
      · intro j _ hji; exact hp_orth j i hji
      · intro hi; exact (hi (Finset.mem_univ _)).elim
    rw [← h1, ← Matrix.mul_assoc, hq_S0, zero_mul]
  have hpi_q : ∀ i : Fin m, p i * q = 0 := fun i => by
    have := congrArg star (hq_pi i); rwa [star_mul, (hBad (p i) (hp_bad i)).1.1, hq.1, star_zero] at this
  let p' : Fin (m + 1) → Matrix (Fin d) (Fin d) ℂ := Fin.cons q p
  have hp'_bad : ∀ i, Bad (p' i) := fun i => Fin.cases hq_bad hp_bad i
  have hp'_orth : ∀ i j, i ≠ j → p' i * p' j = 0 := fun i j => by
    refine Fin.cases ?_ (fun i' => ?_) i
    · refine Fin.cases (fun h => (h rfl).elim) (fun j' _ => hq_pi j') j
    · refine Fin.cases (fun _ => hpi_q i') (fun j' h => hp_orth i' j' (fun heq => h (congrArg Fin.succ heq))) j
  have hsum_eq : ∑ i : Fin (m + 1), p' i = q + ∑ i : Fin m, p i := by
    dsimp only [p']; rw [Fin.sum_univ_succ]; rfl
  have hS' : IsProj (∑ i : Fin (m + 1), p' i) := by
    rw [hsum_eq]; exact proj_orth_add hq hSp hq_S0
  let k' := projRank (∑ i : Fin (m + 1), p' i) hS'
  have hk'_gt : kmax < k' := by
    have hq_rk_pos : 1 ≤ projRank q hq := by
      have : projRank q hq ≠ 0 := fun h0 => hq_ne ((projRank_eq_zero_iff hq).1 h0)
      omega
    have hcast : (k' : ℝ) = (projRank q hq : ℝ) + (kmax : ℝ) := by
      dsimp only [k']; rw [projRank_cast, hsum_eq, Matrix.trace_add, Complex.add_re,
        ← projRank_cast hq, ← hSp_rk, ← projRank_cast hSp]
    have hnat : k' = projRank q hq + kmax := by exact_mod_cast hcast
    omega
  have hk'_le_d : k' < d + 1 := by
    have h1 := projRank_le_card hS'; simp only [Fintype.card_fin] at h1; omega
  have hk'_mem : k' ∈ S := Finset.mem_filter.2 ⟨Finset.mem_range.2 hk'_le_d, m + 1, p', hp'_bad, hp'_orth, hS', rfl⟩
  have hk'_le : k' ≤ kmax := Finset.le_max' S k' hk'_mem
  omega

lemma spectral_cut_dist_le_nine {d : ℕ} {z p : Matrix (Fin d) (Fin d) ℂ}
    (hz_psd : z.PosSemidef) (hz_le1 : (1 - z).PosSemidef) (hp : IsProj p)
    {s : ℝ} (hs_lo : 1 / 3 ≤ s) (hs_hi : s ≤ 2 / 3) :
    let f := hermFn z hz_psd.isHermitian (fun t => if s ≤ t then 1 else 0)
    ss (f - p) ≤ 9 * ss (z - p) := by
  intro f
  have hZ := hz_psd.isHermitian
  let U := (hZ.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
  have hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ := hZ.eigenvectorUnitary.2
  have hlam_nn : ∀ i, 0 ≤ hZ.eigenvalues i := hZ.posSemidef_iff_eigenvalues_nonneg.1 hz_psd
  have hlam_le1 : ∀ i, hZ.eigenvalues i ≤ 1 := hermFn_eig_upper_of_posSemidef hZ (by simpa using hz_le1)
  let P' := star U * p * U
  have hP' : IsProj P' := by
    refine ⟨by change star (star U * p * U) = star U * p * U; rw [star_mul, star_mul, star_star, hp.1, ← Matrix.mul_assoc], ?_⟩
    dsimp only [P']
    calc star U * p * U * (star U * p * U) = star U * p * (U * star U) * p * U := by simp only [Matrix.mul_assoc]
      _ = star U * (p * p) * U := by rw [Unitary.mul_star_self_of_mem hU, mul_one]; simp only [Matrix.mul_assoc]
      _ = star U * p * U := by rw [hp.2]
  have hb_bounds : ∀ i, 0 ≤ (P' i i).re ∧ (P' i i).re ≤ 1 := fun i => by
    let e : Fin d → ℂ := fun j => if j = i then 1 else 0
    have h1 := (Matrix.posSemidef_iff_dotProduct_mulVec.1 hP'.posSemidef).2 e
    have h2 := (Matrix.posSemidef_iff_dotProduct_mulVec.1 hP'.one_sub.posSemidef).2 e
    have hval1 : star e ⬝ᵥ (P'.mulVec e) = P' i i := by
      simp [dotProduct, Matrix.mulVec, e]
    have hval2 : star e ⬝ᵥ ((1 - P').mulVec e) = 1 - P' i i := by
      simp [dotProduct, Matrix.mulVec, e]
    rw [hval1] at h1; rw [hval2] at h2
    exact ⟨(Complex.le_def.1 h1).1, by have := (Complex.le_def.1 h2).1; simp at this; linarith⟩
  have hss_diag : ∀ g : ℝ → ℝ,
      ss (hermFn z hZ g - p) = ∑ i : Fin d, ((g (hZ.eigenvalues i)) ^ 2 * (1 - (P' i i).re) +
        (1 - g (hZ.eigenvalues i)) ^ 2 * (P' i i).re) := fun g => by
    let D := Matrix.diagonal (fun i : Fin d => (g (hZ.eigenvalues i) : ℂ))
    have hconj : star U * (hermFn z hZ g - p) * U = D - P' := by
      dsimp only [hermFn, U, P', D]; rw [mul_sub, sub_mul]
      congr 1; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (star U) U, Unitary.star_mul_self_of_mem hU, one_mul, mul_one]
    have hss_eq : ss (hermFn z hZ g - p) = ss (D - P') := by
      rw [← hconj, ss_mul_unitary' hU, ss_unitary_mul' (Unitary.star_mem hU)]
    rw [hss_eq, ← re_trace_conjTranspose_mul_self]
    have hD_sa : Dᴴ = D := by
      ext i j; by_cases hij : i = j
      · subst hij; simp [D]
      · simp [D, hij, Ne.symm hij]
    have hexp : (D - P')ᴴ * (D - P') = D * D - D * P' - P' * D + P' := by
      rw [Matrix.conjTranspose_sub, hD_sa, hP'.conjTranspose_eq, sub_mul, mul_sub, mul_sub, hP'.2]; abel
    rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_mul_comm P' D,
      Complex.add_re, Complex.sub_re, Complex.sub_re]
    have htr1 : ((D * D).trace).re = ∑ i : Fin d, (g (hZ.eigenvalues i)) ^ 2 := by
      rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [← Complex.ofReal_mul, Complex.ofReal_re, sq]
    have htr2 : ((D * P').trace).re = ∑ i : Fin d, g (hZ.eigenvalues i) * (P' i i).re := by
      simp only [Matrix.trace, Matrix.diag_apply, D, Matrix.diagonal_mul, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [Complex.re_ofReal_mul]
    have htr3 : (P'.trace).re = ∑ i : Fin d, (P' i i).re := by
      simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
    rw [htr1, htr2, htr3, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have h1 := hss_diag (fun t => if s ≤ t then 1 else 0)
  have h2 := hss_diag id
  rw [hermFn_id] at h2
  rw [h1, h2, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  obtain ⟨hb0, hb1⟩ := hb_bounds i
  have hlo := hlam_nn i; have hhi := hlam_le1 i
  dsimp only [id]
  split_ifs with hsi
  · have hlam_ge : 1 / 3 ≤ hZ.eigenvalues i := hs_lo.trans hsi
    have h9 : 1 ≤ 9 * (hZ.eigenvalues i) ^ 2 := by nlinarith
    have hA : 1 - (P' i i).re ≤ 9 * ((hZ.eigenvalues i) ^ 2 * (1 - (P' i i).re)) := by
      have := mul_le_mul_of_nonneg_right h9 (sub_nonneg.2 hb1); linarith
    have hB : 0 ≤ (1 - hZ.eigenvalues i) ^ 2 * (P' i i).re := mul_nonneg (sq_nonneg _) hb0
    nlinarith
  · have hlam_lt : hZ.eigenvalues i < 2 / 3 := (not_le.1 hsi).trans_le hs_hi
    have h9 : 1 ≤ 9 * (1 - hZ.eigenvalues i) ^ 2 := by nlinarith
    have hA : (P' i i).re ≤ 9 * ((1 - hZ.eigenvalues i) ^ 2 * (P' i i).re) := by
      have := mul_le_mul_of_nonneg_right h9 hb0; linarith
    have hB : 0 ≤ (hZ.eigenvalues i) ^ 2 * (1 - (P' i i).re) := mul_nonneg (sq_nonneg _) (sub_nonneg.2 hb1)
    nlinarith

lemma lazy_markov_ucp {k : ℕ} {α : Type*} [Fintype α] [Nonempty α]
    (U : α → Matrix.unitaryGroup (Fin k) ℂ)
    (S T : Module.End ℂ (Matrix (Fin k) (Fin k) ℂ))
    (hS : ∀ x, S x = (1 / (2 * (Fintype.card α : ℂ))) •
      ∑ a : α, ((U a : Matrix (Fin k) (Fin k) ℂ) * x * star (U a : Matrix (Fin k) (Fin k) ℂ) +
        star (U a : Matrix (Fin k) (Fin k) ℂ) * x * (U a : Matrix (Fin k) (Fin k) ℂ)))
    (hT : T = (1 / 2 : ℂ) • 1 + (1 / 2 : ℂ) • S) :
    (∀ r : ℕ, (T ^ r) 1 = 1) ∧
    (∀ r : ℕ, ∀ A : Matrix (Fin k) (Fin k) ℂ, A.PosSemidef → ((T ^ r) A).PosSemidef) ∧
    (∀ r : ℕ, ∀ A : Matrix (Fin k) (Fin k) ℂ, ((T ^ r) A).trace = A.trace) := by
  have hcard : (Fintype.card α : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hT1 : T 1 = 1 := by
    rw [hT]; simp only [LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply, hS]
    have hsum : ∑ a : α, ((U a : Matrix (Fin k) (Fin k) ℂ) * 1 * star (U a : Matrix (Fin k) (Fin k) ℂ) +
        star (U a : Matrix (Fin k) (Fin k) ℂ) * 1 * (U a : Matrix (Fin k) (Fin k) ℂ)) =
        (2 * (Fintype.card α : ℂ)) • (1 : Matrix (Fin k) (Fin k) ℂ) := by
      have hterm : ∀ a : α, (U a : Matrix (Fin k) (Fin k) ℂ) * 1 * star (U a : Matrix (Fin k) (Fin k) ℂ) +
          star (U a : Matrix (Fin k) (Fin k) ℂ) * 1 * (U a : Matrix (Fin k) (Fin k) ℂ) =
          (2 : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ) := fun a => by
        rw [mul_one, mul_one, Unitary.mul_star_self_of_mem (U a).2, Unitary.star_mul_self_of_mem (U a).2, two_smul]
      rw [Finset.sum_congr rfl fun a _ => hterm a, Finset.sum_const, Finset.card_univ,
        ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_comm]
    rw [hsum, smul_smul, smul_smul, mul_assoc, one_div_mul_cancel (mul_ne_zero two_ne_zero hcard), mul_one, ← add_smul]
    norm_num
  have hT_psd : ∀ A : Matrix (Fin k) (Fin k) ℂ, A.PosSemidef → (T A).PosSemidef := fun A hA => by
    rw [hT]; simp only [LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply]
    have hS_psd : (S A).PosSemidef := by
      rw [hS]
      have hsum_psd : ∀ s : Finset α, (∑ a ∈ s, ((U a : Matrix (Fin k) (Fin k) ℂ) * A * star (U a : Matrix (Fin k) (Fin k) ℂ) +
          star (U a : Matrix (Fin k) (Fin k) ℂ) * A * (U a : Matrix (Fin k) (Fin k) ℂ))).PosSemidef := fun s => by
        classical
        induction s using Finset.induction_on with
        | empty => simp [Matrix.PosSemidef.zero]
        | insert a t ha ih =>
          rw [Finset.sum_insert ha]
          have h1 : ((U a : Matrix (Fin k) (Fin k) ℂ) * A * star (U a : Matrix (Fin k) (Fin k) ℂ)).PosSemidef := by
            have := hA.conjTranspose_mul_mul_same (star (U a : Matrix (Fin k) (Fin k) ℂ))
            simpa [Matrix.star_eq_conjTranspose] using this
          have h2 : (star (U a : Matrix (Fin k) (Fin k) ℂ) * A * (U a : Matrix (Fin k) (Fin k) ℂ)).PosSemidef := by
            have := hA.conjTranspose_mul_mul_same (U a : Matrix (Fin k) (Fin k) ℂ)
            simpa [Matrix.star_eq_conjTranspose] using this
          exact (h1.add h2).add ih
      have hc : (0 : ℂ) ≤ 1 / (2 * (Fintype.card α : ℂ)) := by
        rw [show (1 / (2 * (Fintype.card α : ℂ))) = ((1 / (2 * (Fintype.card α : ℝ)) : ℝ) : ℂ) by push_cast; rfl]
        exact Complex.le_def.2 ⟨by simp only [Complex.zero_re, Complex.ofReal_re]; positivity, by simp⟩
      exact (hsum_psd Finset.univ).smul hc
    have hhalf : (0 : ℂ) ≤ (1 / 2 : ℂ) := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl]
      exact Complex.le_def.2 ⟨by norm_num, by simp⟩
    exact (hA.smul hhalf).add (hS_psd.smul hhalf)
  have hT_tr : ∀ A : Matrix (Fin k) (Fin k) ℂ, (T A).trace = A.trace := fun A => by
    rw [hT]; simp only [LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply, hS,
      Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Matrix.trace_sum]
    have hterm : ∀ a : α, ((U a : Matrix (Fin k) (Fin k) ℂ) * A * star (U a : Matrix (Fin k) (Fin k) ℂ)).trace +
        (star (U a : Matrix (Fin k) (Fin k) ℂ) * A * (U a : Matrix (Fin k) (Fin k) ℂ)).trace = 2 * A.trace := fun a => by
      rw [Matrix.trace_mul_comm ((U a : Matrix (Fin k) (Fin k) ℂ) * A),
        ← Matrix.mul_assoc (star (U a : Matrix (Fin k) (Fin k) ℂ)), Unitary.star_mul_self_of_mem (U a).2, one_mul,
        Matrix.trace_mul_comm (star (U a : Matrix (Fin k) (Fin k) ℂ) * A),
        ← Matrix.mul_assoc (U a : Matrix (Fin k) (Fin k) ℂ), Unitary.mul_star_self_of_mem (U a).2, one_mul, two_mul]
    rw [Finset.sum_congr rfl fun a _ => hterm a, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hcard]; ring
  refine ⟨fun r => ?_, fun r A hA => ?_, fun r A => ?_⟩
  · induction r with
    | zero => simp
    | succ r ih => rw [pow_succ', Module.End.mul_apply, ih, hT1]
  · induction r with
    | zero => simpa using hA
    | succ r ih => rw [pow_succ', Module.End.mul_apply]; exact hT_psd _ ih
  · induction r with
    | zero => simp
    | succ r ih => rw [pow_succ', Module.End.mul_apply, hT_tr, ih]

set_option maxHeartbeats 1200000 in
theorem proof_H1 :
    OMA.R_Green100_green_100_parts_ii_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
  classical
  intro d hd ι _ _ u κ hκ_pos hκ_le1 q E B K hgap
  have hι_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  -- Build lazy Markov operators T n from R_..._H3_R1.lazy_markov_props
  choose Sn Tn hSn hTn hTn_sa hTn_lazy hTn_ss hTn_op hTn_sub hTn_energy using
    fun n => OMA.R_Green100_green_100_parts_ii_R1_H2_R1_H2_R1_H2_R1_H3_R1.lazy_markov_props (fun a => u a n)
  have hTn_ucp : ∀ n, (∀ r : ℕ, (Tn n ^ r) 1 = 1) ∧
      (∀ r : ℕ, ∀ A : Matrix (Fin (d n)) (Fin (d n)) ℂ, A.PosSemidef → ((Tn n ^ r) A).PosSemidef) ∧
      (∀ r : ℕ, ∀ A : Matrix (Fin (d n)) (Fin (d n)) ℂ, ((Tn n ^ r) A).trace = A.trace) := fun n =>
    lazy_markov_ucp (fun a => u a n) (Sn n) (Tn n) (hSn n) (hTn n)
  have hE_eq : ∀ n (y : Matrix (Fin (d n)) (Fin (d n)) ℂ),
      E n y = ((star y * (y - Tn n y)).trace).re / (d n : ℝ) := fun n y => by
    dsimp only [E, q]; rw [hTn_energy n y, ← Finset.sum_div]; ring
  -- Apply lazy_cauchy_of_gap with κ0 = min κ (1/2)
  let κ0 : ℝ := min κ (1 / 2)
  have hκ0_pos : 0 < κ0 := lt_min hκ_pos (by norm_num)
  have hκ0_le : κ0 ≤ 1 / 2 := min_le_right _ _
  have hκ0_leκ : κ0 ≤ κ := min_le_left _ _
  have hgap_T : ∀ y : (n : ℕ) → Matrix (Fin (d n)) (Fin (d n)) ℂ,
      (∃ C : ℝ, ∀ n, ‖Matrix.toEuclideanCLM (n := Fin (d n)) (𝕜 := ℂ) (y n)‖ ≤ C) →
      ∃ e : (n : ℕ) → Matrix (Fin (d n)) (Fin (d n)) ℂ,
        (∃ Ce : ℝ, ∀ n, ‖Matrix.toEuclideanCLM (n := Fin (d n)) (𝕜 := ℂ) (e n)‖ ≤ Ce) ∧
        (∀ r : ℕ, Tendsto (fun n => (∑ i, ∑ j, ‖(e n - (Tn n ^ r) (e n)) i j‖ ^ 2) / (d n : ℝ))
          (hyperfilter ℕ) (𝓝 0)) ∧
        ∀ ε > 0, ∀ᶠ n in hyperfilter ℕ,
          κ0 * ((∑ i, ∑ j, ‖(y n - e n) i j‖ ^ 2) / (d n : ℝ)) ≤
            ε + ((star (y n) * (y n - Tn n (y n))).trace).re / (d n : ℝ) := by
    intro y hy
    obtain ⟨e, ⟨heB, he_comm⟩, he_gap⟩ := hgap y hy
    have he_E : Tendsto (fun n => E n (e n)) (hyperfilter ℕ) (𝓝 0) := by
      dsimp only [E]
      have hsum : Tendsto (fun n => ∑ a : ι, q n ((u a n : Matrix _ _ ℂ) * e n - e n * (u a n : Matrix _ _ ℂ)))
          (hyperfilter ℕ) (𝓝 0) := by
        simpa using tendsto_finsetSum Finset.univ fun a _ => he_comm a
      simpa using hsum.const_mul (1 / (4 * (Fintype.card ι : ℝ)))
    have he_fix : ∀ r : ℕ, Tendsto (fun n => q n (e n - (Tn n ^ r) (e n))) (hyperfilter ℕ) (𝓝 0) := by
      intro r
      induction r with
      | zero => simp [q]
      | succ r ih =>
        have hstep1 : Tendsto (fun n => q n (e n - Tn n (e n))) (hyperfilter ℕ) (𝓝 0) := by
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he_E
            (Filter.Eventually.of_forall fun n => by have : (0 : ℝ) < (d n : ℝ) := Nat.cast_pos.2 (hd n); dsimp only [q]; positivity)
            (Filter.Eventually.of_forall fun n => by
              rw [hE_eq n]; dsimp only [q]
              exact div_le_div_of_nonneg_right (hTn_sub n (e n)) (Nat.cast_nonneg _))
        have hbound : ∀ n, q n (e n - (Tn n ^ (r + 1)) (e n)) ≤
            2 * q n (e n - Tn n (e n)) + 2 * q n (e n - (Tn n ^ r) (e n)) := fun n => by
          have hsp : e n - (Tn n ^ (r + 1)) (e n) = (e n - Tn n (e n)) + Tn n (e n - (Tn n ^ r) (e n)) := by
            rw [map_sub, ← Module.End.mul_apply, ← pow_succ']; abel
          have h1 : ss (e n - (Tn n ^ (r + 1)) (e n)) ≤
              2 * ss (e n - Tn n (e n)) + 2 * ss (Tn n (e n - (Tn n ^ r) (e n))) := by
            rw [hsp]; exact ss_add_le' _ _
          have h2 : ss (Tn n (e n - (Tn n ^ r) (e n))) ≤ ss (e n - (Tn n ^ r) (e n)) := hTn_ss n _
          have h12 : ss (e n - (Tn n ^ (r + 1)) (e n)) ≤
              2 * ss (e n - Tn n (e n)) + 2 * ss (e n - (Tn n ^ r) (e n)) := by linarith
          dsimp only [q]; have hdn : (0 : ℝ) < (d n : ℝ) := Nat.cast_pos.2 (hd n)
          have h3 := div_le_div_of_nonneg_right h12 hdn.le
          rwa [add_div, mul_div_assoc, mul_div_assoc] at h3
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
          (by simpa using (hstep1.const_mul 2).add (ih.const_mul 2))
          (Filter.Eventually.of_forall fun n => by have : (0 : ℝ) < (d n : ℝ) := Nat.cast_pos.2 (hd n); dsimp only [q]; positivity)
          (Filter.Eventually.of_forall hbound)
    refine ⟨e, heB, he_fix, fun ε hε => ?_⟩
    filter_upwards [he_gap ε hε] with n hn
    rw [← hE_eq n]
    have hqnn : 0 ≤ q n (y n - e n) := by have : (0 : ℝ) < (d n : ℝ) := Nat.cast_pos.2 (hd n); dsimp only [q]; positivity
    have := mul_le_mul_of_nonneg_right hκ0_leκ hqnn
    linarith
  have hcauchy_unif : ∀ j k : ℕ, j ≤ k → ∀ ε > 0,
      ∀ᶠ n in hyperfilter ℕ, ∀ x : Matrix (Fin (d n)) (Fin (d n)) ℂ,
        ‖Matrix.toEuclideanCLM (n := Fin (d n)) (𝕜 := ℂ) x‖ ≤ 1 →
        q n ((Tn n ^ k) x - (Tn n ^ j) x) ≤ (1 - κ0) ^ j + ε := fun j k hjk ε hε =>
    OMA.R_Green100_green_100_parts_ii_R1_H2_R1_H2_R1_H2_R1_H3_R1.lazy_uniform_transfer Tn
      (fun y hy j' k' hjk' ε' hε' =>
        OMA.R_Green100_green_100_parts_ii_R1_H2_R1_H2_R1_H2_R1_H3_R1.lazy_cauchy_of_gap hd Tn
          hTn_sa hTn_lazy hTn_ss hTn_op hκ0_pos hκ0_le hgap_T y hy j' k' hjk' hε')
      j k hjk hε
  -- Diagonalize ℓ_n -> ∞ so that T_n^k - T_n^j is small for 1 ≤ j ≤ k ≤ 2 * ℓ_n
  let W : ℕ → ℕ → Prop := fun m n =>
    m ≤ n ∧ ∀ j k : ℕ, 1 ≤ j → j ≤ k → k ≤ 2 * m →
      ∀ x : Matrix (Fin (d n)) (Fin (d n)) ℂ, ‖Matrix.toEuclideanCLM (n := Fin (d n)) (𝕜 := ℂ) x‖ ≤ 1 →
        q n ((Tn n ^ k) x - (Tn n ^ j) x) ≤ (1 - κ0) ^ j + 1 / ((m : ℝ) + 1)
  have hW_ev : ∀ m : ℕ, ∀ᶠ n in hyperfilter ℕ, W m n := fun m => by
    have hge : ∀ᶠ n in hyperfilter ℕ, m ≤ n :=
      OMA.R_Green100_green_100_parts_ii_R1_H2_R1_H2_R1_H2_R1_H3_R1.hyperfilter_le_atTop
        (Filter.eventually_ge_atTop m)
    have hfin : ∀ᶠ n in hyperfilter ℕ, ∀ p ∈ (Finset.Icc 1 (2 * m)) ×ˢ (Finset.Icc 1 (2 * m)),
        p.1 ≤ p.2 → ∀ x : Matrix (Fin (d n)) (Fin (d n)) ℂ,
          ‖Matrix.toEuclideanCLM (n := Fin (d n)) (𝕜 := ℂ) x‖ ≤ 1 →
          q n ((Tn n ^ p.2) x - (Tn n ^ p.1) x) ≤ (1 - κ0) ^ p.1 + 1 / ((m : ℝ) + 1) := by
      rw [Filter.eventually_all_finset]
      intro p _
      by_cases hp : p.1 ≤ p.2
      · filter_upwards [hcauchy_unif p.1 p.2 hp (1 / ((m : ℝ) + 1)) (by positivity)] with n hn _ x hx
        exact hn x hx
      · exact Filter.Eventually.of_forall fun n h => (hp h).elim
    filter_upwards [hge, hfin] with n h1 h2
    refine ⟨h1, fun j k hj hjk hk x hx => h2 (j, k) (Finset.mem_product.2
      ⟨Finset.mem_Icc.2 ⟨hj, hjk.trans hk⟩, Finset.mem_Icc.2 ⟨hj.trans hjk, hk⟩⟩) hjk x hx⟩
  let ell : ℕ → ℕ := fun n =>
    (((Finset.range (n + 1)).filter (fun m => W m n)) ∪ {1}).max' (by simp)
  have hell_ge1 : ∀ n, 1 ≤ ell n := fun n =>
    Finset.le_max' _ 1 (by simp)
  have hell_atTop : Tendsto ell (hyperfilter ℕ) atTop := by
    rw [Filter.tendsto_atTop]
    intro M
    filter_upwards [hW_ev M] with n hn
    exact Finset.le_max' _ M (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hn⟩))
  let Φ : (n : ℕ) → Module.End ℂ (Matrix (Fin (d n)) (Fin (d n)) ℂ) := fun n => Tn n ^ ell n
  -- Φ n is asymptotically idempotent and fixes every e ∈ K
  have hΦ_idem : ∀ ε > 0, ∀ᶠ n in hyperfilter ℕ, ∀ x : Matrix (Fin (d n)) (Fin (d n)) ℂ,
      ‖Matrix.toEuclideanCLM (n := Fin (d n)) (𝕜 := ℂ) x‖ ≤ 1 →
      q n (Φ n (Φ n x) - Φ n x) ≤ ε := by
    intro ε hε
    have h1κ_lt : 1 - κ0 < 1 := by linarith
    have h1κ_nn : 0 ≤ 1 - κ0 := by linarith
    have hpow_lim : Tendsto (fun m : ℕ => (1 - κ0) ^ m + 1 / ((m : ℝ) + 1)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m : ℕ => (1 - κ0) ^ m) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one h1κ_nn h1κ_lt
      have h2 : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using h1.add h2
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 ((tendsto_order.1 hpow_lim).2 ε hε)
    filter_upwards [hW_ev 1, Filter.tendsto_atTop.1 hell_atTop (max M 1)] with n hW1 hell_ge
    have hmax_mem := Finset.max'_mem (((Finset.range (n + 1)).filter (fun m => W m n)) ∪ {1}) (by simp)
    have hW_ell : W (ell n) n := by
      rcases Finset.mem_union.1 hmax_mem with hL | hR
      · exact (Finset.mem_filter.1 hL).2
      · dsimp only [ell]; rw [Finset.mem_singleton.1 hR]; exact hW1
    intro x hx
    have hpow : Φ n (Φ n x) = (Tn n ^ (2 * ell n)) x := by
      dsimp only [Φ]; rw [← Module.End.mul_apply, ← pow_add, two_mul]
    rw [hpow]
    have h1 := hW_ell.2 (ell n) (2 * ell n) (hell_ge1 n) (by omega) le_rfl x hx
    have h2 := hM (ell n) (le_trans (le_max_left M 1) hell_ge)
    linarith
  have hΦ_approx : ∀ j : ℕ, 1 ≤ j → ∀ ε > 0, ∀ᶠ n in hyperfilter ℕ,
      ∀ x : Matrix (Fin (d n)) (Fin (d n)) ℂ, ‖Matrix.toEuclideanCLM (n := Fin (d n)) (𝕜 := ℂ) x‖ ≤ 1 →
      q n (Φ n x - (Tn n ^ j) x) ≤ (1 - κ0) ^ j + ε := by
    intro j hj ε hε
    obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
    filter_upwards [hW_ev 1, Filter.tendsto_atTop.1 hell_atTop (max j M)] with n hW1 hell_ge
    have hmax_mem := Finset.max'_mem (((Finset.range (n + 1)).filter (fun m => W m n)) ∪ {1}) (by simp)
    have hW_ell : W (ell n) n := by
      rcases Finset.mem_union.1 hmax_mem with hL | hR
      · exact (Finset.mem_filter.1 hL).2
      · dsimp only [ell]; rw [Finset.mem_singleton.1 hR]; exact hW1
    intro x hx
    have h1 := hW_ell.2 j (ell n) hj (le_trans (le_max_left j M) hell_ge) (by omega) x hx
    have hinv : 1 / ((ell n : ℝ) + 1) ≤ ε := by
      have hgeM : (M : ℝ) ≤ (ell n : ℝ) := by exact_mod_cast le_trans (le_max_right j M) hell_ge
      rw [div_le_iff₀ (by positivity)]
      have h1' : 1 / ε < (M : ℝ) := hM
      rw [div_lt_iff₀ hε] at h1'; nlinarith
    linarith
  -- Uniform energy bound for Φ_n via energy_pow_le
  have hΦ_E_unif : ∀ n (x : Matrix (Fin (d n)) (Fin (d n)) ℂ),
      ‖Matrix.toEuclideanCLM (n := Fin (d n)) (𝕜 := ℂ) x‖ ≤ 1 →
      E n (Φ n x) ≤ 1 / (2 * (ell n : ℝ) + 1) := fun n x hx => by
    have hdn : (0 : ℝ) < (d n : ℝ) := Nat.cast_pos.2 (hd n)
    have hTpos : ∀ y, 0 ≤ ((star y * Tn n y).trace).re := fun y =>
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _).trans (hTn_lazy n y)
    have hep := OMA.R_Green100_green_100_parts_ii_R1_H2_R1_H2_R1_H2_R1_H3_R1.energy_pow_le
      (Tn n) (hTn_sa n) hTpos (ell n) x
    have hqx : q n x ≤ 1 := by
      have h1 := OMA.R_Green100_green_100_parts_ii_R1_H2_R1_H2_R1_H2_R1_H3_R1.q_le_opNorm_sq (hd n) x
      have h2 : ‖Matrix.toEuclideanCLM (n := Fin (d n)) (𝕜 := ℂ) x‖ ^ 2 ≤ 1 ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hx 2
      linarith
    rw [hE_eq n]; dsimp only [Φ]
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (ell n : ℝ) + 1)]
    have hdiv := div_le_div_of_nonneg_right hep hdn.le
    rw [mul_div_assoc, mul_comm] at hdiv
    exact hdiv.trans hqx
  -- Uniform distance bound for x - Φ_n x by ultraproduct contradiction
  have hΦ_dist_unif : ∀ ε > 0, ∀ᶠ n in hyperfilter ℕ,
      ∀ x : Matrix (Fin (d n)) (Fin (d n)) ℂ, ‖Matrix.toEuclideanCLM (n := Fin (d n)) (𝕜 := ℂ) x‖ ≤ 1 →
        Real.sqrt (q n (x - Φ n x)) ≤ (1 / Real.sqrt κ) * Real.sqrt (E n x) + ε := by
    intro ε hε
    by_contra hnot
    have hbad : ∀ᶠ n in hyperfilter ℕ, ∃ x : Matrix (Fin (d n)) (Fin (d n)) ℂ,
        ‖Matrix.toEuclideanCLM (n := Fin (d n)) (𝕜 := ℂ) x‖ ≤ 1 ∧
        (1 / Real.sqrt κ) * Real.sqrt (E n x) + ε < Real.sqrt (q n (x - Φ n x)) := by
      filter_upwards [Ultrafilter.eventually_not.2 hnot] with n hn
      push Not at hn; exact hn
    let y : (n : ℕ) → Matrix (Fin (d n)) (Fin (d n)) ℂ := fun n =>
      if h : ∃ x : Matrix (Fin (d n)) (Fin (d n)) ℂ,
          ‖Matrix.toEuclideanCLM (n := Fin (d n)) (𝕜 := ℂ) x‖ ≤ 1 ∧
          (1 / Real.sqrt κ) * Real.sqrt (E n x) + ε < Real.sqrt (q n (x - Φ n x))
      then h.choose else 0
    have hy : ∀ n, ‖Matrix.toEuclideanCLM (n := Fin (d n)) (𝕜 := ℂ) (y n)‖ ≤ 1 := fun n => by
      dsimp only [y]; split_ifs with h
      · exact h.choose_spec.1
      · simp
    obtain ⟨e, ⟨⟨Ce, hCe⟩, he_comm⟩, he_gap⟩ := hgap y ⟨1, hy⟩
    have hCe' : 0 ≤ max Ce 1 := le_trans (by norm_num) (le_max_right Ce 1)
    let M := max Ce 1
    have hM_pos : 0 < M := lt_of_lt_of_le (by norm_num) (le_max_right Ce 1)
    -- Show q n (e n - Φ n (e n)) ->_ω 0
    have he_Φ_lim : Tendsto (fun n => q n (e n - Φ n (e n))) (hyperfilter ℕ) (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro η hη
      have h1κ_lt : 1 - κ0 < 1 := by linarith
      have h1κ_nn : 0 ≤ 1 - κ0 := by linarith
      have hpow_lim := tendsto_pow_atTop_nhds_zero_of_lt_one h1κ_nn h1κ_lt
      obtain ⟨j0, hj0⟩ := Filter.eventually_atTop.1 ((tendsto_order.1 hpow_lim).2 (η / (8 * M ^ 2)) (by positivity))
      let j := max j0 1
      have hj1 : 1 ≤ j := le_max_right _ _
      have hj_pow : (1 - κ0) ^ j < η / (8 * M ^ 2) := hj0 j (le_max_left _ _)
      have he_j : Tendsto (fun n => q n (e n - (Tn n ^ j) (e n))) (hyperfilter ℕ) (𝓝 0) := by
        -- Reuse the finite-step fix proof for e
        have he_E : Tendsto (fun n => E n (e n)) (hyperfilter ℕ) (𝓝 0) := by
          dsimp only [E]
          have hsum : Tendsto (fun n => ∑ a : ι, q n ((u a n : Matrix _ _ ℂ) * e n - e n * (u a n : Matrix _ _ ℂ)))
              (hyperfilter ℕ) (𝓝 0) := by
            simpa using tendsto_finsetSum Finset.univ fun a _ => he_comm a
          simpa using hsum.const_mul (1 / (4 * (Fintype.card ι : ℝ)))
        have hstep1 : Tendsto (fun n => q n (e n - Tn n (e n))) (hyperfilter ℕ) (𝓝 0) :=
          tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he_E
            (Filter.Eventually.of_forall fun n => by have : (0 : ℝ) < (d n : ℝ) := Nat.cast_pos.2 (hd n); dsimp only [q]; positivity)
            (Filter.Eventually.of_forall fun n => by rw [hE_eq n]; dsimp only [q]; exact div_le_div_of_nonneg_right (hTn_sub n (e n)) (Nat.cast_nonneg _))
        have hrec : ∀ r : ℕ, Tendsto (fun n => q n (e n - (Tn n ^ r) (e n))) (hyperfilter ℕ) (𝓝 0) := by
          intro r; induction r with
          | zero => simp [q]
          | succ r ih =>
            refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
              (by simpa using (hstep1.const_mul 2).add (ih.const_mul 2))
              (Filter.Eventually.of_forall fun n => by have : (0 : ℝ) < (d n : ℝ) := Nat.cast_pos.2 (hd n); dsimp only [q]; positivity)
              (Filter.Eventually.of_forall fun n => by
                have hsp : e n - (Tn n ^ (r + 1)) (e n) = (e n - Tn n (e n)) + Tn n (e n - (Tn n ^ r) (e n)) := by
                  rw [map_sub, ← Module.End.mul_apply, ← pow_succ']; abel
                have h1 : ss (e n - (Tn n ^ (r + 1)) (e n)) ≤ 2 * ss (e n - Tn n (e n)) + 2 * ss (e n - (Tn n ^ r) (e n)) := by
                  have hss2 : ss (Tn n (e n - (Tn n ^ r) (e n))) ≤ ss (e n - (Tn n ^ r) (e n)) := hTn_ss n _
                  rw [hsp]; linarith [ss_add_le' (e n - Tn n (e n)) (Tn n (e n - (Tn n ^ r) (e n)))]
                dsimp only [q]; have hdn : (0 : ℝ) < (d n : ℝ) := Nat.cast_pos.2 (hd n)
                have h3 := div_le_div_of_nonneg_right h1 hdn.le
                rwa [add_div, mul_div_assoc, mul_div_assoc] at h3)
        exact hrec j
      filter_upwards [(tendsto_order.1 he_j).2 (η / 4) (by positivity),
        hΦ_approx j hj1 (η / (8 * M ^ 2)) (by positivity)] with n hn1 hn2
      have he_scaled : ‖Matrix.toEuclideanCLM (n := Fin (d n)) (𝕜 := ℂ) (((M⁻¹ : ℝ) : ℂ) • e n)‖ ≤ 1 := by
        rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hM_pos.le)]
        calc M⁻¹ * ‖Matrix.toEuclideanCLM (n := Fin (d n)) (𝕜 := ℂ) (e n)‖
            ≤ M⁻¹ * M := mul_le_mul_of_nonneg_left ((hCe n).trans (le_max_left Ce 1)) (inv_nonneg.2 hM_pos.le)
          _ = 1 := inv_mul_cancel₀ hM_pos.ne'
      have h2 := hn2 (((M⁻¹ : ℝ) : ℂ) • e n) he_scaled
      have hscale : q n (Φ n (((M⁻¹ : ℝ) : ℂ) • e n) - (Tn n ^ j) (((M⁻¹ : ℝ) : ℂ) • e n)) =
          (M ^ 2)⁻¹ * q n (Φ n (e n) - (Tn n ^ j) (e n)) := by
        rw [map_smul, map_smul, ← smul_sub]
        dsimp only [q]
        have hss_s : ss (((M⁻¹ : ℝ) : ℂ) • (Φ n (e n) - (Tn n ^ j) (e n))) =
            (M ^ 2)⁻¹ * ss (Φ n (e n) - (Tn n ^ j) (e n)) := by
          rw [ss_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hM_pos.le), inv_pow]
        dsimp only [ss] at hss_s; rw [hss_s, mul_div_assoc]
      rw [hscale] at h2
      have h2' : q n (Φ n (e n) - (Tn n ^ j) (e n)) ≤ M ^ 2 * ((1 - κ0) ^ j + η / (8 * M ^ 2)) := by
        have := mul_le_mul_of_nonneg_left h2 (sq_nonneg M)
        rwa [← mul_assoc, mul_inv_cancel₀ (sq_pos_of_pos hM_pos).ne', one_mul] at this
      have htri : q n (e n - Φ n (e n)) ≤ 2 * q n (e n - (Tn n ^ j) (e n)) + 2 * q n (Φ n (e n) - (Tn n ^ j) (e n)) := by
        have hsp : e n - Φ n (e n) = (e n - (Tn n ^ j) (e n)) - (Φ n (e n) - (Tn n ^ j) (e n)) := by abel
        have h1 : ss (e n - Φ n (e n)) ≤ 2 * ss (e n - (Tn n ^ j) (e n)) + 2 * ss (Φ n (e n) - (Tn n ^ j) (e n)) := by
          rw [hsp]; exact ss_sub_le' _ _
        dsimp only [q]; have hdn : (0 : ℝ) < (d n : ℝ) := Nat.cast_pos.2 (hd n)
        have h3 := div_le_div_of_nonneg_right h1 hdn.le
        rwa [add_div, mul_div_assoc, mul_div_assoc] at h3
      have hqnn : 0 ≤ q n (e n - Φ n (e n)) := by have : (0 : ℝ) < (d n : ℝ) := Nat.cast_pos.2 (hd n); dsimp only [q]; positivity
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hqnn]
      have hM2_bound : M ^ 2 * ((1 - κ0) ^ j + η / (8 * M ^ 2)) < η / 4 := by
        have h1 : M ^ 2 * (1 - κ0) ^ j < M ^ 2 * (η / (8 * M ^ 2)) :=
          mul_lt_mul_of_pos_left hj_pow (sq_pos_of_pos hM_pos)
        have h2 : M ^ 2 * (η / (8 * M ^ 2)) = η / 8 := by field_simp [hM_pos.ne']
        linarith
      linarith
    -- Now contradict hbad using orthogonality identity q(y - Φ y) ≤ q(y - e) + o(1)
    let δ := κ * ε ^ 2 / 4
    have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
    have hboth : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), False := by
      filter_upwards [hbad, he_gap (δ / 3) (by positivity),
        hΦ_idem ((δ / (12 * κ)) ^ 2) (by positivity),
        (tendsto_order.1 he_Φ_lim).2 ((δ / (12 * κ)) ^ 2) (by positivity)] with n hbn hgn hidem heΦ
      have hy_eq : y n = hbn.choose := by dsimp only [y]; rw [dif_pos hbn]
      have hbad_n : (1 / Real.sqrt κ) * Real.sqrt (E n (y n)) + ε < Real.sqrt (q n (y n - Φ n (y n))) := by
        rw [hy_eq]; exact hbn.choose_spec.2
      have hdn : (0 : ℝ) < (d n : ℝ) := Nat.cast_pos.2 (hd n)
      have hqy : q n (y n) ≤ 1 := by
        have h1 := OMA.R_Green100_green_100_parts_ii_R1_H2_R1_H2_R1_H2_R1_H3_R1.q_le_opNorm_sq (hd n) (y n)
        have h2 : ‖Matrix.toEuclideanCLM (n := Fin (d n)) (𝕜 := ℂ) (y n)‖ ^ 2 ≤ 1 ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hy n) 2
        linarith
      -- Algebraic identity: q(y - e) = q(y - Φ y) + q(Φ y - e) + 2 Re ⟨y - Φ y, Φ y - e⟩ / d
      have hΦ_sa : ∀ a b, (star (Φ n a) * b).trace = (star a * Φ n b).trace :=
        OMA.R_Green100_green_100_parts_ii_R1_H2_R1_H2_R1_H2_R1_H3_R1.pow_sa (Tn n) (hTn_sa n) (ell n)
      have hcross : ((star (y n - Φ n (y n)) * (Φ n (y n) - e n)).trace).re =
          ((star (y n) * (Φ n (y n) - Φ n (Φ n (y n)))).trace).re -
          ((star (y n) * (e n - Φ n (e n))).trace).re := by
        have h1 : (star (y n - Φ n (y n)) * (Φ n (y n) - e n)).trace =
            (star (y n) * (Φ n (y n) - Φ n (Φ n (y n)))).trace -
            (star (y n) * (e n - Φ n (e n))).trace := by
          rw [star_sub, sub_mul, mul_sub, mul_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
            hΦ_sa (y n) (Φ n (y n)), hΦ_sa (y n) (e n), mul_sub, mul_sub, Matrix.trace_sub, Matrix.trace_sub]
          ring
        rw [h1, Complex.sub_re]
      have hcs1 : |((star (y n) * (Φ n (y n) - Φ n (Φ n (y n)))).trace).re| / (d n : ℝ) ≤ δ / (12 * κ) := by
        have h1 := abs_re_trace_conjTranspose_mul_le (y n) (Φ n (y n) - Φ n (Φ n (y n)))
        have hdiv : |((star (y n) * (Φ n (y n) - Φ n (Φ n (y n)))).trace).re| / (d n : ℝ) ≤
            Real.sqrt (q n (y n)) * Real.sqrt (q n (Φ n (Φ n (y n)) - Φ n (y n))) := by
          change _ ≤ Real.sqrt (ss (y n) / (d n : ℝ)) * Real.sqrt (ss (Φ n (Φ n (y n)) - Φ n (y n)) / (d n : ℝ))
          rw [Real.sqrt_div (ss_nonneg _), Real.sqrt_div (ss_nonneg _), div_mul_div_comm,
            Real.mul_self_sqrt hdn.le, show ss (Φ n (Φ n (y n)) - Φ n (y n)) = ss (Φ n (y n) - Φ n (Φ n (y n))) by
              rw [← ss_neg, neg_sub]]
          exact div_le_div_of_nonneg_right h1 hdn.le
        have h2 : Real.sqrt (q n (y n)) ≤ 1 := by simpa using Real.sqrt_le_sqrt hqy
        have h3 : Real.sqrt (q n (Φ n (Φ n (y n)) - Φ n (y n))) ≤ δ / (12 * κ) := by
          have := Real.sqrt_le_sqrt (hidem (y n) (hy n))
          rwa [Real.sqrt_sq (by positivity)] at this
        calc _ ≤ Real.sqrt (q n (y n)) * Real.sqrt (q n (Φ n (Φ n (y n)) - Φ n (y n))) := hdiv
          _ ≤ 1 * (δ / (12 * κ)) := mul_le_mul h2 h3 (Real.sqrt_nonneg _) (by norm_num)
          _ = δ / (12 * κ) := one_mul _
      have hcs2 : |((star (y n) * (e n - Φ n (e n))).trace).re| / (d n : ℝ) ≤ δ / (12 * κ) := by
        have h1 := abs_re_trace_conjTranspose_mul_le (y n) (e n - Φ n (e n))
        have hdiv : |((star (y n) * (e n - Φ n (e n))).trace).re| / (d n : ℝ) ≤
            Real.sqrt (q n (y n)) * Real.sqrt (q n (e n - Φ n (e n))) := by
          change _ ≤ Real.sqrt (ss (y n) / (d n : ℝ)) * Real.sqrt (ss (e n - Φ n (e n)) / (d n : ℝ))
          rw [Real.sqrt_div (ss_nonneg _), Real.sqrt_div (ss_nonneg _), div_mul_div_comm,
            Real.mul_self_sqrt hdn.le]
          exact div_le_div_of_nonneg_right h1 hdn.le
        have h2 : Real.sqrt (q n (y n)) ≤ 1 := by simpa using Real.sqrt_le_sqrt hqy
        have h3 : Real.sqrt (q n (e n - Φ n (e n))) ≤ δ / (12 * κ) := by
          have := Real.sqrt_le_sqrt heΦ.le
          rwa [Real.sqrt_sq (by positivity)] at this
        calc _ ≤ Real.sqrt (q n (y n)) * Real.sqrt (q n (e n - Φ n (e n))) := hdiv
          _ ≤ 1 * (δ / (12 * κ)) := mul_le_mul h2 h3 (Real.sqrt_nonneg _) (by norm_num)
          _ = δ / (12 * κ) := one_mul _
      have hq_le : q n (y n - Φ n (y n)) ≤ q n (y n - e n) + δ / (3 * κ) := by
        have hsp : y n - e n = (y n - Φ n (y n)) + (Φ n (y n) - e n) := by abel
        have hadd := ss_add_eq' (y n - Φ n (y n)) (Φ n (y n) - e n)
        rw [← hsp] at hadd
        have hnn : 0 ≤ ss (Φ n (y n) - e n) := ss_nonneg _
        have hcross_le : -(((star (y n - Φ n (y n)) * (Φ n (y n) - e n)).trace).re / (d n : ℝ)) ≤
            δ / (6 * κ) := by
          rw [hcross, sub_div]
          have h1 := neg_le_abs (((star (y n) * (Φ n (y n) - Φ n (Φ n (y n)))).trace).re / (d n : ℝ))
          have h2 := le_abs_self (((star (y n) * (e n - Φ n (e n))).trace).re / (d n : ℝ))
          rw [abs_div, abs_of_pos hdn] at h1 h2
          have h12 : δ / (12 * κ) + δ / (12 * κ) = δ / (6 * κ) := by ring
          linarith only [h1, h2, hcs1, hcs2, h12]
        rw [Matrix.star_eq_conjTranspose] at hcross_le
        dsimp only [q]
        have hdiv := congrArg (· / (d n : ℝ)) hadd
        rw [add_div, add_div, mul_div_assoc] at hdiv
        have hnn_d : 0 ≤ ss (Φ n (y n) - e n) / (d n : ℝ) := div_nonneg hnn hdn.le
        change ss (y n - Φ n (y n)) / (d n : ℝ) ≤ ss (y n - e n) / (d n : ℝ) + δ / (3 * κ)
        have h26 : 2 * (δ / (6 * κ)) = δ / (3 * κ) := by ring
        rw [hdiv]; linarith only [hcross_le, hnn_d, h26]
      have hκ_le : κ * q n (y n - Φ n (y n)) ≤ (2 / 3) * δ + E n (y n) := by
        have h1 := mul_le_mul_of_nonneg_left hq_le hκ_pos.le
        have h2 : κ * (δ / (3 * κ)) = δ / 3 := by field_simp [hκ_pos.ne']
        linarith only [h1, h2, hgn]
      have hsq_bad : (1 / κ) * E n (y n) + ε ^ 2 < q n (y n - Φ n (y n)) := by
        have hq_nn_all : ∀ z, 0 ≤ q n z := fun z => div_nonneg (ss_nonneg z) hdn.le
        have hE_nn : 0 ≤ E n (y n) :=
          mul_nonneg (div_nonneg zero_le_one (mul_nonneg (by norm_num) (Nat.cast_nonneg _)))
            (Finset.sum_nonneg fun _ _ => hq_nn_all _)
        have hq_nn : 0 ≤ q n (y n - Φ n (y n)) := hq_nn_all _
        have hbad_nn : 0 ≤ (1 / Real.sqrt κ) * Real.sqrt (E n (y n)) + ε :=
          add_nonneg (mul_nonneg (div_nonneg zero_le_one (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)) hε.le
        have hsq := pow_lt_pow_left₀ hbad_n hbad_nn (by norm_num : 2 ≠ 0)
        rw [Real.sq_sqrt hq_nn, add_sq, mul_pow, one_div, inv_pow, Real.sq_sqrt hκ_pos.le,
          Real.sq_sqrt hE_nn] at hsq
        have hcross_nn : 0 ≤ 2 * ((Real.sqrt κ)⁻¹ * Real.sqrt (E n (y n))) * ε :=
          mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))) hε.le
        have heq1 : (1 / κ) * E n (y n) = κ⁻¹ * E n (y n) := by rw [one_div]
        linarith only [hsq, hcross_nn, heq1]
      have hκ_gt : E n (y n) + κ * ε ^ 2 < κ * q n (y n - Φ n (y n)) := by
        have h1 := mul_lt_mul_of_pos_left hsq_bad hκ_pos
        have h2 : κ * ((1 / κ) * E n (y n) + ε ^ 2) = E n (y n) + κ * ε ^ 2 := by
          field_simp [hκ_pos.ne']
        linarith only [h1, h2]
      dsimp only [δ] at hκ_le
      have hδ_pos : 0 < κ * ε ^ 2 := mul_pos hκ_pos (sq_pos_of_pos hε)
      linarith only [hκ_le, hκ_gt, hδ_pos]
    exact (Filter.NeBot.ne (inferInstance : (hyperfilter ℕ : Filter ℕ).NeBot))
      (Filter.eventually_false_iff_eq_bot.1 hboth)
  -- Construct β n > 0 with β n ->_ω 0 holding uniformly for EVERY n
  let GoodB : ℕ → ℕ → Prop := fun m n =>
    ∀ x : Matrix (Fin (d n)) (Fin (d n)) ℂ, ‖Matrix.toEuclideanCLM (n := Fin (d n)) (𝕜 := ℂ) x‖ ≤ 1 →
      Real.sqrt (q n (x - Φ n x)) ≤ (1 / Real.sqrt κ) * Real.sqrt (E n x) + 2 / ((m : ℝ) + 1) ∧
      E n (Φ n x) ≤ (2 / ((m : ℝ) + 1)) ^ 2
  have hGoodB0 : ∀ n, GoodB 0 n := fun n x hx => by
    have hdn : (0 : ℝ) < (d n : ℝ) := Nat.cast_pos.2 (hd n)
    have hqx : q n x ≤ 1 := by
      have h1 := OMA.R_Green100_green_100_parts_ii_R1_H2_R1_H2_R1_H2_R1_H3_R1.q_le_opNorm_sq (hd n) x
      have h2 : ‖Matrix.toEuclideanCLM (n := Fin (d n)) (𝕜 := ℂ) x‖ ^ 2 ≤ 1 ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hx 2
      linarith
    have hqΦx : q n (Φ n x) ≤ 1 := by
      have h1 : ss (Φ n x) ≤ ss x := OMA.R_Green100_green_100_parts_ii_R1_H2_R1_H2_R1_H2_R1_H3_R1.pow_ss_le (Tn n) (hTn_ss n) (ell n) x
      dsimp only [q]; exact (div_le_div_of_nonneg_right h1 hdn.le).trans hqx
    constructor
    · have htri : Real.sqrt (q n (x - Φ n x)) ≤ Real.sqrt (q n x) + Real.sqrt (q n (Φ n x)) := by
        change Real.sqrt (ss (x - Φ n x) / (d n : ℝ)) ≤ Real.sqrt (ss x / (d n : ℝ)) + Real.sqrt (ss (Φ n x) / (d n : ℝ))
        rw [Real.sqrt_div (ss_nonneg _), Real.sqrt_div (ss_nonneg _), Real.sqrt_div (ss_nonneg _),
          ← add_div]
        exact div_le_div_of_nonneg_right (sqrt_ss_sub_le' x (Φ n x)) (Real.sqrt_nonneg _)
      have h1 : Real.sqrt (q n x) ≤ 1 := by simpa using Real.sqrt_le_sqrt hqx
      have h2 : Real.sqrt (q n (Φ n x)) ≤ 1 := by simpa using Real.sqrt_le_sqrt hqΦx
      have hnn : 0 ≤ (1 / Real.sqrt κ) * Real.sqrt (E n x) := by positivity
      simp only [Nat.cast_zero, zero_add, div_one]; linarith
    · have h1 := hΦ_E_unif n x hx
      have h2 : (1 : ℝ) / (2 * (ell n : ℝ) + 1) ≤ 1 :=
        div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) (ell n)]) (by positivity)
      simp only [Nat.cast_zero, zero_add, div_one]; norm_num; linarith
  have hGoodB_ev : ∀ m : ℕ, ∀ᶠ n in hyperfilter ℕ, GoodB m n := fun m => by
    let ε := 2 / ((m : ℝ) + 1)
    have hε : 0 < ε := by positivity
    obtain ⟨L, hL⟩ := exists_nat_gt (1 / (2 * ε ^ 2))
    filter_upwards [hΦ_dist_unif ε hε, Filter.tendsto_atTop.1 hell_atTop L] with n hdist hge x hx
    refine ⟨hdist x hx, (hΦ_E_unif n x hx).trans ?_⟩
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (ell n : ℝ) + 1)]
    have hge' : (L : ℝ) ≤ (ell n : ℝ) := by exact_mod_cast hge
    have hL' : 1 < (L : ℝ) * (2 * ε ^ 2) := (div_lt_iff₀ (by positivity)).1 hL
    nlinarith
  let mB : ℕ → ℕ := fun n =>
    ((Finset.range (n + 1)).filter (fun m => GoodB m n)).max'
      ⟨0, Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.succ_pos n), hGoodB0 n⟩⟩
  let β : ℕ → ℝ := fun n => 2 / ((mB n : ℝ) + 1)
  have hβ_pos : ∀ n, 0 < β n := fun n => by dsimp only [β]; positivity
  have hβ_prop : ∀ n (x : Matrix (Fin (d n)) (Fin (d n)) ℂ),
      ‖Matrix.toEuclideanCLM (n := Fin (d n)) (𝕜 := ℂ) x‖ ≤ 1 →
      Real.sqrt (q n (x - Φ n x)) ≤ (1 / Real.sqrt κ) * Real.sqrt (E n x) + β n ∧
      E n (Φ n x) ≤ (β n) ^ 2 := fun n =>
    (Finset.mem_filter.1 (Finset.max'_mem ((Finset.range (n + 1)).filter (fun m => GoodB m n))
      ⟨0, Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.succ_pos n), hGoodB0 n⟩⟩)).2
  have hβ_lim : Tendsto β (hyperfilter ℕ) (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_gt (2 / ε)
    filter_upwards [hGoodB_ev M,
      OMA.R_Green100_green_100_parts_ii_R1_H2_R1_H2_R1_H2_R1_H3_R1.hyperfilter_le_atTop
        (Filter.eventually_ge_atTop M)] with n hGM hnM
    have hgeM : M ≤ mB n :=
      Finset.le_max' _ M (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hGM⟩)
    have hgeM' : (M : ℝ) ≤ (mB n : ℝ) := by exact_mod_cast hgeM
    rw [Real.dist_eq, sub_zero, abs_of_pos (hβ_pos n)]
    dsimp only [β]
    rw [div_lt_iff₀ (by positivity)]
    have hM' : 2 < (M : ℝ) * ε := (div_lt_iff₀ hε).1 hM
    nlinarith
  let α : ℕ → ℝ := fun n => 8 * Real.sqrt (β n) + 2 * β n
  have hα_pos : ∀ n, 0 < α n := fun n => by dsimp only [α]; have := hβ_pos n; positivity
  have hα_lim : Tendsto α (hyperfilter ℕ) (𝓝 0) := by
    have hcont : Continuous (fun t : ℝ => 8 * Real.sqrt t + 2 * t) := by fun_prop
    have h0 : 8 * Real.sqrt (0 : ℝ) + 2 * (0 : ℝ) = 0 := by simp
    rw [← h0]; exact (hcont.tendsto 0).comp hβ_lim
  -- Coordinatewise repair projection r n
  have hr_ex : ∀ n : ℕ, ∃ rn : Matrix (Fin (d n)) (Fin (d n)) ℂ,
      (star rn = rn ∧ rn * rn = rn) ∧
      ((1 - rn).trace).re / (d n : ℝ) ≤ α n ∧
      ∀ p : Matrix (Fin (d n)) (Fin (d n)) ℂ,
        star p = p → p * p = p → p * rn = p →
        E n p ≤ (κ / 64) * ((p.trace).re / (d n : ℝ)) →
        ∃ f : Matrix (Fin (d n)) (Fin (d n)) ℂ,
          star f = f ∧ f * f = f ∧
          q n (f - p) ≤ (36 / κ) * E n p ∧
          (1 / 3 : ℝ) * (p.trace).re ≤ (f.trace).re ∧
          (f.trace).re ≤ (5 / 3 : ℝ) * (p.trace).re ∧
          E n f ≤ α n * ((p.trace).re / (d n : ℝ)) := by
    intro n
    have hdn : (0 : ℝ) < (d n : ℝ) := Nat.cast_pos.2 (hd n)
    have hq_ss : ∀ y, q n y = ss y / (d n : ℝ) := fun _ => rfl
    have hE_ss : ∀ y, E n y = (1 / (4 * (Fintype.card ι : ℝ))) *
        ∑ a : ι, ss ((u a n : Matrix (Fin (d n)) (Fin (d n)) ℂ) * y - y * (u a n : Matrix (Fin (d n)) (Fin (d n)) ℂ)) / (d n : ℝ) :=
      fun _ => rfl
    have hq_nn : ∀ y, 0 ≤ q n y := fun y => div_nonneg (ss_nonneg y) hdn.le
    have hE_nn : ∀ y, 0 ≤ E n y := fun y =>
      mul_nonneg (div_nonneg zero_le_one (mul_nonneg (by norm_num) hι_pos.le))
        (Finset.sum_nonneg fun _ _ => hq_nn _)
    have : Nonempty (Fin (d n)) := ⟨⟨0, hd n⟩⟩
    let DBad : Matrix (Fin (d n)) (Fin (d n)) ℂ → Prop := fun p =>
      IsProj p ∧ p ≠ 0 ∧ α n * ((p.trace).re / (d n : ℝ)) ≤ E n p ∧
      (2 / Real.sqrt κ) * Real.sqrt (E n p) < Real.sqrt (q n (p - Φ n p))
    let EBad : Matrix (Fin (d n)) (Fin (d n)) ℂ → Prop := fun p =>
      IsProj p ∧ p ≠ 0 ∧ ((α n) ^ 2 / 36) * ((p.trace).re / (d n : ℝ)) < E n (Φ n p)
    obtain ⟨m1, p1, hp1_bad, hp1_orth, hp1_max⟩ := max_orth_bad_family DBad (fun p h => ⟨h.1, h.2.1⟩)
    obtain ⟨m2, p2, hp2_bad, hp2_orth, hp2_max⟩ := max_orth_bad_family EBad (fun p h => ⟨h.1, h.2.1⟩)
    let b := ∑ i : Fin m1, p1 i
    let c := ∑ i : Fin m2, p2 i
    have hb_proj : IsProj b := proj_finset_sum Finset.univ p1 (fun i _ => (hp1_bad i).1) (fun i _ j _ hij => hp1_orth i j hij)
    have hc_proj : IsProj c := proj_finset_sum Finset.univ p2 (fun i _ => (hp2_bad i).1) (fun i _ j _ hij => hp2_orth i j hij)
    -- Bound trace of b via Rademacher averaging + Minkowski
    have hb_tr : (b.trace).re / (d n : ℝ) ≤ κ * (β n) ^ 2 / α n := by
      by_cases hm1 : m1 = 0
      · subst hm1; simp only [b, Finset.univ_eq_empty, Finset.sum_empty, Matrix.trace_zero, Complex.zero_re, zero_div]
        have := hβ_pos n; have := hα_pos n; positivity
      · have hm1_pos : 0 < m1 := Nat.pos_of_ne_zero hm1
        let X : (Fin m1 → Bool) → Matrix (Fin (d n)) (Fin (d n)) ℂ := fun ε =>
          ∑ i : Fin m1, (if ε i then (1 : ℂ) else -1) • p1 i
        have hX_con : ∀ ε, ‖Matrix.toEuclideanCLM (n := Fin (d n)) (𝕜 := ℂ) (X ε)‖ ≤ 1 := fun ε =>
          rademacher_sum_contraction (fun i => (hp1_bad i).1) hp1_orth ε
        have havg_dist : (∑ ε : Fin m1 → Bool, q n (X ε - Φ n (X ε))) = (2 ^ m1 : ℝ) * ∑ i : Fin m1, q n (p1 i - Φ n (p1 i)) := by
          have hsub : ∀ ε, X ε - Φ n (X ε) = ∑ i : Fin m1, (if ε i then (1 : ℂ) else -1) • (p1 i - Φ n (p1 i)) := fun ε => by
            dsimp only [X]; rw [map_sum, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_sub]
          simp_rw [hq_ss]
          rw [← Finset.sum_div, Finset.sum_congr rfl fun ε _ => by rw [hsub ε],
            rademacher_avg_ss (fun i => p1 i - Φ n (p1 i)), mul_div_assoc, Finset.sum_div]
        have havg_E : (∑ ε : Fin m1 → Bool, E n (X ε)) = (2 ^ m1 : ℝ) * ∑ i : Fin m1, E n (p1 i) := by
          simp_rw [hE_ss]
          rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_assoc, mul_comm (2 ^ m1 : ℝ), mul_assoc]
          refine congrArg ((1 / (4 * (Fintype.card ι : ℝ))) * ·) ?_
          rw [Finset.sum_comm]
          conv_rhs => rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← Finset.sum_div, ← Finset.sum_div, ← mul_div_assoc]
          refine congrArg (fun x : ℝ => x / (d n : ℝ)) ?_
          have hcomm : ∀ ε, (u a n : Matrix (Fin (d n)) (Fin (d n)) ℂ) * X ε - X ε * (u a n : Matrix (Fin (d n)) (Fin (d n)) ℂ) =
              ∑ i : Fin m1, (if ε i then (1 : ℂ) else -1) •
                ((u a n : Matrix (Fin (d n)) (Fin (d n)) ℂ) * p1 i - p1 i * (u a n : Matrix (Fin (d n)) (Fin (d n)) ℂ)) := fun ε => by
            dsimp only [X]; rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun i _ => by rw [Matrix.mul_smul, Matrix.smul_mul, smul_sub]
          rw [Finset.sum_congr rfl fun ε _ => by rw [hcomm ε]]
          exact rademacher_avg_ss _
        -- Apply Minkowski / Cauchy-Schwarz on Fin m1 -> Bool
        have hmink : Real.sqrt (∑ i : Fin m1, q n (p1 i - Φ n (p1 i))) ≤
            (1 / Real.sqrt κ) * Real.sqrt (∑ i : Fin m1, E n (p1 i)) + β n := by
          have h2m : (0 : ℝ) < (2 ^ m1 : ℝ) := by positivity
          have hsq : (∑ ε : Fin m1 → Bool, q n (X ε - Φ n (X ε))) ≤
              ∑ ε : Fin m1 → Bool, ((1 / Real.sqrt κ) * Real.sqrt (E n (X ε)) + β n) ^ 2 := by
            refine Finset.sum_le_sum fun ε _ => ?_
            have h1 := (hβ_prop n (X ε) (hX_con ε)).1
            have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
            rwa [Real.sq_sqrt (hq_nn _)] at h2
          have hexp_sum : ∑ ε : Fin m1 → Bool, ((1 / Real.sqrt κ) * Real.sqrt (E n (X ε)) + β n) ^ 2 ≤
              (2 ^ m1 : ℝ) * ((1 / Real.sqrt κ) * Real.sqrt (∑ i : Fin m1, E n (p1 i)) + β n) ^ 2 := by
            have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m1 → Bool))
              (fun ε => Real.sqrt (E n (X ε))) (fun _ => (1 : ℝ))
            have hrt_cs : ∑ ε : Fin m1 → Bool, Real.sqrt (E n (X ε)) ≤
                Real.sqrt (∑ ε : Fin m1 → Bool, E n (X ε)) * Real.sqrt (2 ^ m1 : ℝ) := by
              have h1 := Real.sqrt_le_sqrt hcs
              rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (by norm_num))] at h1
              simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
                Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at h1
              rw [Finset.sum_congr rfl fun ε _ => Real.sq_sqrt (hE_nn _),
                Real.sqrt_mul (Finset.sum_nonneg fun ε _ => hE_nn _)] at h1
              exact h1
            have hsum_sq : ∑ ε : Fin m1 → Bool, ((1 / Real.sqrt κ) * Real.sqrt (E n (X ε)) + β n) ^ 2 =
                (1 / κ) * (∑ ε : Fin m1 → Bool, E n (X ε)) +
                2 * (1 / Real.sqrt κ) * β n * (∑ ε : Fin m1 → Bool, Real.sqrt (E n (X ε))) +
                (2 ^ m1 : ℝ) * (β n) ^ 2 := by
              have h1 : ∀ ε, ((1 / Real.sqrt κ) * Real.sqrt (E n (X ε)) + β n) ^ 2 =
                  (1 / κ) * E n (X ε) + 2 * (1 / Real.sqrt κ) * β n * Real.sqrt (E n (X ε)) + (β n) ^ 2 := fun ε => by
                rw [add_sq, mul_pow, one_div, inv_pow, Real.sq_sqrt hκ_pos.le, Real.sq_sqrt (hE_nn _)]; ring
              rw [Finset.sum_congr rfl fun ε _ => h1 ε, Finset.sum_add_distrib, Finset.sum_add_distrib]
              rw [← Finset.mul_sum (f := fun ε => E n (X ε)),
                ← Finset.mul_sum (f := fun ε => Real.sqrt (E n (X ε))),
                Finset.sum_const, Finset.card_univ, Fintype.card_fun,
                Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
            rw [hsum_sq, havg_E]
            have hrt_eq : Real.sqrt ((2 ^ m1 : ℝ) * ∑ i : Fin m1, E n (p1 i)) * Real.sqrt (2 ^ m1 : ℝ) =
                (2 ^ m1 : ℝ) * Real.sqrt (∑ i : Fin m1, E n (p1 i)) := by
              rw [Real.sqrt_mul h2m.le]
              calc Real.sqrt (2 ^ m1 : ℝ) * Real.sqrt (∑ i : Fin m1, E n (p1 i)) * Real.sqrt (2 ^ m1 : ℝ)
                  = (Real.sqrt (2 ^ m1 : ℝ) * Real.sqrt (2 ^ m1 : ℝ)) * Real.sqrt (∑ i : Fin m1, E n (p1 i)) := by ring
                _ = (2 ^ m1 : ℝ) * Real.sqrt (∑ i : Fin m1, E n (p1 i)) := by rw [Real.mul_self_sqrt h2m.le]
            rw [havg_E, hrt_eq] at hrt_cs
            have hmid : 2 * (1 / Real.sqrt κ) * β n * (∑ ε : Fin m1 → Bool, Real.sqrt (E n (X ε))) ≤
                2 * (1 / Real.sqrt κ) * β n * ((2 ^ m1 : ℝ) * Real.sqrt (∑ i : Fin m1, E n (p1 i))) :=
              mul_le_mul_of_nonneg_left hrt_cs
                (mul_nonneg (mul_nonneg (by norm_num) (div_nonneg zero_le_one (Real.sqrt_nonneg _))) (hβ_pos n).le)
            have hRHS : (2 ^ m1 : ℝ) * ((1 / Real.sqrt κ) * Real.sqrt (∑ i : Fin m1, E n (p1 i)) + β n) ^ 2 =
                (1 / κ) * ((2 ^ m1 : ℝ) * ∑ i : Fin m1, E n (p1 i)) +
                2 * (1 / Real.sqrt κ) * β n * ((2 ^ m1 : ℝ) * Real.sqrt (∑ i : Fin m1, E n (p1 i))) +
                (2 ^ m1 : ℝ) * (β n) ^ 2 := by
              have hS_nn : 0 ≤ ∑ i : Fin m1, E n (p1 i) := Finset.sum_nonneg fun _ _ => hE_nn _
              rw [add_sq, mul_pow, one_div, inv_pow, Real.sq_sqrt hκ_pos.le, Real.sq_sqrt hS_nn]; ring
            linarith only [hmid, hRHS]
          rw [havg_dist] at hsq
          have hdiv := le_of_mul_le_mul_left (hsq.trans hexp_sum) h2m
          have hrt := Real.sqrt_le_sqrt hdiv
          have hrhs_nn : 0 ≤ (1 / Real.sqrt κ) * Real.sqrt (∑ i : Fin m1, E n (p1 i)) + β n :=
            add_nonneg (mul_nonneg (div_nonneg zero_le_one (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)) (hβ_pos n).le
          rwa [Real.sqrt_sq hrhs_nn] at hrt
        -- Strict lower bound from distance-badness
        have hstrict : (2 / Real.sqrt κ) * Real.sqrt (∑ i : Fin m1, E n (p1 i)) <
            Real.sqrt (∑ i : Fin m1, q n (p1 i - Φ n (p1 i))) := by
          have hterm : ∀ i : Fin m1, (4 / κ) * E n (p1 i) < q n (p1 i - Φ n (p1 i)) := fun i => by
            have h1 := (hp1_bad i).2.2.2
            have hlhs_nn : 0 ≤ (2 / Real.sqrt κ) * Real.sqrt (E n (p1 i)) :=
              mul_nonneg (div_nonneg (by norm_num) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
            have hsq := pow_lt_pow_left₀ h1 hlhs_nn (by norm_num : 2 ≠ 0)
            rw [mul_pow, div_pow, Real.sq_sqrt hκ_pos.le, Real.sq_sqrt (hE_nn _), Real.sq_sqrt (hq_nn _)] at hsq
            norm_num at hsq; exact hsq
          have hsum_lt : (4 / κ) * ∑ i : Fin m1, E n (p1 i) < ∑ i : Fin m1, q n (p1 i - Φ n (p1 i)) := by
            rw [Finset.mul_sum]
            exact Finset.sum_lt_sum_of_nonempty ⟨⟨0, hm1_pos⟩, Finset.mem_univ _⟩ fun i _ => hterm i
          have hS_nn : 0 ≤ ∑ i : Fin m1, E n (p1 i) := Finset.sum_nonneg fun _ _ => hE_nn _
          have hrt := Real.sqrt_lt_sqrt (mul_nonneg (div_nonneg (by norm_num) hκ_pos.le) hS_nn) hsum_lt
          have hL : Real.sqrt ((4 / κ) * ∑ i : Fin m1, E n (p1 i)) = (2 / Real.sqrt κ) * Real.sqrt (∑ i : Fin m1, E n (p1 i)) := by
            rw [Real.sqrt_mul (div_nonneg (by norm_num) hκ_pos.le), Real.sqrt_div (by norm_num), show Real.sqrt (4 : ℝ) = 2 by norm_num]
          rwa [hL] at hrt
        have hE_sum_le : ∑ i : Fin m1, E n (p1 i) ≤ κ * (β n) ^ 2 := by
          have h1 : (1 / Real.sqrt κ) * Real.sqrt (∑ i : Fin m1, E n (p1 i)) ≤ β n := by
            have h2 := hstrict.le.trans hmink
            have heq2 : (2 / Real.sqrt κ) * Real.sqrt (∑ i : Fin m1, E n (p1 i)) =
                2 * ((1 / Real.sqrt κ) * Real.sqrt (∑ i : Fin m1, E n (p1 i))) := by ring
            linarith only [h2, heq2]
          have h1_nn : 0 ≤ (1 / Real.sqrt κ) * Real.sqrt (∑ i : Fin m1, E n (p1 i)) :=
            mul_nonneg (div_nonneg zero_le_one (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
          have hsq := pow_le_pow_left₀ h1_nn h1 2
          have hS_nn : 0 ≤ ∑ i : Fin m1, E n (p1 i) := Finset.sum_nonneg fun _ _ => hE_nn _
          rw [mul_pow, one_div, inv_pow, Real.sq_sqrt hκ_pos.le, Real.sq_sqrt hS_nn] at hsq
          have h2 := mul_le_mul_of_nonneg_left hsq hκ_pos.le
          rwa [← mul_assoc, mul_inv_cancel₀ hκ_pos.ne', one_mul] at h2
        have htr_sum : α n * ((b.trace).re / (d n : ℝ)) ≤ ∑ i : Fin m1, E n (p1 i) := by
          dsimp only [b]; rw [Matrix.trace_sum, Complex.re_sum, Finset.sum_div, Finset.mul_sum]
          exact Finset.sum_le_sum fun i _ => (hp1_bad i).2.2.1
        rw [le_div_iff₀ (hα_pos n)]; linarith only [hE_sum_le, htr_sum]
    -- Bound trace of c via Rademacher averaging
    have hc_tr : (c.trace).re / (d n : ℝ) ≤ 36 * (β n) ^ 2 / (α n) ^ 2 := by
      by_cases hm2 : m2 = 0
      · subst hm2; simp only [c, Finset.univ_eq_empty, Finset.sum_empty, Matrix.trace_zero, Complex.zero_re, zero_div]
        exact div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _)
      · have hm2_pos : 0 < m2 := Nat.pos_of_ne_zero hm2
        let Y : (Fin m2 → Bool) → Matrix (Fin (d n)) (Fin (d n)) ℂ := fun ε =>
          ∑ i : Fin m2, (if ε i then (1 : ℂ) else -1) • p2 i
        have hY_con : ∀ ε, ‖Matrix.toEuclideanCLM (n := Fin (d n)) (𝕜 := ℂ) (Y ε)‖ ≤ 1 := fun ε =>
          rademacher_sum_contraction (fun i => (hp2_bad i).1) hp2_orth ε
        have havg_E : (∑ ε : Fin m2 → Bool, E n (Φ n (Y ε))) = (2 ^ m2 : ℝ) * ∑ i : Fin m2, E n (Φ n (p2 i)) := by
          simp_rw [hE_ss]
          rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_assoc, mul_comm (2 ^ m2 : ℝ), mul_assoc]
          refine congrArg ((1 / (4 * (Fintype.card ι : ℝ))) * ·) ?_
          rw [Finset.sum_comm]
          conv_rhs => rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← Finset.sum_div, ← Finset.sum_div, ← mul_div_assoc]
          refine congrArg (fun x : ℝ => x / (d n : ℝ)) ?_
          have hcomm : ∀ ε, (u a n : Matrix (Fin (d n)) (Fin (d n)) ℂ) * Φ n (Y ε) - Φ n (Y ε) * (u a n : Matrix (Fin (d n)) (Fin (d n)) ℂ) =
              ∑ i : Fin m2, (if ε i then (1 : ℂ) else -1) •
                ((u a n : Matrix (Fin (d n)) (Fin (d n)) ℂ) * Φ n (p2 i) - Φ n (p2 i) * (u a n : Matrix (Fin (d n)) (Fin (d n)) ℂ)) := fun ε => by
            dsimp only [Y]; rw [map_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun i _ => by rw [map_smul, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
          rw [Finset.sum_congr rfl fun ε _ => by rw [hcomm ε]]
          exact rademacher_avg_ss _
        have hsum_le : ∑ i : Fin m2, E n (Φ n (p2 i)) ≤ (β n) ^ 2 := by
          have h2m : (0 : ℝ) < (2 ^ m2 : ℝ) := by positivity
          have h1 : ∑ ε : Fin m2 → Bool, E n (Φ n (Y ε)) ≤ (2 ^ m2 : ℝ) * (β n) ^ 2 := by
            calc _ ≤ ∑ _ε : Fin m2 → Bool, (β n) ^ 2 := Finset.sum_le_sum fun ε _ => (hβ_prop n (Y ε) (hY_con ε)).2
              _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
                  Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
          rw [havg_E] at h1; exact le_of_mul_le_mul_left h1 h2m
        have htr_sum : ((α n) ^ 2 / 36) * ((c.trace).re / (d n : ℝ)) ≤ ∑ i : Fin m2, E n (Φ n (p2 i)) := by
          dsimp only [c]; rw [Matrix.trace_sum, Complex.re_sum, Finset.sum_div, Finset.mul_sum]
          exact Finset.sum_le_sum fun i _ => (hp2_bad i).2.2.le
        rw [le_div_iff₀ (sq_pos_of_pos (hα_pos n))]; linarith
    -- Form join J = b ∨ c and set rn = 1 - J
    obtain ⟨J, hJ, hbJ, hcJ, hJ_tr⟩ := proj_join_exists hb_proj hc_proj
    let rn := 1 - J
    have hrn : IsProj rn := hJ.one_sub
    have h1rn_tr : ((1 - rn).trace).re / (d n : ℝ) ≤ α n := by
      have h1rn : 1 - rn = J := by dsimp only [rn]; abel
      rw [h1rn]
      have hJ_div : (J.trace).re / (d n : ℝ) ≤ (b.trace).re / (d n : ℝ) + (c.trace).re / (d n : ℝ) := by
        rw [← add_div]; exact div_le_div_of_nonneg_right hJ_tr hdn.le
      have hβp := hβ_pos n; have hαp := hα_pos n
      have hterm1 : κ * (β n) ^ 2 / α n ≤ α n / 4 := by
        rw [div_le_iff₀ hαp]
        have h1 : 2 * β n ≤ α n := by dsimp only [α]; linarith [Real.sqrt_nonneg (β n)]
        nlinarith [sq_nonneg (β n)]
      have hterm2 : 36 * (β n) ^ 2 / (α n) ^ 2 ≤ (9 / 32 : ℝ) * α n := by
        rw [div_le_iff₀ (sq_pos_of_pos hαp)]
        have h1 : 8 * Real.sqrt (β n) ≤ α n := by dsimp only [α]; linarith
        have h2 : 2 * β n ≤ α n := by dsimp only [α]; linarith [Real.sqrt_nonneg (β n)]
        have hsq : 64 * β n ≤ (α n) ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) h1 2
          rw [mul_pow, Real.sq_sqrt hβp.le] at this; norm_num at this; exact this
        have h3 : 36 * (β n) ^ 2 ≤ (9 / 16 : ℝ) * β n * (α n) ^ 2 := by nlinarith
        nlinarith
      linarith
    refine ⟨rn, ⟨hrn.1, hrn.2⟩, h1rn_tr, ?_⟩
    intro p hp1 hp2 hpr hEp
    have hp : IsProj p := ⟨hp1, hp2⟩
    by_cases hp0 : p = 0
    · subst hp0
      refine ⟨0, by simp, by simp, by simp [q, E], by simp, by simp, by simp [E, q]⟩
    · by_cases hE_small : E n p ≤ α n * ((p.trace).re / (d n : ℝ))
      · refine ⟨p, hp1, hp2, ?_, ?_, ?_, hE_small⟩
        · simp only [sub_self, q, Matrix.zero_apply, norm_zero, sq, mul_zero, Finset.sum_const_zero, zero_div]
          exact mul_nonneg (div_nonneg (by norm_num) hκ_pos.le) (hE_nn p)
        · have := posSemidef_re_trace_nonneg hp.posSemidef; linarith
        · have := posSemidef_re_trace_nonneg hp.posSemidef; linarith
      · push Not at hE_small
        have hp_le_1b : p * (1 - b) = p := by
          have hJ1 : J * rn = 0 := by dsimp only [rn]; rw [mul_sub, mul_one, hJ.2, sub_self]
          have hb_rn : b * rn = 0 := by rw [← hbJ, Matrix.mul_assoc, hJ1, mul_zero]
          have hrn_b : rn * b = 0 := by have := congrArg star hb_rn; rwa [star_mul, hrn.1, hb_proj.1, star_zero] at this
          have hpb : p * b = 0 := by rw [← hpr, Matrix.mul_assoc, hrn_b, mul_zero]
          rw [mul_sub, mul_one, hpb, sub_zero]
        have hp_le_1c : p * (1 - c) = p := by
          have hJ1 : J * rn = 0 := by dsimp only [rn]; rw [mul_sub, mul_one, hJ.2, sub_self]
          have hc_rn : c * rn = 0 := by rw [← hcJ, Matrix.mul_assoc, hJ1, mul_zero]
          have hrn_c : rn * c = 0 := by have := congrArg star hc_rn; rwa [star_mul, hrn.1, hc_proj.1, star_zero] at this
          have hpc : p * c = 0 := by rw [← hpr, Matrix.mul_assoc, hrn_c, mul_zero]
          rw [mul_sub, mul_one, hpc, sub_zero]
        have hnot_D : ¬ DBad p := fun h => hp1_max p h hp_le_1b
        have hnot_E : ¬ EBad p := fun h => hp2_max p h hp_le_1c
        have hdist_z : q n (Φ n p - p) ≤ (4 / κ) * E n p := by
          have h1 : Real.sqrt (q n (p - Φ n p)) ≤ (2 / Real.sqrt κ) * Real.sqrt (E n p) := by
            by_contra hlt; push Not at hlt; exact hnot_D ⟨hp, hp0, hE_small.le, hlt⟩
          have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
          rw [Real.sq_sqrt (hq_nn _), mul_pow, div_pow, Real.sq_sqrt hκ_pos.le, Real.sq_sqrt (hE_nn _)] at hsq
          have hsym : q n (Φ n p - p) = q n (p - Φ n p) := by
            dsimp only [q]; congr 1; exact (by rw [← ss_neg, neg_sub] : ss (Φ n p - p) = ss (p - Φ n p))
          norm_num at hsq; linarith only [hsq, hsym]
        have hE_z : E n (Φ n p) ≤ ((α n) ^ 2 / 36) * ((p.trace).re / (d n : ℝ)) := by
          by_contra hlt; push Not at hlt; exact hnot_E ⟨hp, hp0, hlt⟩
        let z := Φ n p
        have hz_psd : z.PosSemidef := (hTn_ucp n).2.1 (ell n) p hp.posSemidef
        have hz_le1 : (1 - z).PosSemidef := by
          have h1 : 1 - z = Φ n (1 - p) := by dsimp only [z, Φ]; rw [map_sub, (hTn_ucp n).1]
          rw [h1]; exact (hTn_ucp n).2.1 (ell n) (1 - p) hp.one_sub.posSemidef
        have hz_tr : z.trace = p.trace := (hTn_ucp n).2.2 (ell n) p
        -- Spectral coarea on [1/3, 2/3]
        obtain ⟨s, ⟨hs_lo, hs_hi⟩, _, hs_E⟩ :=
          spectral_coarea_family (u := fun a => (u a n : Matrix (Fin (d n)) (Fin (d n)) ℂ))
            (fun a => (u a n).2) (fun _ : Unit => z) (fun _ => hz_psd) (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (1 / 3 : ℝ) < 2 / 3)
        let f := hermFn z hz_psd.isHermitian (fun t => if s ≤ t then 1 else 0)
        have hf : IsProj f := IsProj.hermFn_indicator z hz_psd.isHermitian (fun t => s ≤ t)
        have hE_conv : ∀ y : Matrix (Fin (d n)) (Fin (d n)) ℂ,
            energy (fun a => (u a n : Matrix (Fin (d n)) (Fin (d n)) ℂ)) y = E n y := fun y => by
          dsimp only [energy, E, q, ss]; simp only [Fintype.card_fin]
          rw [← Finset.sum_div]; field_simp [hι_pos.ne', hdn.ne']
        have hf_E : E n f ≤ α n * ((p.trace).re / (d n : ℝ)) := by
          simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, hE_conv] at hs_E
          dsimp only [ntrace] at hs_E; simp only [Fintype.card_fin] at hs_E
          rw [hz_tr] at hs_E
          have hp_tr_nn : 0 ≤ (p.trace).re / (d n : ℝ) := div_nonneg (posSemidef_re_trace_nonneg hp.posSemidef) hdn.le
          have h1 : (1 / (2 / 3 - 1 / 3 : ℝ)) * Real.sqrt ((((p.trace).re / (d n : ℝ)) / (2 * (1 / 3 : ℝ))) * E n z) ≤
              6 * Real.sqrt (((p.trace).re / (d n : ℝ)) * E n z) := by
            have hcoeff : (1 / (2 / 3 - 1 / 3 : ℝ)) = 3 := by norm_num
            rw [hcoeff]
            have hrt : Real.sqrt ((((p.trace).re / (d n : ℝ)) / (2 * (1 / 3 : ℝ))) * E n z) ≤
                2 * Real.sqrt (((p.trace).re / (d n : ℝ)) * E n z) := by
              rw [show (((p.trace).re / (d n : ℝ)) / (2 * (1 / 3 : ℝ))) * E n z =
                  (3 / 2 : ℝ) * (((p.trace).re / (d n : ℝ)) * E n z) by ring,
                Real.sqrt_mul (by norm_num)]
              have hrt32 : Real.sqrt (3 / 2 : ℝ) ≤ 2 := by
                have := Real.sqrt_le_sqrt (by norm_num : (3 / 2 : ℝ) ≤ 4)
                rwa [show Real.sqrt (4 : ℝ) = 2 by norm_num] at this
              exact mul_le_mul_of_nonneg_right hrt32 (Real.sqrt_nonneg _)
            linarith
          have h2 : 6 * Real.sqrt (((p.trace).re / (d n : ℝ)) * E n z) ≤ α n * ((p.trace).re / (d n : ℝ)) := by
            have hprod : ((p.trace).re / (d n : ℝ)) * E n z ≤ ((α n / 6) * ((p.trace).re / (d n : ℝ))) ^ 2 := by
              have := mul_le_mul_of_nonneg_left hE_z hp_tr_nn
              linarith [show ((p.trace).re / (d n : ℝ)) * (((α n) ^ 2 / 36) * ((p.trace).re / (d n : ℝ))) =
                ((α n / 6) * ((p.trace).re / (d n : ℝ))) ^ 2 by ring]
            have hrt := Real.sqrt_le_sqrt hprod
            rw [Real.sqrt_sq (by have := hα_pos n; positivity)] at hrt
            linarith
          exact hs_E.trans (h1.trans h2)
        have hf_dist : q n (f - p) ≤ (36 / κ) * E n p := by
          have h9 := spectral_cut_dist_le_nine hz_psd hz_le1 hp hs_lo.le hs_hi.le
          have h9q : q n (f - p) ≤ 9 * q n (z - p) := by
            dsimp only [q]; rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right h9 hdn.le
          have h36 : 9 * ((4 / κ) * E n p) = (36 / κ) * E n p := by ring
          linarith
        have hf_tr_diff : |(f.trace).re - (p.trace).re| / (d n : ℝ) ≤ (9 / 16 : ℝ) * ((p.trace).re / (d n : ℝ)) := by
          have h1 := proj_abs_trace_sub_le_dist_sq hf hp
          have h2 : |(f.trace).re - (p.trace).re| / (d n : ℝ) ≤ q n (f - p) :=
            div_le_div_of_nonneg_right h1 hdn.le
          have h3 : (36 / κ) * E n p ≤ (36 / κ) * ((κ / 64) * ((p.trace).re / (d n : ℝ))) :=
            mul_le_mul_of_nonneg_left hEp (by positivity)
          have h4 : (36 / κ) * ((κ / 64) * ((p.trace).re / (d n : ℝ))) = (9 / 16 : ℝ) * ((p.trace).re / (d n : ℝ)) := by
            field_simp [hκ_pos.ne']; ring
          linarith
        have htr_abs : |(f.trace).re - (p.trace).re| ≤ (9 / 16 : ℝ) * (p.trace).re := by
          have h1 := mul_le_mul_of_nonneg_right hf_tr_diff hdn.le
          rwa [div_mul_cancel₀ _ hdn.ne', mul_div_assoc', div_mul_cancel₀ _ hdn.ne'] at h1
        have hlo : (1 / 3 : ℝ) * (p.trace).re ≤ (f.trace).re := by
          have := (abs_le.1 htr_abs).1; have := posSemidef_re_trace_nonneg hp.posSemidef; linarith
        have hhi : (f.trace).re ≤ (5 / 3 : ℝ) * (p.trace).re := by
          have := (abs_le.1 htr_abs).2; have := posSemidef_re_trace_nonneg hp.posSemidef; linarith
        exact ⟨f, hf.1, hf.2, hf_dist, hlo, hhi, hf_E⟩
  choose r hr hr_tr hr_rep using hr_ex
  exact ⟨r, α, hr, hα_pos, hα_lim, hr_tr, hr_rep⟩

end OMA.Proof_Green100_H3_R1_H1

theorem OMA.solution : OMA.R_Green100_green_100_parts_ii_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := OMA.Proof_Green100_H3_R1_H1.proof_H1
