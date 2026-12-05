import OMAStatements.S_mo_323233
import Mathlib.GroupTheory.Coxeter.Inversion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Matrix.Spectrum

namespace MO323233

open CoxeterSystem

section TitsRep

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {W : Type*} [Group W]
variable {M : CoxeterMatrix ι} (S : CoxeterSystem M W)

/-- The symmetric Coxeter bilinear matrix `Bmat M i j = -cos(pi / M i j)` (or `-1` if `M i j = 0`). -/
noncomputable def Bmat (M : CoxeterMatrix ι) (i j : ι) : ℝ :=
  if M i j = 0 then -1 else -Real.cos (Real.pi / (M i j : ℝ))

omit [Fintype ι] [DecidableEq ι] in
lemma Bmat_symm (M : CoxeterMatrix ι) (i j : ι) : Bmat M i j = Bmat M j i := by
  simp only [Bmat, M.symmetric i j]

omit [Fintype ι] [DecidableEq ι] in
@[simp]
lemma Bmat_diag (M : CoxeterMatrix ι) (i : ι) : Bmat M i i = 1 := by
  simp [Bmat]

omit [Fintype ι] [DecidableEq ι] in
lemma Bmat_eq_zero_of_two (M : CoxeterMatrix ι) {i j : ι} (h : M i j = 2) : Bmat M i j = 0 := by
  simp [Bmat, h]

omit [Fintype ι] [DecidableEq ι] in
lemma Bmat_nonpos_of_ne (M : CoxeterMatrix ι) {i j : ι} (h : i ≠ j) : Bmat M i j ≤ 0 := by
  unfold Bmat
  split_ifs with h0
  · linarith
  · have hne1 : M i j ≠ 1 := M.off_diagonal i j h
    have hge2 : (2 : ℝ) ≤ (M i j : ℝ) := by
      exact_mod_cast (show 2 ≤ M i j by omega)
    have hle : Real.pi / (M i j : ℝ) ≤ Real.pi / 2 :=
      div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) hge2
    have hnn : 0 ≤ Real.pi / (M i j : ℝ) := by positivity
    have hcos : 0 ≤ Real.cos (Real.pi / (M i j : ℝ)) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hle⟩
    linarith

omit [Fintype ι] [DecidableEq ι] in
lemma Bmat_neg_of_ne_two (M : CoxeterMatrix ι) {i j : ι} (hne : i ≠ j) (h2 : M i j ≠ 2) :
    Bmat M i j < 0 := by
  unfold Bmat
  split_ifs with h0
  · linarith
  · have hne1 : M i j ≠ 1 := M.off_diagonal i j hne
    have hge3 : (3 : ℝ) ≤ (M i j : ℝ) := by
      exact_mod_cast (show 3 ≤ M i j by omega)
    have hlt : Real.pi / (M i j : ℝ) < Real.pi / 2 :=
      div_lt_div_of_pos_left Real.pi_pos (by positivity) (by linarith)
    have hpos : 0 < Real.pi / (M i j : ℝ) := by positivity
    have hcos : 0 < Real.cos (Real.pi / (M i j : ℝ)) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlt⟩
    linarith

omit [Fintype ι] [DecidableEq ι] in
lemma Bmat_le_neg_half_of_ne_two (M : CoxeterMatrix ι) {i j : ι} (hne : i ≠ j) (h2 : M i j ≠ 2) :
    Bmat M i j ≤ -(1 / 2 : ℝ) := by
  unfold Bmat
  split_ifs with h0
  · linarith
  · have hne1 : M i j ≠ 1 := M.off_diagonal i j hne
    have hge3 : (3 : ℝ) ≤ (M i j : ℝ) := by
      exact_mod_cast (show 3 ≤ M i j by omega)
    have hle : Real.pi / (M i j : ℝ) ≤ Real.pi / 3 :=
      div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) hge3
    have hnn : 0 ≤ Real.pi / (M i j : ℝ) := by positivity
    have hcos : Real.cos (Real.pi / 3) ≤ Real.cos (Real.pi / (M i j : ℝ)) :=
      Real.strictAntiOn_cos.antitoneOn ⟨hnn, by linarith [Real.pi_pos]⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ hle
    rw [Real.cos_pi_div_three] at hcos
    linarith

omit [Fintype ι] [DecidableEq ι] in
lemma Bmat_eq_zero_iff (M : CoxeterMatrix ι) {i j : ι} : Bmat M i j = 0 ↔ M i j = 2 := by
  constructor
  · intro h
    by_cases hij : i = j
    · subst hij; simp at h
    · by_contra h2
      linarith [Bmat_neg_of_ne_two M hij h2]
  · exact Bmat_eq_zero_of_two M

/-- Symmetric bilinear form on `ι → ℝ`. -/
noncomputable def Bform (M : CoxeterMatrix ι) (u v : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, u i * Bmat M i j * v j

/-- Standard basis vector `e i : ι → ℝ`. -/
def stdBasis (i : ι) : ι → ℝ := Pi.single i (1 : ℝ)

omit [DecidableEq ι] in
lemma Bform_symm (M : CoxeterMatrix ι) (u v : ι → ℝ) : Bform M u v = Bform M v u := by
  unfold Bform
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [Bmat_symm]
  ring

lemma Bform_stdBasis_left (M : CoxeterMatrix ι) (i : ι) (v : ι → ℝ) :
    Bform M (stdBasis i) v = ∑ j, Bmat M i j * v j := by
  unfold Bform stdBasis
  simp [Pi.single_apply]

lemma Bform_stdBasis_right (M : CoxeterMatrix ι) (u : ι → ℝ) (j : ι) :
    Bform M u (stdBasis j) = ∑ i, u i * Bmat M i j := by
  rw [Bform_symm, Bform_stdBasis_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Bmat_symm]; ring

@[simp]
lemma Bform_stdBasis (M : CoxeterMatrix ι) (i j : ι) :
    Bform M (stdBasis i) (stdBasis j) = Bmat M i j := by
  rw [Bform_stdBasis_left]
  simp [stdBasis, Pi.single_apply]

omit [DecidableEq ι] in
lemma Bform_add_left (M : CoxeterMatrix ι) (u₁ u₂ v : ι → ℝ) :
    Bform M (u₁ + u₂) v = Bform M u₁ v + Bform M u₂ v := by
  simp only [Bform, Pi.add_apply, add_mul, Finset.sum_add_distrib]

omit [DecidableEq ι] in
lemma Bform_add_right (M : CoxeterMatrix ι) (u v₁ v₂ : ι → ℝ) :
    Bform M u (v₁ + v₂) = Bform M u v₁ + Bform M u v₂ := by
  rw [Bform_symm, Bform_add_left, Bform_symm M v₁, Bform_symm M v₂]

omit [DecidableEq ι] in
lemma Bform_sub_left (M : CoxeterMatrix ι) (u₁ u₂ v : ι → ℝ) :
    Bform M (u₁ - u₂) v = Bform M u₁ v - Bform M u₂ v := by
  simp only [Bform, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

omit [DecidableEq ι] in
lemma Bform_sub_right (M : CoxeterMatrix ι) (u v₁ v₂ : ι → ℝ) :
    Bform M u (v₁ - v₂) = Bform M u v₁ - Bform M u v₂ := by
  rw [Bform_symm, Bform_sub_left, Bform_symm M v₁, Bform_symm M v₂]

omit [DecidableEq ι] in
lemma Bform_smul_left (M : CoxeterMatrix ι) (c : ℝ) (u v : ι → ℝ) :
    Bform M (c • u) v = c * Bform M u v := by
  simp only [Bform, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

omit [DecidableEq ι] in
lemma Bform_smul_right (M : CoxeterMatrix ι) (c : ℝ) (u v : ι → ℝ) :
    Bform M u (c • v) = c * Bform M u v := by
  rw [Bform_symm, Bform_smul_left, Bform_symm]

omit [DecidableEq ι] in
lemma Bform_neg_left (M : CoxeterMatrix ι) (u v : ι → ℝ) :
    Bform M (-u) v = -Bform M u v := by
  simpa using Bform_smul_left M (-1) u v

omit [DecidableEq ι] in
lemma Bform_neg_right (M : CoxeterMatrix ι) (u v : ι → ℝ) :
    Bform M u (-v) = -Bform M u v := by
  rw [Bform_symm, Bform_neg_left, Bform_symm]

omit [DecidableEq ι] in
lemma Bform_zero_left (M : CoxeterMatrix ι) (v : ι → ℝ) : Bform M 0 v = 0 := by
  simp [Bform]

omit [DecidableEq ι] in
lemma Bform_zero_right (M : CoxeterMatrix ι) (u : ι → ℝ) : Bform M u 0 = 0 := by
  simp [Bform]

omit [DecidableEq ι] in
lemma Bform_sum_left {α : Type*} (M : CoxeterMatrix ι) (s : Finset α) (f : α → ι → ℝ) (v : ι → ℝ) :
    Bform M (∑ a ∈ s, f a) v = ∑ a ∈ s, Bform M (f a) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Bform_zero_left]
  | insert a s ha ih => rw [Finset.sum_insert ha, Bform_add_left, ih, Finset.sum_insert ha]

omit [DecidableEq ι] in
lemma Bform_sum_right {α : Type*} (M : CoxeterMatrix ι) (u : ι → ℝ) (s : Finset α) (f : α → ι → ℝ) :
    Bform M u (∑ a ∈ s, f a) = ∑ a ∈ s, Bform M u (f a) := by
  rw [Bform_symm, Bform_sum_left]
  exact Finset.sum_congr rfl fun a _ => Bform_symm M _ _

/-- Simple reflection linear map on `ι → ℝ`. -/
noncomputable def reflLin (M : CoxeterMatrix ι) (i : ι) : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun v := v - (2 * Bform M (stdBasis i) v) • stdBasis i
  map_add' u v := by
    rw [Bform_add_right]; ext k; simp; ring
  map_smul' c v := by
    rw [Bform_smul_right]; ext k; simp; ring

lemma reflLin_apply (M : CoxeterMatrix ι) (i : ι) (v : ι → ℝ) :
    reflLin M i v = v - (2 * Bform M (stdBasis i) v) • stdBasis i := rfl

lemma reflLin_stdBasis (M : CoxeterMatrix ι) (i j : ι) :
    reflLin M i (stdBasis j) = stdBasis j - (2 * Bmat M i j) • stdBasis i := by
  rw [reflLin_apply, Bform_stdBasis]

lemma reflLin_self (M : CoxeterMatrix ι) (i : ι) :
    reflLin M i (stdBasis i) = -stdBasis i := by
  rw [reflLin_stdBasis, Bmat_diag]
  ext k; simp [stdBasis]; ring

lemma reflLin_involutive (M : CoxeterMatrix ι) (i : ι) :
    reflLin M i * reflLin M i = 1 := by
  apply LinearMap.ext; intro v; ext k
  simp only [Module.End.mul_apply, Module.End.one_apply, reflLin_apply]
  rw [Bform_sub_right, Bform_smul_right, Bform_stdBasis, Bmat_diag]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma Bform_reflLin (M : CoxeterMatrix ι) (i : ι) (u v : ι → ℝ) :
    Bform M (reflLin M i u) (reflLin M i v) = Bform M u v := by
  simp only [reflLin_apply, Bform_sub_left, Bform_sub_right, Bform_smul_left, Bform_smul_right,
    Bform_stdBasis, Bmat_diag]
  rw [Bform_symm M u (stdBasis i)]
  ring

/-- Explicit powers of `(reflLin M i * reflLin M j)` on `stdBasis i` and `stdBasis j`
when `M i j = m >= 2`. -/
lemma reflLin_mul_pow_basis (M : CoxeterMatrix ι) {i j : ι} (_hne : i ≠ j) (hm : 2 ≤ M i j) :
    let θ := Real.pi / (M i j : ℝ)
    ∀ k : ℕ,
      ((reflLin M i * reflLin M j) ^ k) (stdBasis i) =
        (Real.sin ((2 * (k : ℝ) + 1) * θ) / Real.sin θ) • stdBasis i +
        (Real.sin ((2 * (k : ℝ)) * θ) / Real.sin θ) • stdBasis j ∧
      ((reflLin M i * reflLin M j) ^ k) (stdBasis j) =
        -(Real.sin ((2 * (k : ℝ)) * θ) / Real.sin θ) • stdBasis i -
        (Real.sin ((2 * (k : ℝ) - 1) * θ) / Real.sin θ) • stdBasis j := by
  intro θ k
  have hθ_pos : 0 < θ := div_pos Real.pi_pos (by exact_mod_cast (show 0 < M i j by omega))
  have hθ_le : θ ≤ Real.pi / 2 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by exact_mod_cast hm)
  have hsin_ne : Real.sin θ ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.pi_pos])).ne'
  have hB : Bmat M i j = -Real.cos θ := by
    have h0 : M i j ≠ 0 := by omega
    simp [Bmat, h0, θ]
  have hB' : Bmat M j i = -Real.cos θ := by rw [Bmat_symm, hB]
  have hRi : (reflLin M i * reflLin M j) (stdBasis i) =
      (4 * Real.cos θ ^ 2 - 1) • stdBasis i + (2 * Real.cos θ) • stdBasis j := by
    simp only [Module.End.mul_apply, reflLin_stdBasis, map_sub, map_smul, reflLin_self, hB, hB']
    ext t; simp; ring
  have hRj : (reflLin M i * reflLin M j) (stdBasis j) =
      -(2 * Real.cos θ) • stdBasis i - stdBasis j := by
    simp only [Module.End.mul_apply, reflLin_self, map_neg, reflLin_stdBasis, hB]
    ext t; simp; ring
  induction k with
  | zero =>
    have h1 : Real.sin (-(1 : ℝ) * θ) = -Real.sin θ := by rw [neg_one_mul, Real.sin_neg]
    constructor
    · simp [div_self hsin_ne]
    · simp only [pow_zero, Module.End.one_apply, Nat.cast_zero, mul_zero, zero_mul, Real.sin_zero,
        zero_div, zero_smul, neg_zero, zero_sub, h1]
      rw [neg_div, div_self hsin_ne, neg_one_smul, neg_neg]
  | succ k ih =>
    rcases ih with ⟨ihi, ihj⟩
    have hstep : ∀ a b : ℝ,
        (reflLin M i * reflLin M j) (a • stdBasis i + b • stdBasis j) =
          (a * (4 * Real.cos θ ^ 2 - 1) - b * (2 * Real.cos θ)) • stdBasis i +
          (a * (2 * Real.cos θ) - b) • stdBasis j := by
      intro a b
      rw [map_add, map_smul, map_smul, hRi, hRj]
      ext t; simp; ring
    have cheb : ∀ x : ℝ, Real.sin ((x + 1) * θ) + Real.sin ((x - 1) * θ) =
        2 * Real.cos θ * Real.sin (x * θ) := by
      intro x
      have h1 : (x + 1) * θ = x * θ + θ := by ring
      have h2 : (x - 1) * θ = x * θ - θ := by ring
      rw [h1, h2, Real.sin_add, Real.sin_sub]
      ring
    have cheb2 : ∀ x : ℝ,
        Real.sin ((x + 2) * θ) =
          (4 * Real.cos θ ^ 2 - 1) * Real.sin (x * θ) - 2 * Real.cos θ * Real.sin ((x - 1) * θ) := by
      intro x
      have c1 := cheb (x + 1)
      have c2 := cheb x
      have e1 : x + 1 + 1 = x + 2 := by ring
      have e2 : x + 1 - 1 = x := by ring
      rw [e1, e2] at c1
      have hsub : Real.sin ((x + 1) * θ) = 2 * Real.cos θ * Real.sin (x * θ) - Real.sin ((x - 1) * θ) := by
        linarith
      rw [hsub] at c1
      linarith
    have cheb3 : ∀ x : ℝ,
        Real.sin ((x + 1) * θ) = 2 * Real.cos θ * Real.sin (x * θ) - Real.sin ((x - 1) * θ) := by
      intro x; linarith [cheb x]
    rw [pow_succ']
    simp only [Nat.cast_add, Nat.cast_one]
    constructor
    · rw [Module.End.mul_apply, ihi, hstep]
      have cA := cheb2 (2 * (k : ℝ) + 1)
      have cB := cheb3 (2 * (k : ℝ) + 1)
      have eA : (2 * (k : ℝ) + 1) + 2 = 2 * ((k : ℝ) + 1) + 1 := by ring
      have eB : (2 * (k : ℝ) + 1) - 1 = 2 * (k : ℝ) := by ring
      have eC : (2 * (k : ℝ) + 1) + 1 = 2 * ((k : ℝ) + 1) := by ring
      rw [eA, eB] at cA
      rw [eC, eB] at cB
      rw [cA, cB]
      ext t; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [hsin_ne]
    · have ihj' : ((reflLin M i * reflLin M j) ^ k) (stdBasis j) =
          (-(Real.sin (2 * (k : ℝ) * θ) / Real.sin θ)) • stdBasis i +
          (-(Real.sin ((2 * (k : ℝ) - 1) * θ) / Real.sin θ)) • stdBasis j := by
        rw [ihj]; ext t; simp; ring
      rw [Module.End.mul_apply, ihj', hstep]
      have cA := cheb2 (2 * (k : ℝ))
      have cB := cheb3 (2 * (k : ℝ))
      have eA : 2 * (k : ℝ) + 2 = 2 * ((k : ℝ) + 1) := by ring
      have eC : 2 * (k : ℝ) + 1 = 2 * ((k : ℝ) + 1) - 1 := by ring
      rw [eA] at cA
      rw [eC] at cB
      rw [cA, cB]
      ext t; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [hsin_ne]
      ring

lemma reflLin_isLiftable (M : CoxeterMatrix ι) : CoxeterMatrix.IsLiftable M (reflLin M) := by
  intro i j
  by_cases hij : i = j
  · subst hij; simp [reflLin_involutive]
  · by_cases h0 : M i j = 0
    · simp [h0]
    · have hm : 2 ≤ M i j := by
        have := M.off_diagonal i j hij
        omega
      set m := M i j
      set θ := Real.pi / (m : ℝ)
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
      have hθ_pos : 0 < θ := div_pos Real.pi_pos hm_pos
      have hθ_le : θ ≤ Real.pi / 2 :=
        div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by exact_mod_cast hm)
      have hsin_ne : Real.sin θ ≠ 0 :=
        (Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.pi_pos])).ne'
      have hmθ : (m : ℝ) * θ = Real.pi := mul_div_cancel₀ Real.pi hm_pos.ne'
      have hpow := reflLin_mul_pow_basis M hij hm m
      have hpi : ((reflLin M i * reflLin M j) ^ m) (stdBasis i) = stdBasis i := by
        rw [hpow.1]
        change (Real.sin ((2 * (m : ℝ) + 1) * θ) / Real.sin θ) • stdBasis i +
          (Real.sin ((2 * (m : ℝ)) * θ) / Real.sin θ) • stdBasis j = stdBasis i
        have e1 : (2 * (m : ℝ) + 1) * θ = θ + 2 * Real.pi := by
          calc (2 * (m : ℝ) + 1) * θ = θ + 2 * ((m : ℝ) * θ) := by ring
            _ = θ + 2 * Real.pi := by rw [hmθ]
        have e2 : (2 * (m : ℝ)) * θ = 2 * Real.pi := by
          calc 2 * (m : ℝ) * θ = 2 * ((m : ℝ) * θ) := by ring
            _ = 2 * Real.pi := by rw [hmθ]
        rw [e1, e2, Real.sin_add, Real.sin_two_pi, Real.cos_two_pi]
        simp [div_self hsin_ne]
      have hpj : ((reflLin M i * reflLin M j) ^ m) (stdBasis j) = stdBasis j := by
        rw [hpow.2]
        change -(Real.sin ((2 * (m : ℝ)) * θ) / Real.sin θ) • stdBasis i -
          (Real.sin ((2 * (m : ℝ) - 1) * θ) / Real.sin θ) • stdBasis j = stdBasis j
        have e1 : (2 * (m : ℝ)) * θ = 2 * Real.pi := by
          calc 2 * (m : ℝ) * θ = 2 * ((m : ℝ) * θ) := by ring
            _ = 2 * Real.pi := by rw [hmθ]
        have e2 : (2 * (m : ℝ) - 1) * θ = 2 * Real.pi - θ := by
          calc (2 * (m : ℝ) - 1) * θ = 2 * ((m : ℝ) * θ) - θ := by ring
            _ = 2 * Real.pi - θ := by rw [hmθ]
        rw [e1, e2, Real.sin_sub, Real.sin_two_pi, Real.cos_two_pi]
        simp [neg_div, div_self hsin_ne]
      apply LinearMap.ext; intro v
      simp only [Module.End.one_apply]
      have hB : Bmat M i j = -Real.cos θ := by simp [Bmat, h0, θ, m]
      have hB' : Bmat M j i = -Real.cos θ := by rw [Bmat_symm, hB]
      set det := 1 - Real.cos θ ^ 2
      have hdet : det ≠ 0 := by
        have : det = Real.sin θ ^ 2 := by
          dsimp [det]; linarith [Real.sin_sq_add_cos_sq θ]
        rw [this]; exact pow_ne_zero 2 hsin_ne
      set ci := Bform M (stdBasis i) v
      set cj := Bform M (stdBasis j) v
      set a := (ci + Real.cos θ * cj) / det
      set b := (Real.cos θ * ci + cj) / det
      set v0 := v - a • stdBasis i - b • stdBasis j
      have hv : v = a • stdBasis i + b • stdBasis j + v0 := by
        ext t; simp [v0]
      have hv0i : Bform M (stdBasis i) v0 = 0 := by
        simp only [v0, Bform_sub_right, Bform_smul_right, Bform_stdBasis, Bmat_diag, hB]
        change ci - a * 1 - b * (-Real.cos θ) = 0
        have hdet' : 1 - Real.cos θ ^ 2 ≠ 0 := hdet
        dsimp [a, b, det]
        field_simp [hdet']; ring
      have hv0j : Bform M (stdBasis j) v0 = 0 := by
        simp only [v0, Bform_sub_right, Bform_smul_right, Bform_stdBasis, Bmat_diag, hB']
        change cj - a * (-Real.cos θ) - b * 1 = 0
        have hdet' : 1 - Real.cos θ ^ 2 ≠ 0 := hdet
        dsimp [a, b, det]
        field_simp [hdet']; ring
      have hRv0 : (reflLin M i * reflLin M j) v0 = v0 := by
        simp only [Module.End.mul_apply, reflLin_apply, hv0j, mul_zero, zero_smul, sub_zero, hv0i]
      have hRmv0 : ((reflLin M i * reflLin M j) ^ m) v0 = v0 := by
        clear hpow hpi hpj
        induction m with
        | zero => simp
        | succ n ih => rw [pow_succ', Module.End.mul_apply, ih, hRv0]
      conv_lhs => rw [hv]
      rw [map_add, map_add, map_smul, map_smul, hpi, hpj, hRmv0, ← hv]

/-- The Tits geometric representation `titsRep S : W →* End_ℝ (ι → ℝ)`. -/
noncomputable def titsRep : W →* ((ι → ℝ) →ₗ[ℝ] (ι → ℝ)) :=
  S.lift ⟨reflLin M, reflLin_isLiftable M⟩

lemma titsRep_simple (i : ι) : titsRep S (S.simple i) = reflLin M i :=
  S.lift_apply_simple (reflLin_isLiftable M) i

lemma Bform_titsRep (w : W) (u v : ι → ℝ) :
    Bform M (titsRep S w u) (titsRep S w v) = Bform M u v := by
  induction w using S.simple_induction_left with
  | one => simp
  | mul_simple_left w i ih =>
    rw [map_mul, Module.End.mul_apply, Module.End.mul_apply, titsRep_simple, Bform_reflLin, ih]

lemma titsRep_inv_apply (w : W) (v : ι → ℝ) :
    titsRep S w⁻¹ (titsRep S w v) = v := by
  have : titsRep S w⁻¹ * titsRep S w = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  exact congrFun (congrArg DFunLike.coe this) v

lemma titsRep_apply_inv (w : W) (v : ι → ℝ) :
    titsRep S w (titsRep S w⁻¹ v) = v := by
  have := titsRep_inv_apply S w⁻¹ v
  rwa [inv_inv] at this

lemma titsRep_injective_apply (w : W) : Function.Injective (titsRep S w) := by
  intro u v h
  have := congrArg (titsRep S w⁻¹) h
  simpa [titsRep_inv_apply] using this

lemma Bform_titsRep_left (w : W) (u v : ι → ℝ) :
    Bform M (titsRep S w u) v = Bform M u (titsRep S w⁻¹ v) := by
  have := Bform_titsRep S w u (titsRep S w⁻¹ v)
  rwa [titsRep_apply_inv] at this

/-- Positive vectors in `ι → ℝ` (all coordinates nonnegative, not zero). -/
def IsPos (v : ι → ℝ) : Prop := (∀ i, 0 ≤ v i) ∧ v ≠ 0

/-- Negative vectors in `ι → ℝ`. -/
def IsNeg (v : ι → ℝ) : Prop := IsPos (-v)

omit [Fintype ι] in
lemma isPos_stdBasis (i : ι) : IsPos (stdBasis i) := by
  constructor
  · intro j; by_cases h : j = i <;> simp [stdBasis, h]
  · intro h; have := congrFun h i; simp [stdBasis] at this

omit [Fintype ι] [DecidableEq ι] in
lemma isPos_add {u v : ι → ℝ} (hu : IsPos u) (hv : IsPos v) : IsPos (u + v) := by
  constructor
  · intro i; exact add_nonneg (hu.1 i) (hv.1 i)
  · intro h
    apply hu.2
    ext i
    have hi : u i + v i = 0 := congrFun h i
    simp only [Pi.zero_apply]
    linarith [hu.1 i, hv.1 i]

omit [Fintype ι] [DecidableEq ι] in
lemma isPos_smul {c : ℝ} (hc : 0 < c) {v : ι → ℝ} (hv : IsPos v) : IsPos (c • v) := by
  constructor
  · intro i; exact mul_nonneg hc.le (hv.1 i)
  · intro h
    apply hv.2
    ext i
    have hi : c * v i = 0 := congrFun h i
    exact (mul_eq_zero.mp hi).resolve_left hc.ne'

omit [Fintype ι] [DecidableEq ι] in
lemma isPos_combo {a b : ℝ} {u v : ι → ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≠ 0 ∨ b ≠ 0)
    (hu : IsPos u) (hv : IsPos v) : IsPos (a • u + b • v) := by
  rcases eq_or_lt_of_le ha with rfl | ha'
  · have hb' : 0 < b := lt_of_le_of_ne hb (Ne.symm (hab.resolve_left (by simp)))
    simpa using isPos_smul hb' hv
  · rcases eq_or_lt_of_le hb with rfl | hb'
    · simpa using isPos_smul ha' hu
    · exact isPos_add (isPos_smul ha' hu) (isPos_smul hb' hv)

omit [Fintype ι] [DecidableEq ι] in
lemma not_isPos_of_isNeg {v : ι → ℝ} (h : IsNeg v) : ¬ IsPos v := by
  intro hp
  apply hp.2
  ext i
  have h1 := hp.1 i
  have h2 : 0 ≤ -v i := h.1 i
  simp only [Pi.zero_apply]
  linarith

omit [Fintype ι] [DecidableEq ι] in
lemma isNeg_iff_forall_nonpos {v : ι → ℝ} : IsNeg v ↔ (∀ i, v i ≤ 0) ∧ v ≠ 0 := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => by have := h1 i; simp at this; linarith, fun h => h2 (by simp [h])⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => by simp [h1 i], fun h => h2 (by simpa using h)⟩

/-- Key dihedral positivity computation for alternating words of length `< M i j` (or any length if `M i j = 0`). -/
lemma titsRep_alternatingWord_stdBasis (i j : ι) (hne : i ≠ j) (k : ℕ)
    (hk : M i j = 0 ∨ k < M i j) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ (a ≠ 0 ∨ b ≠ 0) ∧
      titsRep S (S.wordProd (alternatingWord i j k)) (stdBasis i) =
        a • stdBasis i + b • stdBasis j := by
  have hprod := S.prod_alternatingWord_eq_mul_pow i j k
  rcases hk with h0 | hlt
  · have hB : Bmat M i j = -1 := by simp [Bmat, h0]
    have hB' : Bmat M j i = -1 := by rw [Bmat_symm, hB]
    suffices ∀ m : ℕ,
        titsRep S (S.wordProd (alternatingWord i j m)) (stdBasis i) =
          (if Even m then ((m : ℝ) + 1) • stdBasis i + (m : ℝ) • stdBasis j
           else (m : ℝ) • stdBasis i + ((m : ℝ) + 1) • stdBasis j) ∧
        titsRep S (S.wordProd (alternatingWord j i m)) (stdBasis j) =
          (if Even m then ((m : ℝ) + 1) • stdBasis j + (m : ℝ) • stdBasis i
           else (m : ℝ) • stdBasis j + ((m : ℝ) + 1) • stdBasis i) by
      have hmk := (this k).1
      split_ifs at hmk with he
      · exact ⟨(k : ℝ) + 1, k, by positivity, by positivity, Or.inl (by positivity), hmk⟩
      · exact ⟨k, (k : ℝ) + 1, by positivity, by positivity, Or.inr (by positivity), hmk⟩
    intro m
    induction m with
    | zero => simp [alternatingWord]
    | succ m ih =>
      rcases ih with ⟨ih1, ih2⟩
      constructor
      · rw [alternatingWord_succ', S.wordProd_cons, map_mul, Module.End.mul_apply, ih1]
        by_cases hm : Even m
        · have hodd : ¬ Even (m + 1) := by simp [hm, parity_simps]
          simp only [hm, hodd, ↓reduceIte, titsRep_simple, map_add, map_smul, reflLin_stdBasis,
            reflLin_self, hB, hB']
          ext t; simp; push_cast; ring
        · have hev : Even (m + 1) := by simp [hm, parity_simps]
          simp only [hm, hev, ↓reduceIte, titsRep_simple, map_add, map_smul, reflLin_stdBasis,
            reflLin_self, hB, hB']
          ext t; simp; push_cast; ring
      · rw [alternatingWord_succ', S.wordProd_cons, map_mul, Module.End.mul_apply, ih2]
        by_cases hm : Even m
        · have hodd : ¬ Even (m + 1) := by simp [hm, parity_simps]
          simp only [hm, hodd, ↓reduceIte, titsRep_simple, map_add, map_smul, reflLin_stdBasis,
            reflLin_self, hB, hB']
          ext t; simp; push_cast; ring
        · have hev : Even (m + 1) := by simp [hm, parity_simps]
          simp only [hm, hev, ↓reduceIte, titsRep_simple, map_add, map_smul, reflLin_stdBasis,
            reflLin_self, hB, hB']
          ext t; simp; push_cast; ring
  · have hm : 2 ≤ M i j := by
      have hne1 := M.off_diagonal i j hne
      omega
    set m := M i j
    set θ := Real.pi / (m : ℝ)
    have hθ_pos : 0 < θ := div_pos Real.pi_pos (by exact_mod_cast (show 0 < m by omega))
    have hθ_le : θ ≤ Real.pi / 2 :=
      div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by exact_mod_cast hm)
    have hsin_pos : 0 < Real.sin θ :=
      Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.pi_pos])
    have hB : Bmat M i j = -Real.cos θ := by
      have h0 : m ≠ 0 := by omega
      simp [Bmat, h0, θ, m]
    have hB' : Bmat M j i = -Real.cos θ := by rw [Bmat_symm, hB]
    have hmθ : (m : ℝ) * θ = Real.pi := mul_div_cancel₀ Real.pi (by exact_mod_cast (show m ≠ 0 by omega))
    rw [hprod, map_mul, map_pow, map_mul, titsRep_simple, titsRep_simple]
    have hpow := reflLin_mul_pow_basis M hne hm (k / 2)
    by_cases he : Even k
    · simp only [he, ↓reduceIte, map_one, Module.End.one_apply, Module.End.mul_apply]
      rw [hpow.1]
      have h2k : 2 * (k / 2) = k := Nat.mul_div_cancel' he.two_dvd
      have h2kR : 2 * ((k / 2 : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast h2k
      rw [h2kR]
      have h1_lt : ((k : ℝ) + 1) * θ ≤ Real.pi := by
        have : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (show k + 1 ≤ m by omega)
        calc ((k : ℝ) + 1) * θ ≤ (m : ℝ) * θ := mul_le_mul_of_nonneg_right this hθ_pos.le
          _ = Real.pi := hmθ
      have h2_lt : (k : ℝ) * θ < Real.pi := by
        have : (k : ℝ) < (m : ℝ) := by exact_mod_cast hlt
        calc (k : ℝ) * θ < (m : ℝ) * θ := mul_lt_mul_of_pos_right this hθ_pos
          _ = Real.pi := hmθ
      have ha : 0 ≤ Real.sin (((k : ℝ) + 1) * θ) / Real.sin θ :=
        div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) h1_lt) hsin_pos.le
      have hb : 0 ≤ Real.sin ((k : ℝ) * θ) / Real.sin θ :=
        div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) h2_lt.le) hsin_pos.le
      refine ⟨_, _, ha, hb, ?_, rfl⟩
      by_cases hk0 : k = 0
      · left; subst hk0; simp [div_self hsin_pos.ne']
      · right
        have hkpos : 0 < (k : ℝ) * θ := mul_pos (by exact_mod_cast (show 0 < k by omega)) hθ_pos
        exact (div_pos (Real.sin_pos_of_pos_of_lt_pi hkpos h2_lt) hsin_pos).ne'
    · simp only [he, ↓reduceIte, titsRep_simple, Module.End.mul_apply]
      rw [hpow.1, map_add, map_smul, map_smul, reflLin_stdBasis, reflLin_self, hB']
      have h2k : 2 * (k / 2) + 1 = k := by
        rcases Nat.not_even_iff_odd.mp he with ⟨r, hr⟩
        omega
      have h2kR : 2 * ((k / 2 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast h2k
      have h2kR' : 2 * ((k / 2 : ℕ) : ℝ) = (k : ℝ) - 1 := by linarith
      rw [h2kR, h2kR']
      have hcheb : 2 * Real.cos θ * Real.sin ((k : ℝ) * θ) - Real.sin (((k : ℝ) - 1) * θ) =
          Real.sin (((k : ℝ) + 1) * θ) := by
        have e1 : ((k : ℝ) + 1) * θ = (k : ℝ) * θ + θ := by ring
        have e2 : ((k : ℝ) - 1) * θ = (k : ℝ) * θ - θ := by ring
        rw [e1, e2, Real.sin_add, Real.sin_sub]; ring
      have hvec :
          (Real.sin ((k : ℝ) * θ) / Real.sin θ) • (stdBasis i - (2 * -Real.cos θ) • stdBasis j) +
          (Real.sin (((k : ℝ) - 1) * θ) / Real.sin θ) • (-stdBasis j) =
          (Real.sin ((k : ℝ) * θ) / Real.sin θ) • stdBasis i +
          (Real.sin (((k : ℝ) + 1) * θ) / Real.sin θ) • stdBasis j := by
        ext t
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
        rw [← hcheb]
        ring
      rw [hvec]
      have hkpos_nat : 0 < k := by
        have := Nat.not_even_iff_odd.mp he
        omega
      have h1_lt : (k : ℝ) * θ < Real.pi := by
        have : (k : ℝ) < (m : ℝ) := by exact_mod_cast hlt
        calc (k : ℝ) * θ < (m : ℝ) * θ := mul_lt_mul_of_pos_right this hθ_pos
          _ = Real.pi := hmθ
      have h2_le : ((k : ℝ) + 1) * θ ≤ Real.pi := by
        have : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (show k + 1 ≤ m by omega)
        calc ((k : ℝ) + 1) * θ ≤ (m : ℝ) * θ := mul_le_mul_of_nonneg_right this hθ_pos.le
          _ = Real.pi := hmθ
      have hkpos : 0 < (k : ℝ) * θ := mul_pos (by exact_mod_cast hkpos_nat) hθ_pos
      have ha : 0 < Real.sin ((k : ℝ) * θ) / Real.sin θ :=
        div_pos (Real.sin_pos_of_pos_of_lt_pi hkpos h1_lt) hsin_pos
      have hb : 0 ≤ Real.sin (((k : ℝ) + 1) * θ) / Real.sin θ :=
        div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) h2_le) hsin_pos.le
      exact ⟨_, _, ha.le, hb, Or.inl ha.ne', rfl⟩

/-- Tits positivity theorem (Humphreys Thm 5.4):
if `i` is not a right descent of `w`, then `titsRep S w (stdBasis i)` is positive. -/
theorem titsRep_isPos_of_not_isRightDescent :
    ∀ n : ℕ, ∀ w : W, S.length w = n → ∀ i : ι, ¬ S.IsRightDescent w i →
      IsPos (titsRep S w (stdBasis i)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro w hlen i hi
    by_cases hw : w = 1
    · subst hw; simp [isPos_stdBasis]
    · obtain ⟨j, hj⟩ := S.exists_rightDescent_of_ne_one hw
      have hne : i ≠ j := by rintro rfl; exact hi hj
      let P : ℕ → Prop := fun k => S.length (w * (S.wordProd (alternatingWord i j k))⁻¹) + k = n
      have hP0 : P 0 := by simp [P, alternatingWord, hlen]
      have hP1 : P 1 := by
        simp only [P, alternatingWord, List.concat_eq_append, List.nil_append, S.wordProd_singleton,
          S.inv_simple]
        have := S.isRightDescent_iff.mp hj
        omega
      have hPbound : ∀ k, P k → k ≤ n := fun k hk => by dsimp [P] at hk; omega
      have hex : ∃ k, P k ∧ ∀ k', P k' → k' ≤ k := by
        classical
        let fin := (Finset.range (n + 1)).filter P
        have hne_fin : fin.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hP0⟩⟩
        refine ⟨fin.max' hne_fin, (Finset.mem_filter.mp (Finset.max'_mem fin hne_fin)).2, ?_⟩
        intro k' hk'
        exact Finset.le_max' fin k' (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hPbound k' hk'; omega), hk'⟩)
      obtain ⟨k, hkP, hkmax⟩ := hex
      have hk_pos : 1 ≤ k := hkmax 1 hP1
      set u := S.wordProd (alternatingWord i j k)
      set w' := w * u⁻¹
      have hw_eq : w = w' * u := by simp [w']
      have hw'_len : S.length w' + k = n := hkP
      have hw'_lt : S.length w' < n := by omega
      have h_no_desc : ¬ S.IsRightDescent w' i ∧ ¬ S.IsRightDescent w' j := by
        have hstep_inv :
            (S.wordProd (alternatingWord i j (k + 1)))⁻¹ =
              u⁻¹ * S.simple (if Even k then j else i) := by
          rw [alternatingWord_succ', S.wordProd_cons, mul_inv_rev, S.inv_simple]
        have hprev_inv :
            (S.wordProd (alternatingWord i j (k - 1)))⁻¹ =
              u⁻¹ * S.simple (if Even (k - 1) then j else i) := by
          have hk1 : (k - 1) + 1 = k := by omega
          have h1 : u = S.simple (if Even (k - 1) then j else i) *
              S.wordProd (alternatingWord i j (k - 1)) := by
            dsimp [u]
            conv_lhs => rw [← hk1, alternatingWord_succ', S.wordProd_cons]
          rw [h1, mul_inv_rev, S.inv_simple, mul_assoc, S.simple_mul_simple_self, mul_one]
        have h_next_nd : ¬ S.IsRightDescent w' (if Even k then j else i) := by
          intro hdesc
          have h1 := S.isRightDescent_iff.mp hdesc
          have hPk1 : P (k + 1) := by
            dsimp [P]
            rw [hstep_inv, ← mul_assoc]
            change S.length (w' * S.simple (if Even k then j else i)) + (k + 1) = n
            omega
          have := hkmax (k + 1) hPk1
          omega
        have h_prev_nd : ¬ S.IsRightDescent w' (if Even (k - 1) then j else i) := by
          intro hdesc
          have h1 := S.isRightDescent_iff.mp hdesc
          have hlen_prev : S.length (w * (S.wordProd (alternatingWord i j (k - 1)))⁻¹) = S.length w' - 1 := by
            rw [hprev_inv, ← mul_assoc]
            change S.length (w' * S.simple (if Even (k - 1) then j else i)) = S.length w' - 1
            omega
          have hle1 : S.length w ≤ S.length (w * (S.wordProd (alternatingWord i j (k - 1)))⁻¹) +
              S.length (S.wordProd (alternatingWord i j (k - 1))) := by
            have := S.length_mul_le (w * (S.wordProd (alternatingWord i j (k - 1)))⁻¹)
              (S.wordProd (alternatingWord i j (k - 1)))
            simpa [mul_assoc] using this
          have hle2 : S.length (S.wordProd (alternatingWord i j (k - 1))) ≤ k - 1 := by
            simpa [length_alternatingWord] using S.length_wordProd_le (alternatingWord i j (k - 1))
          omega
        by_cases he : Even k
        · have ho : ¬ Even (k - 1) := by
            have hk1 : (k - 1) + 1 = k := by omega
            intro h
            have := Even.add_one h
            rw [hk1] at this
            exact (Nat.not_even_iff_odd.mpr this) he
          simp only [he, ↓reduceIte] at h_next_nd
          simp only [ho, ↓reduceIte] at h_prev_nd
          exact ⟨h_prev_nd, h_next_nd⟩
        · have he' : Even (k - 1) := by
            have hk1 : (k - 1) + 1 = k := by omega
            by_contra ho
            have := Odd.add_one (Nat.not_even_iff_odd.mp ho)
            rw [hk1] at this
            exact he this
          simp only [he, ↓reduceIte] at h_next_nd
          simp only [he', ↓reduceIte] at h_prev_nd
          exact ⟨h_next_nd, h_prev_nd⟩
      have hk_bound : M i j = 0 ∨ k < M i j := by
        by_cases h0 : M i j = 0
        · exact Or.inl h0
        · right
          by_contra hge
          push Not at hge
          rcases eq_or_lt_of_le hge with heq | hgt
          · have hbraid : u = S.wordProd (alternatingWord j i (M i j)) := by
              have h1 : S.wordProd (braidWord M i j) = S.wordProd (braidWord M j i) :=
                S.wordProd_braidWord_eq i j
              have hsym : M j i = M i j := M.symmetric j i
              dsimp [u, braidWord] at h1 ⊢
              rw [← heq, h1, hsym]
            have hM1 : (M i j - 1) + 1 = M i j := by omega
            have hu_end_i : u * S.simple i = S.wordProd (alternatingWord i j (M i j - 1)) := by
              rw [hbraid]
              conv_lhs => rw [← hM1, alternatingWord_succ, S.wordProd_concat]
              rw [mul_assoc, S.simple_mul_simple_self, mul_one]
            have hws_le : S.length (w * S.simple i) ≤ S.length w' + (M i j - 1) := by
              rw [hw_eq, mul_assoc, hu_end_i]
              calc S.length (w' * S.wordProd (alternatingWord i j (M i j - 1)))
                  ≤ S.length w' + S.length (S.wordProd (alternatingWord i j (M i j - 1))) :=
                    S.length_mul_le _ _
                _ ≤ S.length w' + (M i j - 1) := by
                    gcongr
                    simpa [length_alternatingWord] using S.length_wordProd_le (alternatingWord i j (M i j - 1))
            have hnd := S.not_isRightDescent_iff.mp hi
            omega
          · have hnotred := S.not_isReduced_alternatingWord i j h0 hgt
            have hlt_u : S.length u < k := by
              have hle : S.length u ≤ k := by
                simpa [u, length_alternatingWord] using S.length_wordProd_le (alternatingWord i j k)
              have hne_u : S.length u ≠ k := by
                intro heq; apply hnotred; unfold CoxeterSystem.IsReduced; rw [length_alternatingWord]; exact heq
              omega
            have hle_w : S.length w ≤ S.length w' + S.length u := by
              rw [hw_eq]; exact S.length_mul_le _ _
            omega
      have hpos_i : IsPos (titsRep S w' (stdBasis i)) := ih (S.length w') hw'_lt w' rfl i h_no_desc.1
      have hpos_j : IsPos (titsRep S w' (stdBasis j)) := ih (S.length w') hw'_lt w' rfl j h_no_desc.2
      obtain ⟨a, b, ha, hb, hab, hcomb⟩ := titsRep_alternatingWord_stdBasis S i j hne k hk_bound
      rw [hw_eq, map_mul, Module.End.mul_apply, hcomb, map_add, map_smul, map_smul]
      exact isPos_combo ha hb hab hpos_i hpos_j

lemma titsRep_isPos_iff_not_isRightDescent (w : W) (i : ι) :
    IsPos (titsRep S w (stdBasis i)) ↔ ¬ S.IsRightDescent w i := by
  constructor
  · intro hp hd
    have hnd : ¬ S.IsRightDescent (w * S.simple i) i := by
      rwa [S.isRightDescent_iff_not_isRightDescent_mul] at hd
    have hp' := titsRep_isPos_of_not_isRightDescent S (S.length (w * S.simple i)) (w * S.simple i) rfl i hnd
    rw [map_mul, Module.End.mul_apply, titsRep_simple, reflLin_self, map_neg] at hp'
    exact not_isPos_of_isNeg hp' hp
  · exact titsRep_isPos_of_not_isRightDescent S (S.length w) w rfl i

lemma titsRep_isNeg_iff_isRightDescent (w : W) (i : ι) :
    IsNeg (titsRep S w (stdBasis i)) ↔ S.IsRightDescent w i := by
  constructor
  · intro hn
    by_contra hnd
    exact not_isPos_of_isNeg hn ((titsRep_isPos_iff_not_isRightDescent S w i).mpr hnd)
  · intro hd
    have hnd : ¬ S.IsRightDescent (w * S.simple i) i := by
      rwa [S.isRightDescent_iff_not_isRightDescent_mul] at hd
    have hp := (titsRep_isPos_iff_not_isRightDescent S (w * S.simple i) i).mpr hnd
    rw [map_mul, Module.End.mul_apply, titsRep_simple, reflLin_self, map_neg] at hp
    exact hp

lemma titsRep_root_isPos_or_isNeg (w : W) (i : ι) :
    IsPos (titsRep S w (stdBasis i)) ∨ IsNeg (titsRep S w (stdBasis i)) := by
  by_cases h : S.IsRightDescent w i
  · exact Or.inr ((titsRep_isNeg_iff_isRightDescent S w i).mpr h)
  · exact Or.inl ((titsRep_isPos_iff_not_isRightDescent S w i).mpr h)

/-- Faithfulness of the Tits geometric representation. -/
theorem titsRep_injective : Function.Injective (titsRep S) := by
  intro w₁ w₂ h
  suffices w₁⁻¹ * w₂ = 1 by exact (inv_mul_eq_one.mp this)
  by_contra hne
  obtain ⟨i, hi⟩ := S.exists_rightDescent_of_ne_one hne
  have hneg := (titsRep_isNeg_iff_isRightDescent S (w₁⁻¹ * w₂) i).mpr hi
  have hid : titsRep S (w₁⁻¹ * w₂) = 1 := by
    rw [map_mul, ← h, ← map_mul, inv_mul_cancel, map_one]
  rw [hid, Module.End.one_apply] at hneg
  exact not_isPos_of_isNeg hneg (isPos_stdBasis i)

/-- A root in the Tits representation is any vector of the form `titsRep S w (stdBasis i)`. -/
def IsRoot (v : ι → ℝ) : Prop := ∃ (w : W) (i : ι), v = titsRep S w (stdBasis i)

/-- Positive root predicate. -/
def IsPosRoot (v : ι → ℝ) : Prop := IsRoot S v ∧ IsPos v

lemma isRoot_stdBasis (i : ι) : IsRoot S (stdBasis i) := ⟨1, i, by simp⟩

lemma isPosRoot_stdBasis (i : ι) : IsPosRoot S (stdBasis i) :=
  ⟨isRoot_stdBasis S i, isPos_stdBasis i⟩

lemma isRoot_titsRep {v : ι → ℝ} (hv : IsRoot S v) (w : W) : IsRoot S (titsRep S w v) := by
  rcases hv with ⟨u, i, rfl⟩
  exact ⟨w * u, i, by rw [map_mul, Module.End.mul_apply]⟩

lemma isRoot_neg {v : ι → ℝ} (hv : IsRoot S v) : IsRoot S (-v) := by
  rcases hv with ⟨u, i, rfl⟩
  exact ⟨u * S.simple i, i, by rw [map_mul, Module.End.mul_apply, titsRep_simple, reflLin_self, map_neg]⟩

lemma isRoot_Bform_self {v : ι → ℝ} (hv : IsRoot S v) : Bform M v v = 1 := by
  rcases hv with ⟨w, i, rfl⟩
  rw [Bform_titsRep, Bform_stdBasis, Bmat_diag]

lemma isRoot_isPos_or_isNeg {v : ι → ℝ} (hv : IsRoot S v) : IsPos v ∨ IsNeg v := by
  rcases hv with ⟨w, i, rfl⟩
  exact titsRep_root_isPos_or_isNeg S w i

lemma isPosRoot_refl_formula {t : W} (ht : S.IsReflection t) :
    ∃ α : ι → ℝ, IsPosRoot S α ∧
      ∀ v : ι → ℝ, titsRep S t v = v - (2 * Bform M α v) • α := by
  rcases ht with ⟨w, i, rfl⟩
  have hformula : ∀ u : ι → ℝ, ∀ v : ι → ℝ,
      u = titsRep S w (stdBasis i) ∨ u = -titsRep S w (stdBasis i) →
      titsRep S (w * S.simple i * w⁻¹) v = v - (2 * Bform M u v) • u := by
    intro u v hu
    have h1 : titsRep S (w * S.simple i * w⁻¹) v =
        v - (2 * Bform M (titsRep S w (stdBasis i)) v) • titsRep S w (stdBasis i) := by
      simp only [map_mul, Module.End.mul_apply, titsRep_simple, reflLin_apply, map_sub, map_smul,
        titsRep_apply_inv, Bform_titsRep_left]
    rcases hu with rfl | rfl
    · exact h1
    · rw [h1, Bform_neg_left]; ext k; simp
  rcases titsRep_root_isPos_or_isNeg S w i with hp | hn
  · exact ⟨titsRep S w (stdBasis i), ⟨⟨w, i, rfl⟩, hp⟩, fun v => hformula _ v (Or.inl rfl)⟩
  · exact ⟨-titsRep S w (stdBasis i), ⟨isRoot_neg S ⟨w, i, rfl⟩, hn⟩, fun v => hformula _ v (Or.inr rfl)⟩

lemma isPosRoot_unique_of_refl {α β : ι → ℝ} (hα : IsPosRoot S α) (hβ : IsPosRoot S β)
    (heq : ∀ v, v - (2 * Bform M α v) • α = v - (2 * Bform M β v) • β) : α = β := by
  have h1 := heq α
  rw [isRoot_Bform_self S hα.1] at h1
  have h3 : α = (Bform M β α) • β := by
    ext k
    have hk : α k - (2 * 1) * α k = α k - (2 * Bform M β α) * β k := congrFun h1 k
    simp only [Pi.smul_apply, smul_eq_mul]
    linarith
  have hsq : Bform M β α ^ 2 = 1 := by
    have := isRoot_Bform_self S hα.1
    rw [h3, Bform_smul_left, Bform_smul_right, isRoot_Bform_self S hβ.1] at this
    linarith
  have hpos_c : 0 ≤ Bform M β α := by
    by_contra hlt
    push Not at hlt
    have hneg : IsNeg α := by
      rw [h3]
      change IsPos (-((Bform M β α) • β))
      have : -((Bform M β α) • β) = (-Bform M β α) • β := by ext k; simp
      rw [this]
      exact isPos_smul (by linarith) hβ.2
    exact not_isPos_of_isNeg hneg hα.2
  have hc1 : Bform M β α = 1 := by nlinarith
  rw [h3, hc1, one_smul]

/-- The unique positive root associated to a reflection `t`. -/
noncomputable def posRoot {t : W} (ht : S.IsReflection t) : ι → ℝ :=
  (isPosRoot_refl_formula S ht).choose

lemma posRoot_isPosRoot {t : W} (ht : S.IsReflection t) : IsPosRoot S (posRoot S ht) :=
  (isPosRoot_refl_formula S ht).choose_spec.1

lemma titsRep_refl_eq {t : W} (ht : S.IsReflection t) (v : ι → ℝ) :
    titsRep S t v = v - (2 * Bform M (posRoot S ht) v) • posRoot S ht :=
  (isPosRoot_refl_formula S ht).choose_spec.2 v

lemma posRoot_eq_of_formula {t : W} (ht : S.IsReflection t) {α : ι → ℝ} (hα : IsPosRoot S α)
    (hf : ∀ v, titsRep S t v = v - (2 * Bform M α v) • α) : posRoot S ht = α :=
  isPosRoot_unique_of_refl S (posRoot_isPosRoot S ht) hα (fun v => (titsRep_refl_eq S ht v).symm.trans (hf v))

lemma posRoot_simple (i : ι) : posRoot S (S.isReflection_simple i) = stdBasis i :=
  posRoot_eq_of_formula S (S.isReflection_simple i) (isPosRoot_stdBasis S i)
    (fun v => by rw [titsRep_simple, reflLin_apply])

lemma posRoot_inj {t₁ t₂ : W} (h₁ : S.IsReflection t₁) (h₂ : S.IsReflection t₂)
    (heq : posRoot S h₁ = posRoot S h₂) : t₁ = t₂ := by
  apply titsRep_injective S
  apply LinearMap.ext; intro v
  rw [titsRep_refl_eq S h₁ v, titsRep_refl_eq S h₂ v, heq]

lemma refl_of_root {α : ι → ℝ} (hα : IsRoot S α) :
    ∃ t : W, ∃ ht : S.IsReflection t, (posRoot S ht = α ∨ posRoot S ht = -α) := by
  rcases hα with ⟨w, i, rfl⟩
  have ht : S.IsReflection (w * S.simple i * w⁻¹) := ⟨w, i, rfl⟩
  have hform : ∀ v, titsRep S (w * S.simple i * w⁻¹) v =
      v - (2 * Bform M (titsRep S w (stdBasis i)) v) • titsRep S w (stdBasis i) := by
    intro v
    simp only [map_mul, Module.End.mul_apply, titsRep_simple, reflLin_apply, map_sub, map_smul,
      titsRep_apply_inv, Bform_titsRep_left]
  rcases titsRep_root_isPos_or_isNeg S w i with hp | hn
  · exact ⟨_, ht, Or.inl (posRoot_eq_of_formula S ht ⟨⟨w, i, rfl⟩, hp⟩ hform)⟩
  · refine ⟨_, ht, Or.inr (posRoot_eq_of_formula S ht ⟨isRoot_neg S ⟨w, i, rfl⟩, hn⟩ fun v => ?_)⟩
    rw [hform v, Bform_neg_left]; ext k; simp

lemma posRoot_conj {t : W} (ht : S.IsReflection t) (w : W) :
    posRoot S (ht.conj w) = titsRep S w (posRoot S ht) ∨
    posRoot S (ht.conj w) = -titsRep S w (posRoot S ht) := by
  have hform : ∀ v, titsRep S (w * t * w⁻¹) v =
      v - (2 * Bform M (titsRep S w (posRoot S ht)) v) • titsRep S w (posRoot S ht) := by
    intro v
    simp only [map_mul, Module.End.mul_apply, titsRep_refl_eq S ht, map_sub, map_smul,
      titsRep_apply_inv, Bform_titsRep_left]
  have hr : IsRoot S (titsRep S w (posRoot S ht)) := isRoot_titsRep S (posRoot_isPosRoot S ht).1 w
  rcases isRoot_isPos_or_isNeg S hr with hp | hn
  · exact Or.inl (posRoot_eq_of_formula S (ht.conj w) ⟨hr, hp⟩ hform)
  · refine Or.inr (posRoot_eq_of_formula S (ht.conj w) ⟨isRoot_neg S hr, hn⟩ fun v => ?_)
    rw [hform v, Bform_neg_left]; ext k; simp

lemma reflLin_isNeg_iff {i : ι} {α : ι → ℝ} (hα : IsPosRoot S α) :
    IsNeg (reflLin M i α) ↔ α = stdBasis i := by
  constructor
  · intro hneg
    have hle := (isNeg_iff_forall_nonpos.mp hneg).1
    have hother : ∀ j ≠ i, α j = 0 := by
      intro j hj
      have h1 := hα.2.1 j
      have h2 := hle j
      simp [reflLin_apply, stdBasis, hj] at h2
      linarith
    have hα_eq : α = (α i) • stdBasis i := by
      ext j
      by_cases hj : j = i
      · subst hj; simp [stdBasis]
      · simp [stdBasis, hj, hother j hj]
    have hsq : α i ^ 2 = 1 := by
      have := isRoot_Bform_self S hα.1
      rw [hα_eq, Bform_smul_left, Bform_smul_right, Bform_stdBasis, Bmat_diag] at this
      linarith
    have hnn : 0 ≤ α i := hα.2.1 i
    have hi1 : α i = 1 := by nlinarith
    rw [hα_eq, hi1, one_smul]
  · rintro rfl
    rw [reflLin_self]
    change IsPos (- -stdBasis i)
    rw [neg_neg]
    exact isPos_stdBasis i

/-- Strong Exchange Lemma (via sign change along a word): if `titsRep S (π ω) (posRoot S ht)` is negative,
then `t` appears in `ris ω` and `π ω * t = π (ω.eraseIdx p)` for some `p < ω.length`. -/
lemma strong_exchange_of_isNeg (ω : List ι) {t : W} (ht : S.IsReflection t)
    (hneg : IsNeg (titsRep S (S.wordProd ω) (posRoot S ht))) :
    ∃ p : ℕ, p < ω.length ∧ t = (S.rightInvSeq ω).getD p 1 ∧
      S.wordProd ω * t = S.wordProd (ω.eraseIdx p) := by
  induction ω with
  | nil =>
    simp only [S.wordProd_nil, map_one, Module.End.one_apply] at hneg
    exact False.elim (not_isPos_of_isNeg hneg (posRoot_isPosRoot S ht).2)
  | cons a ω ih =>
    have hroot : IsRoot S (titsRep S (S.wordProd ω) (posRoot S ht)) :=
      isRoot_titsRep S (posRoot_isPosRoot S ht).1 _
    rcases isRoot_isPos_or_isNeg S hroot with hp | hn
    · rw [S.wordProd_cons, map_mul, Module.End.mul_apply, titsRep_simple] at hneg
      have heq := (reflLin_isNeg_iff S ⟨hroot, hp⟩).mp hneg
      have ht_eq : t = (S.wordProd ω)⁻¹ * S.simple a * S.wordProd ω := by
        have ht2 : S.IsReflection ((S.wordProd ω)⁻¹ * S.simple a * (S.wordProd ω)⁻¹⁻¹) :=
          (S.isReflection_simple a).conj (S.wordProd ω)⁻¹
        have hres : t = (S.wordProd ω)⁻¹ * S.simple a * (S.wordProd ω)⁻¹⁻¹ := by
          apply posRoot_inj S ht ht2
          have hc := posRoot_conj S (S.isReflection_simple a) (S.wordProd ω)⁻¹
          rw [posRoot_simple, ← heq, titsRep_inv_apply] at hc
          rcases hc with h1 | h2
          · exact h1.symm
          · exfalso
            have hpos1 := (posRoot_isPosRoot S ht2).2
            rw [h2] at hpos1
            exact not_isPos_of_isNeg hpos1 (posRoot_isPosRoot S ht).2
        simpa using hres
      refine ⟨0, by simp, ?_, ?_⟩
      · simp [CoxeterSystem.rightInvSeq, ht_eq]
      · have := S.wordProd_mul_getD_rightInvSeq (a :: ω) 0
        simpa [CoxeterSystem.rightInvSeq, ht_eq] using this
    · obtain ⟨p, hp, hget, herase⟩ := ih hn
      refine ⟨p + 1, by simpa using Nat.succ_lt_succ hp, ?_, ?_⟩
      · simp [CoxeterSystem.rightInvSeq, hget]
      · rw [S.wordProd_cons, mul_assoc, herase]
        simp [S.wordProd_cons]

/-- `IsRightInversion w t` iff `titsRep S w (posRoot S ht)` is negative. -/
theorem isRightInversion_iff_isNeg {w t : W} (ht : S.IsReflection t) :
    S.IsRightInversion w t ↔ IsNeg (titsRep S w (posRoot S ht)) := by
  constructor
  · intro hinv
    rcases isRoot_isPos_or_isNeg S (isRoot_titsRep S (posRoot_isPosRoot S ht).1 w) with hp | hn
    · exfalso
      have hneg_wt : IsNeg (titsRep S (w * t) (posRoot S ht)) := by
        rw [map_mul, Module.End.mul_apply, titsRep_refl_eq S ht, isRoot_Bform_self S (posRoot_isPosRoot S ht).1,
          mul_one]
        have hsub : posRoot S ht - (2 : ℝ) • posRoot S ht = -posRoot S ht := by ext k; simp; ring
        rw [hsub, map_neg]
        change IsPos (- -titsRep S w (posRoot S ht))
        rw [neg_neg]; exact hp
      obtain ⟨ω, hred, hprod⟩ := S.exists_isReduced (w * t)
      rw [hprod] at hneg_wt
      obtain ⟨p, hp_lt, _, herase⟩ := strong_exchange_of_isNeg S ω ht hneg_wt
      have hlen_lt : S.length w < S.length (w * t) := by
        have hwt : w = S.wordProd (ω.eraseIdx p) := by
          rw [← herase, ← hprod, mul_assoc, ht.mul_self, mul_one]
        calc S.length w = S.length (S.wordProd (ω.eraseIdx p)) := by rw [hwt]
          _ ≤ (ω.eraseIdx p).length := S.length_wordProd_le _
          _ < ω.length := by rw [← List.length_eraseIdx_add_one hp_lt]; exact Nat.lt_succ_self _
          _ = S.length (w * t) := by rw [← hred.eq, ← hprod]
      exact Nat.lt_asymm hinv.2 hlen_lt
    · exact hn
  · intro hneg
    refine ⟨ht, ?_⟩
    obtain ⟨ω, hred, hprod⟩ := S.exists_isReduced w
    rw [hprod] at hneg
    obtain ⟨p, hp_lt, _, herase⟩ := strong_exchange_of_isNeg S ω ht hneg
    rw [hprod, herase]
    calc S.length (S.wordProd (ω.eraseIdx p))
        ≤ (ω.eraseIdx p).length := S.length_wordProd_le _
      _ < ω.length := by rw [← List.length_eraseIdx_add_one hp_lt]; exact Nat.lt_succ_self _
      _ = S.length (S.wordProd ω) := hred.eq.symm

/-- For a reduced word `ω`, `ris ω` is the exact set of right inversions of `π ω`. -/
lemma mem_rightInvSeq_iff_isRightInversion {ω : List ι} (hω : S.IsReduced ω) {t : W} :
    t ∈ S.rightInvSeq ω ↔ S.IsRightInversion (S.wordProd ω) t := by
  constructor
  · exact S.isRightInversion_of_mem_rightInvSeq hω
  · intro hinv
    have hneg := (isRightInversion_iff_isNeg S hinv.1).mp hinv
    obtain ⟨p, hp, hget, _⟩ := strong_exchange_of_isNeg S ω hinv.1 hneg
    rw [hget, List.getD_eq_getElem _ _ (by simpa using hp)]
    exact List.getElem_mem _

lemma mem_leftInvSeq_iff_isLeftInversion {ω : List ι} (hω : S.IsReduced ω) {t : W} :
    t ∈ S.leftInvSeq ω ↔ S.IsLeftInversion (S.wordProd ω) t := by
  have hrev := S.isReduced_reverse_iff ω |>.mpr hω
  rw [← S.isRightInversion_inv_iff, ← S.wordProd_reverse, ← mem_rightInvSeq_iff_isRightInversion S hrev,
    S.rightInvSeq_reverse, List.mem_reverse]

/-- Every `Nodup` word is reduced. -/
lemma isReduced_of_nodup {ω : List ι} (hnd : ω.Nodup) : S.IsReduced ω := by
  induction ω with
  | nil => simp [CoxeterSystem.IsReduced]
  | cons a ω ih =>
    rcases List.nodup_cons.mp hnd with ⟨ha, hnd'⟩
    have hred := ih hnd'
    have hcoord : ∀ u : List ι, a ∉ u → ∀ v : ι → ℝ, (titsRep S (S.wordProd u) v) a = v a := by
      intro u hu v
      induction u with
      | nil => simp
      | cons b u ihu =>
        have hba : b ≠ a := fun h => hu (by simp [h])
        have hau : a ∉ u := fun h => hu (by simp [h])
        rw [S.wordProd_cons, map_mul, Module.End.mul_apply, titsRep_simple, reflLin_apply]
        simp [stdBasis, Ne.symm hba, ihu hau]
    have hnot_ld : ¬ S.IsLeftDescent (S.wordProd ω) a := by
      rw [← S.isRightDescent_inv_iff, ← titsRep_isNeg_iff_isRightDescent S]
      intro hneg
      have hle := (isNeg_iff_forall_nonpos.mp hneg).1 a
      rw [← S.wordProd_reverse] at hle
      have ha' : a ∉ ω.reverse := by simpa using ha
      rw [hcoord ω.reverse ha' (stdBasis a)] at hle
      simp [stdBasis] at hle
      linarith
    unfold CoxeterSystem.IsReduced
    rw [S.wordProd_cons, (S.not_isLeftDescent_iff).mp hnot_ld, hred.eq]
    simp

/-- `W` is finite iff the set of positive roots is finite. -/
lemma finite_iff_posRoots_finite :
    Finite W ↔ {v : ι → ℝ | IsPosRoot S v}.Finite := by
  constructor
  · intro hfin
    have hsub : {v : ι → ℝ | IsPosRoot S v} ⊆ Set.range (fun p : W × ι => titsRep S p.1 (stdBasis p.2)) := by
      rintro v ⟨⟨w, i, rfl⟩, _⟩
      exact ⟨(w, i), rfl⟩
    exact (Set.finite_range _).subset hsub
  · intro hfin
    haveI : Fintype {v : ι → ℝ | IsPosRoot S v} := hfin.fintype
    set N := Fintype.card {v : ι → ℝ | IsPosRoot S v}
    have hlen_le : ∀ w : W, S.length w ≤ N := by
      intro w
      obtain ⟨ω, hred, rfl⟩ := S.exists_isReduced w
      have hnd := hred.nodup_rightInvSeq
      let f : Fin (S.rightInvSeq ω).length → {v : ι → ℝ | IsPosRoot S v} :=
        fun p => ⟨posRoot S (S.isReflection_of_mem_rightInvSeq ω (List.getElem_mem p.2)),
          posRoot_isPosRoot S (S.isReflection_of_mem_rightInvSeq ω (List.getElem_mem p.2))⟩
      have hf : Function.Injective f := by
        intro p₁ p₂ heq
        have hteq : (S.rightInvSeq ω)[p₁.1]'p₁.2 = (S.rightInvSeq ω)[p₂.1]'p₂.2 :=
          posRoot_inj S (S.isReflection_of_mem_rightInvSeq ω (List.getElem_mem p₁.2))
            (S.isReflection_of_mem_rightInvSeq ω (List.getElem_mem p₂.2)) (congrArg Subtype.val heq)
        exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hteq)
      have hcard : (S.rightInvSeq ω).length ≤ N := by
        have hc := Fintype.card_le_of_injective f hf
        rw [Fintype.card_fin] at hc
        exact hc
      rw [S.length_rightInvSeq, ← hred.eq] at hcard
      exact hcard
    let Wwords := {ω : List ι // ω.length ≤ N}
    have hfinW : Finite Wwords := by
      let e : Wwords → Σ k : Fin (N + 1), Fin k → ι := fun ⟨ω, hω⟩ =>
        ⟨⟨ω.length, Nat.lt_succ_of_le hω⟩, fun i => ω[i.1]'i.2⟩
      have he : Function.Injective e := by
        rintro ⟨ω₁, h₁⟩ ⟨ω₂, h₂⟩ heq
        apply Subtype.ext
        have hlen : ω₁.length = ω₂.length := by
          have := congrArg (fun p => (p.1 : ℕ)) heq
          simpa [e] using this
        refine List.ext_getElem hlen fun i hi₁ hi₂ => ?_
        have hfn : ∀ (p₁ p₂ : Σ k : Fin (N + 1), Fin k → ι),
            p₁ = p₂ → ∀ (hi₁ : i < p₁.1.1) (hi₂ : i < p₂.1.1), p₁.2 ⟨i, hi₁⟩ = p₂.2 ⟨i, hi₂⟩ := by
          rintro p _ rfl _ _; rfl
        exact hfn _ _ heq hi₁ hi₂
      exact Finite.of_injective e he
    have hsurj : Function.Surjective (fun p : Wwords => S.wordProd p.1) := by
      intro w
      obtain ⟨ω, hred, rfl⟩ := S.exists_isReduced w
      exact ⟨⟨ω, by rw [← hred.eq]; exact hlen_le _⟩, rfl⟩
    exact Finite.of_surjective _ hsurj

/-- Standard parabolic subgroup `W_I = closure (S.simple '' I)`. -/
def parab (I : Set ι) : Subgroup W := Subgroup.closure (S.simple '' I)

lemma mem_parab_coord_invariant {I : Set ι} {w : W} (hw : w ∈ parab S I)
    {j : ι} (hj : j ∉ I) (v : ι → ℝ) : (titsRep S w v) j = v j := by
  induction hw using Subgroup.closure_induction generalizing v with
  | mem x hx =>
    rcases hx with ⟨i, hi, rfl⟩
    have hij : i ≠ j := fun h => hj (h ▸ hi)
    rw [titsRep_simple, reflLin_apply]
    simp [stdBasis, Ne.symm hij]
  | one => simp
  | mul x y _ _ ihx ihy => rw [map_mul, Module.End.mul_apply, ihx, ihy]
  | inv x _ ihx =>
    have := ihx (titsRep S x⁻¹ v)
    rw [titsRep_apply_inv] at this
    exact this.symm

lemma mem_parab_isPos_of_not_mem {I : Set ι} {w : W} (hw : w ∈ parab S I)
    {j : ι} (hj : j ∉ I) : IsPos (titsRep S w (stdBasis j)) := by
  rcases titsRep_root_isPos_or_isNeg S w j with hp | hn
  · exact hp
  · exfalso
    have hle := (isNeg_iff_forall_nonpos.mp hn).1 j
    rw [mem_parab_coord_invariant S hw hj] at hle
    simp [stdBasis] at hle
    linarith

lemma mem_parab_reduced_word_subset {I : Set ι} {w : W} (hw : w ∈ parab S I)
    {ω : List ι} (hred : S.IsReduced ω) (hprod : S.wordProd ω = w) : ∀ i ∈ ω, i ∈ I := by
  intro i hi
  generalize hn : ω.length = n
  induction n generalizing w ω with
  | zero =>
    have : ω = [] := List.eq_nil_of_length_eq_zero hn
    subst this; simp at hi
  | succ n ih =>
    have hne : ω ≠ [] := by intro h; simp [h] at hn
    obtain ⟨ω', j, rfl⟩ : ∃ ω' j, ω = ω' ++ [j] := by
      rcases List.exists_cons_of_ne_nil (List.reverse_ne_nil_iff.mpr hne) with ⟨j, r, hr⟩
      refine ⟨r.reverse, j, ?_⟩
      have := congrArg List.reverse hr
      simpa using this
    have hj_desc : S.IsRightDescent w j := by
      rw [← hprod, S.isRightDescent_iff, S.wordProd_append, S.wordProd_singleton,
        S.simple_mul_simple_cancel_right, ← S.wordProd_singleton j, ← S.wordProd_append]
      have hred' : S.IsReduced ω' := by
        have := hred.take ω'.length
        simpa using this
      rw [hred.eq, hred'.eq]
      simp
    have hjI : j ∈ I := by
      by_contra hj
      exact not_isPos_of_isNeg ((titsRep_isNeg_iff_isRightDescent S w j).mpr hj_desc)
        (mem_parab_isPos_of_not_mem S hw hj)
    have hi_cases : i ∈ ω' ∨ i = j := by simpa using hi
    rcases hi_cases with hi' | rfl
    · have hred' : S.IsReduced ω' := by
        have := hred.take ω'.length
        simpa using this
      have hw' : S.wordProd ω' ∈ parab S I := by
        have : S.wordProd ω' = w * S.simple j := by
          rw [← hprod, S.wordProd_append, S.wordProd_singleton, S.simple_mul_simple_cancel_right]
        rw [this]
        exact Subgroup.mul_mem _ hw (Subgroup.subset_closure ⟨j, hjI, rfl⟩)
      exact ih hw' hred' rfl hi' (by simp at hn; omega)
    · exact hjI

/-- Restriction of a Coxeter matrix to a subtype `I`. -/
def restrictMatrix (M : CoxeterMatrix ι) (I : Set ι) : CoxeterMatrix I where
  M := Matrix.of fun a b : I => M a.1 b.1
  isSymm := by
    ext a b; exact M.symmetric b.1 a.1
  diagonal a := M.diagonal a.1
  off_diagonal a b h := M.off_diagonal a.1 b.1 (fun heq => h (Subtype.ext heq))

/-- Canonical homomorphism from `(restrictMatrix M I).Group` onto `parab S I`. -/
noncomputable def parabHom (I : Set ι) : (restrictMatrix M I).Group →* parab S I :=
  (restrictMatrix M I).toCoxeterSystem.lift
    ⟨fun a => ⟨S.simple a.1, Subgroup.subset_closure ⟨a.1, a.2, rfl⟩⟩, by
      intro a b; ext; simp [restrictMatrix, S.simple_mul_simple_pow]⟩

lemma parabHom_simple (I : Set ι) (a : I) :
    (parabHom S I ((restrictMatrix M I).simple a)).1 = S.simple a.1 := by
  have := (restrictMatrix M I).toCoxeterSystem.lift_apply_simple
    (f := fun a : I => (⟨S.simple a.1, Subgroup.subset_closure ⟨a.1, a.2, rfl⟩⟩ : parab S I))
    (by intro a b; ext; simp [restrictMatrix, S.simple_mul_simple_pow]) a
  exact congrArg Subtype.val this

lemma parabHom_bijective (I : Set ι) : Function.Bijective (parabHom S I) := by
  let MI := restrictMatrix M I
  constructor
  · -- Injectivity via Tits representation
    classical
    let emb : (I → ℝ) →ₗ[ℝ] (ι → ℝ) :=
      { toFun := fun v k => if hk : k ∈ I then v ⟨k, hk⟩ else 0
        map_add' := fun u v => by ext k; by_cases hk : k ∈ I <;> simp [hk]
        map_smul' := fun c v => by ext k; by_cases hk : k ∈ I <;> simp [hk] }
    have hemb_inj : Function.Injective emb := by
      intro u v h
      ext ⟨k, hk⟩
      have := congrFun h k
      simpa [emb, hk] using this
    have hemb_std : ∀ a : I, emb (stdBasis a) = stdBasis a.1 := by
      intro ⟨k, hk⟩
      ext j
      by_cases hjk : j = k
      · subst hjk; simp [emb, stdBasis, hk]
      · by_cases hjI : j ∈ I
        · simp [emb, stdBasis, hjI, hjk, Subtype.ext_iff]
        · simp [emb, stdBasis, hjI, hjk]
    have hB_emb : ∀ a : I, ∀ v : I → ℝ,
        Bform M (stdBasis a.1) (emb v) = Bform MI (stdBasis a) v := by
      intro a v
      rw [Bform_stdBasis_left, Bform_stdBasis_left]
      have h1 : ∑ j : ι, Bmat M a.1 j * emb v j =
          ∑ j ∈ Finset.univ.filter (· ∈ I), Bmat M a.1 j * emb v j := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j ∈ I <;> simp [emb, hj]
      rw [h1]
      symm
      refine Finset.sum_nbij (fun x : I => (x : ι)) ?_ ?_ ?_ ?_
      · intro x _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩
      · intro x _ y _ h; exact Subtype.ext h
      · intro j hj
        have hjI : j ∈ I := (Finset.mem_filter.mp hj).2
        exact ⟨⟨j, hjI⟩, Finset.mem_univ _, rfl⟩
      · intro x _; simp [emb, x.2, Bmat, MI, restrictMatrix]
    have hcomm : ∀ u : MI.Group, ∀ v : I → ℝ,
        titsRep S (parabHom S I u).1 (emb v) = emb (titsRep MI.toCoxeterSystem u v) := by
      intro u
      induction u using MI.toCoxeterSystem.simple_induction_left with
      | one => intro v; simp
      | mul_simple_left u a ih =>
        intro v
        have hφa : (parabHom S I (MI.toCoxeterSystem.simple a)).1 = S.simple a.1 :=
          parabHom_simple S I a
        rw [map_mul, map_mul, Subgroup.coe_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply,
          ih, hφa, titsRep_simple, titsRep_simple, reflLin_apply, reflLin_apply,
          map_sub, map_smul, hemb_std, hB_emb]
    intro u₁ u₂ heq
    apply titsRep_injective MI.toCoxeterSystem
    apply LinearMap.ext; intro v
    have h1 := hcomm u₁ v
    have h2 := hcomm u₂ v
    rw [heq] at h1
    exact hemb_inj (h1.symm.trans h2)
  · -- Surjectivity
    rintro ⟨w, hw⟩
    induction hw using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with ⟨i, hi, rfl⟩
      exact ⟨MI.simple ⟨i, hi⟩, Subtype.ext (parabHom_simple S I ⟨i, hi⟩)⟩
    | one => exact ⟨1, map_one _⟩
    | mul x y _ _ ihx ihy =>
      rcases ihx with ⟨ux, hux⟩; rcases ihy with ⟨uy, huy⟩
      exact ⟨ux * uy, by rw [map_mul, hux, huy]; rfl⟩
    | inv x _ ihx =>
      rcases ihx with ⟨ux, hux⟩
      exact ⟨ux⁻¹, by rw [map_inv, hux]; rfl⟩

/-- Every standard parabolic subgroup `parab S I` is canonically a Coxeter system for `restrictMatrix M I`. -/
noncomputable def parabCoxeterSystem (I : Set ι) :
    CoxeterSystem (restrictMatrix M I) (parab S I) :=
  ⟨(MulEquiv.ofBijective (parabHom S I) (parabHom_bijective S I)).symm⟩

lemma parabCoxeterSystem_simple (I : Set ι) (a : I) :
    ((parabCoxeterSystem S I).simple a).1 = S.simple a.1 := by
  change (parabHom S I ((restrictMatrix M I).simple a)).1 = S.simple a.1
  exact parabHom_simple S I a

end TitsRep

section FiniteIrred

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {W : Type*} [Group W]
variable {M : CoxeterMatrix ι} (S : CoxeterSystem M W)

/-- Irreducibility of a Coxeter matrix: no nontrivial separation into commuting subsets. -/
def IsIrreducible (M : CoxeterMatrix ι) : Prop :=
  ∀ A : Set ι, A.Nonempty → A ≠ Set.univ → ∃ i ∈ A, ∃ j ∉ A, M i j ≠ 2

/-- Adjacency in the Coxeter diagram: distinct indices with `M i j ≠ 2`. -/
def CoxAdj (M : CoxeterMatrix ι) (i j : ι) : Prop := i ≠ j ∧ M i j ≠ 2

omit [Fintype ι] [DecidableEq ι] in
lemma coxAdj_symm {M : CoxeterMatrix ι} {i j : ι} (h : CoxAdj M i j) : CoxAdj M j i :=
  ⟨h.1.symm, by rw [M.symmetric]; exact h.2⟩

omit [Fintype ι] [DecidableEq ι] in
/-- Simple reflections commute when `M i j = 2`. -/
lemma simple_comm_of_two {i j : ι} (h : M i j = 2) : S.simple i * S.simple j = S.simple j * S.simple i := by
  have h1 := S.simple_mul_simple_pow i j
  rw [h, pow_two] at h1
  have h2 : S.simple i * S.simple j = (S.simple i * S.simple j)⁻¹ :=
    eq_inv_of_mul_eq_one_left h1
  rw [mul_inv_rev, S.inv_simple, S.inv_simple] at h2
  exact h2

include S in
/-- If `W` is finite and `M` is irreducible, then `Bform M` is positive definite. -/
lemma Bform_pos_def_of_finite_irred [Nonempty ι] [Finite W] (hirr : IsIrreducible M) :
    ∀ v : ι → ℝ, v ≠ 0 → 0 < Bform M v v := by
  classical
  letI : Fintype W := Fintype.ofFinite W
  let Q : (ι → ℝ) → (ι → ℝ) → ℝ := fun u v =>
    ∑ w : W, ∑ i : ι, titsRep S w u i * titsRep S w v i
  have hQ_symm : ∀ u v, Q u v = Q v u := fun u v => by
    dsimp [Q]
    exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hQ_inv : ∀ x : W, ∀ u v, Q (titsRep S x u) (titsRep S x v) = Q u v := fun x u v => by
    dsimp [Q]
    have hmul : ∀ w : W, ∀ z : ι → ℝ, titsRep S w (titsRep S x z) = titsRep S (w * x) z := fun w z => by
      rw [map_mul, Module.End.mul_apply]
    simp_rw [hmul]
    exact Fintype.sum_equiv (Equiv.mulRight x) _ _ (fun _ => rfl)
  have hQ_add_right : ∀ u v₁ v₂, Q u (v₁ + v₂) = Q u v₁ + Q u v₂ := fun u v₁ v₂ => by
    dsimp [Q]; simp only [map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  have hQ_sub_right : ∀ u v₁ v₂, Q u (v₁ - v₂) = Q u v₁ - Q u v₂ := fun u v₁ v₂ => by
    dsimp [Q]; simp only [map_sub, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  have hQ_smul_right : ∀ u (c : ℝ) v, Q u (c • v) = c * Q u v := fun u c v => by
    dsimp [Q]; simp only [map_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun i _ => by ring
  have hQ_neg_left : ∀ u v, Q (-u) v = -Q u v := fun u v => by
    dsimp [Q]; simp only [map_neg, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
  have hQ_pos : ∀ v, v ≠ 0 → 0 < Q v v := fun v hv => by
    have hex : ∃ i, v i ≠ 0 := by
      by_contra h; push Not at h; exact hv (funext h)
    obtain ⟨i₀, hi₀⟩ := hex
    have hterm_nn : ∀ w : W, 0 ≤ ∑ i : ι, titsRep S w v i * titsRep S w v i := fun w =>
      Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have h1_pos : 0 < ∑ i : ι, titsRep S (1 : W) v i * titsRep S (1 : W) v i := by
      have hi_pos : 0 < titsRep S (1 : W) v i₀ * titsRep S (1 : W) v i₀ := by
        simp [mul_self_pos.mpr hi₀]
      exact Finset.sum_pos' (fun i _ => mul_self_nonneg _) ⟨i₀, Finset.mem_univ _, hi_pos⟩
    exact Finset.sum_pos' (fun w _ => hterm_nn w) ⟨1, Finset.mem_univ _, h1_pos⟩
  have hQ_rel : ∀ i j, Q (stdBasis i) (stdBasis j) = Bmat M i j * Q (stdBasis i) (stdBasis i) := by
    intro i j
    have h1 := hQ_inv (S.simple i) (stdBasis i) (stdBasis j)
    rw [titsRep_simple, reflLin_self, reflLin_stdBasis, hQ_neg_left, hQ_sub_right, hQ_smul_right] at h1
    linarith
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  set c := Q (stdBasis i₀) (stdBasis i₀)
  have hc_pos : 0 < c := hQ_pos (stdBasis i₀) (isPos_stdBasis i₀).2
  have hQ_diag : ∀ i, Q (stdBasis i) (stdBasis i) = c := by
    let A : Set ι := {i | Q (stdBasis i) (stdBasis i) = c}
    have hne : A.Nonempty := ⟨i₀, rfl⟩
    have huniv : A = Set.univ := by
      by_contra hne_u
      obtain ⟨i, hi, j, hj, hM⟩ := hirr A hne hne_u
      have hBne : Bmat M i j ≠ 0 := fun h0 => hM ((Bmat_eq_zero_iff M).mp h0)
      have h1 := hQ_rel i j
      have h2 := hQ_rel j i
      rw [hQ_symm, Bmat_symm] at h2
      have heq : Bmat M i j * Q (stdBasis i) (stdBasis i) = Bmat M i j * Q (stdBasis j) (stdBasis j) :=
        h1.symm.trans h2
      have hdiag : Q (stdBasis j) (stdBasis j) = Q (stdBasis i) (stdBasis i) :=
        (mul_left_cancel₀ hBne heq).symm
      exact hj (hdiag.trans hi)
    intro i
    have : i ∈ A := by rw [huniv]; trivial
    exact this
  have hQ_eq : ∀ u v, Q u v = c * Bform M u v := by
    intro u v
    have hu : u = ∑ i, u i • stdBasis i := by
      ext k; simp [stdBasis, Pi.single_apply]
    have hv : v = ∑ j, v j • stdBasis j := by
      ext k; simp [stdBasis, Pi.single_apply]
    have hQ_sum_left : ∀ (s : Finset ι) (f : ι → ι → ℝ) (y : ι → ℝ),
        Q (∑ i ∈ s, f i) y = ∑ i ∈ s, Q (f i) y := by
      intro s f y
      induction s using Finset.induction_on with
      | empty => dsimp [Q]; simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, hQ_symm, hQ_add_right, hQ_symm y (f a), hQ_symm y, ih, Finset.sum_insert ha]
    have hQ_sum_right : ∀ (x : ι → ℝ) (s : Finset ι) (f : ι → ι → ℝ),
        Q x (∑ j ∈ s, f j) = ∑ j ∈ s, Q x (f j) := by
      intro x s f
      rw [hQ_symm, hQ_sum_left]
      exact Finset.sum_congr rfl fun j _ => hQ_symm _ _
    conv_lhs => rw [hu, hv]
    rw [hQ_sum_left]
    unfold Bform
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hQ_sum_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hQ_symm, hQ_smul_right, hQ_symm, hQ_smul_right, hQ_rel, hQ_diag]
    ring
  intro v hv
  have h1 := hQ_pos v hv
  rw [hQ_eq] at h1
  nlinarith

/-- Positive definiteness of `Bform M` implies the Coxeter graph has no simple cycle of length >= 3. -/
lemma no_cycle_of_Bform_pos_def (hpd : ∀ v : ι → ℝ, v ≠ 0 → 0 < Bform M v v)
    (L : List ι) (hnd : L.Nodup) (hlen : 3 ≤ L.length)
    (hadj : ∀ k : Fin L.length, CoxAdj M L[k.1] (L[(k.1 + 1) % L.length]'(Nat.mod_lt _ (by omega)))) :
    False := by
  set m := L.length
  let s := L.toFinset
  have hscard : s.card = m := List.toFinset_card_of_nodup hnd
  let v : ι → ℝ := ∑ i ∈ s, stdBasis i
  have hv_ne : v ≠ 0 := by
    intro h0
    have hmem : L[0]'(by omega) ∈ s := List.mem_toFinset.mpr (List.getElem_mem _)
    have hv0 := congrFun h0 (L[0]'(by omega))
    simp only [v, Finset.sum_apply, stdBasis, Pi.single_apply, Pi.zero_apply] at hv0
    rw [Finset.sum_ite_eq s (L[0]'(by omega))] at hv0
    simp [hmem] at hv0
  have hpos := hpd v hv_ne
  -- Compute Bform M v v = m + ∑_{(a, b) ∈ s ×ˢ s, a ≠ b} Bmat M a b
  have hBsum : Bform M v v = ∑ a ∈ s, ∑ b ∈ s, Bmat M a b := by
    dsimp [v]
    rw [Bform_sum_left]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Bform_sum_right]
    refine Finset.sum_congr rfl fun b _ => Bform_stdBasis M a b
  -- Split diagonal and off-diagonal
  have hsplit : Bform M v v = (m : ℝ) + ∑ p ∈ (s ×ˢ s).filter (fun p => p.1 ≠ p.2), Bmat M p.1 p.2 := by
    rw [hBsum, ← Finset.sum_product']
    have hpart := Finset.sum_filter_add_sum_filter_not (s ×ˢ s) (fun p : ι × ι => p.1 = p.2)
      (fun p => Bmat M p.1 p.2)
    have hdiag : ∑ p ∈ (s ×ˢ s).filter (fun p => p.1 = p.2), Bmat M p.1 p.2 = (m : ℝ) := by
      have h1 : (s ×ˢ s).filter (fun p => p.1 = p.2) = s.image (fun a => (a, a)) := by
        ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image]
        constructor
        · rintro ⟨⟨ha, _⟩, rfl⟩; exact ⟨a, ha, rfl⟩
        · rintro ⟨c, hc, hce⟩; rcases Prod.mk.inj hce with ⟨rfl, rfl⟩; exact ⟨⟨hc, hc⟩, rfl⟩
      rw [h1, Finset.sum_image (fun a _ b _ h => (Prod.mk.inj h).1)]
      simp [hscard]
    linarith
  -- Construct 2m distinct directed cycle edges in (s ×ˢ s).filter (fun p => p.1 ≠ p.2)
  let fwd : Fin m → ι × ι := fun k => (L[k.1], L[(k.1 + 1) % m]'(Nat.mod_lt _ (by omega)))
  let bwd : Fin m → ι × ι := fun k => (L[(k.1 + 1) % m]'(Nat.mod_lt _ (by omega)), L[k.1])
  let E : Finset (ι × ι) := Finset.univ.image fwd ∪ Finset.univ.image bwd
  have hfwd_inj : Function.Injective fwd := by
    intro k₁ k₂ h
    have h1 : L[k₁.1] = L[k₂.1] := (Prod.mk.inj h).1
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h1)
  have hbwd_inj : Function.Injective bwd := by
    intro k₁ k₂ h
    have h1 : L[k₁.1] = L[k₂.1] := (Prod.mk.inj h).2
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h1)
  have hdisj : Disjoint (Finset.univ.image fwd) (Finset.univ.image bwd) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_image.mp hp1 with ⟨k₁, _, rfl⟩
    rcases Finset.mem_image.mp hp2 with ⟨k₂, _, h2⟩
    rcases Prod.mk.inj h2 with ⟨e1, e2⟩
    have idx1 : (k₂.1 + 1) % m = k₁.1 := (List.Nodup.getElem_inj_iff hnd).mp e1
    have idx2 : k₂.1 = (k₁.1 + 1) % m := (List.Nodup.getElem_inj_iff hnd).mp e2
    have hmod : (k₂.1 + 2) % m = k₂.1 := by
      have h1 : (k₂.1 + 2) % m = ((k₂.1 + 1) % m + 1) % m := by
        rw [show k₂.1 + 2 = (k₂.1 + 1) + 1 by omega, Nat.add_mod (k₂.1 + 1) 1 m,
          Nat.add_mod ((k₂.1 + 1) % m) 1 m, Nat.mod_mod]
      rw [h1, idx1, ← idx2]
    have hk2 := k₂.2
    have hm3 : 3 ≤ m := hlen
    by_cases hlt2 : k₂.1 + 2 < m
    · rw [Nat.mod_eq_of_lt hlt2] at hmod; omega
    · have hsub : (k₂.1 + 2) % m = k₂.1 + 2 - m := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hsub] at hmod; omega
  have hEcard : E.card = 2 * m := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hfwd_inj,
      Finset.card_image_of_injective _ hbwd_inj, Finset.card_fin]
    omega
  have hEsub : E ⊆ (s ×ˢ s).filter (fun p => p.1 ≠ p.2) := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp1 | hp2
    · rcases Finset.mem_image.mp hp1 with ⟨k, _, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨List.mem_toFinset.mpr (List.getElem_mem _), List.mem_toFinset.mpr (List.getElem_mem _)⟩,
        (hadj k).1⟩
    · rcases Finset.mem_image.mp hp2 with ⟨k, _, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨List.mem_toFinset.mpr (List.getElem_mem _), List.mem_toFinset.mpr (List.getElem_mem _)⟩,
        (hadj k).1.symm⟩
  have hEle : ∀ p ∈ E, Bmat M p.1 p.2 ≤ -(1 / 2 : ℝ) := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp1 | hp2
    · rcases Finset.mem_image.mp hp1 with ⟨k, _, rfl⟩
      exact Bmat_le_neg_half_of_ne_two M (hadj k).1 (hadj k).2
    · rcases Finset.mem_image.mp hp2 with ⟨k, _, rfl⟩
      have hca := coxAdj_symm (hadj k)
      exact Bmat_le_neg_half_of_ne_two M hca.1 hca.2
  have hoff_le : ∑ p ∈ (s ×ˢ s).filter (fun p => p.1 ≠ p.2), Bmat M p.1 p.2 ≤ -(m : ℝ) := by
    have hsub_sum : ∑ p ∈ (s ×ˢ s).filter (fun p => p.1 ≠ p.2), Bmat M p.1 p.2 ≤
        ∑ p ∈ E, Bmat M p.1 p.2 := by
      rw [← Finset.sum_sdiff hEsub]
      have hnp : ∑ p ∈ ((s ×ˢ s).filter (fun p => p.1 ≠ p.2)) \ E, Bmat M p.1 p.2 ≤ 0 :=
        Finset.sum_nonpos fun p hp => Bmat_nonpos_of_ne M (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
      linarith
    have hE_sum : ∑ p ∈ E, Bmat M p.1 p.2 ≤ -(m : ℝ) := by
      calc ∑ p ∈ E, Bmat M p.1 p.2
          ≤ ∑ _p ∈ E, (-(1 / 2 : ℝ)) := Finset.sum_le_sum hEle
        _ = (E.card : ℝ) * (-(1 / 2 : ℝ)) := by simp
        _ = ((2 * m : ℕ) : ℝ) * (-(1 / 2 : ℝ)) := by rw [hEcard]
        _ = -(m : ℝ) := by push_cast; ring
    linarith
  linarith

/-- Predicate: `M` has no simple cycle of length >= 3 in its Coxeter graph. -/
def IsAcyclic (M : CoxeterMatrix ι) : Prop :=
  ∀ (L : List ι), L.Nodup → ∀ (h3 : 3 ≤ L.length),
    (∀ k : Fin L.length, CoxAdj M L[k.1] (L[(k.1 + 1) % L.length]'(Nat.mod_lt _ (by omega)))) → False

/-- In an acyclic finite graph, every nonempty `s : Finset ι` has a vertex with at most 1 neighbor in `s`. -/
lemma exists_leaf_of_isAcyclic (hacyc : IsAcyclic M) (s : Finset ι) (hs : s.Nonempty) :
    ∃ v ∈ s, ∃ u₀ : ι, ∀ u ∈ s, CoxAdj M v u → u = u₀ := by
  classical
  let IsPath (P : List ι) : Prop :=
    P ≠ [] ∧ P.Nodup ∧ (∀ x ∈ P, x ∈ s) ∧
      ∀ k (hk : k + 1 < P.length), CoxAdj M (P[k]'(by omega)) (P[k + 1]'hk)
  have hbound : ∀ P, IsPath P → P.length ≤ s.card := by
    intro P ⟨_, hnd, hsub, _⟩
    have : P.toFinset ⊆ s := fun x hx => hsub x (List.mem_toFinset.mp hx)
    rw [← List.toFinset_card_of_nodup hnd]
    exact Finset.card_le_card this
  obtain ⟨v₀, hv₀⟩ := hs
  have hex1 : ∃ P, IsPath P := ⟨[v₀], by simp, List.nodup_singleton _, by simpa, by intro k hk; simp at hk⟩
  have hex_max : ∃ n, (∃ P, IsPath P ∧ P.length = n) ∧ ∀ m, (∃ P, IsPath P ∧ P.length = m) → m ≤ n := by
    let lengths := (Finset.range (s.card + 1)).filter (fun n => ∃ P, IsPath P ∧ P.length = n)
    have hne_l : lengths.Nonempty := by
      rcases hex1 with ⟨P, hP⟩
      exact ⟨P.length, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hbound P hP; omega), P, hP, rfl⟩⟩
    refine ⟨lengths.max' hne_l, (Finset.mem_filter.mp (Finset.max'_mem lengths hne_l)).2, ?_⟩
    rintro m ⟨P, hP, rfl⟩
    exact Finset.le_max' lengths _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hbound P hP; omega), P, hP, rfl⟩)
  obtain ⟨n, ⟨P, hP, hPlen⟩, hmax⟩ := hex_max
  rcases hP with ⟨hne, hnd, hsub, hadj⟩
  have hn_pos : 0 < P.length := List.length_pos_iff_ne_nil.mpr hne
  set v := P[P.length - 1]'(by omega)
  have hv_mem : v ∈ s := hsub v (List.getElem_mem _)
  by_cases hlen1 : P.length = 1
  · refine ⟨v, hv_mem, v, fun u hu huv => False.elim ?_⟩
    have hpath2 : IsPath [v, u] := by
      refine ⟨by simp, by simp [huv.1], ?_, ?_⟩
      · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
      · intro k hk
        have hk0 : k = 0 := by simp at hk; omega
        subst hk0; simpa using huv
    have := hmax 2 ⟨[v, u], hpath2, rfl⟩
    omega
  · set prev := P[P.length - 2]'(by omega)
    refine ⟨v, hv_mem, prev, fun u hu huv => ?_⟩
    have huP : u ∈ P := by
      by_contra hu_nP
      have hpath' : IsPath (P ++ [u]) := by
        refine ⟨by simp, List.nodup_append.mpr ⟨hnd, List.nodup_singleton _, fun x hx y hy => ?_⟩, ?_, ?_⟩
        · simp at hy; subst hy; intro h; subst h; exact hu_nP hx
        · intro x hx; simp at hx; rcases hx with h | rfl; exact hsub x h; exact hu
        · intro k hk
          simp only [List.length_append, List.length_singleton] at hk
          by_cases hklt : k + 1 < P.length
          · simp only [List.getElem_append_left (by omega : k < P.length),
              List.getElem_append_left hklt]
            exact hadj k hklt
          · have hkeq : k = P.length - 1 := by omega
            subst hkeq
            simp only [List.getElem_append_left (by omega : P.length - 1 < P.length)]
            have hr : (P ++ [u])[P.length - 1 + 1]'(by simp; omega) = u := by
              rw [List.getElem_append_right (by omega)]
              have : P.length - 1 + 1 - P.length = 0 := by omega
              simp [this]
            rw [hr]
            exact huv
      have := hmax (P.length + 1) ⟨P ++ [u], hpath', by simp⟩
      omega
    obtain ⟨r, hr_lt, rfl⟩ := List.mem_iff_getElem.mp huP
    have hr_ne_last : r ≠ P.length - 1 := by
      intro heq; subst heq; exact huv.1 rfl
    by_cases hreq : r = P.length - 2
    · subst hreq; rfl
    · exfalso
      have hr_lt2 : r + 2 < P.length := by omega
      let C := P.drop r
      have hClen : C.length = P.length - r := List.length_drop
      have hCge3 : 3 ≤ C.length := by omega
      have hCnd : C.Nodup := hnd.sublist (List.drop_sublist r P)
      apply hacyc C hCnd hCge3
      intro k
      have hget : ∀ (j : ℕ) (hj : j < C.length), C[j]'hj = P[r + j]'(by omega) :=
        fun j hj => List.getElem_drop
      rw [hget k.1 k.2, hget ((k.1 + 1) % C.length) (Nat.mod_lt _ (by omega))]
      by_cases hkl : k.1 + 1 < C.length
      · have hidx : r + (k.1 + 1) % C.length = (r + k.1) + 1 := by
          rw [Nat.mod_eq_of_lt hkl]; omega
        simp_rw [hidx]
        exact hadj (r + k.1) (by omega)
      · have hkeq : k.1 + 1 = C.length := by omega
        have hidx1 : r + k.1 = P.length - 1 := by omega
        have hidx2 : r + (k.1 + 1) % C.length = r := by rw [hkeq, Nat.mod_self, add_zero]
        simp_rw [hidx1, hidx2]
        exact huv

/-- Every acyclic finite Coxeter graph admits a proper 2-coloring `col : ι → Bool`. -/
lemma exists_bipartite_of_isAcyclic (hacyc : IsAcyclic M) :
    ∃ col : ι → Bool, ∀ i j, CoxAdj M i j → col i ≠ col j := by
  classical
  suffices ∀ n : ℕ, ∀ s : Finset ι, s.card = n →
      ∃ col : ι → Bool, ∀ i ∈ s, ∀ j ∈ s, CoxAdj M i j → col i ≠ col j by
    obtain ⟨col, hcol⟩ := this (Fintype.card ι) Finset.univ rfl
    exact ⟨col, fun i j hij => hcol i (Finset.mem_univ _) j (Finset.mem_univ _) hij⟩
  intro n
  induction n with
  | zero =>
    intro s hs
    exact ⟨fun _ => false, fun i hi => False.elim (Finset.card_eq_zero.mp hs ▸ hi |> Finset.notMem_empty i)⟩
  | succ n ih =>
    intro s hs
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨v, hv, u₀, hu₀⟩ := exists_leaf_of_isAcyclic hacyc s hne
    let s' := s.erase v
    have hs'card : s'.card = n := by rw [Finset.card_erase_of_mem hv, hs]; simp
    obtain ⟨col', hcol'⟩ := ih s' hs'card
    refine ⟨Function.update col' v (!col' u₀), ?_⟩
    intro i hi j hj hij
    by_cases hiv : i = v
    · subst hiv
      have hju : j = u₀ := hu₀ j hj hij
      subst hju
      simp [Function.update_self, Function.update_of_ne hij.1.symm]
    · by_cases hjv : j = v
      · subst hjv
        have hiu : i = u₀ := hu₀ i hi (coxAdj_symm hij)
        subst hiu
        simp [Function.update_self, Function.update_of_ne hij.1]
      · rw [Function.update_of_ne hiv, Function.update_of_ne hjv]
        exact hcol' i (Finset.mem_erase.mpr ⟨hiv, hi⟩) j (Finset.mem_erase.mpr ⟨hjv, hj⟩) hij

/-- Removing an edge `(u, v)` from an acyclic graph separates `u` and `v` into two sets with no other edges between them. -/
lemma acyclic_edge_cut (hacyc : IsAcyclic M) {u v : ι} (huv : CoxAdj M u v) :
    ∃ Tu : Set ι, u ∈ Tu ∧ v ∉ Tu ∧
      ∀ a ∈ Tu, ∀ b ∉ Tu, CoxAdj M a b → (a = u ∧ b = v) := by
  classical
  let adj' (a b : ι) : Prop := CoxAdj M a b ∧ ¬ ((a = u ∧ b = v) ∨ (a = v ∧ b = u))
  let R : ι → ι → Prop := Relation.ReflTransGen adj'
  let Tu : Set ι := {x | R u x}
  have hu : u ∈ Tu := Relation.ReflTransGen.refl
  have hwalk : ∀ x, R u x → ∃ P : List ι, ∃ hne : 1 ≤ P.length,
      P[0]'(by omega) = u ∧ P[P.length - 1]'(by omega) = x ∧
      ∀ k (hk : k + 1 < P.length), adj' (P[k]'(by omega)) (P[k + 1]'hk) := by
    intro x hux
    induction hux with
    | refl => exact ⟨[u], by simp, rfl, rfl, fun k hk => by simp at hk⟩
    | @tail y z _ hstep ih =>
      rcases ih with ⟨P, hne, h0, hlast, hadj⟩
      refine ⟨P ++ [z], by simp, ?_, ?_, ?_⟩
      · rw [List.getElem_append_left (by omega)]; exact h0
      · rw [List.getElem_append_right (by simp)]
        have : (P ++ [z]).length - 1 - P.length = 0 := by simp
        simp [this]
      · intro k hk
        simp only [List.length_append, List.length_singleton] at hk
        by_cases hklt : k + 1 < P.length
        · simp only [List.getElem_append_left (by omega : k < P.length),
            List.getElem_append_left hklt]
          exact hadj k hklt
        · have hkeq : k = P.length - 1 := by omega
          subst hkeq
          simp only [List.getElem_append_left (by omega : P.length - 1 < P.length)]
          have hz : (P ++ [z])[P.length - 1 + 1]'(by simp; omega) = z := by
            rw [List.getElem_append_right (by omega)]
            have : P.length - 1 + 1 - P.length = 0 := by omega
            simp [this]
          rw [hz, hlast]
          exact hstep
  have hv : v ∉ Tu := by
    intro hvu
    let GoodLen (n : ℕ) : Prop := ∃ P : List ι, P.length = n ∧ ∃ _ : 1 ≤ P.length,
      P[0]'(by omega) = u ∧ P[P.length - 1]'(by omega) = v ∧
      ∀ k (hk : k + 1 < P.length), adj' (P[k]'(by omega)) (P[k + 1]'hk)
    have hex : ∃ n, GoodLen n := by
      rcases hwalk v hvu with ⟨P, hne, h0, hlast, hadj⟩
      exact ⟨P.length, P, rfl, hne, h0, hlast, hadj⟩
    set n := Nat.find hex
    obtain ⟨P, hPlen, hne, h0, hlast, hadj⟩ := Nat.find_spec hex
    have hnd : P.Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro ⟨a, ha⟩ ⟨b, hb⟩ hab
      by_contra hne_ab
      have hne_nat : a ≠ b := fun h => hne_ab (Fin.ext h)
      wlog hlt : a < b generalizing a b
      · exact this b hb a ha hab.symm (Ne.symm hne_ab) (Ne.symm hne_nat) (by omega)
      -- Shortcut P.take a ++ P.drop b has strictly shorter length!
      let Q := P.take a ++ P.drop b
      have hQlen : Q.length = a + (P.length - b) := by
        simp [Q, List.length_take, List.length_drop, Nat.min_eq_left (by omega : a ≤ P.length)]
      have hQlt : Q.length < n := by omega
      have hQne : 1 ≤ Q.length := by omega
      have hQget : ∀ (k : ℕ) (hk : k < Q.length),
          Q[k]'hk = if hk' : k < a then P[k]'(by omega) else P[b + (k - a)]'(by omega) := by
        intro k hk
        by_cases hk' : k < a
        · have hta : k < (P.take a).length := by
            rw [List.length_take, Nat.min_eq_left (by omega)]; exact hk'
          simp only [Q, List.getElem_append_left hta, List.getElem_take, hk', ↓reduceDIte]
        · have hta : (P.take a).length ≤ k := by
            rw [List.length_take, Nat.min_eq_left (by omega)]; omega
          have hta_eq : (P.take a).length = a := by
            rw [List.length_take, Nat.min_eq_left (by omega)]
          simp only [Q, List.getElem_append_right hta, hta_eq, List.getElem_drop, hk', ↓reduceDIte]
      have hQ0 : Q[0]'(by omega) = u := by
        rw [hQget 0 (by omega)]
        by_cases ha0 : 0 < a
        · simp [ha0, h0]
        · have : a = 0 := by omega
          subst this; simp [← hab, h0]
      have hQlast : Q[Q.length - 1]'(by omega) = v := by
        rw [hQget (Q.length - 1) (by omega)]
        have hnot : ¬ Q.length - 1 < a := by omega
        have hidx : b + (Q.length - 1 - a) = P.length - 1 := by omega
        simp [hnot, hidx, hlast]
      have hQadj : ∀ k (hk : k + 1 < Q.length), adj' (Q[k]'(by omega)) (Q[k + 1]'hk) := by
        intro k hk
        rw [hQget k (by omega), hQget (k + 1) hk]
        by_cases hk1 : k + 1 < a
        · have hk0 : k < a := by omega
          simp only [hk0, hk1, ↓reduceDIte]
          exact hadj k (by omega)
        · by_cases hk0 : k < a
          · have hkeq : k + 1 = a := by omega
            simp only [hk0, hk1, ↓reduceDIte]
            have hidx : b + (k + 1 - a) = b := by omega
            simp_rw [hidx, ← hab]
            have : P[a]'ha = P[k + 1]'(by omega) := by congr 1; omega
            rw [this]
            exact hadj k (by omega)
          · simp only [hk0, hk1, ↓reduceDIte]
            have hidx : b + (k + 1 - a) = b + (k - a) + 1 := by omega
            simp_rw [hidx]
            exact hadj (b + (k - a)) (by omega)
      exact Nat.find_min hex hQlt ⟨Q, rfl, hQne, hQ0, hQlast, hQadj⟩
    have hge3 : 3 ≤ P.length := by
      by_contra hlt3
      push Not at hlt3
      have hcases : P.length = 1 ∨ P.length = 2 := by omega
      rcases hcases with h1 | h2
      · have : u = v := by
          rw [← h0, ← hlast]; congr 1; omega
        exact huv.1 this
      · have hstep := hadj 0 (by omega)
        have h1' : P[1]'(by omega) = v := by
          have : P.length - 1 = 1 := by omega
          simpa [this] using hlast
        rw [h0, h1'] at hstep
        exact hstep.2 (Or.inl ⟨rfl, rfl⟩)
    apply hacyc P hnd hge3
    intro k
    by_cases hkl : k.1 + 1 < P.length
    · have hidx : (k.1 + 1) % P.length = k.1 + 1 := Nat.mod_eq_of_lt hkl
      simp_rw [hidx]
      exact (hadj k.1 hkl).1
    · have hkeq : k.1 + 1 = P.length := by omega
      have hidx : (k.1 + 1) % P.length = 0 := by rw [hkeq, Nat.mod_self]
      have hk_last : k.1 = P.length - 1 := by omega
      simp_rw [hidx, hk_last]
      rw [hlast, h0]
      exact coxAdj_symm huv
  refine ⟨Tu, hu, hv, ?_⟩
  intro a ha b hb hab
  by_contra hne_ab
  by_cases hrev : a = v ∧ b = u
  · exact hv (hrev.1 ▸ ha)
  · exact hb (Relation.ReflTransGen.tail ha ⟨hab, fun h => h.elim hne_ab hrev⟩)

/-- For any acyclic Coxeter graph and any `Nodup` word `ω` covering `ι`, there is a height function
`d : ι → ℤ` such that whenever `CoxAdj M a b` and `a` precedes `b` in `ω`, `d b = d a + 1`. -/
lemma exists_height_of_isAcyclic (hacyc : IsAcyclic M) (ω : List ι) (hnd : ω.Nodup) (hcov : ∀ i, i ∈ ω) :
    ∃ d : ι → ℤ, ∀ (p q : ℕ) (hp : p < ω.length) (hq : q < ω.length),
      p < q → CoxAdj M (ω[p]'hp) (ω[q]'hq) → d (ω[q]'hq) = d (ω[p]'hp) + 1 := by
  classical
  let idx (i : ι) : ℕ := ω.idxOf i
  have hidx_get : ∀ (p : ℕ) (hp : p < ω.length), idx (ω[p]'hp) = p := fun p hp =>
    List.Nodup.idxOf_getElem hnd p hp
  suffices ∀ n : ℕ, ∀ s : Finset ι, s.card = n →
      ∃ d : ι → ℤ, ∀ a ∈ s, ∀ b ∈ s, CoxAdj M a b → idx a < idx b → d b = d a + 1 by
    obtain ⟨d, hd⟩ := this (Fintype.card ι) Finset.univ rfl
    refine ⟨d, fun p q hp hq hpq hadj => ?_⟩
    exact hd _ (Finset.mem_univ _) _ (Finset.mem_univ _) hadj (by rw [hidx_get, hidx_get]; exact hpq)
  intro n
  induction n with
  | zero =>
    intro s hs
    exact ⟨fun _ => 0, fun a ha => False.elim (Finset.card_eq_zero.mp hs ▸ ha |> Finset.notMem_empty a)⟩
  | succ n ih =>
    intro s hs
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨v, hv, u₀, hu₀⟩ := exists_leaf_of_isAcyclic hacyc s hne
    let s' := s.erase v
    have hs'card : s'.card = n := by rw [Finset.card_erase_of_mem hv, hs]; simp
    obtain ⟨d', hd'⟩ := ih s' hs'card
    let dv : ℤ := if idx u₀ < idx v then d' u₀ + 1 else d' u₀ - 1
    refine ⟨Function.update d' v dv, ?_⟩
    intro a ha b hb hab hidx_lt
    by_cases hav : a = v
    · subst hav
      have hbu : b = u₀ := hu₀ b hb hab
      subst hbu
      have hnot : ¬ idx b < idx a := by omega
      simp [Function.update_self, Function.update_of_ne hab.1.symm, dv, hnot]
    · by_cases hbv : b = v
      · subst hbv
        have hau : a = u₀ := hu₀ a ha (coxAdj_symm hab)
        subst hau
        simp [Function.update_self, Function.update_of_ne hab.1, dv, hidx_lt]
      · rw [Function.update_of_ne hav, Function.update_of_ne hbv]
        exact hd' a (Finset.mem_erase.mpr ⟨hav, ha⟩) b (Finset.mem_erase.mpr ⟨hbv, hb⟩) hab hidx_lt

/-- Filtering a `Nodup` list preserves relative `idxOf` order. -/
lemma filter_idxOf_lt_iff {α : Type*} [DecidableEq α] {L : List α} (hnd : L.Nodup)
    (p : α → Bool) {a b : α} (ha : a ∈ L) (hb : b ∈ L) (hpa : p a = true) (hpb : p b = true) :
    (L.filter p).idxOf a < (L.filter p).idxOf b ↔ L.idxOf a < L.idxOf b := by
  induction L with
  | nil => simp at ha
  | cons x xs ihL =>
    rcases List.nodup_cons.mp hnd with ⟨_, hnd_xs⟩
    by_cases hxa : a = x
    · subst hxa
      by_cases hxb : b = a
      · subst hxb; simp
      · simp [List.filter_cons, hpa, List.idxOf_cons_self, List.idxOf_cons_ne _ (Ne.symm hxb)]
    · by_cases hxb : b = x
      · subst hxb
        simp [List.filter_cons, hpb, List.idxOf_cons_self, List.idxOf_cons_ne _ (Ne.symm hxa)]
      · have has : a ∈ xs := (List.mem_cons.mp ha).resolve_left hxa
        have hbs : b ∈ xs := (List.mem_cons.mp hb).resolve_left hxb
        rw [List.filter_cons]
        by_cases hpx : p x = true
        · simp [hpx, List.idxOf_cons_ne _ (Ne.symm hxa), List.idxOf_cons_ne _ (Ne.symm hxb),
            ihL hnd_xs has hbs]
        · simp [hpx, List.idxOf_cons_ne _ (Ne.symm hxa), List.idxOf_cons_ne _ (Ne.symm hxb),
            ihL hnd_xs has hbs]

/-- Two `Nodup` words with the same set of letters that agree on the relative order of every
Coxeter-adjacent pair have the same `wordProd`. -/
lemma wordProd_eq_of_same_orient (ω₁ ω₂ : List ι) (hnd₁ : ω₁.Nodup) (hnd₂ : ω₂.Nodup)
    (heq_mem : ∀ i, i ∈ ω₁ ↔ i ∈ ω₂)
    (hor : ∀ a ∈ ω₁, ∀ b ∈ ω₁, CoxAdj M a b → (ω₁.idxOf a < ω₁.idxOf b ↔ ω₂.idxOf a < ω₂.idxOf b)) :
    S.wordProd ω₁ = S.wordProd ω₂ := by
  generalize hn : ω₁.length = n
  induction n generalizing ω₁ ω₂ with
  | zero =>
    have h1 : ω₁ = [] := List.eq_nil_of_length_eq_zero hn
    subst h1
    have h2 : ω₂ = [] := by
      cases ω₂ with
      | nil => rfl
      | cons x xs => exfalso; have := (heq_mem x).mpr (by simp); simp at this
    subst h2; rfl
  | succ n ih =>
    cases ω₁ with
    | nil => simp at hn
    | cons a ω₁' =>
      rcases List.nodup_cons.mp hnd₁ with ⟨ha_nmem, hnd₁'⟩
      have ha₂ : a ∈ ω₂ := (heq_mem a).mp (by simp)
      obtain ⟨L, R, rfl⟩ := List.append_of_mem ha₂
      have hcomm_L : ∀ x ∈ L, M x a = 2 := by
        intro x hx
        have hxa : x ≠ a := by
          intro h; subst h
          exact (List.nodup_append.mp hnd₂).2.2 x hx x (by simp) rfl
        by_contra hne2
        have hadj : CoxAdj M x a := ⟨hxa, hne2⟩
        have hlt₂ : (L ++ a :: R).idxOf x < (L ++ a :: R).idxOf a := by
          have h1 : (L ++ a :: R).idxOf x < L.length := by
            rw [List.idxOf_append_of_mem hx]
            exact List.idxOf_lt_length_iff.mpr hx
          have ha_nL : a ∉ L := fun h => (List.nodup_append.mp hnd₂).2.2 a h a (by simp) rfl
          have h2 : (L ++ a :: R).idxOf a = L.length := by
            rw [List.idxOf_append_of_notMem ha_nL]; simp
          omega
        have hx_mem : x ∈ a :: ω₁' := (heq_mem x).mpr (by simp [hx])
        have hlt₁ := (hor x hx_mem a (by simp) hadj).mpr hlt₂
        simp only [List.idxOf_cons_self] at hlt₁
        omega
      have hcomm_prod : ∀ U : List ι, (∀ x ∈ U, M x a = 2) →
          S.wordProd U * S.simple a = S.simple a * S.wordProd U := by
        intro U
        induction U with
        | nil => intro _; simp
        | cons x xs ihU =>
          intro hU
          rw [S.wordProd_cons, mul_assoc, ihU (fun y hy => hU y (by simp [hy])),
            ← mul_assoc, simple_comm_of_two S (hU x (by simp)), mul_assoc]
      have hswap : S.wordProd (L ++ a :: R) = S.simple a * S.wordProd (L ++ R) := by
        rw [S.wordProd_append, S.wordProd_cons, S.wordProd_append, ← mul_assoc,
          hcomm_prod L hcomm_L, mul_assoc]
      rw [S.wordProd_cons, hswap]
      congr 1
      have hndLR : (L ++ R).Nodup := by
        have h := List.nodup_append.mp hnd₂
        rcases List.nodup_cons.mp h.2.1 with ⟨_, hndR⟩
        exact List.nodup_append.mpr ⟨h.1, hndR, fun x hx y hy => h.2.2 x hx y (by simp [hy])⟩
      have ha_nL : a ∉ L := fun h => (List.nodup_append.mp hnd₂).2.2 a h a (by simp) rfl
      have ha_nR : a ∉ R := (List.nodup_cons.mp (List.nodup_append.mp hnd₂).2.1).1
      apply ih ω₁' (L ++ R) hnd₁' hndLR
      · intro i
        by_cases hia : i = a
        · subst hia; simp [ha_nmem, ha_nL, ha_nR]
        · have := heq_mem i
          simp [hia] at this ⊢
          exact this
      · intro x hx y hy hxy
        have hxa : x ≠ a := fun h => ha_nmem (h ▸ hx)
        have hya : y ≠ a := fun h => ha_nmem (h ▸ hy)
        have h1 := hor x (by simp [hx]) y (by simp [hy]) hxy
        have hidx_cons : ∀ z, z ≠ a → (a :: ω₁').idxOf z = ω₁'.idxOf z + 1 := fun z hz =>
          List.idxOf_cons_ne _ (Ne.symm hz)
        have hidx_ins : ∀ z, z ≠ a →
            (L ++ a :: R).idxOf z =
              if z ∈ L then (L ++ R).idxOf z else (L ++ R).idxOf z + 1 := fun z hz => by
          by_cases hzL : z ∈ L
          · simp [hzL, List.idxOf_append_of_mem hzL]
          · simp [hzL, List.idxOf_append_of_notMem hzL, List.idxOf_cons_ne _ (Ne.symm hz)]
            omega
        rw [hidx_cons x hxa, hidx_cons y hya, hidx_ins x hxa, hidx_ins y hya] at h1
        by_cases hxL : x ∈ L <;> by_cases hyL : y ∈ L
        · simp only [hxL, hyL, ↓reduceIte] at h1; omega
        · simp only [hxL, hyL, ↓reduceIte] at h1
          have hx_lt : (L ++ R).idxOf x < L.length := by
            rw [List.idxOf_append_of_mem hxL]; exact List.idxOf_lt_length_iff.mpr hxL
          have hy_ge : L.length ≤ (L ++ R).idxOf y := by
            rw [List.idxOf_append_of_notMem hyL]; omega
          omega
        · simp only [hxL, hyL, ↓reduceIte] at h1
          have hy_lt : (L ++ R).idxOf y < L.length := by
            rw [List.idxOf_append_of_mem hyL]; exact List.idxOf_lt_length_iff.mpr hyL
          have hx_ge : L.length ≤ (L ++ R).idxOf x := by
            rw [List.idxOf_append_of_notMem hxL]; omega
          omega
        · simp only [hxL, hyL, ↓reduceIte] at h1; omega
      · simp at hn; exact hn

/-- In an acyclic finite Coxeter system, any two standard Coxeter elements are conjugate. -/
lemma coxeter_conj_of_isAcyclic (hacyc : IsAcyclic M) (ω₁ ω₂ : List ι)
    (hnd₁ : ω₁.Nodup) (hcov₁ : ∀ i, i ∈ ω₁) (hnd₂ : ω₂.Nodup) (hcov₂ : ∀ i, i ∈ ω₂) :
    ∃ x : W, x * S.wordProd ω₁ * x⁻¹ = S.wordProd ω₂ := by
  classical
  -- Count the number of ordered adjacent pairs where ω₁ and ω₂ disagree
  let dis (L : List ι) : Finset (ι × ι) :=
    Finset.univ.filter (fun p : ι × ι => CoxAdj M p.1 p.2 ∧ L.idxOf p.1 < L.idxOf p.2 ∧ ω₂.idxOf p.2 < ω₂.idxOf p.1)
  suffices ∀ k : ℕ, ∀ L : List ι, L.Nodup → (∀ i, i ∈ L) → (dis L).card = k →
      ∃ x : W, x * S.wordProd L * x⁻¹ = S.wordProd ω₂ by
    exact this (dis ω₁).card ω₁ hnd₁ hcov₁ rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro L hndL hcovL hcard
    by_cases hk0 : k = 0
    · refine ⟨1, ?_⟩
      simp only [one_mul, inv_one, mul_one]
      apply wordProd_eq_of_same_orient S L ω₂ hndL hnd₂ (fun i => by simp [hcovL, hcov₂])
      intro a _ b _ hab
      have h0 : dis L = ∅ := Finset.card_eq_zero.mp (hcard.trans hk0)
      have hne_idx₁ : L.idxOf a ≠ L.idxOf b := fun h =>
        hab.1 ((List.idxOf_inj (hcovL a)).mp h)
      have hne_idx₂ : ω₂.idxOf a ≠ ω₂.idxOf b := fun h =>
        hab.1 ((List.idxOf_inj (hcov₂ a)).mp h)
      constructor
      · intro h1
        by_contra h2
        have hlt2 : ω₂.idxOf b < ω₂.idxOf a := by omega
        have : (a, b) ∈ dis L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, h1, hlt2⟩
        rw [h0] at this; exact Finset.notMem_empty _ this
      · intro h2
        by_contra h1
        have hlt1 : L.idxOf b < L.idxOf a := by omega
        have : (b, a) ∈ dis L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, coxAdj_symm hab, hlt1, h2⟩
        rw [h0] at this; exact Finset.notMem_empty _ this
    · have hne_dis : (dis L).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨⟨u, v⟩, huv_mem⟩ := hne_dis
      rcases (Finset.mem_filter.mp huv_mem).2 with ⟨huv, huv_L, hvu_2⟩
      dsimp only at huv huv_L hvu_2
      obtain ⟨Tu, huTu, hvTu, hcut⟩ := acyclic_edge_cut hacyc huv
      let Lu := L.filter (fun x => decide (x ∈ Tu))
      let Lv := L.filter (fun x => decide (x ∉ Tu))
      let L' := Lv ++ Lu
      have hnd_u : Lu.Nodup := hndL.filter _
      have hnd_v : Lv.Nodup := hndL.filter _
      have hnd_uv : (Lu ++ Lv).Nodup := by
        refine List.nodup_append.mpr ⟨hnd_u, hnd_v, ?_⟩
        intro a ha b hb hab
        subst hab
        have h1 : a ∈ Tu := of_decide_eq_true (List.mem_filter.mp ha).2
        have h2 : a ∉ Tu := of_decide_eq_true (List.mem_filter.mp hb).2
        exact h2 h1
      have hnd_L' : L'.Nodup := by
        refine List.nodup_append.mpr ⟨hnd_v, hnd_u, ?_⟩
        intro a ha b hb hab
        subst hab
        have h1 : a ∉ Tu := of_decide_eq_true (List.mem_filter.mp ha).2
        have h2 : a ∈ Tu := of_decide_eq_true (List.mem_filter.mp hb).2
        exact h1 h2
      have hcov_uv : ∀ i, i ∈ Lu ++ Lv := fun i => by
        by_cases hi : i ∈ Tu
        · exact List.mem_append_left _ (List.mem_filter.mpr ⟨hcovL i, decide_eq_true hi⟩)
        · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hcovL i, decide_eq_true hi⟩)
      have hcov_L' : ∀ i, i ∈ L' := fun i => by
        by_cases hi : i ∈ Tu
        · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hcovL i, decide_eq_true hi⟩)
        · exact List.mem_append_left _ (List.mem_filter.mpr ⟨hcovL i, decide_eq_true hi⟩)
      -- First: wordProd L = wordProd (Lu ++ Lv)!
      have hL_eq : S.wordProd L = S.wordProd (Lu ++ Lv) := by
        apply wordProd_eq_of_same_orient S L (Lu ++ Lv) hndL hnd_uv (fun i => by simp [hcovL, hcov_uv])
        intro a _ b _ hab
        by_cases ha : a ∈ Tu <;> by_cases hb : b ∈ Tu
        · have ha_u : a ∈ Lu := List.mem_filter.mpr ⟨hcovL a, decide_eq_true ha⟩
          have hb_u : b ∈ Lu := List.mem_filter.mpr ⟨hcovL b, decide_eq_true hb⟩
          rw [List.idxOf_append_of_mem ha_u, List.idxOf_append_of_mem hb_u]
          exact (filter_idxOf_lt_iff hndL _ (hcovL a) (hcovL b) (decide_eq_true ha) (decide_eq_true hb)).symm
        · obtain ⟨rfl, rfl⟩ := hcut a ha b hb hab
          have hu_u : a ∈ Lu := List.mem_filter.mpr ⟨hcovL a, decide_eq_true ha⟩
          have hv_nu : b ∉ Lu := fun h => hb (of_decide_eq_true (List.mem_filter.mp h).2)
          have hlt2 : (Lu ++ Lv).idxOf a < (Lu ++ Lv).idxOf b := by
            rw [List.idxOf_append_of_mem hu_u, List.idxOf_append_of_notMem hv_nu]
            have := List.idxOf_lt_length_iff.mpr hu_u
            omega
          exact ⟨fun _ => hlt2, fun _ => huv_L⟩
        · obtain ⟨rfl, rfl⟩ := hcut b hb a ha (coxAdj_symm hab)
          have hu_u : b ∈ Lu := List.mem_filter.mpr ⟨hcovL b, decide_eq_true hb⟩
          have hv_nu : a ∉ Lu := fun h => ha (of_decide_eq_true (List.mem_filter.mp h).2)
          have hlt2 : (Lu ++ Lv).idxOf b < (Lu ++ Lv).idxOf a := by
            rw [List.idxOf_append_of_mem hu_u, List.idxOf_append_of_notMem hv_nu]
            have := List.idxOf_lt_length_iff.mpr hu_u
            omega
          constructor
          · intro h; omega
          · intro h; omega
        · have ha_nu : a ∉ Lu := fun h => ha (of_decide_eq_true (List.mem_filter.mp h).2)
          have hb_nu : b ∉ Lu := fun h => hb (of_decide_eq_true (List.mem_filter.mp h).2)
          rw [List.idxOf_append_of_notMem ha_nu, List.idxOf_append_of_notMem hb_nu]
          simp only [add_lt_add_iff_left]
          exact (filter_idxOf_lt_iff hndL _ (hcovL a) (hcovL b) (decide_eq_true ha) (decide_eq_true hb)).symm
      -- Next: wordProd L' = wordProd Lv * wordProd Lu is conjugate to wordProd L!
      have hconj_step : S.wordProd Lv * S.wordProd L * (S.wordProd Lv)⁻¹ = S.wordProd L' := by
        rw [hL_eq, S.wordProd_append]
        change S.wordProd Lv * (S.wordProd Lu * S.wordProd Lv) * (S.wordProd Lv)⁻¹ =
          S.wordProd (Lv ++ Lu)
        rw [S.wordProd_append]
        group
      -- Next: dis L' ⊂ dis L (specifically (u, v) ∈ dis L \ dis L', and dis L' ⊆ dis L)!
      have hdis_sub : dis L' ⊆ (dis L).erase (u, v) := by
        intro ⟨a, b⟩ hab_mem
        rcases (Finset.mem_filter.mp hab_mem).2 with ⟨hab, hab_L', hba_2⟩
        dsimp only at hab hab_L' hba_2
        rw [Finset.mem_erase]
        have hne_uv : (a, b) ≠ (u, v) := by
          intro h
          have hau : a = u := (Prod.mk.inj h).1
          have hbv : b = v := (Prod.mk.inj h).2
          subst hau hbv
          have hv_v : b ∈ Lv := List.mem_filter.mpr ⟨hcovL b, decide_eq_true hvTu⟩
          have hu_nv : a ∉ Lv := fun h => (of_decide_eq_true (List.mem_filter.mp h).2) huTu
          have hlt' : L'.idxOf b < L'.idxOf a := by
            dsimp [L']
            rw [List.idxOf_append_of_mem hv_v, List.idxOf_append_of_notMem hu_nv]
            have := List.idxOf_lt_length_iff.mpr hv_v
            omega
          omega
        refine ⟨hne_uv, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, ?_, hba_2⟩⟩
        by_cases ha : a ∈ Tu <;> by_cases hb : b ∈ Tu
        · have ha_nv : a ∉ Lv := fun h => (of_decide_eq_true (List.mem_filter.mp h).2) ha
          have hb_nv : b ∉ Lv := fun h => (of_decide_eq_true (List.mem_filter.mp h).2) hb
          dsimp [L'] at hab_L'
          rw [List.idxOf_append_of_notMem ha_nv, List.idxOf_append_of_notMem hb_nv] at hab_L'
          have hlt_u : Lu.idxOf a < Lu.idxOf b := by omega
          exact (filter_idxOf_lt_iff hndL (fun x => decide (x ∈ Tu)) (hcovL a) (hcovL b)
            (decide_eq_true ha) (decide_eq_true hb)).mp hlt_u
        · obtain ⟨rfl, rfl⟩ := hcut a ha b hb hab
          exact False.elim (hne_uv rfl)
        · obtain ⟨rfl, rfl⟩ := hcut b hb a ha (coxAdj_symm hab)
          omega
        · have ha_v : a ∈ Lv := List.mem_filter.mpr ⟨hcovL a, decide_eq_true ha⟩
          have hb_v : b ∈ Lv := List.mem_filter.mpr ⟨hcovL b, decide_eq_true hb⟩
          dsimp [L'] at hab_L'
          rw [List.idxOf_append_of_mem ha_v, List.idxOf_append_of_mem hb_v] at hab_L'
          exact (filter_idxOf_lt_iff hndL (fun x => decide (x ∉ Tu)) (hcovL a) (hcovL b)
            (decide_eq_true ha) (decide_eq_true hb)).mp hab_L'
      have hcard_lt : (dis L').card < k := by
        calc (dis L').card ≤ ((dis L).erase (u, v)).card := Finset.card_le_card hdis_sub
          _ = (dis L).card - 1 := Finset.card_erase_of_mem huv_mem
          _ < k := by omega
      obtain ⟨y, hy⟩ := ih (dis L').card hcard_lt L' hnd_L' hcov_L' rfl
      refine ⟨y * S.wordProd Lv, ?_⟩
      calc (y * S.wordProd Lv) * S.wordProd L * (y * S.wordProd Lv)⁻¹
          = y * (S.wordProd Lv * S.wordProd L * (S.wordProd Lv)⁻¹) * y⁻¹ := by group
        _ = y * S.wordProd L' * y⁻¹ := by rw [hconj_step]
        _ = S.wordProd ω₂ := hy

/-- The nonnegative adjacency matrix `Amat M i j = if i = j then 0 else -Bmat M i j`. -/
noncomputable def Amat (M : CoxeterMatrix ι) : Matrix ι ι ℝ :=
  Matrix.of fun i j => if i = j then 0 else -Bmat M i j

lemma Amat_apply (M : CoxeterMatrix ι) (i j : ι) :
    Amat M i j = if i = j then 0 else -Bmat M i j := rfl

lemma Amat_isHermitian (M : CoxeterMatrix ι) : (Amat M).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, Amat_apply]
  by_cases h : j = i
  · subst h; simp
  · have h' : i ≠ j := Ne.symm h
    simp [h, h', Bmat_symm]

lemma Amat_nonneg (M : CoxeterMatrix ι) (i j : ι) : 0 ≤ Amat M i j := by
  rw [Amat_apply]
  split_ifs with h
  · rfl
  · linarith [Bmat_nonpos_of_ne M h]

lemma Bform_eq_dot_sub_Amat (M : CoxeterMatrix ι) (u v : ι → ℝ) :
    Bform M u v = dotProduct u v - dotProduct u ((Amat M).mulVec v) := by
  unfold Bform Matrix.mulVec dotProduct
  have h1 : ∀ i, ∑ j, u i * Bmat M i j * v j =
      u i * v i - u i * ∑ j, Amat M i j * v j := by
    intro i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Bmat_diag, mul_one,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i), Amat_apply, if_pos rfl, zero_mul, zero_add,
      Finset.mul_sum]
    have hneg : ∑ j ∈ Finset.univ.erase i, u i * Bmat M i j * v j =
        -(∑ j ∈ Finset.univ.erase i, u i * (Amat M i j * v j)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      rw [Amat_apply, if_neg hne]; ring
    linarith
  simp_rw [h1, Finset.sum_sub_distrib]

/-- Symmetric Perron-Frobenius theorem for the Coxeter adjacency matrix `Amat M` when `M` is
irreducible, `Bform M` is positive definite, and `2 ≤ Fintype.card ι`. -/
lemma perron_frobenius_Amat [Nonempty ι] (hirr : IsIrreducible M)
    (hpd : ∀ v : ι → ℝ, v ≠ 0 → 0 < Bform M v v) (hcard2 : 2 ≤ Fintype.card ι)
    (col : ι → Bool) (hcol : ∀ i j, CoxAdj M i j → col i ≠ col j) :
    ∃ (μ : ℝ) (u : ι → ℝ),
      0 < μ ∧ μ < 1 ∧ (∀ i, 0 < u i) ∧
      (Amat M).mulVec u = μ • u ∧
      (∀ x : ι → ℝ, (Amat M).mulVec ((Amat M).mulVec x) = (μ ^ 2) • x →
        ∃ a b : ℝ, ∀ i, x i = (if col i then a else b) * u i) := by
  classical
  have hA : (Amat M).IsHermitian := Amat_isHermitian M
  let b := hA.eigenvectorBasis
  let eigs := hA.eigenvalues
  obtain ⟨j₀, _, hj₀_max⟩ := Finset.exists_max_image Finset.univ eigs Finset.univ_nonempty
  set μ := eigs j₀
  have hv_expand : ∀ v : ι → ℝ, v = ∑ k : ι, (dotProduct v (⇑(b k))) • (⇑(b k)) := by
    intro v
    let vE : EuclideanSpace ℝ ι := WithLp.toLp 2 v
    have hcoeff : ∀ k : ι, inner ℝ (b k) vE = dotProduct v (⇑(b k)) := by
      intro k
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [vE]
    ext i
    have hi := congrFun (congrArg WithLp.ofLp (b.sum_repr' vE).symm) i
    simp only [vE, hcoeff, Finset.sum_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul] at hi ⊢
    exact hi
  have hspec : ∀ v : ι → ℝ,
      dotProduct v v = ∑ k : ι, (dotProduct v (⇑(b k))) ^ 2 ∧
      dotProduct v ((Amat M).mulVec v) = ∑ k : ι, eigs k * (dotProduct v (⇑(b k))) ^ 2 := by
    intro v
    have hv_fun := hv_expand v
    have hAv : (Amat M).mulVec v = ∑ k : ι, (eigs k * dotProduct v (⇑(b k))) • (⇑(b k)) := by
      conv_lhs => rw [hv_fun]
      rw [Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.mulVec_smul, hA.mulVec_eigenvectorBasis k, smul_smul, mul_comm]
    constructor
    · conv_lhs => arg 1; rw [hv_fun]
      rw [sum_dotProduct]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_dotProduct, dotProduct_comm, smul_eq_mul, sq]
    · conv_lhs => rw [hAv]
      rw [dotProduct_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [dotProduct_smul, smul_eq_mul]; ring
  have hrayleigh : ∀ v : ι → ℝ,
      dotProduct v ((Amat M).mulVec v) ≤ μ * dotProduct v v ∧
      (dotProduct v ((Amat M).mulVec v) = μ * dotProduct v v → (Amat M).mulVec v = μ • v) := by
    intro v
    rcases hspec v with ⟨h1, h2⟩
    have hle : dotProduct v ((Amat M).mulVec v) ≤ μ * dotProduct v v := by
      rw [h1, h2, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      have hk := hj₀_max k (Finset.mem_univ k)
      exact mul_le_mul_of_nonneg_right hk (sq_nonneg _)
    refine ⟨hle, fun heq => ?_⟩
    have hdiff0 : ∑ k : ι, (μ - eigs k) * (dotProduct v (⇑(b k))) ^ 2 = 0 := by
      have : ∑ k : ι, (μ - eigs k) * (dotProduct v (⇑(b k))) ^ 2 =
          μ * (∑ k : ι, (dotProduct v (⇑(b k))) ^ 2) - ∑ k : ι, eigs k * (dotProduct v (⇑(b k))) ^ 2 := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [this, ← h1, ← h2, heq, sub_self]
    have hterm0 : ∀ k : ι, (μ - eigs k) * (dotProduct v (⇑(b k))) ^ 2 = 0 := fun k =>
      (Finset.sum_eq_zero_iff_of_nonneg fun r _ =>
        mul_nonneg (sub_nonneg.mpr (hj₀_max r (Finset.mem_univ r))) (sq_nonneg _)).mp hdiff0 k (Finset.mem_univ k)
    have hv_fun := hv_expand v
    conv_lhs => rw [hv_fun]
    conv_rhs => rw [hv_fun]
    rw [Matrix.mulVec_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mulVec_smul, hA.mulVec_eigenvectorBasis k, smul_smul, smul_smul]
    have hk := hterm0 k
    rcases mul_eq_zero.mp hk with hμk | hc0
    · have : hA.eigenvalues k = μ := by dsimp [eigs] at hμk; linarith
      rw [this, mul_comm]
    · have hc : dotProduct v (⇑(b k)) = 0 := sq_eq_zero_iff.mp hc0
      simp [hc]
  have hμ_lt1 : μ < 1 := by
    let v₀ : ι → ℝ := ⇑(b j₀)
    have hv₀_norm : dotProduct v₀ v₀ = 1 := by
      have h1 := b.orthonormal.1 j₀
      rw [EuclideanSpace.norm_eq] at h1
      have h2 : ∑ i : ι, ‖v₀ i‖ ^ 2 = 1 := by
        have := congrArg (· ^ 2) h1
        rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at this
        simpa using this
      simpa [dotProduct, sq] using h2
    have hv₀_ne : v₀ ≠ 0 := by intro h; rw [h] at hv₀_norm; simp at hv₀_norm
    have hpos := hpd v₀ hv₀_ne
    rw [Bform_eq_dot_sub_Amat, hA.mulVec_eigenvectorBasis j₀, dotProduct_smul, smul_eq_mul, hv₀_norm] at hpos
    dsimp [μ, eigs]
    linarith
  have hμ_pos : 0 < μ := by
    obtain ⟨i₁⟩ := ‹Nonempty ι›
    have hne_univ : ({i₁} : Set ι) ≠ Set.univ := by
      intro h
      have hcard1 : Fintype.card ι = 1 := by
        have : (Finset.univ : Finset ι) = {i₁} := by
          ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
          have : x ∈ ({i₁} : Set ι) := by rw [h]; trivial
          exact this
        rw [← Finset.card_univ, this, Finset.card_singleton]
      omega
    obtain ⟨a, ha, b₀, hb₀, hMab⟩ := hirr {i₁} (Set.singleton_nonempty i₁) hne_univ
    have hab : a ≠ b₀ := fun h => hb₀ (h ▸ ha)
    have hApos : 0 < Amat M a b₀ := by
      rw [Amat_apply, if_neg hab]; linarith [Bmat_neg_of_ne_two M hab hMab]
    let w : ι → ℝ := stdBasis a + stdBasis b₀
    have hw_dot : dotProduct w w = 2 := by
      have h1 : dotProduct (stdBasis a) (stdBasis a) = 1 := by
        unfold dotProduct stdBasis; simp [Pi.single_apply]
      have h2 : dotProduct (stdBasis b₀) (stdBasis b₀) = 1 := by
        unfold dotProduct stdBasis; simp [Pi.single_apply]
      have h3 : dotProduct (stdBasis a) (stdBasis b₀) = 0 := by
        unfold dotProduct stdBasis; simp [Pi.single_apply, hab.symm]
      have h4 : dotProduct (stdBasis b₀) (stdBasis a) = 0 := by rw [dotProduct_comm, h3]
      dsimp [w]; rw [add_dotProduct, dotProduct_add, dotProduct_add, h1, h2, h3, h4]; ring
    have hw_Aw : dotProduct w ((Amat M).mulVec w) = 2 * Amat M a b₀ := by
      have hmul : ∀ x y : ι, dotProduct (stdBasis x) ((Amat M).mulVec (stdBasis y)) = Amat M x y := by
        intro x y; unfold dotProduct Matrix.mulVec stdBasis; simp [Pi.single_apply]
      dsimp [w]
      rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
        hmul a a, hmul a b₀, hmul b₀ a, hmul b₀ b₀]
      have hsym : Amat M b₀ a = Amat M a b₀ := by simp [Amat_apply, hab, hab.symm, Bmat_symm]
      have haa : Amat M a a = 0 := by simp [Amat_apply]
      have hbb : Amat M b₀ b₀ = 0 := by simp [Amat_apply]
      rw [haa, hbb, hsym]; ring
    have hle := (hrayleigh w).1
    rw [hw_dot, hw_Aw] at hle
    linarith
  let u₀ : ι → ℝ := ⇑(b j₀)
  let u : ι → ℝ := fun i => |u₀ i|
  have hu₀_norm : dotProduct u₀ u₀ = 1 := by
    have h1 := b.orthonormal.1 j₀
    rw [EuclideanSpace.norm_eq] at h1
    have h2 : ∑ i : ι, ‖u₀ i‖ ^ 2 = 1 := by
      have := congrArg (· ^ 2) h1
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at this
      simpa using this
    simpa [dotProduct, sq] using h2
  have hu_norm : dotProduct u u = 1 := by
    simpa [dotProduct, u, abs_mul_abs_self] using hu₀_norm
  have hu_eig : (Amat M).mulVec u = μ • u := by
    apply (hrayleigh u).2
    have hge : μ ≤ dotProduct u ((Amat M).mulVec u) := by
      have h1 : μ = dotProduct u₀ ((Amat M).mulVec u₀) := by
        rw [hA.mulVec_eigenvectorBasis j₀, dotProduct_smul, smul_eq_mul, hu₀_norm, mul_one]
      rw [h1]
      unfold dotProduct Matrix.mulVec
      have hmul_sum : ∀ v : ι → ℝ, ∑ i : ι, v i * (∑ j : ι, Amat M i j * v j) =
          ∑ i : ι, ∑ j : ι, v i * (Amat M i j * v j) := fun v =>
        Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      change ∑ i : ι, u₀ i * (∑ j : ι, Amat M i j * u₀ j) ≤
          ∑ i : ι, u i * (∑ j : ι, Amat M i j * u j)
      rw [hmul_sum u₀, hmul_sum u]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      have hnn := Amat_nonneg M i j
      dsimp [u]
      calc u₀ i * (Amat M i j * u₀ j) = Amat M i j * (u₀ i * u₀ j) := by ring
        _ ≤ Amat M i j * |u₀ i * u₀ j| := mul_le_mul_of_nonneg_left (le_abs_self _) hnn
        _ = |u₀ i| * (Amat M i j * |u₀ j|) := by rw [abs_mul]; ring
    have hle := (hrayleigh u).1
    rw [hu_norm, mul_one] at hle ⊢
    linarith
  have hnonneg_eig_pos : ∀ w : ι → ℝ, (∀ i, 0 ≤ w i) → (Amat M).mulVec w = μ • w →
      w = 0 ∨ ∀ i, 0 < w i := by
    intro w hwnn hweig
    let Z : Set ι := {i | w i = 0}
    by_cases hZne : Z.Nonempty
    · left
      by_contra hne0
      have hZ_nu : Z ≠ Set.univ := by
        intro h
        apply hne0; ext i
        have : i ∈ Z := by rw [h]; trivial
        exact this
      obtain ⟨i, hiZ, j, hjZ, hMij⟩ := hirr Z hZne hZ_nu
      have hij : i ≠ j := fun h => hjZ (h ▸ hiZ)
      have hApos : 0 < Amat M i j := by
        rw [Amat_apply, if_neg hij]; linarith [Bmat_neg_of_ne_two M hij hMij]
      have hwj_pos : 0 < w j := lt_of_le_of_ne (hwnn j) (Ne.symm hjZ)
      have hrow : ((Amat M).mulVec w) i = 0 := by
        rw [hweig]; simp only [Pi.smul_apply, smul_eq_mul]; rw [show w i = 0 from hiZ, mul_zero]
      have hrow_pos : 0 < ∑ k : ι, Amat M i k * w k :=
        Finset.sum_pos' (fun k _ => mul_nonneg (Amat_nonneg M i k) (hwnn k))
          ⟨j, Finset.mem_univ _, mul_pos hApos hwj_pos⟩
      have : ((Amat M).mulVec w) i = ∑ k : ι, Amat M i k * w k := rfl
      linarith
    · right
      intro i
      have hne0 : w i ≠ 0 := fun h => hZne ⟨i, h⟩
      exact lt_of_le_of_ne (hwnn i) (Ne.symm hne0)
  have hu_pos : ∀ i, 0 < u i := by
    rcases hnonneg_eig_pos u (fun i => abs_nonneg _) hu_eig with h0 | hpos
    · exfalso; rw [h0] at hu_norm; simp at hu_norm
    · exact hpos
  have huniq_pos : ∀ w : ι → ℝ, (Amat M).mulVec w = μ • w → ∃ c : ℝ, w = c • u := by
    intro w hweig
    obtain ⟨i₀, _, hi₀_min⟩ := Finset.exists_min_image Finset.univ (fun i => w i / u i) Finset.univ_nonempty
    set c := w i₀ / u i₀
    let r : ι → ℝ := w - c • u
    have hrnn : ∀ i, 0 ≤ r i := fun i => by
      have hle := hi₀_min i (Finset.mem_univ i)
      have hui := hu_pos i
      have : c * u i ≤ w i := (le_div_iff₀ hui).mp hle
      dsimp [r]; linarith
    have hreig : (Amat M).mulVec r = μ • r := by
      dsimp [r]; rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hweig, hu_eig, smul_sub, smul_comm]
    have hri₀ : r i₀ = 0 := by
      dsimp [r, c]; field_simp [(hu_pos i₀).ne']; ring
    rcases hnonneg_eig_pos r hrnn hreig with hr0 | hrpos
    · refine ⟨c, ?_⟩
      ext i
      have := congrFun hr0 i
      simp only [r, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
      linarith
    · exfalso; linarith [hrpos i₀]
  -- Now prove the A² characterization: if A *ᵥ (A *ᵥ x) = μ² • x, then x i = (if col i then a else b) * u i!
  have huniq_sq : ∀ x : ι → ℝ, (Amat M).mulVec ((Amat M).mulVec x) = (μ ^ 2) • x →
      ∃ a b : ℝ, ∀ i, x i = (if col i then a else b) * u i := by
    intro x hx
    let y₁ : ι → ℝ := (Amat M).mulVec x + μ • x
    let y₂ : ι → ℝ := (Amat M).mulVec x - μ • x
    have hy₁ : (Amat M).mulVec y₁ = μ • y₁ := by
      dsimp [y₁]
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, hx]
      ext i; simp; ring
    have hy₂ : (Amat M).mulVec y₂ = (-μ) • y₂ := by
      dsimp [y₂]
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hx]
      ext i; simp; ring
    -- Flip signs on col = false for y₂ to turn eigenvalue -μ into +μ!
    let sgn : ι → ℝ := fun i => if col i then 1 else -1
    let y₂' : ι → ℝ := fun i => sgn i * y₂ i
    have hy₂' : (Amat M).mulVec y₂' = μ • y₂' := by
      ext i
      have hrow : ((Amat M).mulVec y₂') i = ∑ j : ι, Amat M i j * (sgn j * y₂ j) := rfl
      have hrow2 : ((Amat M).mulVec y₂) i = -μ * y₂ i := by
        have := congrFun hy₂ i; simpa using this
      rw [hrow]
      have hsign_edge : ∀ j : ι, Amat M i j * (sgn j * y₂ j) = -sgn i * (Amat M i j * y₂ j) := by
        intro j
        by_cases hij : i = j
        · subst hij; simp [Amat_apply]
        · by_cases hM : M i j = 2
          · simp [Amat_apply, hij, Bmat_eq_zero_of_two M hM]
          · have hcol_ne := hcol i j ⟨hij, hM⟩
            dsimp [sgn]
            cases hc1 : col i <;> cases hc2 : col j
            · exact False.elim (hcol_ne (hc1.trans hc2.symm))
            · simp
            · simp
            · exact False.elim (hcol_ne (hc1.trans hc2.symm))
      simp_rw [hsign_edge, ← Finset.mul_sum]
      change -sgn i * ((Amat M).mulVec y₂) i = μ * (sgn i * y₂ i)
      rw [hrow2]; ring
    obtain ⟨c₁, hc₁⟩ := huniq_pos y₁ hy₁
    obtain ⟨c₂, hc₂⟩ := huniq_pos y₂' hy₂'
    refine ⟨(c₁ - c₂) / (2 * μ), (c₁ + c₂) / (2 * μ), fun i => ?_⟩
    have h1 : ((Amat M).mulVec x) i + μ * x i = c₁ * u i := by
      have := congrFun hc₁ i; simpa [y₁] using this
    have h2 : sgn i * (((Amat M).mulVec x) i - μ * x i) = c₂ * u i := by
      have := congrFun hc₂ i; simpa [y₂', y₂] using this
    have h2μ : 2 * μ ≠ 0 := by linarith
    cases hci : col i
    · have hsgn : sgn i = -1 := by simp [sgn, hci]
      rw [hsgn] at h2
      simp only [Bool.false_eq_true, ↓reduceIte]
      field_simp [h2μ]; linarith
    · have hsgn : sgn i = 1 := by simp [sgn, hci]
      rw [hsgn] at h2
      simp only [↓reduceIte]
      field_simp [h2μ]; linarith
  exact ⟨μ, u, hμ_pos, hμ_lt1, hu_pos, hu_eig, huniq_sq⟩

/-- Open fundamental chamber: `v ∈ C` iff `Bform M (stdBasis k) v > 0` for all `k`.
If `v ∈ C` and `titsRep S w v ∈ C`, then `w = 1`. -/
lemma eq_one_of_mem_chamber {w : W} {v : ι → ℝ}
    (hv : ∀ k, 0 < Bform M (stdBasis k) v)
    (hwv : ∀ k, 0 < Bform M (stdBasis k) (titsRep S w v)) : w = 1 := by
  by_contra hne
  obtain ⟨i, hi⟩ := S.exists_rightDescent_of_ne_one hne
  have hneg := (titsRep_isNeg_iff_isRightDescent S w i).mpr hi
  have hpos_val : 0 < Bform M (titsRep S w (stdBasis i)) (titsRep S w v) := by
    rw [Bform_titsRep]; exact hv i
  set α := titsRep S w (stdBasis i)
  have hα_exp : α = ∑ k : ι, α k • stdBasis k := by
    ext j; simp [stdBasis, Pi.single_apply]
  have hneg_val : Bform M α (titsRep S w v) < 0 := by
    conv_lhs => rw [hα_exp]
    rw [Bform_sum_left]
    have hle := (isNeg_iff_forall_nonpos.mp hneg).1
    have hne0 := (isNeg_iff_forall_nonpos.mp hneg).2
    have hex : ∃ k, α k < 0 := by
      by_contra h; push Not at h
      apply hne0; ext k; simp only [Pi.zero_apply]; linarith [hle k, h k]
    obtain ⟨k₀, hk₀⟩ := hex
    have hsum_neg : ∑ k : ι, (-α k) * Bform M (stdBasis k) (titsRep S w v) > 0 :=
      Finset.sum_pos' (fun k _ => mul_nonneg (by linarith [hle k]) (hwv k).le)
        ⟨k₀, Finset.mem_univ _, mul_pos (by linarith) (hwv k₀)⟩
    have hrew : ∑ k : ι, Bform M (α k • stdBasis k) (titsRep S w v) =
        -(∑ k : ι, (-α k) * Bform M (stdBasis k) (titsRep S w v)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Bform_smul_left]; ring
    linarith
  linarith

omit [Fintype ι] [DecidableEq ι] in
/-- Helper: if `S.simple a` commutes with every letter in `L`, it commutes with `S.wordProd L`. -/
lemma simple_comm_wordProd {a : ι} {L : List ι} (h : ∀ x ∈ L, M a x = 2) :
    S.simple a * S.wordProd L = S.wordProd L * S.simple a := by
  induction L with
  | nil => simp
  | cons y ys ih =>
    rw [S.wordProd_cons, ← mul_assoc, simple_comm_of_two S (h y (by simp)), mul_assoc,
      ih (fun x hx => h x (by simp [hx])), ← mul_assoc]

/-- Helper for finite irreducible case: given a 2D orthonormal Coxeter plane `f₁, f₂` where
`cbip` rotates by `2θ` (`0 < θ < π/2`), `w₁` reflects `f₁ ↦ -f₁, f₂ ↦ f₂`, `cbip + cbip⁻¹ = 4 A² - 2 I`,
and open sector `φ ∈ (π/2 - θ, π/2)` lies in the fundamental chamber, the centralizer of `cbip` is `zpowers cbip`. -/
lemma centralizer_eq_zpowers_of_coxeter_plane
    {cbip w₁ : W} {θ : ℝ} {f₁ f₂ : ι → ℝ}
    (hθ_pos : 0 < θ) (hθ_lt : θ < Real.pi / 2)
    (hBf₁f₁ : Bform M f₁ f₁ = 1) (hBf₁f₂ : Bform M f₁ f₂ = 0) (hBf₂f₂ : Bform M f₂ f₂ = 1)
    (hw₁_f₁ : titsRep S w₁ f₁ = -f₁) (hw₁_f₂ : titsRep S w₁ f₂ = f₂)
    (hcbip_f₁ : titsRep S cbip f₁ = Real.cos (2 * θ) • f₁ + Real.sin (2 * θ) • f₂)
    (hcbip_f₂ : titsRep S cbip f₂ = -Real.sin (2 * θ) • f₁ + Real.cos (2 * θ) • f₂)
    (hrot_chamber : ∀ φ : ℝ, Real.pi / 2 - θ < φ → φ < Real.pi / 2 →
      ∀ k : ι, 0 < Bform M (stdBasis k) (Real.cos φ • f₁ + Real.sin φ • f₂))
    (hg_preserves : ∀ g : W, cbip * g = g * cbip →
      (∃ p₁ q₁ : ℝ, titsRep S g f₁ = p₁ • f₁ + q₁ • f₂) ∧
      (∃ p₂ q₂ : ℝ, titsRep S g f₂ = p₂ • f₁ + q₂ • f₂)) :
    Subgroup.centralizer ({cbip} : Set W) = Subgroup.zpowers cbip ∧
    (∀ m : ℤ, Real.cos ((m : ℝ) * (2 * θ)) = 1 → Real.sin ((m : ℝ) * (2 * θ)) = 0 → cbip ^ m = 1) := by
  have hsinθ_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.pi_pos])
  have hsin2θ_pos : 0 < Real.sin (2 * θ) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  let rotVec (φ : ℝ) : ι → ℝ := Real.cos φ • f₁ + Real.sin φ • f₂
  have hcbip_rot : ∀ φ : ℝ, titsRep S cbip (rotVec φ) = rotVec (φ + 2 * θ) := by
    intro φ
    dsimp [rotVec]
    rw [map_add, map_smul, map_smul, hcbip_f₁, hcbip_f₂, Real.cos_add, Real.sin_add]
    ext k; simp; ring
  have hcbip_zpow_rot : ∀ (m : ℤ) (φ : ℝ),
      titsRep S (cbip ^ m) (rotVec φ) = rotVec (φ + (m : ℝ) * (2 * θ)) := by
    intro m
    induction m using Int.induction_on with
    | zero => intro φ; simp
    | succ n ih =>
      intro φ
      rw [zpow_add_one, map_mul, Module.End.mul_apply, hcbip_rot, ih]
      congr 1; push_cast; ring
    | pred n ih =>
      intro φ
      have hcomm_p : cbip * cbip ^ (-(n : ℤ) - 1) = cbip ^ (-(n : ℤ) - 1) * cbip :=
        (Commute.zpow_right (Commute.refl cbip) _).eq
      have h1 : cbip ^ (-(n : ℤ) - 1) * cbip = cbip ^ (-(n : ℤ)) := by
        rw [← zpow_add_one]; congr 1; omega
      apply titsRep_injective_apply S cbip
      rw [← Module.End.mul_apply, ← map_mul, hcomm_p, h1, ih, hcbip_rot]
      congr 1; push_cast; ring
  have hlin_ind : ∀ a b : ℝ, a • f₁ + b • f₂ = 0 → a = 0 ∧ b = 0 := by
    intro a b h0
    have h1 : Bform M f₁ (a • f₁ + b • f₂) = 0 := by rw [h0, Bform_zero_right]
    have h2 : Bform M f₂ (a • f₁ + b • f₂) = 0 := by rw [h0, Bform_zero_right]
    rw [Bform_add_right, Bform_smul_right, Bform_smul_right, hBf₁f₁, hBf₁f₂] at h1
    rw [Bform_add_right, Bform_smul_right, Bform_smul_right, Bform_symm M f₂ f₁, hBf₁f₂, hBf₂f₂] at h2
    exact ⟨by linarith, by linarith⟩
  constructor
  · apply le_antisymm
    · intro g hg
      have hcomm : cbip * g = g * cbip := hg cbip rfl
      obtain ⟨⟨p₁, q₁, hgf₁⟩, ⟨p₂, q₂, hgf₂⟩⟩ := hg_preserves g hcomm
      have horth1 : p₁ ^ 2 + q₁ ^ 2 = 1 := by
        have h := Bform_titsRep S g f₁ f₁
        rw [hgf₁, hBf₁f₁, Bform_add_left, Bform_add_right, Bform_add_right,
          Bform_smul_left, Bform_smul_right, Bform_smul_left, Bform_smul_right,
          Bform_smul_left, Bform_smul_right, Bform_smul_left, Bform_smul_right,
          hBf₁f₁, hBf₁f₂, Bform_symm M f₂ f₁, hBf₁f₂, hBf₂f₂] at h
        linarith
      have hcomm_f₁ : titsRep S cbip (titsRep S g f₁) = titsRep S g (titsRep S cbip f₁) := by
        rw [← Module.End.mul_apply, ← map_mul, hcomm, map_mul, Module.End.mul_apply]
      rw [hgf₁, hcbip_f₁, map_add, map_smul, map_smul, hcbip_f₁, hcbip_f₂,
        map_add, map_smul, map_smul, hgf₁, hgf₂] at hcomm_f₁
      have hdiff0 : ((Real.cos (2 * θ) * p₁ - Real.sin (2 * θ) * q₁) -
          (Real.cos (2 * θ) * p₁ + Real.sin (2 * θ) * p₂)) • f₁ +
          ((Real.sin (2 * θ) * p₁ + Real.cos (2 * θ) * q₁) -
          (Real.cos (2 * θ) * q₁ + Real.sin (2 * θ) * q₂)) • f₂ = 0 := by
        ext k
        have hk := congrFun hcomm_f₁ k
        simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, Pi.zero_apply] at hk ⊢
        linarith
      obtain ⟨heq1, heq2⟩ := hlin_ind _ _ hdiff0
      have hp2 : p₂ = -q₁ := by nlinarith [hsin2θ_pos]
      have hq2 : q₂ = p₁ := by nlinarith [hsin2θ_pos]
      have hex_ψ : ∃ ψ : ℝ, Real.cos ψ = p₁ ∧ Real.sin ψ = q₁ := by
        by_cases hq : 0 ≤ q₁
        · refine ⟨Real.arccos p₁, Real.cos_arccos (by nlinarith) (by nlinarith), ?_⟩
          rw [Real.sin_arccos]
          have : 1 - p₁ ^ 2 = q₁ ^ 2 := by linarith
          rw [this, Real.sqrt_sq hq]
        · refine ⟨-Real.arccos p₁, by rw [Real.cos_neg]; exact Real.cos_arccos (by nlinarith) (by nlinarith), ?_⟩
          rw [Real.sin_neg, Real.sin_arccos]
          have : 1 - p₁ ^ 2 = q₁ ^ 2 := by linarith
          rw [this, Real.sqrt_sq_eq_abs, abs_of_neg (by linarith)]
          ring
      obtain ⟨ψ, hcosψ, hsinψ⟩ := hex_ψ
      have hg_rot : ∀ φ : ℝ, titsRep S g (rotVec φ) = rotVec (φ + ψ) := by
        intro φ
        dsimp [rotVec]
        rw [map_add, map_smul, map_smul, hgf₁, hgf₂, hp2, hq2, ← hcosψ, ← hsinψ, Real.cos_add, Real.sin_add]
        ext k; simp; ring
      set k : ℤ := Int.floor ((ψ + θ) / (2 * θ))
      set g' := cbip ^ (-k) * g
      set ψ' := ψ - (k : ℝ) * (2 * θ)
      have hψ'_lo : -θ ≤ ψ' := by
        have hfl := Int.floor_le ((ψ + θ) / (2 * θ))
        have h2θ : 0 < 2 * θ := by linarith
        have := (le_div_iff₀ h2θ).mp hfl
        dsimp [ψ']; linarith
      have hψ'_hi : ψ' < θ := by
        have hfl := Int.lt_floor_add_one ((ψ + θ) / (2 * θ))
        have h2θ : 0 < 2 * θ := by linarith
        have := (div_lt_iff₀ h2θ).mp hfl
        dsimp [ψ']; linarith
      have hg'_rot : ∀ φ : ℝ, titsRep S g' (rotVec φ) = rotVec (φ + ψ') := by
        intro φ
        dsimp [g']
        rw [map_mul, Module.End.mul_apply, hg_rot, hcbip_zpow_rot]
        congr 1; dsimp [ψ']; push_cast; ring
      have hg'_one : g' = 1 := by
        rcases eq_or_lt_of_le hψ'_lo with heq_negθ | hgt_negθ
        · exfalso
          have hφ_mid : Real.pi / 2 - θ < Real.pi / 2 - θ / 2 := by linarith
          have hφ_hi : Real.pi / 2 - θ / 2 < Real.pi / 2 := by linarith
          have h1 : titsRep S (w₁ * g'⁻¹) (rotVec (Real.pi / 2 - θ / 2)) = rotVec (Real.pi / 2 - θ / 2) := by
            have hg'inv : titsRep S g'⁻¹ (rotVec (Real.pi / 2 - θ / 2)) = rotVec (Real.pi / 2 + θ / 2) := by
              apply titsRep_injective_apply S g'
              rw [titsRep_apply_inv, hg'_rot, ← heq_negθ]
              congr 1; ring
            rw [map_mul, Module.End.mul_apply, hg'inv]
            dsimp [rotVec]
            rw [map_add, map_smul, map_smul, hw₁_f₁, hw₁_f₂]
            have hc : Real.cos (Real.pi / 2 + θ / 2) = -Real.cos (Real.pi / 2 - θ / 2) := by
              rw [Real.cos_add, Real.cos_sub, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
            have hs : Real.sin (Real.pi / 2 + θ / 2) = Real.sin (Real.pi / 2 - θ / 2) := by
              rw [Real.sin_add, Real.sin_sub, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
            rw [hc, hs]; ext t; simp
          have hwg : w₁ * g'⁻¹ = 1 :=
            eq_one_of_mem_chamber S (hrot_chamber _ hφ_mid hφ_hi)
              (by rw [h1]; exact hrot_chamber _ hφ_mid hφ_hi)
          have hg'_eq_w₁ : g' = w₁ := by
            have := congrArg (· * g') hwg
            simpa [mul_assoc] using this.symm
          have hcheck1 : titsRep S g' f₁ = Real.cos (-θ) • f₁ + Real.sin (-θ) • f₂ := by
            have h := hg'_rot 0
            simpa [rotVec, ← heq_negθ] using h
          have hcheck2 : titsRep S g' f₁ = -f₁ := by rw [hg'_eq_w₁, hw₁_f₁]
          have hdiff : (Real.cos (-θ) + 1) • f₁ + Real.sin (-θ) • f₂ = 0 := by
            have := hcheck1.symm.trans hcheck2
            ext t; have ht := congrFun this t
            simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, Pi.zero_apply] at ht ⊢
            linarith
          have hsin0 := (hlin_ind _ _ hdiff).2
          rw [Real.sin_neg] at hsin0
          linarith [hsinθ_pos]
        · set φ₀ := Real.pi / 2 - θ / 2 - ψ' / 2
          have h1 : Real.pi / 2 - θ < φ₀ := by dsimp [φ₀]; linarith
          have h2 : φ₀ < Real.pi / 2 := by dsimp [φ₀]; linarith
          have h3 : Real.pi / 2 - θ < φ₀ + ψ' := by dsimp [φ₀]; linarith
          have h4 : φ₀ + ψ' < Real.pi / 2 := by dsimp [φ₀]; linarith
          exact eq_one_of_mem_chamber S (hrot_chamber φ₀ h1 h2)
            (by rw [hg'_rot]; exact hrot_chamber (φ₀ + ψ') h3 h4)
      have hg_eq : g = cbip ^ k := by
        have := congrArg (cbip ^ k * ·) hg'_one
        simpa [g', ← mul_assoc, ← zpow_add] using this
      exact ⟨k, hg_eq.symm⟩
    · rintro g ⟨k, rfl⟩ x hx
      rw [Set.mem_singleton_iff] at hx
      rw [hx]
      exact (Commute.zpow_right (Commute.refl cbip) k).eq
  · intro m hcos1 hsin0
    apply eq_one_of_mem_chamber S (hrot_chamber (Real.pi / 2 - θ / 2) (by linarith) (by linarith))
    rw [hcbip_zpow_rot]
    have heq_vec : rotVec (Real.pi / 2 - θ / 2 + (m : ℝ) * (2 * θ)) = rotVec (Real.pi / 2 - θ / 2) := by
      dsimp [rotVec]
      rw [Real.cos_add, Real.sin_add, hcos1, hsin0]
      ext i; simp
    rw [heq_vec]
    exact hrot_chamber (Real.pi / 2 - θ / 2) (by linarith) (by linarith)

/-- Helper: explicit rotation action of any standard Coxeter element `c = S.wordProd word`
on the real eigenplane `(p₁, p₂)` built from the Perron-Frobenius eigenvector `u` and tree height `d`. -/
lemma coxeter_eigenplane_zpow_fix
    (hacyc : IsAcyclic M) {θ : ℝ} {u : ι → ℝ}
    (hu_pos : ∀ i, 0 < u i) (hu_eig : (Amat M).mulVec u = Real.cos θ • u)
    (word : List ι) (hnd : word.Nodup) (hcov : ∀ i, i ∈ word)
    {J : Set ι} (hJ : J ≠ Set.univ) {k : ℤ} (hck : (S.wordProd word) ^ k ∈ parab S J) :
    Real.cos ((k : ℝ) * (2 * θ)) = 1 ∧ Real.sin ((k : ℝ) * (2 * θ)) = 0 := by
  have hex_j : ∃ j : ι, j ∉ J := by
    by_contra h; push Not at h; exact hJ (Set.eq_univ_iff_forall.mpr h)
  obtain ⟨j₀, hj₀⟩ := hex_j
  obtain ⟨d, hd⟩ := exists_height_of_isAcyclic hacyc word hnd hcov
  let p₁ : ι → ℝ := fun i => u i * Real.cos ((d i : ℝ) * θ)
  let p₂ : ι → ℝ := fun i => -u i * Real.sin ((d i : ℝ) * θ)
  have hrot_suffix : ∀ r : ℕ, r ≤ word.length →
      (∀ i : ι,
        titsRep S (S.wordProd (word.drop r)) p₁ i =
          if r ≤ word.idxOf i then Real.cos (2 * θ) * p₁ i - Real.sin (2 * θ) * p₂ i else p₁ i) ∧
      (∀ i : ι,
        titsRep S (S.wordProd (word.drop r)) p₂ i =
          if r ≤ word.idxOf i then Real.sin (2 * θ) * p₁ i + Real.cos (2 * θ) * p₂ i else p₂ i) := by
    intro r hr
    generalize hm : word.length - r = m
    induction m generalizing r with
    | zero =>
      have hr_eq : r = word.length := by omega
      subst hr_eq
      have hnot : ∀ i : ι, ¬ word.length ≤ word.idxOf i := fun i =>
        Nat.not_le.mpr (List.idxOf_lt_length_iff.mpr (hcov i))
      simp [hnot]
    | succ m ih =>
      have hr_lt : r < word.length := by omega
      obtain ⟨ih1, ih2⟩ := ih (r + 1) (by omega) (by omega)
      set a := word[r]'hr_lt
      have hdrop : word.drop r = a :: word.drop (r + 1) := List.drop_eq_getElem_cons hr_lt
      have hidx_a : word.idxOf a = r := List.Nodup.idxOf_getElem hnd r hr_lt
      set v₁ := titsRep S (S.wordProd (word.drop (r + 1))) p₁
      set v₂ := titsRep S (S.wordProd (word.drop (r + 1))) p₂
      have hv₁a : v₁ a = p₁ a := by rw [ih1 a, if_neg (by omega)]
      have hv₂a : v₂ a = p₂ a := by rw [ih2 a, if_neg (by omega)]
      have hv_nbr : ∀ j : ι, CoxAdj M a j →
          v₁ j = u j * Real.cos (((d a : ℝ) - 1) * θ) ∧
          v₂ j = -u j * Real.sin (((d a : ℝ) - 1) * θ) := by
        intro j haj
        have hj_lt : word.idxOf j < word.length := List.idxOf_lt_length_iff.mpr (hcov j)
        have hj_get : word[word.idxOf j]'hj_lt = j := List.getElem_idxOf hj_lt
        have hne_idx : word.idxOf j ≠ r := by
          intro h
          have : j = a := by rw [← hj_get]; simp [a, h]
          exact haj.1 this.symm
        by_cases hgt : r < word.idxOf j
        · have hge : r + 1 ≤ word.idxOf j := by omega
          have hdj : d j = d a + 1 := by
            have := hd r (word.idxOf j) hr_lt hj_lt hgt (by simpa [a, hj_get] using haj)
            simpa [a, hj_get] using this
          have hdjR : (d j : ℝ) = (d a : ℝ) + 1 := by exact_mod_cast hdj
          constructor
          · rw [ih1 j, if_pos hge]; dsimp [p₁, p₂]; rw [hdjR]
            have htrig : Real.cos (2 * θ) * Real.cos (((d a : ℝ) + 1) * θ) +
                Real.sin (2 * θ) * Real.sin (((d a : ℝ) + 1) * θ) =
                Real.cos (((d a : ℝ) - 1) * θ) := by
              rw [← Real.cos_sub, show 2 * θ - ((d a : ℝ) + 1) * θ = -(((d a : ℝ) - 1) * θ) by ring,
                Real.cos_neg]
            calc Real.cos (2 * θ) * (u j * Real.cos (((d a : ℝ) + 1) * θ)) -
                  Real.sin (2 * θ) * (-u j * Real.sin (((d a : ℝ) + 1) * θ))
                = u j * (Real.cos (2 * θ) * Real.cos (((d a : ℝ) + 1) * θ) +
                  Real.sin (2 * θ) * Real.sin (((d a : ℝ) + 1) * θ)) := by ring
              _ = u j * Real.cos (((d a : ℝ) - 1) * θ) := by rw [htrig]
          · rw [ih2 j, if_pos hge]; dsimp [p₁, p₂]; rw [hdjR]
            have htrig : Real.sin (2 * θ) * Real.cos (((d a : ℝ) + 1) * θ) -
                Real.cos (2 * θ) * Real.sin (((d a : ℝ) + 1) * θ) =
                -Real.sin (((d a : ℝ) - 1) * θ) := by
              rw [← Real.sin_sub, show 2 * θ - ((d a : ℝ) + 1) * θ = -(((d a : ℝ) - 1) * θ) by ring,
                Real.sin_neg]
            calc Real.sin (2 * θ) * (u j * Real.cos (((d a : ℝ) + 1) * θ)) +
                  Real.cos (2 * θ) * (-u j * Real.sin (((d a : ℝ) + 1) * θ))
                = u j * (Real.sin (2 * θ) * Real.cos (((d a : ℝ) + 1) * θ) -
                  Real.cos (2 * θ) * Real.sin (((d a : ℝ) + 1) * θ)) := by ring
              _ = -u j * Real.sin (((d a : ℝ) - 1) * θ) := by rw [htrig]; ring
        · have hlt : word.idxOf j < r := by omega
          have hda : d a = d j + 1 := by
            have := hd (word.idxOf j) r hj_lt hr_lt hlt (by simpa [a, hj_get] using coxAdj_symm haj)
            simpa [a, hj_get] using this
          have hdjR : (d j : ℝ) = (d a : ℝ) - 1 := by
            have : (d a : ℝ) = (d j : ℝ) + 1 := by exact_mod_cast hda
            linarith
          constructor
          · rw [ih1 j, if_neg (by omega)]; dsimp [p₁]; rw [hdjR]
          · rw [ih2 j, if_neg (by omega)]; dsimp [p₂]; rw [hdjR]
      have hAu_a : ∑ j : ι, Amat M a j * u j = Real.cos θ * u a := by
        have := congrFun hu_eig a
        simpa [Matrix.mulVec, dotProduct] using this
      have hBv₁ : Bform M (stdBasis a) v₁ =
          p₁ a - Real.cos θ * u a * Real.cos (((d a : ℝ) - 1) * θ) := by
        rw [Bform_stdBasis_left, ← Finset.add_sum_erase _ _ (Finset.mem_univ a), Bmat_diag, one_mul, hv₁a]
        have hsum_er : ∑ j ∈ Finset.univ.erase a, Bmat M a j * v₁ j =
            -(∑ j : ι, Amat M a j * u j) * Real.cos (((d a : ℝ) - 1) * θ) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), Amat_apply, if_pos rfl, zero_mul, zero_add,
            ← Finset.sum_neg_distrib, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hne : a ≠ j := (Finset.mem_erase.mp hj).1.symm
          by_cases hM : M a j = 2
          · simp [Amat_apply, hne, Bmat_eq_zero_of_two M hM]
          · rw [(hv_nbr j ⟨hne, hM⟩).1, Amat_apply, if_neg hne]; ring
        rw [hsum_er, hAu_a]; ring
      have hBv₂ : Bform M (stdBasis a) v₂ =
          p₂ a + Real.cos θ * u a * Real.sin (((d a : ℝ) - 1) * θ) := by
        rw [Bform_stdBasis_left, ← Finset.add_sum_erase _ _ (Finset.mem_univ a), Bmat_diag, one_mul, hv₂a]
        have hsum_er : ∑ j ∈ Finset.univ.erase a, Bmat M a j * v₂ j =
            (∑ j : ι, Amat M a j * u j) * Real.sin (((d a : ℝ) - 1) * θ) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), Amat_apply, if_pos rfl, zero_mul, zero_add,
            Finset.sum_mul]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hne : a ≠ j := (Finset.mem_erase.mp hj).1.symm
          by_cases hM : M a j = 2
          · simp [Amat_apply, hne, Bmat_eq_zero_of_two M hM]
          · rw [(hv_nbr j ⟨hne, hM⟩).2, Amat_apply, if_neg hne]; ring
        rw [hsum_er, hAu_a]
      have hs1 : v₁ a - 2 * Bform M (stdBasis a) v₁ = Real.cos (2 * θ) * p₁ a - Real.sin (2 * θ) * p₂ a := by
        rw [hv₁a, hBv₁]
        have htrig : -Real.cos ((d a : ℝ) * θ) + 2 * Real.cos θ * Real.cos (((d a : ℝ) - 1) * θ) =
            Real.cos (2 * θ) * Real.cos ((d a : ℝ) * θ) + Real.sin (2 * θ) * Real.sin ((d a : ℝ) * θ) := by
          have h1 : Real.cos (((d a : ℝ) - 2) * θ) + Real.cos ((d a : ℝ) * θ) =
              2 * Real.cos θ * Real.cos (((d a : ℝ) - 1) * θ) := by
            have e1 : ((d a : ℝ) - 2) * θ = ((d a : ℝ) - 1) * θ - θ := by ring
            have e2 : (d a : ℝ) * θ = ((d a : ℝ) - 1) * θ + θ := by ring
            rw [e1, e2, Real.cos_sub, Real.cos_add]; ring
          have h2 : Real.cos (2 * θ) * Real.cos ((d a : ℝ) * θ) +
              Real.sin (2 * θ) * Real.sin ((d a : ℝ) * θ) = Real.cos (((d a : ℝ) - 2) * θ) := by
            rw [← Real.cos_sub, show 2 * θ - (d a : ℝ) * θ = -(((d a : ℝ) - 2) * θ) by ring, Real.cos_neg]
          linarith
        dsimp [p₁, p₂]
        calc u a * Real.cos ((d a : ℝ) * θ) - 2 * (u a * Real.cos ((d a : ℝ) * θ) -
                Real.cos θ * u a * Real.cos (((d a : ℝ) - 1) * θ))
            = u a * (-Real.cos ((d a : ℝ) * θ) + 2 * Real.cos θ * Real.cos (((d a : ℝ) - 1) * θ)) := by ring
          _ = u a * (Real.cos (2 * θ) * Real.cos ((d a : ℝ) * θ) +
                Real.sin (2 * θ) * Real.sin ((d a : ℝ) * θ)) := by rw [htrig]
          _ = Real.cos (2 * θ) * (u a * Real.cos ((d a : ℝ) * θ)) -
                Real.sin (2 * θ) * (-u a * Real.sin ((d a : ℝ) * θ)) := by ring
      have hs2 : v₂ a - 2 * Bform M (stdBasis a) v₂ = Real.sin (2 * θ) * p₁ a + Real.cos (2 * θ) * p₂ a := by
        rw [hv₂a, hBv₂]
        have htrig : Real.sin ((d a : ℝ) * θ) - 2 * Real.cos θ * Real.sin (((d a : ℝ) - 1) * θ) =
            Real.sin (2 * θ) * Real.cos ((d a : ℝ) * θ) - Real.cos (2 * θ) * Real.sin ((d a : ℝ) * θ) := by
          have h1 : Real.sin (((d a : ℝ) - 2) * θ) + Real.sin ((d a : ℝ) * θ) =
              2 * Real.cos θ * Real.sin (((d a : ℝ) - 1) * θ) := by
            have e1 : ((d a : ℝ) - 2) * θ = ((d a : ℝ) - 1) * θ - θ := by ring
            have e2 : (d a : ℝ) * θ = ((d a : ℝ) - 1) * θ + θ := by ring
            rw [e1, e2, Real.sin_sub, Real.sin_add]; ring
          have h2 : Real.sin (2 * θ) * Real.cos ((d a : ℝ) * θ) -
              Real.cos (2 * θ) * Real.sin ((d a : ℝ) * θ) = -Real.sin (((d a : ℝ) - 2) * θ) := by
            rw [← Real.sin_sub, show 2 * θ - (d a : ℝ) * θ = -(((d a : ℝ) - 2) * θ) by ring, Real.sin_neg]
          linarith
        dsimp [p₁, p₂]
        calc -u a * Real.sin ((d a : ℝ) * θ) - 2 * (-u a * Real.sin ((d a : ℝ) * θ) +
                Real.cos θ * u a * Real.sin (((d a : ℝ) - 1) * θ))
            = u a * (Real.sin ((d a : ℝ) * θ) - 2 * Real.cos θ * Real.sin (((d a : ℝ) - 1) * θ)) := by ring
          _ = u a * (Real.sin (2 * θ) * Real.cos ((d a : ℝ) * θ) -
                Real.cos (2 * θ) * Real.sin ((d a : ℝ) * θ)) := by rw [htrig]
          _ = Real.sin (2 * θ) * (u a * Real.cos ((d a : ℝ) * θ)) +
                Real.cos (2 * θ) * (-u a * Real.sin ((d a : ℝ) * θ)) := by ring
      constructor
      · intro i
        rw [hdrop, S.wordProd_cons, map_mul, Module.End.mul_apply, titsRep_simple, reflLin_apply]
        by_cases hia : i = a
        · subst hia
          have h1 : stdBasis a a = 1 := Pi.single_eq_same a 1
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h1, mul_one, hidx_a, le_refl, ↓reduceIte]
          exact hs1
        · have h0 : stdBasis a i = 0 := Pi.single_eq_of_ne hia 1
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h0, mul_zero, sub_zero]
          change v₁ i = _
          rw [ih1 i]
          have hne_idx : word.idxOf i ≠ r := fun h => hia (by rw [← hidx_a] at h; exact (List.idxOf_inj (hcov i)).mp h)
          have hiff : r + 1 ≤ word.idxOf i ↔ r ≤ word.idxOf i := by omega
          simp [hiff]
      · intro i
        rw [hdrop, S.wordProd_cons, map_mul, Module.End.mul_apply, titsRep_simple, reflLin_apply]
        by_cases hia : i = a
        · subst hia
          have h1 : stdBasis a a = 1 := Pi.single_eq_same a 1
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h1, mul_one, hidx_a, le_refl, ↓reduceIte]
          exact hs2
        · have h0 : stdBasis a i = 0 := Pi.single_eq_of_ne hia 1
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h0, mul_zero, sub_zero]
          change v₂ i = _
          rw [ih2 i]
          have hne_idx : word.idxOf i ≠ r := fun h => hia (by rw [← hidx_a] at h; exact (List.idxOf_inj (hcov i)).mp h)
          have hiff : r + 1 ≤ word.idxOf i ↔ r ≤ word.idxOf i := by omega
          simp [hiff]
  set c := S.wordProd word
  obtain ⟨hc1, hc2⟩ := hrot_suffix 0 (Nat.zero_le _)
  have hcp₁ : titsRep S c p₁ = Real.cos (2 * θ) • p₁ - Real.sin (2 * θ) • p₂ := by
    ext i; simpa [c] using hc1 i
  have hcp₂ : titsRep S c p₂ = Real.sin (2 * θ) • p₁ + Real.cos (2 * θ) • p₂ := by
    ext i; simpa [c] using hc2 i
  have hck_rot : ∀ m : ℤ,
      titsRep S (c ^ m) p₁ = Real.cos ((m : ℝ) * (2 * θ)) • p₁ - Real.sin ((m : ℝ) * (2 * θ)) • p₂ ∧
      titsRep S (c ^ m) p₂ = Real.sin ((m : ℝ) * (2 * θ)) • p₁ + Real.cos ((m : ℝ) * (2 * θ)) • p₂ := by
    intro m
    induction m using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have hcast : (((n : ℤ) : ℝ)) = (n : ℝ) := Int.cast_natCast n
      rw [hcast] at ih
      rw [zpow_add_one, map_mul, Module.End.mul_apply, Module.End.mul_apply,
        hcp₁, hcp₂, map_sub, map_add, map_smul, map_smul, map_smul, map_smul, ih.1, ih.2]
      have hca : Real.cos ((((n : ℤ) + 1 : ℤ) : ℝ) * (2 * θ)) =
          Real.cos ((n : ℝ) * (2 * θ)) * Real.cos (2 * θ) - Real.sin ((n : ℝ) * (2 * θ)) * Real.sin (2 * θ) := by
        push_cast; rw [add_mul, one_mul, Real.cos_add]
      have hsa : Real.sin ((((n : ℤ) + 1 : ℤ) : ℝ) * (2 * θ)) =
          Real.sin ((n : ℝ) * (2 * θ)) * Real.cos (2 * θ) + Real.cos ((n : ℝ) * (2 * θ)) * Real.sin (2 * θ) := by
        push_cast; rw [add_mul, one_mul, Real.sin_add]
      constructor
      · ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; rw [hca, hsa]; ring
      · ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; rw [hca, hsa]; ring
    | pred n ih =>
      have hcast : (((-(n : ℤ) : ℤ) : ℝ)) = -((n : ℝ)) := by push_cast; rfl
      rw [hcast] at ih
      have hc_inv_p₁ : titsRep S c⁻¹ p₁ = Real.cos (2 * θ) • p₁ + Real.sin (2 * θ) • p₂ := by
        apply titsRep_injective_apply S c
        rw [titsRep_apply_inv, map_add, map_smul, map_smul, hcp₁, hcp₂]
        ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        have hsc := Real.sin_sq_add_cos_sq (2 * θ)
        calc p₁ i = (Real.sin (2 * θ) ^ 2 + Real.cos (2 * θ) ^ 2) * p₁ i := by rw [hsc, one_mul]
          _ = _ := by ring
      have hc_inv_p₂ : titsRep S c⁻¹ p₂ = -Real.sin (2 * θ) • p₁ + Real.cos (2 * θ) • p₂ := by
        apply titsRep_injective_apply S c
        rw [titsRep_apply_inv, map_add, map_smul, map_smul, hcp₁, hcp₂]
        ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        have hsc := Real.sin_sq_add_cos_sq (2 * θ)
        calc p₂ i = (Real.sin (2 * θ) ^ 2 + Real.cos (2 * θ) ^ 2) * p₂ i := by rw [hsc, one_mul]
          _ = _ := by ring
      have hsplit : c ^ (-(n : ℤ) - 1) = c ^ (-(n : ℤ)) * c⁻¹ := by
        rw [← zpow_neg_one, ← zpow_add]; rfl
      rw [hsplit, map_mul, Module.End.mul_apply, Module.End.mul_apply, hc_inv_p₁, hc_inv_p₂,
        map_add, map_add, map_smul, map_smul, map_smul, map_smul, ih.1, ih.2]
      have hcs : Real.cos (((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * θ)) =
          Real.cos ((-(n : ℝ)) * (2 * θ)) * Real.cos (2 * θ) + Real.sin ((-(n : ℝ)) * (2 * θ)) * Real.sin (2 * θ) := by
        push_cast; rw [sub_mul, one_mul, Real.cos_sub]
      have hss : Real.sin (((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * θ)) =
          Real.sin ((-(n : ℝ)) * (2 * θ)) * Real.cos (2 * θ) - Real.cos ((-(n : ℝ)) * (2 * θ)) * Real.sin (2 * θ) := by
        push_cast; rw [sub_mul, one_mul, Real.sin_sub]
      constructor
      · ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; rw [hcs, hss]; ring
      · ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; rw [hcs, hss]; ring
  have hfix1 : (titsRep S (c ^ k) p₁) j₀ = p₁ j₀ := mem_parab_coord_invariant S hck hj₀ p₁
  have hfix2 : (titsRep S (c ^ k) p₂) j₀ = p₂ j₀ := mem_parab_coord_invariant S hck hj₀ p₂
  rw [(hck_rot k).1] at hfix1
  rw [(hck_rot k).2] at hfix2
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hfix1 hfix2
  have hnz : (p₁ j₀) ^ 2 + (p₂ j₀) ^ 2 > 0 := by
    dsimp [p₁, p₂]
    have : (u j₀ * Real.cos ((d j₀ : ℝ) * θ)) ^ 2 + (-u j₀ * Real.sin ((d j₀ : ℝ) * θ)) ^ 2 =
        u j₀ ^ 2 := by nlinarith [Real.sin_sq_add_cos_sq ((d j₀ : ℝ) * θ)]
    rw [this]; exact sq_pos_of_pos (hu_pos j₀)
  have hcos_eq1 : Real.cos ((k : ℝ) * (2 * θ)) = 1 := by
    have hcomb : (Real.cos ((k : ℝ) * (2 * θ)) - 1) * ((p₁ j₀) ^ 2 + (p₂ j₀) ^ 2) = 0 := by
      calc (Real.cos ((k : ℝ) * (2 * θ)) - 1) * ((p₁ j₀) ^ 2 + (p₂ j₀) ^ 2)
          = (Real.cos ((k : ℝ) * (2 * θ)) * p₁ j₀ - Real.sin ((k : ℝ) * (2 * θ)) * p₂ j₀ - p₁ j₀) * p₁ j₀ +
            (Real.sin ((k : ℝ) * (2 * θ)) * p₁ j₀ + Real.cos ((k : ℝ) * (2 * θ)) * p₂ j₀ - p₂ j₀) * p₂ j₀ := by ring
        _ = 0 := by rw [hfix1, hfix2]; ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp hcomb).resolve_right hnz.ne')
  have hsin_eq0 : Real.sin ((k : ℝ) * (2 * θ)) = 0 := by
    have hsq := Real.sin_sq_add_cos_sq ((k : ℝ) * (2 * θ))
    rw [hcos_eq1] at hsq
    nlinarith
  exact ⟨hcos_eq1, hsin_eq0⟩

/-- Finite irreducible case (`2 ≤ card ι`): for ANY standard Coxeter element `c = S.wordProd word`,
both `Subgroup.centralizer {c} = Subgroup.zpowers c` AND no non-identity power `c ^ k` lies in a proper parabolic subgroup `parab S J`. -/
theorem finite_irred_centralizer_and_pow [Nonempty ι] [Finite W]
    (hirr : IsIrreducible M) (hcard2 : 2 ≤ Fintype.card ι)
    (word : List ι) (hnd : word.Nodup) (hcov : ∀ i, i ∈ word) :
    Subgroup.centralizer ({S.wordProd word} : Set W) = Subgroup.zpowers (S.wordProd word) ∧
    (∀ (J : Set ι), J ≠ Set.univ → ∀ k : ℤ, (S.wordProd word) ^ k ∈ parab S J → (S.wordProd word) ^ k = 1) := by
  classical
  have hpd := Bform_pos_def_of_finite_irred S hirr
  have hacyc : IsAcyclic M := fun L hL h3 hadj => no_cycle_of_Bform_pos_def hpd L hL h3 hadj
  obtain ⟨col, hcol⟩ := exists_bipartite_of_isAcyclic hacyc
  obtain ⟨μ, u, hμ_pos, hμ_lt1, hu_pos, hu_eig, huniq_sq⟩ :=
    perron_frobenius_Amat hirr hpd hcard2 col hcol
  let L₁ := Finset.univ.toList.filter (fun i => col i = true)
  let L₂ := Finset.univ.toList.filter (fun i => col i = false)
  have hnd₁ : L₁.Nodup := (Finset.nodup_toList _).filter _
  have hnd₂ : L₂.Nodup := (Finset.nodup_toList _).filter _
  have hnd_bip : (L₁ ++ L₂).Nodup := by
    refine List.nodup_append.mpr ⟨hnd₁, hnd₂, fun a ha b hb h => ?_⟩
    subst h
    have h1 := (List.mem_filter.mp ha).2
    have h2 := (List.mem_filter.mp hb).2
    simp at h1 h2; rw [h1] at h2; cases h2
  have hcov_bip : ∀ i, i ∈ L₁ ++ L₂ := fun i => by
    cases hci : col i
    · exact List.mem_append_right _ (List.mem_filter.mpr ⟨Finset.mem_toList.mpr (Finset.mem_univ _), by simp [hci]⟩)
    · exact List.mem_append_left _ (List.mem_filter.mpr ⟨Finset.mem_toList.mpr (Finset.mem_univ _), by simp [hci]⟩)
  set w₁ := S.wordProd L₁
  set w₂ := S.wordProd L₂
  set cbip := w₁ * w₂
  have hcbip_eq : S.wordProd (L₁ ++ L₂) = cbip := S.wordProd_append L₁ L₂
  have hcomm_same : ∀ (b : Bool) (a c : ι), col a = b → col c = b → a ≠ c → M a c = 2 := by
    intro b a c ha hc hne
    by_contra h2
    exact hcol a c ⟨hne, h2⟩ (ha.trans hc.symm)
  have hw_action : ∀ (b : Bool) (L : List ι), L.Nodup → (∀ i, i ∈ L ↔ col i = b) →
      S.wordProd L * S.wordProd L = 1 ∧
      ∀ v : ι → ℝ, ∀ k : ι,
        titsRep S (S.wordProd L) v k =
          if col k = b then -v k + 2 * ((Amat M).mulVec v) k else v k := by
    intro b L hndL hmemL
    have hpart : ∀ (L' : List ι), L'.Nodup → (∀ i ∈ L', col i = b) →
        S.wordProd L' * S.wordProd L' = 1 ∧
        ∀ v : ι → ℝ, ∀ k : ι,
          titsRep S (S.wordProd L') v k =
            if k ∈ L' then -v k + 2 * ((Amat M).mulVec v) k else v k := by
      intro L'
      induction L' with
      | nil => intro _ _; exact ⟨by simp, fun v k => by simp⟩
      | cons a xs ih =>
        intro hnd_ax hcol_ax
        rcases List.nodup_cons.mp hnd_ax with ⟨ha_nxs, hnd_xs⟩
        have ha_col : col a = b := hcol_ax a (by simp)
        have hxs_col : ∀ i ∈ xs, col i = b := fun i hi => hcol_ax i (by simp [hi])
        obtain ⟨hsq_xs, hact_xs⟩ := ih hnd_xs hxs_col
        have ha_comm_xs : S.simple a * S.wordProd xs = S.wordProd xs * S.simple a :=
          simple_comm_wordProd S (fun x hx => hcomm_same b a x ha_col (hxs_col x hx) (fun h => ha_nxs (h ▸ hx)))
        constructor
        · rw [S.wordProd_cons]
          calc (S.simple a * S.wordProd xs) * (S.simple a * S.wordProd xs)
              = S.simple a * (S.wordProd xs * S.simple a) * S.wordProd xs := by group
            _ = S.simple a * (S.simple a * S.wordProd xs) * S.wordProd xs := by rw [ha_comm_xs]
            _ = (S.simple a * S.simple a) * (S.wordProd xs * S.wordProd xs) := by group
            _ = 1 := by rw [S.simple_mul_simple_self, hsq_xs, mul_one]
        · intro v k
          rw [S.wordProd_cons, map_mul, Module.End.mul_apply, titsRep_simple, reflLin_apply]
          by_cases hka : k = a
          · subst hka
            have h1 : stdBasis k k = 1 := Pi.single_eq_same k 1
            simp only [List.mem_cons, true_or, ↓reduceIte, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
              h1, mul_one]
            rw [hact_xs v k, if_neg ha_nxs, Bform_stdBasis_left]
            have hsum_eq : ∑ j : ι, Bmat M k j * titsRep S (S.wordProd xs) v j =
                v k - ((Amat M).mulVec v) k := by
              have hterm : ∀ j : ι, Bmat M k j * titsRep S (S.wordProd xs) v j =
                  Bmat M k j * v j := fun j => by
                rw [hact_xs v j]
                by_cases hj : j ∈ xs
                · have hkj : k ≠ j := fun h => ha_nxs (h ▸ hj)
                  have hM : M k j = 2 := hcomm_same b k j ha_col (hxs_col j hj) hkj
                  simp [Bmat_eq_zero_of_two M hM]
                · simp [hj]
              simp_rw [hterm]
              unfold Matrix.mulVec dotProduct
              dsimp only
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), Bmat_diag, one_mul,
                ← Finset.add_sum_erase _ _ (Finset.mem_univ k), Amat_apply, if_pos rfl, zero_mul, zero_add]
              have hneg : ∑ j ∈ Finset.univ.erase k, Bmat M k j * v j =
                  -∑ j ∈ Finset.univ.erase k, Amat M k j * v j := by
                rw [← Finset.sum_neg_distrib]
                refine Finset.sum_congr rfl fun j hj => ?_
                have hne : k ≠ j := (Finset.mem_erase.mp hj).1.symm
                rw [Amat_apply, if_neg hne]; ring
              linarith
            rw [hsum_eq]; ring
          · have h0 : stdBasis a k = 0 := Pi.single_eq_of_ne hka 1
            simp only [List.mem_cons, hka, false_or, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
              h0, mul_zero, sub_zero]
            exact hact_xs v k
    obtain ⟨hsq, hact⟩ := hpart L hndL (fun i hi => (hmemL i).mp hi)
    exact ⟨hsq, fun v k => by rw [hact v k]; simp [hmemL k]⟩
  have hmemL₁ : ∀ i, i ∈ L₁ ↔ col i = true := fun i => by simp [L₁, Finset.mem_toList]
  have hmemL₂ : ∀ i, i ∈ L₂ ↔ col i = false := fun i => by simp [L₂, Finset.mem_toList]
  obtain ⟨hw₁_sq, hw₁_act⟩ := hw_action true L₁ hnd₁ hmemL₁
  obtain ⟨hw₂_sq, hw₂_act⟩ := hw_action false L₂ hnd₂ hmemL₂
  have hA_flip : ∀ (v : ι → ℝ) (k : ι),
      ((Amat M).mulVec (fun j => if col j = col k then v j else 0)) k = 0 := by
    intro v k
    unfold Matrix.mulVec dotProduct
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hkj : k = j
    · subst hkj; simp [Amat_apply]
    · by_cases hc : col j = col k
      · have hM : M k j = 2 := hcomm_same (col k) k j rfl hc hkj
        simp [Amat_apply, hkj, Bmat_eq_zero_of_two M hM]
      · simp [hc]
  have hA_other : ∀ (v w : ι → ℝ) (k : ι),
      (∀ j, col j ≠ col k → w j = v j) → ((Amat M).mulVec w) k = ((Amat M).mulVec v) k := by
    intro v w k hagree
    unfold Matrix.mulVec dotProduct
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hkj : k = j
    · subst hkj; simp [Amat_apply]
    · by_cases hc : col j = col k
      · have hM : M k j = 2 := hcomm_same (col k) k j rfl hc hkj
        simp [Amat_apply, hkj, Bmat_eq_zero_of_two M hM]
      · rw [hagree j hc]
  have hcbip_inv : cbip⁻¹ = w₂ * w₁ := by
    dsimp [cbip]
    have hw₁_inv : w₁⁻¹ = w₁ := (eq_inv_of_mul_eq_one_right hw₁_sq).symm
    have hw₂_inv : w₂⁻¹ = w₂ := (eq_inv_of_mul_eq_one_right hw₂_sq).symm
    rw [mul_inv_rev, hw₁_inv, hw₂_inv]
  have hcbip_sum : ∀ v : ι → ℝ,
      titsRep S cbip v + titsRep S cbip⁻¹ v = (4 : ℝ) • (Amat M).mulVec ((Amat M).mulVec v) - (2 : ℝ) • v := by
    intro v
    ext k
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [hcbip_inv]
    dsimp [cbip]
    rw [map_mul, Module.End.mul_apply, map_mul, Module.End.mul_apply]
    cases hck : col k
    · rw [hw₁_act _ k, if_neg (by simp [hck]), hw₂_act v k, if_pos hck]
      rw [hw₂_act _ k, if_pos hck, hw₁_act v k, if_neg (by simp [hck])]
      have hA_w₁v : ((Amat M).mulVec (titsRep S w₁ v)) k =
          -((Amat M).mulVec v) k + 2 * ((Amat M).mulVec ((Amat M).mulVec v)) k := by
        unfold Matrix.mulVec dotProduct
        have hterm : ∀ j : ι, Amat M k j * titsRep S w₁ v j =
            Amat M k j * (-v j + 2 * ((Amat M).mulVec v) j) := fun j => by
          by_cases hkj : k = j
          · subst hkj; simp [Amat_apply]
          · cases hcj : col j
            · have hM : M k j = 2 := hcomm_same false k j hck hcj hkj
              simp [Amat_apply, hkj, Bmat_eq_zero_of_two M hM]
            · rw [hw₁_act v j, if_pos hcj]
        simp_rw [hterm]
        have hsplit : ∑ j : ι, Amat M k j * (-v j + 2 * ∑ r : ι, Amat M j r * v r) =
            -(∑ j : ι, Amat M k j * v j) + 2 * ∑ j : ι, Amat M k j * ∑ r : ι, Amat M j r * v r := by
          rw [← Finset.sum_neg_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
        exact hsplit
      rw [hA_w₁v]; ring
    · rw [hw₁_act _ k, if_pos hck, hw₂_act v k, if_neg (by simp [hck])]
      rw [hw₂_act _ k, if_neg (by simp [hck]), hw₁_act v k, if_pos hck]
      have hA_w₂v : ((Amat M).mulVec (titsRep S w₂ v)) k =
          -((Amat M).mulVec v) k + 2 * ((Amat M).mulVec ((Amat M).mulVec v)) k := by
        unfold Matrix.mulVec dotProduct
        have hterm : ∀ j : ι, Amat M k j * titsRep S w₂ v j =
            Amat M k j * (-v j + 2 * ((Amat M).mulVec v) j) := fun j => by
          by_cases hkj : k = j
          · subst hkj; simp [Amat_apply]
          · cases hcj : col j
            · rw [hw₂_act v j, if_pos hcj]
            · have hM : M k j = 2 := hcomm_same true k j hck hcj hkj
              simp [Amat_apply, hkj, Bmat_eq_zero_of_two M hM]
        simp_rw [hterm]
        have hsplit : ∑ j : ι, Amat M k j * (-v j + 2 * ∑ r : ι, Amat M j r * v r) =
            -(∑ j : ι, Amat M k j * v j) + 2 * ∑ j : ι, Amat M k j * ∑ r : ι, Amat M j r * v r := by
          rw [← Finset.sum_neg_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
        exact hsplit
      rw [hA_w₂v]; ring
  -- Split u = u₁₀ + u₂₀, rescale to opaque u₁, u₂
  let u₁₀ : ι → ℝ := fun i => if col i then u i else 0
  let u₂₀ : ι → ℝ := fun i => if col i then 0 else u i
  have hAu₁₀ : (Amat M).mulVec u₁₀ = μ • u₂₀ := by
    ext k
    cases hck : col k
    · have h1 := hA_other u u₁₀ k (fun j hj => by
        cases hcj : col j <;> simp_all [u₁₀])
      rw [h1, hu_eig]; simp [u₂₀, hck]
    · have h1 := hA_flip u k
      have heq : (fun j => if col j = col k then u j else 0) = u₁₀ := by
        ext j; cases h : col j <;> simp [u₁₀, hck, h]
      rw [heq] at h1
      rw [h1]; simp [u₂₀, hck]
  have hAu₂₀ : (Amat M).mulVec u₂₀ = μ • u₁₀ := by
    ext k
    cases hck : col k
    · have h1 := hA_flip u k
      have heq : (fun j => if col j = col k then u j else 0) = u₂₀ := by
        ext j; cases h : col j <;> simp [u₂₀, hck, h]
      rw [heq] at h1
      rw [h1]; simp [u₁₀, hck]
    · have h1 := hA_other u u₂₀ k (fun j hj => by
        cases hcj : col j <;> simp_all [u₂₀])
      rw [h1, hu_eig]; simp [u₁₀, hck]
  have hnorm_eq : dotProduct u₁₀ u₁₀ = dotProduct u₂₀ u₂₀ := by
    have h1 : dotProduct u₁₀ ((Amat M).mulVec u₂₀) = μ * dotProduct u₁₀ u₁₀ := by
      rw [hAu₂₀, dotProduct_smul, smul_eq_mul]
    have h2 : dotProduct u₁₀ ((Amat M).mulVec u₂₀) = μ * dotProduct u₂₀ u₂₀ := by
      have hsym : dotProduct u₁₀ ((Amat M).mulVec u₂₀) = dotProduct ((Amat M).mulVec u₁₀) u₂₀ := by
        unfold dotProduct Matrix.mulVec
        have hL : ∑ i : ι, u₁₀ i * (∑ j : ι, Amat M i j * u₂₀ j) =
            ∑ i : ι, ∑ j : ι, u₁₀ i * (Amat M i j * u₂₀ j) :=
          Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
        have hR : ∑ j : ι, (∑ i : ι, Amat M j i * u₁₀ i) * u₂₀ j =
            ∑ j : ι, ∑ i : ι, (Amat M j i * u₁₀ i) * u₂₀ j :=
          Finset.sum_congr rfl fun j _ => Finset.sum_mul _ _ _
        change ∑ i : ι, u₁₀ i * (∑ j : ι, Amat M i j * u₂₀ j) =
            ∑ j : ι, (∑ i : ι, Amat M j i * u₁₀ i) * u₂₀ j
        rw [hL, hR, Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        have hAij : Amat M i j = Amat M j i := by
          by_cases h : i = j
          · subst h; rfl
          · simp [Amat_apply, h, Ne.symm h, Bmat_symm]
        rw [hAij]; ring
      rw [hsym, hAu₁₀, smul_dotProduct, smul_eq_mul]
    exact mul_left_cancel₀ hμ_pos.ne' (h1.symm.trans h2)
  have hu₁₀_pos : 0 < dotProduct u₁₀ u₁₀ := by
    have htot : dotProduct u₁₀ u₁₀ + dotProduct u₂₀ u₂₀ = dotProduct u u := by
      unfold dotProduct
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      cases h : col i <;> simp [u₁₀, u₂₀, h]
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have huu : 0 < dotProduct u u :=
      Finset.sum_pos' (fun i _ => mul_self_nonneg _) ⟨i₀, Finset.mem_univ _, mul_self_pos.mpr (hu_pos i₀).ne'⟩
    linarith
  set norm_c := Real.sqrt (dotProduct u₁₀ u₁₀)
  have hnc_pos : 0 < norm_c := Real.sqrt_pos.mpr hu₁₀_pos
  -- Make u₁, u₂ opaque so rewrites on smul never unfold them!
  obtain ⟨u₁, hu₁_def⟩ : ∃ v : ι → ℝ, v = (1 / norm_c) • u₁₀ := ⟨_, rfl⟩
  obtain ⟨u₂, hu₂_def⟩ : ∃ v : ι → ℝ, v = (1 / norm_c) • u₂₀ := ⟨_, rfl⟩
  have hu₁_dot : dotProduct u₁ u₁ = 1 := by
    rw [hu₁_def, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have hsq : norm_c * norm_c = dotProduct u₁₀ u₁₀ := Real.mul_self_sqrt hu₁₀_pos.le
    field_simp [hnc_pos.ne']; linarith
  have hu₂_dot : dotProduct u₂ u₂ = 1 := by
    rw [hu₂_def, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← hnorm_eq]
    have hsq : norm_c * norm_c = dotProduct u₁₀ u₁₀ := Real.mul_self_sqrt hu₁₀_pos.le
    field_simp [hnc_pos.ne']; linarith
  have hu₁u₂_dot : dotProduct u₁ u₂ = 0 := by
    rw [hu₁_def, hu₂_def]
    unfold dotProduct u₁₀ u₂₀
    refine Finset.sum_eq_zero fun i _ => ?_
    cases h : col i <;> simp [h]
  have hAu₁ : (Amat M).mulVec u₁ = μ • u₂ := by
    rw [hu₁_def, hu₂_def, Matrix.mulVec_smul, hAu₁₀, smul_comm]
  have hAu₂ : (Amat M).mulVec u₂ = μ • u₁ := by
    rw [hu₁_def, hu₂_def, Matrix.mulVec_smul, hAu₂₀, smul_comm]
  set θ := Real.arccos μ
  have hcosθ : Real.cos θ = μ := Real.cos_arccos (by linarith) (by linarith)
  have hθ_pos : 0 < θ := Real.arccos_pos.mpr hμ_lt1
  have hθ_lt : θ < Real.pi / 2 := Real.arccos_lt_pi_div_two.mpr hμ_pos
  have hsinθ_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.pi_pos])
  obtain ⟨f₁, hf₁_def⟩ : ∃ v : ι → ℝ, v = u₁ := ⟨_, rfl⟩
  obtain ⟨f₂, hf₂_def⟩ : ∃ v : ι → ℝ, v = (1 / Real.sin θ) • (u₂ + μ • u₁) := ⟨_, rfl⟩
  have hBu₁u₁ : Bform M u₁ u₁ = 1 := by
    rw [Bform_eq_dot_sub_Amat, hAu₁, dotProduct_smul, hu₁_dot, hu₁u₂_dot]; simp
  have hBu₂u₂ : Bform M u₂ u₂ = 1 := by
    rw [Bform_eq_dot_sub_Amat, hAu₂, dotProduct_smul, hu₂_dot, dotProduct_comm, hu₁u₂_dot]; simp
  have hBu₁u₂ : Bform M u₁ u₂ = -μ := by
    rw [Bform_eq_dot_sub_Amat, hAu₂, dotProduct_smul, hu₁u₂_dot, hu₁_dot]; simp
  have hBf₁f₁ : Bform M f₁ f₁ = 1 := by rw [hf₁_def]; exact hBu₁u₁
  have hBf₁f₂ : Bform M f₁ f₂ = 0 := by
    rw [hf₁_def, hf₂_def, Bform_smul_right, Bform_add_right, Bform_smul_right, hBu₁u₂, hBu₁u₁]; ring
  have hBf₂f₂ : Bform M f₂ f₂ = 1 := by
    rw [hf₂_def, Bform_smul_left, Bform_smul_right, Bform_add_left, Bform_add_right, Bform_add_right,
      Bform_smul_left, Bform_smul_right, Bform_smul_right, Bform_smul_left,
      Bform_symm M u₂ u₁, hBu₁u₁, hBu₂u₂, hBu₁u₂]
    have hsq : Real.sin θ ^ 2 = 1 - μ ^ 2 := by rw [← hcosθ]; linarith [Real.sin_sq_add_cos_sq θ]
    field_simp [hsinθ_pos.ne']
    nlinarith [hsq]
  have hw₁_u₁ : titsRep S w₁ u₁ = -u₁ := by
    ext k; rw [hw₁_act u₁ k, hAu₁, hu₁_def, hu₂_def]
    cases hck : col k <;> simp [u₁₀, u₂₀, hck]
  have hw₁_u₂ : titsRep S w₁ u₂ = u₂ + (2 * μ) • u₁ := by
    ext k; rw [hw₁_act u₂ k, hAu₂, hu₁_def, hu₂_def]
    cases hck : col k <;> simp [u₁₀, u₂₀, hck] <;> ring
  have hw₂_u₂ : titsRep S w₂ u₂ = -u₂ := by
    ext k; rw [hw₂_act u₂ k, hAu₂, hu₁_def, hu₂_def]
    cases hck : col k <;> simp [u₁₀, u₂₀, hck]
  have hw₂_u₁ : titsRep S w₂ u₁ = u₁ + (2 * μ) • u₂ := by
    ext k; rw [hw₂_act u₁ k, hAu₁, hu₁_def, hu₂_def]
    cases hck : col k <;> simp [u₁₀, u₂₀, hck] <;> ring
  have hw₁_f₁ : titsRep S w₁ f₁ = -f₁ := by rw [hf₁_def]; exact hw₁_u₁
  have hw₁_f₂ : titsRep S w₁ f₂ = f₂ := by
    rw [hf₂_def, map_smul, map_add, map_smul, hw₁_u₂, hw₁_u₁]
    ext k; simp only [Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul]; ring
  have hcbip_f₁ : titsRep S cbip f₁ = Real.cos (2 * θ) • f₁ + Real.sin (2 * θ) • f₂ := by
    rw [hf₁_def, hf₂_def]
    dsimp [cbip]
    rw [map_mul, Module.End.mul_apply, hw₂_u₁, map_add, map_smul, hw₁_u₁, hw₁_u₂,
      Real.cos_two_mul, Real.sin_two_mul, hcosθ]
    ext k; simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hsinθ_pos.ne']; ring
  have hcbip_f₂ : titsRep S cbip f₂ = -Real.sin (2 * θ) • f₁ + Real.cos (2 * θ) • f₂ := by
    rw [hf₁_def, hf₂_def]
    dsimp [cbip]
    simp only [map_mul, Module.End.mul_apply, map_smul, map_add, map_neg, hw₂_u₂, hw₂_u₁,
      hw₁_u₂, hw₁_u₁, Real.cos_two_mul, Real.sin_two_mul, hcosθ]
    have hsq : Real.sin θ ^ 2 = 1 - μ ^ 2 := by rw [← hcosθ]; linarith [Real.sin_sq_add_cos_sq θ]
    ext k; simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hsinθ_pos.ne']
    linear_combination 2 * μ * u₁ k * hsq
  have hrot_chamber : ∀ φ : ℝ, Real.pi / 2 - θ < φ → φ < Real.pi / 2 →
      ∀ k : ι, 0 < Bform M (stdBasis k) (Real.cos φ • f₁ + Real.sin φ • f₂) := by
    intro φ hlo hhi k
    have hrel : Real.cos φ • f₁ + Real.sin φ • f₂ =
        (Real.cos φ + (μ / Real.sin θ) * Real.sin φ) • u₁ + (Real.sin φ / Real.sin θ) • u₂ := by
      rw [hf₁_def, hf₂_def]; ext j; simp; ring
    rw [hrel, Bform_add_right, Bform_smul_right, Bform_smul_right]
    have hBu₁k : Bform M (stdBasis k) u₁ = if col k then u₁ k else -μ * u₂ k := by
      rw [Bform_eq_dot_sub_Amat, hAu₁]
      have h1 : dotProduct (stdBasis k) u₁ = u₁ k := by
        unfold dotProduct stdBasis; simp [Pi.single_apply]
      have h2 : dotProduct (stdBasis k) (μ • u₂) = μ * u₂ k := by
        rw [dotProduct_smul, smul_eq_mul]; unfold dotProduct stdBasis; simp [Pi.single_apply]
      rw [h1, h2, hu₁_def, hu₂_def]
      cases hck : col k <;> simp [u₁₀, u₂₀, hck]
    have hBu₂k : Bform M (stdBasis k) u₂ = if col k then -μ * u₁ k else u₂ k := by
      rw [Bform_eq_dot_sub_Amat, hAu₂]
      have h1 : dotProduct (stdBasis k) u₂ = u₂ k := by
        unfold dotProduct stdBasis; simp [Pi.single_apply]
      have h2 : dotProduct (stdBasis k) (μ • u₁) = μ * u₁ k := by
        rw [dotProduct_smul, smul_eq_mul]; unfold dotProduct stdBasis; simp [Pi.single_apply]
      rw [h1, h2, hu₁_def, hu₂_def]
      cases hck : col k <;> simp [u₁₀, u₂₀, hck]
    rw [hBu₁k, hBu₂k]
    have hcosφ_pos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hhi⟩
    have hcos_sum_neg : Real.cos (φ + θ) < 0 := by
      have : Real.cos (Real.pi - (φ + θ)) > 0 :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
      rw [Real.cos_pi_sub] at this; linarith
    have hsq : Real.sin θ ^ 2 = 1 - μ ^ 2 := by rw [← hcosθ]; linarith [Real.sin_sq_add_cos_sq θ]
    cases hck : col k
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hu2_pos : 0 < u₂ k := by
        rw [hu₂_def]; dsimp [u₂₀]; rw [if_neg (by simp [hck])]; exact mul_pos (div_pos one_pos hnc_pos) (hu_pos k)
      have hfactor : (Real.cos φ + μ / Real.sin θ * Real.sin φ) * (-μ * u₂ k) +
          Real.sin φ / Real.sin θ * u₂ k = (-Real.cos (φ + θ)) * u₂ k := by
        rw [Real.cos_add, hcosθ]; field_simp [hsinθ_pos.ne']; linear_combination -Real.sin φ * hsq
      rw [hfactor]
      exact mul_pos (by linarith) hu2_pos
    · simp only [↓reduceIte]
      have hu1_pos : 0 < u₁ k := by
        rw [hu₁_def]; dsimp [u₁₀]; rw [if_pos hck]; exact mul_pos (div_pos one_pos hnc_pos) (hu_pos k)
      have hfactor : (Real.cos φ + μ / Real.sin θ * Real.sin φ) * u₁ k +
          Real.sin φ / Real.sin θ * (-μ * u₁ k) = Real.cos φ * u₁ k := by ring
      rw [hfactor]
      exact mul_pos hcosφ_pos hu1_pos
  have hg_pres : ∀ g : W, cbip * g = g * cbip →
      (∃ p₁ q₁ : ℝ, titsRep S g f₁ = p₁ • f₁ + q₁ • f₂) ∧
      (∃ p₂ q₂ : ℝ, titsRep S g f₂ = p₂ • f₁ + q₂ • f₂) := by
    intro g hcomm
    have hcomm_inv : cbip⁻¹ * g = g * cbip⁻¹ := by
      calc cbip⁻¹ * g = cbip⁻¹ * (g * cbip) * cbip⁻¹ := by group
        _ = cbip⁻¹ * (cbip * g) * cbip⁻¹ := by rw [hcomm]
        _ = g * cbip⁻¹ := by group
    have hA2u₁ : (Amat M).mulVec ((Amat M).mulVec u₁) = (μ ^ 2) • u₁ := by
      rw [hAu₁, Matrix.mulVec_smul, hAu₂, smul_smul, sq]
    have hA2u₂ : (Amat M).mulVec ((Amat M).mulVec u₂) = (μ ^ 2) • u₂ := by
      rw [hAu₂, Matrix.mulVec_smul, hAu₁, smul_smul, sq]
    have hP_of_eig : ∀ v : ι → ℝ, (Amat M).mulVec ((Amat M).mulVec v) = (μ ^ 2) • v →
        ∃ a' b' : ℝ, titsRep S g v = a' • f₁ + b' • f₂ := by
      intro v hAv
      have hgv_eig : (Amat M).mulVec ((Amat M).mulVec (titsRep S g v)) = (μ ^ 2) • titsRep S g v := by
        have hsum_gv : titsRep S cbip (titsRep S g v) + titsRep S cbip⁻¹ (titsRep S g v) =
            (4 * μ ^ 2 - 2) • titsRep S g v := by
          have h1 : titsRep S cbip (titsRep S g v) = titsRep S g (titsRep S cbip v) := by
            rw [← Module.End.mul_apply, ← map_mul, hcomm, map_mul, Module.End.mul_apply]
          have h2 : titsRep S cbip⁻¹ (titsRep S g v) = titsRep S g (titsRep S cbip⁻¹ v) := by
            rw [← Module.End.mul_apply, ← map_mul, hcomm_inv, map_mul, Module.End.mul_apply]
          rw [h1, h2, ← map_add, hcbip_sum, hAv, map_sub, map_smul, map_smul, map_smul]
          ext k; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [hcbip_sum] at hsum_gv
        ext k
        have hk := congrFun hsum_gv k
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hk ⊢
        linarith
      obtain ⟨a₀, b₀, hform⟩ := huniq_sq (titsRep S g v) hgv_eig
      refine ⟨a₀ * norm_c - b₀ * norm_c * μ, b₀ * norm_c * Real.sin θ, ?_⟩
      ext k
      rw [hform k, hf₁_def, hf₂_def, hu₁_def, hu₂_def]
      dsimp [u₁₀, u₂₀]
      cases hck : col k
      · simp only [Bool.false_eq_true, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_zero, zero_add]
        field_simp [hsinθ_pos.ne', hnc_pos.ne']; ring
      · simp only [↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_zero, zero_add, add_zero]
        field_simp [hsinθ_pos.ne', hnc_pos.ne']; ring
    have hA2f₁ : (Amat M).mulVec ((Amat M).mulVec f₁) = (μ ^ 2) • f₁ := by rw [hf₁_def]; exact hA2u₁
    have hA2f₂ : (Amat M).mulVec ((Amat M).mulVec f₂) = (μ ^ 2) • f₂ := by
      rw [hf₂_def, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
        Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul, hA2u₂, hA2u₁]
      ext k; simp; ring
    exact ⟨hP_of_eig f₁ hA2f₁, hP_of_eig f₂ hA2f₂⟩
  obtain ⟨hcent_cbip, hcbip_pow1⟩ :=
    centralizer_eq_zpowers_of_coxeter_plane S hθ_pos hθ_lt hBf₁f₁ hBf₁f₂ hBf₂f₂
      hw₁_f₁ hw₁_f₂ hcbip_f₁ hcbip_f₂ hrot_chamber hg_pres
  obtain ⟨x, hx⟩ := coxeter_conj_of_isAcyclic S hacyc (L₁ ++ L₂) word hnd_bip hcov_bip hnd hcov
  rw [hcbip_eq] at hx
  set c := S.wordProd word
  constructor
  · apply le_antisymm
    · intro g hg
      have hcomm : c * g = g * c := hg c rfl
      have hmem : x⁻¹ * g * x ∈ Subgroup.centralizer ({cbip} : Set W) := by
        intro y hy
        rw [Set.mem_singleton_iff] at hy; subst hy
        have h1 : x * (cbip * (x⁻¹ * g * x)) * x⁻¹ = x * ((x⁻¹ * g * x) * cbip) * x⁻¹ := by
          calc x * (cbip * (x⁻¹ * g * x)) * x⁻¹
              = (x * cbip * x⁻¹) * g := by group
            _ = c * g := by rw [hx]
            _ = g * c := hcomm
            _ = g * (x * cbip * x⁻¹) := by rw [hx]
            _ = x * ((x⁻¹ * g * x) * cbip) * x⁻¹ := by group
        exact mul_left_cancel (mul_right_cancel h1)
      rw [hcent_cbip] at hmem
      rcases hmem with ⟨k, hk⟩
      dsimp only at hk
      refine ⟨k, ?_⟩
      calc c ^ k = (x * cbip * x⁻¹) ^ k := by rw [hx]
        _ = x * cbip ^ k * x⁻¹ := by rw [conj_zpow]
        _ = x * (x⁻¹ * g * x) * x⁻¹ := by rw [hk]
        _ = g := by group
    · rintro g ⟨k, rfl⟩ y hy
      rw [Set.mem_singleton_iff] at hy; subst hy
      exact (Commute.zpow_right (Commute.refl c) k).eq
  · intro J hJ k hck
    have hu_eig' : (Amat M).mulVec u = Real.cos θ • u := by rw [hcosθ]; exact hu_eig
    obtain ⟨hcos1, hsin0⟩ := coxeter_eigenplane_zpow_fix S hacyc hu_pos hu_eig' word hnd hcov hJ hck
    have hcbip_k_one : cbip ^ k = 1 := hcbip_pow1 k hcos1 hsin0
    calc c ^ k = (x * cbip * x⁻¹) ^ k := by rw [hx]
      _ = x * cbip ^ k * x⁻¹ := by rw [conj_zpow]
      _ = 1 := by rw [hcbip_k_one]; simp

end FiniteIrred

/-! ## Section 3: Speyer's Straightness Theorem (Powers of Coxeter elements in infinite irreducible groups are reduced) -/

section Speyer

open scoped Classical

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {W : Type*} [Group W]
variable {M : CoxeterMatrix ι} (S : CoxeterSystem M W)

/-- If two distinct simple reflections commute, then `M a b = 2`. -/
lemma eq_two_of_simple_comm {a b : ι} (hne : a ≠ b)
    (hcomm : S.simple a * S.simple b = S.simple b * S.simple a) : M a b = 2 := by
  have hrep : titsRep S (S.simple a * S.simple b) (stdBasis a) =
      titsRep S (S.simple b * S.simple a) (stdBasis a) := by rw [hcomm]
  simp only [map_mul, Module.End.mul_apply, titsRep_simple, reflLin_stdBasis, map_sub, map_smul] at hrep
  have hb := congrFun hrep b
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, stdBasis, Pi.single_apply,
    Ne.symm hne, ↓reduceIte, Bmat_diag] at hb
  have hB0 : Bmat M b a = 0 := by linarith
  rw [Bmat_symm] at hB0
  exact (Bmat_eq_zero_iff M).mp hB0

/-- Positive root of the `j`-th entry of `leftInvSeq ω` for a reduced word `ω`. -/
lemma posRoot_getElem_leftInvSeq {ω : List ι} (hred : S.IsReduced ω)
    {j : ℕ} (hj : j < ω.length) :
    posRoot S (S.isReflection_of_mem_leftInvSeq ω
      (List.getElem_mem (by simpa using hj : j < (S.leftInvSeq ω).length))) =
    titsRep S (S.wordProd (ω.take j)) (stdBasis (ω[j]'hj)) := by
  have hget : (S.leftInvSeq ω)[j]'(by simpa using hj) =
      S.wordProd (ω.take j) * S.simple (ω[j]'hj) * (S.wordProd (ω.take j))⁻¹ :=
    S.getElem_leftInvSeq ω j hj
  have htake1 : ω.take (j + 1) = ω.take j ++ [ω[j]'hj] := List.take_succ_eq_append_getElem hj
  have hred1 : S.IsReduced (ω.take (j + 1)) := hred.take (j + 1)
  have hred0 : S.IsReduced (ω.take j) := hred.take j
  have hnot_rd : ¬ S.IsRightDescent (S.wordProd (ω.take j)) (ω[j]'hj) := by
    rw [S.isRightDescent_iff]
    have h1 : S.length (S.wordProd (ω.take j) * S.simple (ω[j]'hj)) = j + 1 := by
      have : S.wordProd (ω.take (j + 1)) = S.wordProd (ω.take j) * S.simple (ω[j]'hj) := by
        rw [htake1, S.wordProd_append, S.wordProd_singleton]
      rw [← this, hred1.eq, List.length_take_of_le (by omega)]
    have h0 : S.length (S.wordProd (ω.take j)) = j := by
      rw [hred0.eq, List.length_take_of_le (by omega)]
    omega
  have hpos : IsPos (titsRep S (S.wordProd (ω.take j)) (stdBasis (ω[j]'hj))) :=
    (titsRep_isPos_iff_not_isRightDescent S _ _).mpr hnot_rd
  have ht_ref := S.isReflection_of_mem_leftInvSeq ω
    (List.getElem_mem (by simpa using hj : j < (S.leftInvSeq ω).length))
  have ht_conj : S.IsReflection (S.wordProd (ω.take j) * S.simple (ω[j]'hj) * (S.wordProd (ω.take j))⁻¹) :=
    (S.isReflection_simple (ω[j]'hj)).conj (S.wordProd (ω.take j))
  have hpr_eq : posRoot S ht_ref = posRoot S ht_conj := by
    apply posRoot_eq_of_formula S ht_ref (posRoot_isPosRoot S ht_conj)
    intro v; rw [hget]; exact titsRep_refl_eq S ht_conj v
  rw [hpr_eq]
  have hc := posRoot_conj S (S.isReflection_simple (ω[j]'hj)) (S.wordProd (ω.take j))
  rw [posRoot_simple] at hc
  rcases hc with h1 | h2
  · exact h1
  · exfalso
    have hp := (posRoot_isPosRoot S ht_conj).2
    rw [h2] at hp
    exact not_isPos_of_isNeg hp hpos

/-- An orientation of the Coxeter graph `CoxAdj M`. -/
def IsOrient (M : CoxeterMatrix ι) (O : ι → ι → Bool) : Prop :=
  ∀ i j, CoxAdj M i j → O j i = !(O i j)

/-- Vertex `x` is initial (source) in orientation `O`: all incident edges leave `x`. -/
def IsInitial (M : CoxeterMatrix ι) (O : ι → ι → Bool) (x : ι) : Prop :=
  ∀ y, CoxAdj M x y → O x y = true

/-- Vertex `x` is final (sink) in orientation `O`: all incident edges enter `x`. -/
def IsFinal (M : CoxeterMatrix ι) (O : ι → ι → Bool) (x : ι) : Prop :=
  ∀ y, CoxAdj M x y → O x y = false

/-- Reverse all edges incident to `x` (leaving diagonal entries unchanged). -/
def flipOrient (O : ι → ι → Bool) (x : ι) : ι → ι → Bool :=
  fun i j => if (i = x) ≠ (j = x) then !(O i j) else O i j

omit [Fintype ι] in
lemma isOrient_flipOrient {O : ι → ι → Bool} (hO : IsOrient M O) (x : ι) :
    IsOrient M (flipOrient O x) := by
  intro i j hij
  dsimp [flipOrient]
  by_cases h : (i = x) ≠ (j = x)
  · have h' : (j = x) ≠ (i = x) := Ne.symm h
    rw [if_pos h', if_pos h, hO i j hij]
  · have h' : ¬((j = x) ≠ (i = x)) := fun hc => h (Ne.symm hc)
    rw [if_neg h', if_neg h, hO i j hij]

omit [Fintype ι] in
lemma isFinal_flipOrient_of_isInitial {O : ι → ι → Bool} {x : ι} (hx : IsInitial M O x) :
    IsFinal M (flipOrient O x) x := by
  intro y hxy
  dsimp [flipOrient]
  have hne : (x = x) ≠ (y = x) := by simp [hxy.1.symm]
  rw [if_pos hne, hx y hxy]; rfl

omit [Fintype ι] in
lemma flipOrient_comm (O : ι → ι → Bool) (a b : ι) :
    flipOrient (flipOrient O a) b = flipOrient (flipOrient O b) a := by
  ext i j
  dsimp [flipOrient]
  by_cases ha : (i = a) ≠ (j = a)
  · by_cases hb : (i = b) ≠ (j = b)
    · rw [if_pos hb, if_pos ha, if_pos ha, if_pos hb]
    · rw [if_neg hb, if_pos ha, if_pos ha, if_neg hb]
  · by_cases hb : (i = b) ≠ (j = b)
    · rw [if_pos hb, if_neg ha, if_neg ha, if_pos hb]
    · rw [if_neg hb, if_neg ha, if_neg ha, if_neg hb]

/-- Matrix entries of Speyer's skew-symmetric form `ω_O`. -/
noncomputable def omegaMat (M : CoxeterMatrix ι) (O : ι → ι → Bool) (i j : ι) : ℝ :=
  if CoxAdj M i j then (if O i j then Bmat M i j else -Bmat M i j) else 0

/-- Speyer's skew-symmetric bilinear form `ω_O` on `ι → ℝ`. -/
noncomputable def omegaForm (M : CoxeterMatrix ι) (O : ι → ι → Bool) (u v : ι → ℝ) : ℝ :=
  ∑ i : ι, ∑ j : ι, u i * omegaMat M O i j * v j

lemma omegaMat_skew {O : ι → ι → Bool} (hO : IsOrient M O) (i j : ι) :
    omegaMat M O j i = -omegaMat M O i j := by
  unfold omegaMat
  by_cases hij : CoxAdj M i j
  · have hji : CoxAdj M j i := coxAdj_symm hij
    rw [if_pos hji, if_pos hij, hO i j hij, Bmat_symm]
    cases O i j <;> simp
  · have hji : ¬ CoxAdj M j i := fun h => hij (coxAdj_symm h)
    rw [if_neg hji, if_neg hij, neg_zero]

lemma omegaMat_diag (O : ι → ι → Bool) (i : ι) : omegaMat M O i i = 0 := by
  unfold omegaMat; simp [CoxAdj]

lemma omegaMat_initial {O : ι → ι → Bool} {a : ι} (ha : IsInitial M O a) (j : ι) (hne : a ≠ j) :
    omegaMat M O a j = Bmat M a j := by
  unfold omegaMat
  by_cases hM : M a j = 2
  · rw [if_neg (fun h => h.2 hM), Bmat_eq_zero_of_two M hM]
  · rw [if_pos ⟨hne, hM⟩, ha j ⟨hne, hM⟩]; simp

lemma omegaMat_final {O : ι → ι → Bool} {a : ι} (ha : IsFinal M O a) (j : ι) (hne : a ≠ j) :
    omegaMat M O a j = -Bmat M a j := by
  unfold omegaMat
  by_cases hM : M a j = 2
  · rw [if_neg (fun h => h.2 hM), Bmat_eq_zero_of_two M hM, neg_zero]
  · rw [if_pos ⟨hne, hM⟩, ha j ⟨hne, hM⟩]; simp

lemma omegaForm_stdBasis (O : ι → ι → Bool) (i j : ι) :
    omegaForm M O (stdBasis i) (stdBasis j) = omegaMat M O i j := by
  unfold omegaForm stdBasis
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [Pi.single_apply, hkj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · intro k _ hki
    refine Finset.sum_eq_zero fun r _ => ?_
    simp [Pi.single_apply, hki]
  · intro hi; exact absurd (Finset.mem_univ i) hi

lemma omegaForm_stdBasis_left (O : ι → ι → Bool) (i : ι) (v : ι → ℝ) :
    omegaForm M O (stdBasis i) v = ∑ j : ι, omegaMat M O i j * v j := by
  unfold omegaForm stdBasis
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun j _ => by simp
  · intro k _ hki
    refine Finset.sum_eq_zero fun j _ => by simp [Pi.single_apply, hki]
  · intro hi; exact absurd (Finset.mem_univ i) hi

lemma omegaForm_add_left (O : ι → ι → Bool) (u₁ u₂ v : ι → ℝ) :
    omegaForm M O (u₁ + u₂) v = omegaForm M O u₁ v + omegaForm M O u₂ v := by
  unfold omegaForm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => by simp; ring

lemma omegaForm_add_right (O : ι → ι → Bool) (u v₁ v₂ : ι → ℝ) :
    omegaForm M O u (v₁ + v₂) = omegaForm M O u v₁ + omegaForm M O u v₂ := by
  unfold omegaForm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => by simp; ring

lemma omegaForm_smul_left (O : ι → ι → Bool) (c : ℝ) (u v : ι → ℝ) :
    omegaForm M O (c • u) v = c * omegaForm M O u v := by
  unfold omegaForm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by simp; ring

lemma omegaForm_smul_right (O : ι → ι → Bool) (c : ℝ) (u v : ι → ℝ) :
    omegaForm M O u (c • v) = c * omegaForm M O u v := by
  unfold omegaForm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by simp; ring

lemma omegaForm_sub_left (O : ι → ι → Bool) (u₁ u₂ v : ι → ℝ) :
    omegaForm M O (u₁ - u₂) v = omegaForm M O u₁ v - omegaForm M O u₂ v := by
  rw [sub_eq_add_neg, omegaForm_add_left, show -u₂ = (-1 : ℝ) • u₂ by ext k; simp,
    omegaForm_smul_left]; ring

lemma omegaForm_sub_right (O : ι → ι → Bool) (u v₁ v₂ : ι → ℝ) :
    omegaForm M O u (v₁ - v₂) = omegaForm M O u v₁ - omegaForm M O u v₂ := by
  rw [sub_eq_add_neg, omegaForm_add_right, show -v₂ = (-1 : ℝ) • v₂ by ext k; simp,
    omegaForm_smul_right]; ring

lemma omegaForm_neg_left (O : ι → ι → Bool) (u v : ι → ℝ) :
    omegaForm M O (-u) v = -omegaForm M O u v := by
  rw [show -u = (-1 : ℝ) • u by ext k; simp, omegaForm_smul_left]; ring

lemma omegaForm_neg_right (O : ι → ι → Bool) (u v : ι → ℝ) :
    omegaForm M O u (-v) = -omegaForm M O u v := by
  rw [show -v = (-1 : ℝ) • v by ext k; simp, omegaForm_smul_right]; ring

lemma omegaForm_sum_left {α : Type*} (s : Finset α) (O : ι → ι → Bool) (f : α → ι → ℝ) (v : ι → ℝ) :
    omegaForm M O (∑ x ∈ s, f x) v = ∑ x ∈ s, omegaForm M O (f x) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [omegaForm]
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, omegaForm_add_left, ih]

lemma omegaForm_sum_right {α : Type*} (s : Finset α) (O : ι → ι → Bool) (u : ι → ℝ) (f : α → ι → ℝ) :
    omegaForm M O u (∑ x ∈ s, f x) = ∑ x ∈ s, omegaForm M O u (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [omegaForm]
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, omegaForm_add_right, ih]

lemma omegaForm_skew {O : ι → ι → Bool} (hO : IsOrient M O) (u v : ι → ℝ) :
    omegaForm M O v u = -omegaForm M O u v := by
  unfold omegaForm
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [omegaMat_skew hO i j]; ring

/-- Speyer Proposition 1(1): flipping an initial vertex `a` intertwines `ω_O` via `reflLin M a`. -/
lemma omegaForm_flipOrient {O : ι → ι → Bool} (hO : IsOrient M O) {a : ι} (ha : IsInitial M O a)
    (u v : ι → ℝ) :
    omegaForm M (flipOrient O a) (reflLin M a u) (reflLin M a v) = omegaForm M O u v := by
  have hO' : IsOrient M (flipOrient O a) := isOrient_flipOrient hO a
  have ha' : IsFinal M (flipOrient O a) a := isFinal_flipOrient_of_isInitial ha
  have hbasis : ∀ i j : ι,
      omegaForm M (flipOrient O a) (reflLin M a (stdBasis i)) (reflLin M a (stdBasis j)) =
      omegaMat M O i j := by
    intro i j
    by_cases hia : i = a
    · subst hia
      by_cases hja : j = i
      · subst hja
        rw [reflLin_self, omegaForm_neg_left, omegaForm_neg_right, neg_neg,
          omegaForm_stdBasis, omegaMat_diag, omegaMat_diag]
      · rw [reflLin_self, reflLin_stdBasis, omegaForm_neg_left, omegaForm_sub_right,
          omegaForm_smul_right, omegaForm_stdBasis, omegaForm_stdBasis, omegaMat_diag,
          mul_zero, sub_zero, omegaMat_final ha' j (Ne.symm hja), omegaMat_initial ha j (Ne.symm hja),
          neg_neg]
    · by_cases hja : j = a
      · subst hja
        rw [omegaForm_skew hO', reflLin_self, reflLin_stdBasis, omegaForm_neg_left, omegaForm_sub_right,
          omegaForm_smul_right, omegaForm_stdBasis, omegaForm_stdBasis, omegaMat_diag,
          mul_zero, sub_zero, omegaMat_final ha' i (Ne.symm hia), omegaMat_skew hO j i,
          omegaMat_initial ha i (Ne.symm hia)]; ring
      · rw [reflLin_stdBasis, reflLin_stdBasis, omegaForm_sub_left, omegaForm_sub_right,
          omegaForm_sub_right, omegaForm_smul_left, omegaForm_smul_left, omegaForm_smul_right,
          omegaForm_smul_right, omegaForm_stdBasis, omegaForm_stdBasis, omegaForm_stdBasis,
          omegaForm_stdBasis, omegaMat_diag, omegaMat_final ha' j (Ne.symm hja),
          omegaMat_skew hO' a i, omegaMat_final ha' i (Ne.symm hia)]
        have hsame : omegaMat M (flipOrient O a) i j = omegaMat M O i j := by
          unfold omegaMat flipOrient
          simp [hia, hja]
        rw [hsame]; ring
  have hu : u = ∑ i : ι, u i • stdBasis i := by
    ext k; simp [stdBasis, Pi.single_apply]
  have hv : v = ∑ j : ι, v j • stdBasis j := by
    ext k; simp [stdBasis, Pi.single_apply]
  conv_lhs => rw [hu, hv, map_sum, map_sum]
  rw [omegaForm_sum_left]
  conv_rhs => unfold omegaForm
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [omegaForm_sum_right]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, map_smul, omegaForm_smul_left, omegaForm_smul_right, hbasis i j]; ring

/-- Helper: if `∀ j ≠ a, Bmat M a j * (posRoot S ht) j = 0`, then `S.simple a` commutes with `t`. -/
lemma simple_comm_of_Bmat_mul_posRoot_zero {a : ι} {t : W} (ht : S.IsReflection t)
    (hzero : ∀ j : ι, j ≠ a → Bmat M a j * posRoot S ht j = 0) :
    S.simple a * t = t * S.simple a := by
  set α := posRoot S ht
  have hα : IsPosRoot S α := posRoot_isPosRoot S ht
  have hBa : Bform M (stdBasis a) α = α a := by
    rw [Bform_stdBasis_left, ← Finset.add_sum_erase _ _ (Finset.mem_univ a), Bmat_diag, one_mul]
    have hsum0 : ∑ j ∈ Finset.univ.erase a, Bmat M a j * α j = 0 :=
      Finset.sum_eq_zero fun j hj => hzero j (Finset.mem_erase.mp hj).1
    linarith
  have hroot : IsRoot S (reflLin M a α) := by
    rw [← titsRep_simple S a]; exact isRoot_titsRep S hα.1 (S.simple a)
  rcases isRoot_isPos_or_isNeg S hroot with hp | hn
  · have hαa0 : α a = 0 := by
      have h1 := hα.2.1 a
      have h2 := hp.1 a
      rw [reflLin_apply, hBa] at h2
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, stdBasis, Pi.single_eq_same, mul_one] at h2
      linarith
    have hBa0 : Bform M (stdBasis a) (posRoot S ht) = 0 := hBa.trans hαa0
    have hBαa0 : Bform M (posRoot S ht) (stdBasis a) = 0 := by rw [Bform_symm]; exact hBa0
    apply titsRep_injective S
    apply LinearMap.ext; intro v
    simp only [map_mul, Module.End.mul_apply, titsRep_simple, titsRep_refl_eq S ht, reflLin_apply,
      Bform_sub_right, Bform_smul_right, hBa0, hBαa0, mul_zero, sub_zero]
    ext k; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  · have heq : α = stdBasis a := (reflLin_isNeg_iff S hα).mp hn
    have hteq : t = S.simple a := posRoot_inj S ht (S.isReflection_simple a) (by rw [posRoot_simple]; exact heq)
    rw [hteq]

/-- Speyer Proposition 1(2): for `a` initial in `O` and any reflection `t`, `ω_O(e_a, α_t) ≤ 0`,
and equality implies `s_a` and `t` commute. -/
lemma omegaForm_initial_le_zero {O : ι → ι → Bool} {a : ι} (ha : IsInitial M O a)
    {t : W} (ht : S.IsReflection t) :
    omegaForm M O (stdBasis a) (posRoot S ht) ≤ 0 ∧
    (omegaForm M O (stdBasis a) (posRoot S ht) = 0 → S.simple a * t = t * S.simple a) := by
  set α := posRoot S ht
  have hα : IsPosRoot S α := posRoot_isPosRoot S ht
  have hform : omegaForm M O (stdBasis a) α = ∑ j ∈ Finset.univ.erase a, Bmat M a j * α j := by
    rw [omegaForm_stdBasis_left, ← Finset.add_sum_erase _ _ (Finset.mem_univ a),
      omegaMat_diag, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [omegaMat_initial ha j (Finset.mem_erase.mp hj).1.symm]
  have hterm_nonpos : ∀ j ∈ Finset.univ.erase a, Bmat M a j * α j ≤ 0 := fun j hj =>
    mul_nonpos_of_nonpos_of_nonneg (Bmat_nonpos_of_ne M (Finset.mem_erase.mp hj).1.symm) (hα.2.1 j)
  constructor
  · rw [hform]; exact Finset.sum_nonpos hterm_nonpos
  · intro h0
    rw [hform] at h0
    have hzero : ∀ j : ι, j ≠ a → Bmat M a j * α j = 0 := by
      intro j hja
      have hmem : j ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hja, Finset.mem_univ j⟩
      have hge : 0 ≤ Bmat M a j * α j := by
        have hsplit := Finset.add_sum_erase (Finset.univ.erase a) (fun r => Bmat M a r * α r) hmem
        have hrest : ∑ r ∈ (Finset.univ.erase a).erase j, Bmat M a r * α r ≤ 0 :=
          Finset.sum_nonpos fun r hr => hterm_nonpos r (Finset.mem_erase.mp hr).2
        linarith
      linarith [hterm_nonpos j hmem]
    exact simple_comm_of_Bmat_mul_posRoot_zero S ht hzero

/-- Speyer Proposition 1(3): for `a` final in `O` and any reflection `t`, `0 ≤ ω_O(e_a, α_t)`. -/
lemma omegaForm_final_nonneg {O : ι → ι → Bool} {a : ι} (ha : IsFinal M O a)
    {t : W} (ht : S.IsReflection t) :
    0 ≤ omegaForm M O (stdBasis a) (posRoot S ht) := by
  set α := posRoot S ht
  have hα : IsPosRoot S α := posRoot_isPosRoot S ht
  rw [omegaForm_stdBasis_left, ← Finset.add_sum_erase _ _ (Finset.mem_univ a),
    omegaMat_diag, zero_mul, zero_add]
  refine Finset.sum_nonneg fun j hj => ?_
  rw [omegaMat_final ha j (Finset.mem_erase.mp hj).1.symm]
  have h1 := Bmat_nonpos_of_ne M (Finset.mem_erase.mp hj).1.symm
  have h2 := hα.2.1 j
  nlinarith

/-- `O`-admissible sequences of vertices. -/
def IsAdmissible (M : CoxeterMatrix ι) (O : ι → ι → Bool) : List ι → Prop
  | [] => True
  | a :: xs => IsInitial M O a ∧ IsAdmissible M (flipOrient O a) xs

/-- Orientation obtained after flipping every vertex in `xs` in order. -/
def orientAfter (O : ι → ι → Bool) : List ι → (ι → ι → Bool)
  | [] => O
  | a :: xs => orientAfter (flipOrient O a) xs

omit [Fintype ι] in
lemma isOrient_orientAfter {O : ι → ι → Bool} (hO : IsOrient M O) (xs : List ι) :
    IsOrient M (orientAfter O xs) := by
  induction xs generalizing O with
  | nil => exact hO
  | cons a xs ih => exact ih (isOrient_flipOrient hO a)

omit [Fintype ι] in
lemma orientAfter_append (O : ι → ι → Bool) (xs ys : List ι) :
    orientAfter O (xs ++ ys) = orientAfter (orientAfter O xs) ys := by
  induction xs generalizing O with
  | nil => rfl
  | cons a xs ih => exact ih (flipOrient O a)

omit [Fintype ι] in
lemma orientAfter_flipOrient_comm (O : ι → ι → Bool) (a : ι) (xs : List ι) :
    orientAfter (flipOrient O a) xs = flipOrient (orientAfter O xs) a := by
  induction xs generalizing O with
  | nil => rfl
  | cons b xs ih =>
    dsimp [orientAfter]
    rw [flipOrient_comm, ih (flipOrient O b)]

omit [Fintype ι] in
lemma isAdmissible_append_iff {O : ι → ι → Bool} (xs ys : List ι) :
    IsAdmissible M O (xs ++ ys) ↔ IsAdmissible M O xs ∧ IsAdmissible M (orientAfter O xs) ys := by
  induction xs generalizing O with
  | nil => simp [IsAdmissible, orientAfter]
  | cons a xs ih =>
    dsimp [IsAdmissible, orientAfter]
    rw [ih (O := flipOrient O a), and_assoc]

omit [Fintype ι] in
lemma isAdmissible_flipOrient_of_nonadj {O : ι → ι → Bool} {a : ι} {xs : List ι}
    (hnonadj : ∀ y ∈ xs, y ≠ a ∧ ¬ CoxAdj M a y) :
    IsAdmissible M (flipOrient O a) xs ↔ IsAdmissible M O xs := by
  induction xs generalizing O with
  | nil => simp [IsAdmissible]
  | cons b xs ih =>
    have hb := hnonadj b (by simp)
    have hxs : ∀ y ∈ xs, y ≠ a ∧ ¬ CoxAdj M a y := fun y hy => hnonadj y (by simp [hy])
    have hinit : IsInitial M (flipOrient O a) b ↔ IsInitial M O b := by
      refine forall_congr' fun y => imp_congr_right fun hby => ?_
      have hya : y ≠ a := fun h => hb.2 (by subst h; exact coxAdj_symm hby)
      simp [flipOrient, hb.1, hya]
    dsimp [IsAdmissible]
    rw [hinit, flipOrient_comm, ih hxs]

omit [Fintype ι] in
/-- Along any `O`-admissible sequence, occurrences of adjacent vertices alternate! -/
lemma admissible_adj_count {O : ι → ι → Bool} (hO : IsOrient M O) {xs : List ι}
    (hadm : IsAdmissible M O xs) {a b : ι} (hab : CoxAdj M a b) :
    (O a b = true → xs.count b ≤ xs.count a ∧ xs.count a ≤ xs.count b + 1) ∧
    (O a b = false → xs.count a ≤ xs.count b ∧ xs.count b ≤ xs.count a + 1) := by
  induction xs generalizing O with
  | nil => simp
  | cons x rest ih =>
    rcases hadm with ⟨hx_init, hrest⟩
    have hO' := isOrient_flipOrient hO x
    obtain ⟨ihT, ihF⟩ := ih hO' hrest
    by_cases hxa : x = a
    · subst hxa
      have hOab : O x b = true := hx_init b hab
      have hO'ab : flipOrient O x x b = false := by simp [flipOrient, hOab, hab.1.symm]
      obtain ⟨h1, h2⟩ := ihF hO'ab
      refine ⟨fun _ => ?_, fun hf => by { rw [hOab] at hf; cases hf }⟩
      simp [List.count_cons, hab.1]; omega
    · by_cases hxb : x = b
      · subst hxb
        have hOba : O x a = true := hx_init a (coxAdj_symm hab)
        have hOab : O a x = false := by
          have := hO x a (coxAdj_symm hab)
          rw [hOba] at this; exact this
        have hO'ab : flipOrient O x a x = true := by simp [flipOrient, hOab, hab.1]
        obtain ⟨h1, h2⟩ := ihT hO'ab
        refine ⟨fun ht => by { rw [hOab] at ht; cases ht }, fun _ => ?_⟩
        simp [List.count_cons, hab.1.symm]; omega
      · have hO'ab : flipOrient O x a b = O a b := by
          dsimp [flipOrient]
          simp [Ne.symm hxa, Ne.symm hxb]
        have hca : (x :: rest).count a = rest.count a := by
          simp [List.count_cons, hxa]
        have hcb : (x :: rest).count b = rest.count b := by
          simp [List.count_cons, hxb]
        rw [hca, hcb]
        exact ⟨fun ht => ihT (hO'ab.trans ht), fun hf => ihF (hO'ab.trans hf)⟩

omit [Fintype ι] in
/-- Speyer Proposition 2.2: if `u, v` are `O`-admissible and `u.count x ≤ v.count x` for all `x`,
then `v` has the same `wordProd` and length as `u ++ tail` for some `tail`. -/
lemma admissible_prefix_of_count_le {O : ι → ι → Bool} (hO : IsOrient M O)
    {u v : List ι} (hu : IsAdmissible M O u) (hv : IsAdmissible M O v)
    (hcnt : ∀ x : ι, u.count x ≤ v.count x) :
    ∃ tail : List ι, (u ++ tail).length = v.length ∧ S.wordProd (u ++ tail) = S.wordProd v := by
  induction u generalizing O v with
  | nil => exact ⟨v, by simp, by simp⟩
  | cons a us ih =>
    rcases hu with ⟨ha_init, hus⟩
    have ha_in_v : a ∈ v := by
      have hpos : 0 < v.count a := by
        have := hcnt a
        simp at this
        omega
      exact List.count_pos_iff.mp hpos
    have hsplit : ∃ v₁ v₂ : List ι, v = v₁ ++ a :: v₂ ∧ a ∉ v₁ := by
      clear ih hv hcnt hus ha_init hO
      induction v with
      | nil => simp at ha_in_v
      | cons y ys ihy =>
        by_cases hya : y = a
        · subst hya; exact ⟨[], ys, rfl, by simp⟩
        · have ha_ys : a ∈ ys := by simpa [Ne.symm hya] using ha_in_v
          obtain ⟨v₁, v₂, rfl, hna⟩ := ihy ha_ys
          exact ⟨y :: v₁, v₂, rfl, by simp [Ne.symm hya, hna]⟩
    obtain ⟨v₁, v₂, rfl, ha_nv₁⟩ := hsplit
    have hv₁_adm : IsAdmissible M O v₁ := ((isAdmissible_append_iff v₁ (a :: v₂)).mp hv).1
    have hv₂_adm : IsAdmissible M (orientAfter O (v₁ ++ [a])) v₂ := by
      have h1 := ((isAdmissible_append_iff v₁ (a :: v₂)).mp hv).2
      have h2 : IsAdmissible M (flipOrient (orientAfter O v₁) a) v₂ := h1.2
      rwa [orientAfter_append, orientAfter, orientAfter]
    have hv₁_nonadj : ∀ w ∈ v₁, w ≠ a ∧ ¬ CoxAdj M a w := by
      intro w hw
      have hwa : w ≠ a := fun h => ha_nv₁ (h ▸ hw)
      refine ⟨hwa, fun hadj => ?_⟩
      have h1 := (admissible_adj_count hO hv₁_adm hadj).1 (ha_init w hadj)
      have hca : v₁.count a = 0 := List.count_eq_zero.mpr ha_nv₁
      have hcw : 0 < v₁.count w := List.count_pos_iff.mpr hw
      omega
    have hv₁_M2 : ∀ w ∈ v₁, M a w = 2 := by
      intro w hw
      obtain ⟨hwa, hna⟩ := hv₁_nonadj w hw
      by_contra h2; exact hna ⟨hwa.symm, h2⟩
    have hv'_adm : IsAdmissible M (flipOrient O a) (v₁ ++ v₂) := by
      rw [isAdmissible_append_iff]
      refine ⟨(isAdmissible_flipOrient_of_nonadj hv₁_nonadj).mpr hv₁_adm, ?_⟩
      rw [orientAfter_flipOrient_comm]
      have : orientAfter O (v₁ ++ [a]) = flipOrient (orientAfter O v₁) a := by
        rw [orientAfter_append]; rfl
      rwa [← this]
    have hcnt' : ∀ x : ι, us.count x ≤ (v₁ ++ v₂).count x := by
      intro x
      have hx := hcnt x
      simp only [List.count_append, List.count_cons] at hx ⊢
      by_cases hxa : x = a <;> simp [hxa] at hx ⊢ <;> omega
    obtain ⟨tail, hlen, hprod⟩ := ih (isOrient_flipOrient hO a) hus hv'_adm hcnt'
    refine ⟨tail, ?_, ?_⟩
    · simp only [List.cons_append, List.length_cons, List.length_append] at hlen ⊢; omega
    · simp only [List.cons_append, S.wordProd_cons, hprod, S.wordProd_append]
      rw [← mul_assoc, simple_comm_wordProd S hv₁_M2, mul_assoc]

/-- Speyer Lemma 3.2: for an `O`-admissible reduced word `xs`, the inversions satisfy
`ω_O(α_{t_p}, α_{t_q}) ≤ 0` for `p < q`, with equality implying `t_p * t_q = t_q * t_p`. -/
lemma speyer_order {O : ι → ι → Bool} (hO : IsOrient M O) {xs : List ι}
    (hadm : IsAdmissible M O xs) (hred : S.IsReduced xs)
    {p q : ℕ} (hpq : p < q) (hq : q < xs.length) :
    let ht_p := S.isReflection_of_mem_leftInvSeq xs
      (List.getElem_mem (by simpa using (lt_trans hpq hq) : p < (S.leftInvSeq xs).length))
    let ht_q := S.isReflection_of_mem_leftInvSeq xs
      (List.getElem_mem (by simpa using hq : q < (S.leftInvSeq xs).length))
    omegaForm M O (posRoot S ht_p) (posRoot S ht_q) ≤ 0 ∧
    (omegaForm M O (posRoot S ht_p) (posRoot S ht_q) = 0 →
      (S.leftInvSeq xs)[p]'(by simpa using (lt_trans hpq hq)) *
      (S.leftInvSeq xs)[q]'(by simpa using hq) =
      (S.leftInvSeq xs)[q]'(by simpa using hq) *
      (S.leftInvSeq xs)[p]'(by simpa using (lt_trans hpq hq))) := by
  induction xs generalizing O p q with
  | nil => simp at hq
  | cons a rest ih =>
    rcases hadm with ⟨ha_init, hrest_adm⟩
    have hrest_red : S.IsReduced rest := by
      have := hred.drop 1; simpa using this
    rcases p with _ | p'
    · intro ht_0 ht_q
      have h0_eq : (S.leftInvSeq (a :: rest))[0]'(by simp) = S.simple a := rfl
      have hpr0 : posRoot S ht_0 = stdBasis a := by
        rw [posRoot_getElem_leftInvSeq S hred (by omega)]; simp
      rw [hpr0]
      obtain ⟨hle, hcomm⟩ := omegaForm_initial_le_zero S ha_init ht_q
      exact ⟨hle, fun h0 => by rw [h0_eq]; exact hcomm h0⟩
    · rcases q with _ | q'
      · omega
      · intro ht_p ht_q
        have hp'q' : p' < q' := by omega
        have hq' : q' < rest.length := by simpa using hq
        have hp' : p' < rest.length := lt_trans hp'q' hq'
        have hu_p_ref := S.isReflection_of_mem_leftInvSeq rest
          (List.getElem_mem (by simpa using hp' : p' < (S.leftInvSeq rest).length))
        have hu_q_ref := S.isReflection_of_mem_leftInvSeq rest
          (List.getElem_mem (by simpa using hq' : q' < (S.leftInvSeq rest).length))
        have htp_eq : (S.leftInvSeq (a :: rest))[p' + 1]'(by simpa using (lt_trans hpq hq)) =
            S.simple a * (S.leftInvSeq rest)[p']'(by simpa using hp') * (S.simple a)⁻¹ := by
          simp [CoxeterSystem.leftInvSeq, MulAut.conj_apply]
        have htq_eq : (S.leftInvSeq (a :: rest))[q' + 1]'(by simpa using hq) =
            S.simple a * (S.leftInvSeq rest)[q']'(by simpa using hq') * (S.simple a)⁻¹ := by
          simp [CoxeterSystem.leftInvSeq, MulAut.conj_apply]
        have hpr_p : posRoot S ht_p = reflLin M a (posRoot S hu_p_ref) := by
          rw [posRoot_getElem_leftInvSeq S hred (lt_trans hpq hq),
            posRoot_getElem_leftInvSeq S hrest_red hp']
          simp only [List.take_succ_cons, List.getElem_cons_succ, S.wordProd_cons,
            map_mul, Module.End.mul_apply, titsRep_simple]
        have hpr_q : posRoot S ht_q = reflLin M a (posRoot S hu_q_ref) := by
          rw [posRoot_getElem_leftInvSeq S hred hq,
            posRoot_getElem_leftInvSeq S hrest_red hq']
          simp only [List.take_succ_cons, List.getElem_cons_succ, S.wordProd_cons,
            map_mul, Module.End.mul_apply, titsRep_simple]
        have homega_eq : omegaForm M O (posRoot S ht_p) (posRoot S ht_q) =
            omegaForm M (flipOrient O a) (posRoot S hu_p_ref) (posRoot S hu_q_ref) := by
          have hinv : ∀ v : ι → ℝ, reflLin M a (reflLin M a v) = v := fun v => by
            rw [← titsRep_simple S a, ← Module.End.mul_apply, ← map_mul, S.simple_mul_simple_self,
              map_one, Module.End.one_apply]
          rw [← omegaForm_flipOrient hO ha_init (posRoot S ht_p) (posRoot S ht_q),
            hpr_p, hpr_q, hinv, hinv]
        rw [homega_eq]
        obtain ⟨hle, hcomm⟩ := ih (isOrient_flipOrient hO a) hrest_adm hrest_red hp'q' hq'
        refine ⟨hle, fun h0 => ?_⟩
        have huc := hcomm h0
        rw [htp_eq, htq_eq]
        calc S.simple a * (S.leftInvSeq rest)[p']'(by simpa using hp') * (S.simple a)⁻¹ *
              (S.simple a * (S.leftInvSeq rest)[q']'(by simpa using hq') * (S.simple a)⁻¹)
            = S.simple a * ((S.leftInvSeq rest)[p']'(by simpa using hp') *
              (S.leftInvSeq rest)[q']'(by simpa using hq')) * (S.simple a)⁻¹ := by group
          _ = S.simple a * ((S.leftInvSeq rest)[q']'(by simpa using hq') *
              (S.leftInvSeq rest)[p']'(by simpa using hp')) * (S.simple a)⁻¹ := by rw [huc]
          _ = _ := by group

/-- Demazure (0-Hecke) step: `π_i w = w` if `s_i` is a left descent of `w`, else `s_i * w`. -/
noncomputable def demazureStep (i : ι) (w : W) : W :=
  if S.IsLeftDescent w i then w else S.simple i * w

/-- Demazure product of a word `xs`. -/
noncomputable def demazureProd : List ι → W
  | [] => 1
  | i :: xs => demazureStep S i (demazureProd xs)

lemma demazureProd_of_isReduced {xs : List ι} (hred : S.IsReduced xs) :
    demazureProd S xs = S.wordProd xs := by
  induction xs with
  | nil => simp [demazureProd]
  | cons a rest ih =>
    have hrest : S.IsReduced rest := by have := hred.drop 1; simpa using this
    dsimp [demazureProd, demazureStep]
    rw [ih hrest]
    have hnot : ¬ S.IsLeftDescent (S.wordProd rest) a := by
      rw [S.isLeftDescent_iff]
      have h1 : S.length (S.simple a * S.wordProd rest) = rest.length + 1 := by
        rw [← S.wordProd_cons]; exact hred.eq
      rw [h1, hrest.eq]; omega
    rw [if_neg hnot, S.wordProd_cons]

/-- Speyer Proposition 3.1: any minimal-length `O`-admissible sequence with Demazure product `w`
is reduced and has `S.wordProd xs = w`. -/
lemma min_admissible_isReduced :
    ∀ (N : ℕ) (O : ι → ι → Bool) (xs : List ι),
      IsOrient M O → IsAdmissible M O xs → xs.length = N →
      (∀ ys : List ι, IsAdmissible M O ys → demazureProd S ys = demazureProd S xs → N ≤ ys.length) →
      S.IsReduced xs ∧ S.wordProd xs = demazureProd S xs := by
  intro N
  induction N with
  | zero =>
    intro O xs _ _ hlen _
    have : xs = [] := List.eq_nil_of_length_eq_zero hlen
    subst this; exact ⟨by simp [CoxeterSystem.IsReduced], by simp [demazureProd]⟩
  | succ n ih =>
    intro O xs hO hadm hlen hmin
    cases xs with
    | nil => simp at hlen
    | cons a rest =>
      have hrest_len : rest.length = n := by simpa using hlen
      rcases hadm with ⟨ha_init, hrest_adm⟩
      have hrest_min : ∀ ys : List ι, IsAdmissible M (flipOrient O a) ys →
          demazureProd S ys = demazureProd S rest → n ≤ ys.length := by
        intro ys hys hdp
        have hadm_ay : IsAdmissible M O (a :: ys) := ⟨ha_init, hys⟩
        have hdp_ay : demazureProd S (a :: ys) = demazureProd S (a :: rest) := by
          dsimp [demazureProd]; rw [hdp]
        have hle := hmin (a :: ys) hadm_ay hdp_ay
        simpa using hle
      obtain ⟨hrest_red, hrest_prod⟩ := ih (flipOrient O a) rest (isOrient_flipOrient hO a)
        hrest_adm hrest_len hrest_min
      by_cases hld : S.IsLeftDescent (S.wordProd rest) a
      · exfalso
        have hw_eq : demazureProd S (a :: rest) = S.wordProd rest := by
          dsimp [demazureProd, demazureStep]
          rw [← hrest_prod, if_pos hld]
        have hmem_lis : S.simple a ∈ S.leftInvSeq rest :=
          (mem_leftInvSeq_iff_isLeftInversion S hrest_red).mpr
            ((S.isLeftInversion_simple_iff_isLeftDescent _ _).mpr hld)
        obtain ⟨k, hk_lis, hk_eq⟩ := List.getElem_of_mem hmem_lis
        have hk : k < rest.length := by simpa using hk_lis
        set p₁ := rest.take k
        set b := rest[k]'hk
        set p₂ := rest.drop (k + 1)
        have hrest_split : rest = p₁ ++ b :: p₂ := by
          have h1 : rest = rest.take k ++ rest.drop k := (List.take_append_drop k rest).symm
          rw [h1, List.drop_eq_getElem_cons hk]
        have hcomm_u : ∀ j : ℕ, (hj : j < rest.length) → k < j →
            (S.leftInvSeq rest)[k]'(by simpa using hk) * (S.leftInvSeq rest)[j]'(by simpa using hj) =
            (S.leftInvSeq rest)[j]'(by simpa using hj) * (S.leftInvSeq rest)[k]'(by simpa using hk) := by
          intro j hj hkj
          obtain ⟨hle, hcomm⟩ := speyer_order S (isOrient_flipOrient hO a) hrest_adm hrest_red hkj hj
          have hpr_k : posRoot S (S.isReflection_of_mem_leftInvSeq rest
              (List.getElem_mem (by simpa using hk : k < (S.leftInvSeq rest).length))) = stdBasis a := by
            have h1 := S.isReflection_of_mem_leftInvSeq rest
              (List.getElem_mem (by simpa using hk : k < (S.leftInvSeq rest).length))
            apply posRoot_eq_of_formula S h1 (isPosRoot_stdBasis S a)
            intro v; rw [hk_eq, titsRep_simple, reflLin_apply]
          have hge := omegaForm_final_nonneg S (isFinal_flipOrient_of_isInitial ha_init)
            (S.isReflection_of_mem_leftInvSeq rest
              (List.getElem_mem (by simpa using hj : j < (S.leftInvSeq rest).length)))
          rw [hpr_k] at hle hcomm
          exact hcomm (by linarith)
        -- Deduce `S.simple b` commutes with every `S.simple (p₂[r])` by strong induction on `r`
        have hcomm_p₂ : ∀ r : ℕ, (hr : r < p₂.length) →
            S.simple b * S.simple (p₂[r]'hr) = S.simple (p₂[r]'hr) * S.simple b := by
          intro r
          induction r using Nat.strong_induction_on with
          | h r ihr =>
            intro hr
            have hj : k + 1 + r < rest.length := by
              have : p₂.length = rest.length - (k + 1) := List.length_drop
              omega
            have hget_j : rest[k + 1 + r]'hj = p₂[r]'hr := by simp [p₂]
            have htake_j : rest.take (k + 1 + r) = p₁ ++ b :: p₂.take r := by
              have hlen_p1 : p₁.length = k := List.length_take_of_le (by omega)
              conv_lhs => rw [hrest_split]
              rw [List.take_append, hlen_p1]
              have : k + 1 + r - k = r + 1 := by omega
              rw [this, List.take_of_length_le (by omega), List.take_succ_cons]
            have huk : (S.leftInvSeq rest)[k]'(by simpa using hk) =
                S.wordProd p₁ * S.simple b * (S.wordProd p₁)⁻¹ := by
              rw [S.getElem_leftInvSeq rest k hk]
            have huj : (S.leftInvSeq rest)[k + 1 + r]'(by simpa using hj) =
                S.wordProd p₁ * (S.simple b * S.wordProd (p₂.take r)) * S.simple (p₂[r]'hr) *
                  (S.wordProd p₁ * (S.simple b * S.wordProd (p₂.take r)))⁻¹ := by
              rw [S.getElem_leftInvSeq rest (k + 1 + r) hj, htake_j, hget_j,
                S.wordProd_append, S.wordProd_cons, mul_assoc]
            have hcomm_kj := hcomm_u (k + 1 + r) hj (by omega)
            rw [huk, huj] at hcomm_kj
            set q := S.wordProd (p₂.take r)
            have hbq : S.simple b * q = q * S.simple b := by
              have hq_letters : ∀ y ∈ p₂.take r, S.simple b * S.simple y = S.simple y * S.simple b := by
                intro y hy
                obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hy
                have hm_lt : m < r := by
                  have := List.length_take_of_le (le_of_lt hr); omega
                have hm_p2 : m < p₂.length := lt_trans hm_lt hr
                have : (p₂.take r)[m]'hm = p₂[m]'hm_p2 := List.getElem_take
                rw [this]; exact ihr m hm_lt hm_p2
              have hgen : ∀ L : List ι, (∀ y ∈ L, S.simple b * S.simple y = S.simple y * S.simple b) →
                  S.simple b * S.wordProd L = S.wordProd L * S.simple b := by
                intro L hL
                induction L with
                | nil => simp
                | cons y ys ihy =>
                  rw [S.wordProd_cons, ← mul_assoc, hL y (by simp), mul_assoc,
                    ihy (fun z hz => hL z (by simp [hz])), ← mul_assoc]
              exact hgen _ hq_letters
            have h1 : S.simple b * (S.simple b * q * S.simple (p₂[r]'hr) * (S.simple b * q)⁻¹) =
                (S.simple b * q * S.simple (p₂[r]'hr) * (S.simple b * q)⁻¹) * S.simple b := by
              have := congrArg (fun x => (S.wordProd p₁)⁻¹ * x * S.wordProd p₁) hcomm_kj
              simpa [mul_assoc, mul_inv_rev] using this
            have h2 : S.simple b * (q * S.simple (p₂[r]'hr) * q⁻¹) =
                (q * S.simple (p₂[r]'hr) * q⁻¹) * S.simple b := by
              have hsb_inv : (S.simple b)⁻¹ = S.simple b := S.inv_simple b
              have hstep := congrArg (fun x => S.simple b * x * S.simple b) h1
              simp only [mul_inv_rev, hsb_inv] at hstep
              have hl : S.simple b * (S.simple b * (S.simple b * q * S.simple (p₂[r]'hr) *
                  (q⁻¹ * S.simple b))) * S.simple b =
                  S.simple b * (q * S.simple (p₂[r]'hr) * q⁻¹) := by
                have hs := S.simple_mul_simple_self b
                calc S.simple b * (S.simple b * (S.simple b * q * S.simple (p₂[r]'hr) *
                      (q⁻¹ * S.simple b))) * S.simple b
                    = (S.simple b * S.simple b) * (S.simple b * q * S.simple (p₂[r]'hr) * q⁻¹) *
                      (S.simple b * S.simple b) := by group
                  _ = S.simple b * (q * S.simple (p₂[r]'hr) * q⁻¹) := by rw [hs]; group
              have hr' : S.simple b * (S.simple b * q * S.simple (p₂[r]'hr) *
                  (q⁻¹ * S.simple b) * S.simple b) * S.simple b =
                  (q * S.simple (p₂[r]'hr) * q⁻¹) * S.simple b := by
                have hs := S.simple_mul_simple_self b
                calc S.simple b * (S.simple b * q * S.simple (p₂[r]'hr) *
                      (q⁻¹ * S.simple b) * S.simple b) * S.simple b
                    = (S.simple b * S.simple b) * (q * S.simple (p₂[r]'hr) * q⁻¹) *
                      (S.simple b * S.simple b) * S.simple b := by group
                  _ = (q * S.simple (p₂[r]'hr) * q⁻¹) * S.simple b := by rw [hs]; group
              rw [hl, hr'] at hstep; exact hstep
            have hbq_inv : S.simple b * q⁻¹ = q⁻¹ * S.simple b := by
              have := congrArg (fun x => q⁻¹ * x * q⁻¹) hbq
              simpa [mul_assoc] using this.symm
            have h3 := congrArg (fun x => q⁻¹ * x * q) h2
            calc S.simple b * S.simple (p₂[r]'hr)
                = q⁻¹ * (q * S.simple b) * S.simple (p₂[r]'hr) * (q⁻¹ * q) := by group
              _ = q⁻¹ * (S.simple b * q) * S.simple (p₂[r]'hr) * (q⁻¹ * q) := by rw [hbq]
              _ = q⁻¹ * (S.simple b * (q * S.simple (p₂[r]'hr) * q⁻¹)) * q := by group
              _ = q⁻¹ * ((q * S.simple (p₂[r]'hr) * q⁻¹) * S.simple b) * q := by rw [h2]
              _ = S.simple (p₂[r]'hr) * (q⁻¹ * S.simple b) * q := by group
              _ = S.simple (p₂[r]'hr) * (S.simple b * q⁻¹) * q := by rw [hbq_inv]
              _ = S.simple (p₂[r]'hr) * S.simple b := by group
        have hb_np2 : b ∉ p₂ := by
          intro hb_in
          have hsplit2 : ∃ q₁ q₂ : List ι, p₂ = q₁ ++ b :: q₂ ∧ b ∉ q₁ := by
            suffices ∀ L : List ι, b ∈ L → ∃ q₁ q₂ : List ι, L = q₁ ++ b :: q₂ ∧ b ∉ q₁ from this p₂ hb_in
            intro L hL
            induction L with
            | nil => simp at hL
            | cons y ys ihy =>
              by_cases hyb : y = b
              · subst hyb; exact ⟨[], ys, rfl, by simp⟩
              · obtain ⟨q₁, q₂, rfl, hnb⟩ := ihy (by simpa [Ne.symm hyb] using hL)
                exact ⟨y :: q₁, q₂, rfl, by simp [Ne.symm hyb, hnb]⟩
          obtain ⟨q₁, q₂, hp₂_eq, hb_nq1⟩ := hsplit2
          have hq1_M2 : ∀ y ∈ q₁, M b y = 2 := by
            intro y hy
            have hy_p2 : y ∈ p₂ := by rw [hp₂_eq]; exact List.mem_append_left _ hy
            obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hy_p2
            exact eq_two_of_simple_comm S (fun h => hb_nq1 (h ▸ hy)) (hcomm_p₂ r hr)
          have hprod_short : S.wordProd (p₁ ++ q₁ ++ q₂) = S.wordProd rest := by
            rw [hrest_split, hp₂_eq]
            simp only [S.wordProd_append, S.wordProd_cons, mul_assoc]
            rw [← mul_assoc (S.simple b) (S.wordProd q₁), simple_comm_wordProd S hq1_M2,
              mul_assoc, ← mul_assoc (S.simple b) (S.simple b), S.simple_mul_simple_self, one_mul]
          have hle : S.length (S.wordProd rest) ≤ (p₁ ++ q₁ ++ q₂).length := by
            rw [← hprod_short]; exact S.length_wordProd_le _
          rw [hrest_red.eq, hrest_split, hp₂_eq] at hle
          simp only [List.length_append, List.length_cons] at hle
          omega
        have hp2_nonadj : ∀ y ∈ p₂, y ≠ b ∧ ¬ CoxAdj M b y := by
          intro y hy
          have hyb : y ≠ b := fun h => hb_np2 (h ▸ hy)
          obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hy
          have hM2 := eq_two_of_simple_comm S hyb.symm (hcomm_p₂ r hr)
          exact ⟨hyb, fun hadj => hadj.2 hM2⟩
        have hshort_adm : IsAdmissible M O (a :: (p₁ ++ p₂)) := by
          refine ⟨ha_init, ?_⟩
          rw [isAdmissible_append_iff]
          rw [hrest_split, isAdmissible_append_iff] at hrest_adm
          refine ⟨hrest_adm.1, ?_⟩
          exact (isAdmissible_flipOrient_of_nonadj hp2_nonadj).mp hrest_adm.2.2
        have hshort_prod : S.wordProd (a :: (p₁ ++ p₂)) = S.wordProd rest := by
          have hsa_eq : S.simple a = S.wordProd p₁ * S.simple b * (S.wordProd p₁)⁻¹ := by
            rw [← hk_eq, S.getElem_leftInvSeq rest k hk]
          rw [S.wordProd_cons, hsa_eq, S.wordProd_append, hrest_split, S.wordProd_append, S.wordProd_cons]
          group
        have hshort_len : (a :: (p₁ ++ p₂)).length = rest.length := by
          have : rest.length = p₁.length + 1 + p₂.length := by
            conv_lhs => rw [hrest_split]
            simp; omega
          simp; omega
        have hshort_red : S.IsReduced (a :: (p₁ ++ p₂)) := by
          unfold CoxeterSystem.IsReduced
          rw [hshort_prod, hshort_len, hrest_red.eq]
        have hshort_dp : demazureProd S (a :: (p₁ ++ p₂)) = demazureProd S (a :: rest) := by
          rw [demazureProd_of_isReduced S hshort_red, hshort_prod, hw_eq]
        have hle := hmin (a :: (p₁ ++ p₂)) hshort_adm hshort_dp
        omega
      · have hdp_eq : demazureProd S (a :: rest) = S.wordProd (a :: rest) := by
          dsimp [demazureProd, demazureStep]
          rw [← hrest_prod, if_neg hld, S.wordProd_cons]
        have hred_a : S.IsReduced (a :: rest) := by
          unfold CoxeterSystem.IsReduced
          rw [S.wordProd_cons, (S.not_isLeftDescent_iff).mp hld, hrest_red.eq]
          simp
        exact ⟨hred_a, hdp_eq.symm⟩

/-- Orientation induced by a `Nodup` covering word: `i → j` iff `i` precedes `j` in `word`. -/
def orientOfWord (word : List ι) : ι → ι → Bool :=
  fun i j => decide (word.idxOf i < word.idxOf j)

omit [Fintype ι] in
lemma isOrient_orientOfWord {word : List ι} (hcov : ∀ i, i ∈ word) :
    IsOrient M (orientOfWord word) := by
  intro i j hij
  unfold orientOfWord
  have hne : word.idxOf i ≠ word.idxOf j := fun h => hij.1 ((List.idxOf_inj (hcov i)).mp h)
  by_cases hlt : word.idxOf i < word.idxOf j
  · have hnot : ¬ word.idxOf j < word.idxOf i := by omega
    simp [hlt, hnot]
  · have hlt2 : word.idxOf j < word.idxOf i := by omega
    simp [hlt, hlt2]

omit [Fintype ι] in
lemma orientOfWord_admissible_and_after {word : List ι} (hnd : word.Nodup) (hcov : ∀ i, i ∈ word) :
    IsAdmissible M (orientOfWord word) word ∧ orientAfter (orientOfWord word) word = orientOfWord word := by
  have hstep : ∀ r ≤ word.length,
      IsAdmissible M (orientOfWord word) (word.take r) ∧
      ∀ i j, orientAfter (orientOfWord word) (word.take r) i j =
        if (word.idxOf i < r) ≠ (word.idxOf j < r)
        then !(orientOfWord word i j) else orientOfWord word i j := by
    intro r hr
    induction r with
    | zero => simp [IsAdmissible, orientAfter]
    | succ r ih =>
      obtain ⟨hadm_r, hO_r⟩ := ih (by omega)
      have hr_lt : r < word.length := by omega
      set a := word[r]'hr_lt
      have hidx_a : word.idxOf a = r := List.Nodup.idxOf_getElem hnd r hr_lt
      have htake_succ : word.take (r + 1) = word.take r ++ [a] := List.take_succ_eq_append_getElem hr_lt
      have ha_init : IsInitial M (orientAfter (orientOfWord word) (word.take r)) a := by
        intro y hay
        rw [hO_r a y, hidx_a]
        have hne : word.idxOf y ≠ r := fun h =>
          hay.1 (by rw [← hidx_a] at h; exact ((List.idxOf_inj (hcov y)).mp h).symm)
        unfold orientOfWord
        rw [hidx_a]
        by_cases hylt : word.idxOf y < r
        · have hnot : ¬ r < word.idxOf y := by omega
          simp [hylt, hnot]
        · have hgt : r < word.idxOf y := by omega
          simp [hylt, hgt]
      constructor
      · rw [htake_succ, isAdmissible_append_iff]
        exact ⟨hadm_r, ha_init, trivial⟩
      · intro i j
        rw [htake_succ, orientAfter_append]
        dsimp [orientAfter, flipOrient]
        rw [hO_r i j]
        have hi_eq : i = a ↔ word.idxOf i = r := by
          constructor
          · rintro rfl; exact hidx_a
          · intro h; rw [← hidx_a] at h; exact (List.idxOf_inj (hcov i)).mp h
        have hj_eq : j = a ↔ word.idxOf j = r := by
          constructor
          · rintro rfl; exact hidx_a
          · intro h; rw [← hidx_a] at h; exact (List.idxOf_inj (hcov j)).mp h
        by_cases hi : word.idxOf i = r <;> by_cases hj : word.idxOf j = r
        · have hia := hi_eq.mpr hi
          have hja := hj_eq.mpr hj
          simp [hia, hja, hidx_a]
        · have hia := hi_eq.mpr hi
          have hja : j ≠ a := fun h => hj (hj_eq.mp h)
          by_cases hlt : word.idxOf j < r
          · have hlt1 : word.idxOf j < r + 1 := by omega
            simp [hia, hja, hidx_a, hlt, hlt1]
          · have hnot1 : ¬ word.idxOf j < r + 1 := by omega
            simp [hia, hja, hidx_a, hlt, hnot1]
        · have hia : i ≠ a := fun h => hi (hi_eq.mp h)
          have hja := hj_eq.mpr hj
          by_cases hlt : word.idxOf i < r
          · have hlt1 : word.idxOf i < r + 1 := by omega
            simp [hia, hja, hidx_a, hlt, hlt1]
          · have hnot1 : ¬ word.idxOf i < r + 1 := by omega
            simp [hia, hja, hidx_a, hlt, hnot1]
        · have hia : i ≠ a := fun h => hi (hi_eq.mp h)
          have hja : j ≠ a := fun h => hj (hj_eq.mp h)
          have hi_iff : word.idxOf i < r + 1 ↔ word.idxOf i < r := by omega
          have hj_iff : word.idxOf j < r + 1 ↔ word.idxOf j < r := by omega
          simp [hia, hja, hi_iff, hj_iff]
  obtain ⟨hadm, hO⟩ := hstep word.length le_rfl
  rw [List.take_length] at hadm hO
  refine ⟨hadm, ?_⟩
  ext i j
  rw [hO i j]
  have hi := List.idxOf_lt_length_iff.mpr (hcov i)
  have hj := List.idxOf_lt_length_iff.mpr (hcov j)
  simp [hi, hj]

/-- In an infinite Coxeter group, no element has every generator as a left descent. -/
lemma exists_not_isLeftDescent_of_infinite [Infinite W] (w : W) :
    ∃ i : ι, ¬ S.IsLeftDescent w i := by
  by_contra hall
  push Not at hall
  obtain ⟨ω, hred, hprod⟩ := S.exists_isReduced w⁻¹
  have hsub : {v : ι → ℝ | IsPosRoot S v} ⊆
      (fun t => if ht : S.IsReflection t then posRoot S ht else 0) '' {t | t ∈ S.rightInvSeq ω} := by
    intro α hα
    obtain ⟨t, ht, hsign⟩ := refl_of_root S hα.1
    have hpr : posRoot S ht = α := by
      rcases hsign with h1 | h2
      · exact h1
      · exfalso
        have hp := (posRoot_isPosRoot S ht).2
        rw [h2] at hp
        exact not_isPos_of_isNeg hp hα.2
    have hneg_w : IsNeg (titsRep S w⁻¹ α) := by
      have hdecomp : α = ∑ i : ι, α i • stdBasis i := by
        ext k; simp [stdBasis, Pi.single_apply]
      have hneg_i : ∀ i : ι, IsNeg (titsRep S w⁻¹ (stdBasis i)) := fun i =>
        (titsRep_isNeg_iff_isRightDescent S w⁻¹ i).mpr (S.isRightDescent_inv_iff.mpr (hall i))
      have hsum_eq : -titsRep S w⁻¹ α = ∑ i : ι, α i • (-titsRep S w⁻¹ (stdBasis i)) := by
        conv_lhs => rw [hdecomp, map_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_neg]
      change IsPos (-titsRep S w⁻¹ α)
      rw [hsum_eq]
      constructor
      · intro k
        rw [Finset.sum_apply]
        exact Finset.sum_nonneg fun i _ => by
          simp only [Pi.smul_apply, smul_eq_mul]
          exact mul_nonneg (hα.2.1 i) ((hneg_i i).1 k)
      · have hex_pos : ∀ {v : ι → ℝ}, IsPos v → ∃ i₀ : ι, 0 < v i₀ := fun hv => by
          by_contra hno; push Not at hno
          exact hv.2 (funext fun i => le_antisymm (hno i) (hv.1 i))
        obtain ⟨i₀, hi₀⟩ := hex_pos hα.2
        obtain ⟨k₀, hk₀⟩ := hex_pos (hneg_i i₀)
        intro h0
        have hk0 : (∑ i : ι, α i • (-titsRep S w⁻¹ (stdBasis i))) k₀ = 0 := congrFun h0 k₀
        rw [Finset.sum_apply] at hk0
        have hpos_sum : 0 < ∑ i : ι, (α i • (-titsRep S w⁻¹ (stdBasis i))) k₀ :=
          Finset.sum_pos' (fun i _ => by
            simp only [Pi.smul_apply, smul_eq_mul]
            exact mul_nonneg (hα.2.1 i) ((hneg_i i).1 k₀))
            ⟨i₀, Finset.mem_univ _, by
              simp only [Pi.smul_apply, smul_eq_mul]
              exact mul_pos hi₀ hk₀⟩
        linarith
    have hinv : S.IsRightInversion w⁻¹ t := (isRightInversion_iff_isNeg S ht).mpr (hpr ▸ hneg_w)
    rw [hprod] at hinv
    have hmem : t ∈ S.rightInvSeq ω := (mem_rightInvSeq_iff_isRightInversion S hred).mpr hinv
    exact ⟨t, hmem, by simp [ht, hpr]⟩
  have hfin_pos : {v : ι → ℝ | IsPosRoot S v}.Finite :=
    ((List.finite_toSet (S.rightInvSeq ω)).image _).subset hsub
  have hfinW : Finite W := (finite_iff_posRoots_finite S).mpr hfin_pos
  exact not_finite W

/-- In a connected Coxeter graph, any two vertices are linked by a `CoxAdj` path of length `≤ card ι`. -/
lemma exists_adj_dist_le (hirr : IsIrreducible M) (z x : ι) :
    ∃ L : List ι, L.length ≤ Fintype.card ι ∧
      (∀ r : ℕ, (hr : r + 1 < L.length) → CoxAdj M (L[r]'(by omega)) (L[r + 1]'hr)) ∧
      (L = [] ∧ z = x ∨ ∃ hne : L ≠ [], L[0]'(List.length_pos_iff.mpr hne) = z ∧
        L[L.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr hne) Nat.one_pos) = x) := by
  classical
  let Reach : ℕ → Finset ι := fun d =>
    Nat.rec {z} (fun _ R => R ∪ Finset.univ.filter (fun y => ∃ u ∈ R, CoxAdj M u y)) d
  have hmono : ∀ d, Reach d ⊆ Reach (d + 1) := fun d => Finset.subset_union_left
  have hz_mem : ∀ d, z ∈ Reach d := fun d => by
    induction d with
    | zero => simp [Reach]
    | succ d ih => exact hmono d ih
  have hstep_full : ∀ d, Reach d = Reach (d + 1) → Reach d = Finset.univ := by
    intro d heq
    by_contra hne
    set A : Set ι := {y : ι | y ∈ Reach d}
    have hne_set : A ≠ Set.univ := fun h =>
      hne (Finset.eq_univ_iff_forall.mpr fun y => by
        have hy : y ∈ A := by rw [h]; trivial
        exact hy)
    have hnonempty : A.Nonempty := ⟨z, hz_mem d⟩
    obtain ⟨u, hu, y, hy, hM⟩ := hirr A hnonempty hne_set
    have huy : u ≠ y := fun h => hy (h ▸ hu)
    have hy_in : y ∈ Reach (d + 1) :=
      Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, hu, huy, hM⟩)
    rw [← heq] at hy_in
    exact hy hy_in
  have hcard_grow : ∀ d, Reach d = Finset.univ ∨ d + 1 ≤ (Reach d).card := by
    intro d
    induction d with
    | zero => right; simp [Reach]
    | succ d ih =>
      rcases ih with hfull | hge
      · left; exact Finset.eq_univ_iff_forall.mpr fun y => hmono d (hfull ▸ Finset.mem_univ y)
      · rcases Classical.em (Reach d = Reach (d + 1)) with heqR | hneR
        · left; rw [← heqR]; exact hstep_full d heqR
        · right
          have hss : Reach d ⊂ Reach (d + 1) := Finset.ssubset_iff_subset_ne.mpr ⟨hmono d, hneR⟩
          have hlt := Finset.card_lt_card hss
          omega
  suffices hpath : ∀ d y, y ∈ Reach d →
      ∃ L : List ι, L.length ≤ d + 1 ∧ ∃ hne : L ≠ [],
        L[0]'(List.length_pos_iff.mpr hne) = z ∧
        L[L.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr hne) Nat.one_pos) = y ∧
        ∀ r : ℕ, (hr : r + 1 < L.length) → CoxAdj M (L[r]'(by omega)) (L[r + 1]'hr) by
    have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨z⟩
    have hfull_prev : Reach (Fintype.card ι - 1) = Finset.univ := by
      rcases hcard_grow (Fintype.card ι - 1) with h | hge
      · exact h
      · exact Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) (by omega))
    obtain ⟨L, hlen, hne, h0, hlast, hadj⟩ := hpath (Fintype.card ι - 1) x (by rw [hfull_prev]; exact Finset.mem_univ x)
    exact ⟨L, by omega, hadj, Or.inr ⟨hne, h0, hlast⟩⟩
  intro d
  induction d with
  | zero =>
    intro y hy
    have hyz : y = z := by simpa [Reach] using hy
    subst hyz
    exact ⟨[y], by simp, by simp, rfl, rfl, fun r hr => by simp at hr⟩
  | succ d ih =>
    intro y hy
    rcases Finset.mem_union.mp hy with hy_old | hy_new
    · obtain ⟨L, hlen, hne, h0, hlast, hadj⟩ := ih y hy_old
      exact ⟨L, by omega, hne, h0, hlast, hadj⟩
    · obtain ⟨_, u, hu, huy⟩ := Finset.mem_filter.mp hy_new
      obtain ⟨L, hlen, hne, h0, hlast, hadj⟩ := ih u hu
      have hne' : L ++ [y] ≠ [] := by simp
      refine ⟨L ++ [y], by simp; omega, hne', ?_, ?_, ?_⟩
      · rw [List.getElem_append_left (List.length_pos_iff.mpr hne)]; exact h0
      · have hLpos := List.length_pos_iff.mpr hne
        simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel]
        rw [List.getElem_append_right le_rfl]; simp
      · intro r hr
        have hlen_app : (L ++ [y]).length = L.length + 1 := by simp
        rw [hlen_app] at hr
        by_cases hrl : r + 1 < L.length
        · rw [List.getElem_append_left (by omega), List.getElem_append_left hrl]
          exact hadj r hrl
        · have hr_eq : r = L.length - 1 := by omega
          have hLpos := List.length_pos_iff.mpr hne
          rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
          have h1 : L[r]'(by omega) = u := by
            convert hlast using 2
          have h2 : [y][r + 1 - L.length]'(show r + 1 - L.length < [y].length by simp; omega) = y := by simp
          rw [h1, h2]; exact huy

/-- Speyer's Straightness Theorem: in an infinite irreducible Coxeter group, every power
`(List.replicate m word).flatten` of a standard Coxeter word is reduced, and
`S.length ((S.wordProd word) ^ m) = m.natAbs * word.length` for all `m : ℤ`. -/
theorem speyer_straight_of_infinite_irred [Infinite W]
    (hirr : IsIrreducible M) (word : List ι) (hnd : word.Nodup) (hcov : ∀ i, i ∈ word) :
    (∀ m : ℕ, S.IsReduced (List.replicate m word).flatten) ∧
    (∀ m : ℤ, S.length ((S.wordProd word) ^ m) = m.natAbs * word.length) := by
  have hO := isOrient_orientOfWord (M := M) hcov
  obtain ⟨hword_adm, hword_after⟩ := orientOfWord_admissible_and_after (M := M) hnd hcov
  have hrep_adm : ∀ k : ℕ, IsAdmissible M (orientOfWord word) (List.replicate k word).flatten ∧
      orientAfter (orientOfWord word) (List.replicate k word).flatten = orientOfWord word := by
    intro k
    induction k with
    | zero => simp [IsAdmissible, orientAfter]
    | succ k ih =>
      rw [List.replicate_succ, List.flatten_cons, isAdmissible_append_iff, orientAfter_append,
        hword_after]
      exact ⟨⟨hword_adm, ih.1⟩, ih.2⟩
  -- Length of Demazure product of `k` repetitions of `word` is at least `k`.
  have hdem_step_ge : ∀ (i : ι) (w : W), S.length w ≤ S.length (demazureStep S i w) := by
    intro i w
    dsimp [demazureStep]
    by_cases h : S.IsLeftDescent w i
    · rw [if_pos h]
    · rw [if_neg h, (S.not_isLeftDescent_iff).mp h]; omega
  have hdem_step_strict : ∀ (i : ι) (w : W), ¬ S.IsLeftDescent w i →
      S.length w < S.length (demazureStep S i w) := by
    intro i w h
    dsimp [demazureStep]
    rw [if_neg h, (S.not_isLeftDescent_iff).mp h]; omega
  have hdem_append : ∀ xs ys : List ι,
      demazureProd S (xs ++ ys) = xs.foldr (demazureStep S) (demazureProd S ys) := by
    intro xs ys
    induction xs with
    | nil => rfl
    | cons a xs ih => dsimp [demazureProd, List.foldr]; rw [ih]
  have hfold_eq_w : ∀ (L' : List ι) (w : W),
      (∀ j ∈ L', S.IsLeftDescent w j) → L'.foldr (demazureStep S) w = w := by
    intro L' w hL'
    induction L' with
    | nil => rfl
    | cons b bs ihb =>
      dsimp [List.foldr]
      rw [ihb (fun j hj => hL' j (by simp [hj]))]
      dsimp [demazureStep]
      rw [if_pos (hL' b (by simp))]
  have hfold_ge : ∀ (L : List ι) (w : W),
      S.length w ≤ S.length (L.foldr (demazureStep S) w) ∧
      (S.length w = S.length (L.foldr (demazureStep S) w) → ∀ i ∈ L, S.IsLeftDescent w i) := by
    intro L w
    induction L with
    | nil => simp
    | cons a L ih =>
      dsimp [List.foldr]
      have h1 := hdem_step_ge a (L.foldr (demazureStep S) w)
      have h2 := ih.1
      refine ⟨le_trans h2 h1, fun heq i hi => ?_⟩
      have hL_eq : S.length w = S.length (L.foldr (demazureStep S) w) := by omega
      have hL_all := ih.2 hL_eq
      have hfw : L.foldr (demazureStep S) w = w := hfold_eq_w L w hL_all
      rcases List.mem_cons.mp hi with hia | hiL
      · rw [hia]
        by_contra hnot
        have hlt := hdem_step_strict a w hnot
        rw [hfw] at heq; omega
      · exact hL_all i hiL
  have hdem_grow : ∀ k : ℕ, k ≤ S.length (demazureProd S (List.replicate k word).flatten) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.replicate_succ, List.flatten_cons, hdem_append]
      set wk := demazureProd S (List.replicate k word).flatten
      obtain ⟨hge, hstrict⟩ := hfold_ge word wk
      have hne : S.length wk ≠ S.length (word.foldr (demazureStep S) wk) := by
        intro heq
        obtain ⟨i, hi⟩ := exists_not_isLeftDescent_of_infinite S wk
        exact hi (hstrict heq i (hcov i))
      omega
  haveI : Nonempty ι := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have hpos_empty : {v : ι → ℝ | IsPosRoot S v} = ∅ := by
      ext v; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      intro hv; exact hv.2.2 (funext fun i => hne.elim i)
    have hfinW : Finite W := (finite_iff_posRoots_finite S).mpr (by rw [hpos_empty]; exact Set.finite_empty)
    exact not_finite W
  have hcnt_rep : ∀ (m : ℕ) (x : ι), ((List.replicate m word).flatten).count x = m := by
    intro m x
    have hwx : word.count x = 1 := by rw [List.Nodup.count hnd, if_pos (hcov x)]
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [List.replicate_succ, List.flatten_cons, List.count_append, hwx, ihm]; omega
  have hred_rep : ∀ m : ℕ, S.IsReduced (List.replicate m word).flatten := by
    intro m
    set n := Fintype.card ι
    have hn_pos : 0 < n := Fintype.card_pos
    set k := n * (m + n)
    set target := demazureProd S (List.replicate k word).flatten
    have hex : ∃ len : ℕ, ∃ ω : List ι,
        ω.length = len ∧ IsAdmissible M (orientOfWord word) ω ∧ demazureProd S ω = target :=
      ⟨_, (List.replicate k word).flatten, rfl, (hrep_adm k).1, rfl⟩
    let minLen := Nat.find hex
    obtain ⟨ω, hω_len, hω_adm, hω_dp⟩ := Nat.find_spec hex
    have hω_min : ∀ ys : List ι, IsAdmissible M (orientOfWord word) ys →
        demazureProd S ys = demazureProd S ω → minLen ≤ ys.length := by
      intro ys hys hdp
      exact Nat.find_min' hex ⟨ys, rfl, hys, hdp.trans hω_dp⟩
    obtain ⟨hω_red, hω_prod⟩ := min_admissible_isReduced S minLen (orientOfWord word) ω
      hO hω_adm hω_len hω_min
    have hω_len_ge : k ≤ ω.length := by
      rw [← hω_red.eq, hω_prod, hω_dp]
      exact hdem_grow k
    have hsum_cnt : ∑ i : ι, ω.count i = ω.length := by
      clear hω_len_ge hω_red hω_prod hω_min hω_dp hω_adm hω_len
      induction ω with
      | nil => simp
      | cons x xs ih =>
        simp only [List.count_cons, List.length_cons]
        rw [Finset.sum_add_distrib, ih]
        have h1 : ∑ i : ι, (if x == i then 1 else 0) = 1 := by
          rw [Finset.sum_eq_single x]
          · simp
          · intro b _ hbx; simp [Ne.symm hbx]
          · intro hx; exact absurd (Finset.mem_univ x) hx
        linarith
    have hex_z : ∃ z : ι, k ≤ n * ω.count z := by
      by_contra hall
      push Not at hall
      have hsum_lt : n * (∑ i : ι, ω.count i) < n * k := by
        have h1 : ∑ i : ι, n * ω.count i < ∑ _i : ι, k :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hall i)
        rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h1
        linarith
      rw [hsum_cnt] at hsum_lt
      nlinarith
    obtain ⟨z, hz⟩ := hex_z
    have hcnt_ge : ∀ x : ι, m ≤ ω.count x := by
      intro x
      obtain ⟨L, hL_len, hL_adj, hL_end⟩ := exists_adj_dist_le hirr z x
      have hdiff : ω.count z ≤ ω.count x + n := by
        rcases hL_end with ⟨_, rfl⟩ | ⟨hne, h0, hlast⟩
        · omega
        · have hpath_bound : ∀ r : ℕ, (hr : r < L.length) →
              ω.count z ≤ ω.count (L[r]'hr) + r := by
            intro r
            induction r with
            | zero => intro hr; rw [h0]; omega
            | succ r ihr =>
              intro hr
              have hr0 : r < L.length := by omega
              have hadj := hL_adj r hr
              have hstep : ω.count (L[r]'hr0) ≤ ω.count (L[r + 1]'hr) + 1 := by
                have hc := admissible_adj_count hO hω_adm hadj
                cases hO' : orientOfWord word (L[r]'hr0) (L[r + 1]'hr)
                · exact le_trans (hc.2 hO').1 (Nat.le_succ _)
                · exact (hc.1 hO').2
              have := ihr hr0
              omega
          have hlast_lt := Nat.sub_lt (List.length_pos_iff.mpr hne) Nat.one_pos
          have := hpath_bound (L.length - 1) hlast_lt
          rw [hlast] at this
          omega
      have : n * (m + n) ≤ n * (ω.count x + n) := by
        calc n * (m + n) = k := rfl
          _ ≤ n * ω.count z := hz
          _ ≤ n * (ω.count x + n) := Nat.mul_le_mul_left n hdiff
      have := Nat.le_of_mul_le_mul_left this hn_pos
      omega
    obtain ⟨tail, hlen_eq, hprod_eq⟩ := admissible_prefix_of_count_le S hO (hrep_adm m).1 hω_adm
      (fun x => by rw [hcnt_rep m x]; exact hcnt_ge x)
    have hred_app : S.IsReduced ((List.replicate m word).flatten ++ tail) := by
      unfold CoxeterSystem.IsReduced
      rw [hprod_eq, hlen_eq, hω_red.eq]
    have := hred_app.take ((List.replicate m word).flatten).length
    simpa using this
  refine ⟨hred_rep, fun m => ?_⟩
  have hpow_nat : ∀ k : ℕ, S.wordProd (List.replicate k word).flatten = (S.wordProd word) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.replicate_succ, List.flatten_cons, S.wordProd_append, ih, pow_succ']
  have hlen_nat : ∀ k : ℕ, S.length ((S.wordProd word) ^ k) = k * word.length := by
    intro k
    rw [← hpow_nat k, (hred_rep k).eq, List.length_flatten, List.map_replicate, List.sum_replicate,
      smul_eq_mul]
  rcases Int.natAbs_eq m with hm | hm
  · conv_lhs => rw [hm]
    rw [zpow_natCast]; exact hlen_nat m.natAbs
  · conv_lhs => rw [hm]
    rw [zpow_neg, zpow_natCast, S.length_inv]; exact hlen_nat m.natAbs

end Speyer

/-! ## Section 4: Dihedral Peak Reduction & Reflection Generation for Parabolic Coxeter Elements -/

section DihedralAndHurwitz

open scoped Classical

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {W : Type*} [Group W]
variable {M : CoxeterMatrix ι} (S : CoxeterSystem M W)

/-- Dihedral subgroup algebra for two reflections `t₁, t₂`: every element of `closure {t₁, t₂}`
is `(t₁ * t₂)^m` or `(t₁ * t₂)^m * t₁`, and every `(t₁ * t₂)^k * t₁` is a reflection. -/
lemma dihedral_structure {t₁ t₂ : W} (ht₁ : S.IsReflection t₁) (ht₂ : S.IsReflection t₂) :
    let a := t₁ * t₂
    (∀ m : ℤ, t₁ * a ^ m = a ^ (-m) * t₁) ∧
    (∀ k : ℤ, S.IsReflection (a ^ k * t₁)) ∧
    (∀ u ∈ Subgroup.closure ({t₁, t₂} : Set W), ∃ m : ℤ, u = a ^ m ∨ u = a ^ m * t₁) := by
  intro a
  have ha_conj : t₁ * a * t₁ = a⁻¹ := by
    dsimp [a]
    calc t₁ * (t₁ * t₂) * t₁ = (t₁ * t₁) * t₂ * t₁ := by group
      _ = t₂ * t₁ := by rw [ht₁.mul_self, one_mul]
      _ = t₂⁻¹ * t₁⁻¹ := by rw [ht₁.inv, ht₂.inv]
      _ = (t₁ * t₂)⁻¹ := (mul_inv_rev t₁ t₂).symm
  have hconj_zpow : ∀ m : ℤ, t₁ * a ^ m = a ^ (-m) * t₁ := by
    intro m
    have h1 : t₁ * a ^ m * t₁ = a ^ (-m) := by
      have hinv_t1 : t₁⁻¹ = t₁ := ht₁.inv
      calc t₁ * a ^ m * t₁ = t₁ * a ^ m * t₁⁻¹ := by rw [hinv_t1]
        _ = (t₁ * a * t₁⁻¹) ^ m := conj_zpow.symm
        _ = (t₁ * a * t₁) ^ m := by rw [hinv_t1]
        _ = (a⁻¹) ^ m := by rw [ha_conj]
        _ = a ^ (-m) := by rw [inv_zpow, zpow_neg]
    calc t₁ * a ^ m = (t₁ * a ^ m * t₁) * t₁ := by rw [mul_assoc, ht₁.mul_self, mul_one]
      _ = a ^ (-m) * t₁ := by rw [h1]
  have hrefl : ∀ k : ℤ, S.IsReflection (a ^ k * t₁) := by
    intro k
    rcases Int.even_or_odd k with ⟨q, hq⟩ | ⟨q, hq⟩
    · have hk : a ^ k * t₁ = a ^ q * t₁ * (a ^ q)⁻¹ := by
        rw [hq]
        calc a ^ (q + q) * t₁ = a ^ q * (a ^ q * t₁) := by rw [zpow_add, mul_assoc]
          _ = a ^ q * (t₁ * a ^ (-q)) := by rw [hconj_zpow (-q), neg_neg]
          _ = a ^ q * t₁ * (a ^ q)⁻¹ := by rw [zpow_neg, mul_assoc]
      rw [hk]; exact ht₁.conj (a ^ q)
    · have hk : a ^ k * t₁ = (a ^ q * t₁) * t₂ * (a ^ q * t₁)⁻¹ := by
        have hinv1 : (a ^ q * t₁)⁻¹ = t₁ * a ^ (-q) := by
          rw [mul_inv_rev, ht₁.inv, zpow_neg]
        rw [hq, hinv1]
        have hpow : a ^ (2 * q + 1) = a ^ q * a * a ^ q := by
          calc a ^ (2 * q + 1) = a ^ (q + 1 + q) := by congr 1; omega
            _ = a ^ q * a ^ (1 : ℤ) * a ^ q := by rw [zpow_add, zpow_add]
            _ = a ^ q * a * a ^ q := by rw [zpow_one]
        calc a ^ (2 * q + 1) * t₁ = a ^ q * a * (a ^ q * t₁) := by rw [hpow, mul_assoc]
          _ = a ^ q * (t₁ * t₂) * (t₁ * a ^ (-q)) := by rw [hconj_zpow (-q), neg_neg]
          _ = a ^ q * t₁ * t₂ * (t₁ * a ^ (-q)) := by group
      rw [hk]; exact ht₂.conj (a ^ q * t₁)
  refine ⟨hconj_zpow, hrefl, ?_⟩
  intro u hu
  induction hu using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact ⟨0, Or.inr (by simp)⟩
    · refine ⟨-1, Or.inr ?_⟩
      dsimp [a]
      rw [zpow_neg_one, mul_inv_rev, ht₁.inv, ht₂.inv, mul_assoc, ht₁.mul_self, mul_one]
  | one => exact ⟨0, Or.inl (by simp)⟩
  | mul x y _ _ ihx ihy =>
    rcases ihx with ⟨m, rfl | rfl⟩ <;> rcases ihy with ⟨n, rfl | rfl⟩
    · exact ⟨m + n, Or.inl (by rw [zpow_add])⟩
    · exact ⟨m + n, Or.inr (by rw [zpow_add, mul_assoc])⟩
    · exact ⟨m - n, Or.inr (by rw [mul_assoc, hconj_zpow n, ← mul_assoc, ← zpow_add]; rfl)⟩
    · exact ⟨m - n, Or.inl (by
        rw [mul_assoc, ← mul_assoc t₁ (a ^ n) t₁, hconj_zpow n, mul_assoc, ht₁.mul_self, mul_one,
          ← zpow_add]; rfl)⟩
  | inv x _ ihx =>
    rcases ihx with ⟨m, rfl | rfl⟩
    · exact ⟨-m, Or.inl (by rw [zpow_neg])⟩
    · exact ⟨m, Or.inr ((hrefl m).inv)⟩

/-- Key dihedral sign-flip lemma: if `t₁ ≠ t₂` are reflections and `(t₁ * t₂)^p ≠ 1`, then
`titsRep S ((t₁ * t₂)^p)` sends the positive root of some reflection `(t₁ * t₂)^k * t₁` to a negative root. -/
lemma exists_neg_of_dihedral_even {t₁ t₂ : W} (ht₁ : S.IsReflection t₁) (ht₂ : S.IsReflection t₂)
    (hne : t₁ ≠ t₂) {p : ℤ} (hp_ne : (t₁ * t₂) ^ p ≠ 1) :
    ∃ k : ℤ, ∃ hr : S.IsReflection ((t₁ * t₂) ^ k * t₁),
      IsNeg (titsRep S ((t₁ * t₂) ^ p) (posRoot S hr)) := by
  set a := t₁ * t₂
  set α := posRoot S ht₁
  set β := posRoot S ht₂
  set c := Bform M α β
  obtain ⟨hconj_zpow, hrefl, _⟩ := dihedral_structure S ht₁ ht₂
  have hα_root : IsPosRoot S α := posRoot_isPosRoot S ht₁
  have hβ_root : IsPosRoot S β := posRoot_isPosRoot S ht₂
  have hBαα : Bform M α α = 1 := isRoot_Bform_self S hα_root.1
  have hBββ : Bform M β β = 1 := isRoot_Bform_self S hβ_root.1
  have hBβα : Bform M β α = c := Bform_symm M β α
  have hp0 : p ≠ 0 := fun h => hp_ne (by rw [h, zpow_zero])
  -- α and β are linearly independent
  have hlin : ∀ x y : ℝ, x • α + y • β = 0 → x = 0 ∧ y = 0 := by
    intro x y h0
    by_cases hy : y = 0
    · subst hy; simp only [zero_smul, add_zero] at h0
      rcases smul_eq_zero.mp h0 with rfl | hα0
      · exact ⟨rfl, rfl⟩
      · exact False.elim (hα_root.2.2 hα0)
    · exfalso
      have hβ_eq : β = (-(x / y)) • α := by
        ext k; have hk := congrFun h0 k
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk ⊢
        field_simp [hy]; linarith
      have hsq : (-(x / y)) ^ 2 = 1 := by
        have h := hBββ
        rw [hβ_eq, Bform_smul_left, Bform_smul_right, hBαα] at h
        linarith
      have hnn : 0 ≤ -(x / y) := by
        by_contra hlt; push Not at hlt
        have hneg : IsNeg β := by
          rw [hβ_eq]; change IsPos (-((-(x / y)) • α))
          have : -((-(x / y)) • α) = (x / y) • α := by ext k; simp
          rw [this]; exact isPos_smul (by linarith) hα_root.2
        exact not_isPos_of_isNeg hneg hβ_root.2
      have h1 : -(x / y) = 1 := by nlinarith
      rw [h1, one_smul] at hβ_eq
      exact hne (posRoot_inj S ht₁ ht₂ hβ_eq.symm)
  -- Action of a = t₁ * t₂ on α, β
  have ha_α : titsRep S a α = (4 * c ^ 2 - 1) • α - (2 * c) • β := by
    dsimp [a]
    rw [map_mul, Module.End.mul_apply, titsRep_refl_eq S ht₂, titsRep_refl_eq S ht₁]
    change (α - (2 * Bform M β α) • β) - (2 * Bform M α (α - (2 * Bform M β α) • β)) • α = _
    rw [Bform_sub_right, Bform_smul_right, hBαα, hBβα]
    change (α - (2 * c) • β) - (2 * (1 - 2 * c * c)) • α = _
    ext k; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have ha_β : titsRep S a β = (2 * c) • α - β := by
    dsimp [a]
    rw [map_mul, Module.End.mul_apply, titsRep_refl_eq S ht₂, titsRep_refl_eq S ht₁]
    change (β - (2 * Bform M β β) • β) - (2 * Bform M α (β - (2 * Bform M β β) • β)) • α = _
    rw [hBββ, Bform_sub_right, Bform_smul_right]
    change (β - (2 * 1) • β) - (2 * (c - 2 * 1 * c)) • α = _
    ext k; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  -- Assume for contradiction that a^p maps every posRoot (hrefl k) to a positive root
  by_contra hno
  push Not at hno
  have hall_pos : ∀ k : ℤ, IsPos (titsRep S (a ^ p) (posRoot S (hrefl k))) := by
    intro k
    have hr := isRoot_titsRep S (posRoot_isPosRoot S (hrefl k)).1 (a ^ p)
    rcases isRoot_isPos_or_isNeg S hr with hp | hn
    · exact hp
    · exact False.elim (hno k (hrefl k) hn)
  have hstep_pos : ∀ k : ℤ,
      titsRep S (a ^ p) (posRoot S (hrefl k)) = posRoot S (hrefl (k + 2 * p)) := by
    intro k
    have hconj_rk : a ^ p * (a ^ k * t₁) * (a ^ p)⁻¹ = a ^ (k + 2 * p) * t₁ := by
      calc a ^ p * (a ^ k * t₁) * (a ^ p)⁻¹
          = a ^ p * a ^ k * (t₁ * a ^ (-p)) := by rw [zpow_neg]; group
        _ = a ^ p * a ^ k * (a ^ p * t₁) := by rw [hconj_zpow (-p), neg_neg]
        _ = a ^ (k + 2 * p) * t₁ := by
            rw [← mul_assoc, ← zpow_add, ← zpow_add]; congr 2; omega
    have hc := posRoot_conj S (hrefl k) (a ^ p)
    have hpr_eq : posRoot S ((hrefl k).conj (a ^ p)) = posRoot S (hrefl (k + 2 * p)) := by
      apply posRoot_eq_of_formula S _ (posRoot_isPosRoot S (hrefl (k + 2 * p)))
      intro v; rw [hconj_rk]; exact titsRep_refl_eq S (hrefl (k + 2 * p)) v
    rw [hpr_eq] at hc
    rcases hc with h1 | h2
    · exact h1.symm
    · exfalso
      have hpos1 := (posRoot_isPosRoot S (hrefl (k + 2 * p))).2
      rw [h2] at hpos1
      exact not_isPos_of_isNeg hpos1 (hall_pos k)
  have hpr0 : posRoot S (hrefl 0) = α := by
    apply posRoot_eq_of_formula S (hrefl 0) hα_root
    intro v; simp only [zpow_zero, one_mul]; exact titsRep_refl_eq S ht₁ v
  have horb_pos : ∀ m : ℕ,
      titsRep S (a ^ ((m : ℤ) * p)) α = posRoot S (hrefl (2 * (m : ℤ) * p)) := by
    intro m
    induction m with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, zpow_zero, map_one, Module.End.one_apply]
      convert hpr0.symm using 2; simp
    | succ m ih =>
      have hsplit : a ^ (((m + 1 : ℕ) : ℤ) * p) = a ^ p * a ^ ((m : ℤ) * p) := by
        rw [← zpow_add]; congr 1; push_cast; ring
      rw [hsplit, map_mul, Module.End.mul_apply, ih, hstep_pos]
      congr 2; push_cast; ring
  -- Split on whether the forward orbit `m ↦ a^(m*p) α` is injective on ℕ
  by_cases hinj : Function.Injective (fun m : ℕ => titsRep S (a ^ ((m : ℤ) * p)) α)
  · -- Finiteness of right inversions of t₁ gives some m with t₁(a^(m*p) α) > 0, i.e., a^(-m*p) α < 0!
    obtain ⟨ω, hred, hprod⟩ := S.exists_isReduced t₁
    have hfin_neg : {m : ℕ | IsNeg (titsRep S t₁ (titsRep S (a ^ ((m : ℤ) * p)) α))}.Finite := by
      have hsub : (fun m : ℕ => titsRep S (a ^ ((m : ℤ) * p)) α) ''
          {m : ℕ | IsNeg (titsRep S t₁ (titsRep S (a ^ ((m : ℤ) * p)) α))} ⊆
          (fun t => if ht : S.IsReflection t then posRoot S ht else 0) '' {t | t ∈ S.rightInvSeq ω} := by
        rintro v ⟨m, hm, rfl⟩
        change IsNeg (titsRep S t₁ (titsRep S (a ^ ((m : ℤ) * p)) α)) at hm
        dsimp only
        rw [horb_pos m] at hm ⊢
        have hinv : S.IsRightInversion (S.wordProd ω) (a ^ (2 * (m : ℤ) * p) * t₁) := by
          rw [← hprod]
          exact (isRightInversion_iff_isNeg S (hrefl (2 * (m : ℤ) * p))).mpr hm
        have hmem := (mem_rightInvSeq_iff_isRightInversion S hred).mpr hinv
        refine ⟨a ^ (2 * (m : ℤ) * p) * t₁, hmem, ?_⟩
        dsimp only
        rw [dif_pos (hrefl (2 * (m : ℤ) * p))]
      have hfin_img := ((List.finite_toSet (S.rightInvSeq ω)).image _).subset hsub
      exact hfin_img.of_finite_image hinj.injOn
    have hex_m : ∃ m : ℕ, IsPos (titsRep S t₁ (titsRep S (a ^ ((m : ℤ) * p)) α)) := by
      by_contra hall
      push Not at hall
      have huniv : {m : ℕ | IsNeg (titsRep S t₁ (titsRep S (a ^ ((m : ℤ) * p)) α))} = Set.univ := by
        ext m; simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
        have hr := isRoot_titsRep S (isRoot_titsRep S hα_root.1 (a ^ ((m : ℤ) * p))) t₁
        rcases isRoot_isPos_or_isNeg S hr with hp | hn
        · exact False.elim (hall m hp)
        · exact hn
      rw [huniv] at hfin_neg
      exact Set.infinite_univ hfin_neg
    obtain ⟨m, hm_pos⟩ := hex_m
    have hneg_m : IsNeg (titsRep S (a ^ (-((m : ℤ) * p))) α) := by
      have heq : titsRep S t₁ (titsRep S (a ^ ((m : ℤ) * p)) α) =
          -titsRep S (a ^ (-((m : ℤ) * p))) α := by
        rw [← Module.End.mul_apply, ← map_mul, hconj_zpow ((m : ℤ) * p), map_mul,
          Module.End.mul_apply, titsRep_refl_eq S ht₁]
        change titsRep S (a ^ (-((m : ℤ) * p))) (α - (2 * Bform M α α) • α) = _
        rw [hBαα]
        have hsub : α - (2 * (1 : ℝ)) • α = -α := by ext k; simp; ring
        rw [hsub, map_neg]
      rw [heq] at hm_pos
      exact hm_pos
    -- Walk j from 0 to m to find a sign flip between -j*p and -(j+1)*p
    have hex_flip : ∃ j : ℕ,
        IsPos (titsRep S (a ^ (-((j : ℤ) * p))) α) ∧
        IsNeg (titsRep S (a ^ (-(((j + 1 : ℕ) : ℤ) * p))) α) := by
      clear hfin_neg hred hprod ω hm_pos hinj
      induction m with
      | zero =>
        simp only [Nat.cast_zero, zero_mul, neg_zero, zpow_zero, map_one, Module.End.one_apply] at hneg_m
        exact False.elim (not_isPos_of_isNeg hneg_m hα_root.2)
      | succ m ihm =>
        have hr := isRoot_titsRep S hα_root.1 (a ^ (-((m : ℤ) * p)))
        rcases isRoot_isPos_or_isNeg S hr with hp | hn
        · exact ⟨m, hp, hneg_m⟩
        · exact ihm hn
    obtain ⟨j, hj_pos, hj1_neg⟩ := hex_flip
    set q : ℤ := -(((j + 1 : ℕ) : ℤ) * p)
    have hconj_q : a ^ q * t₁ * (a ^ q)⁻¹ = a ^ (2 * q) * t₁ := by
      have hinv_q : (a ^ q)⁻¹ = a ^ (-q) := (zpow_neg a q).symm
      calc a ^ q * t₁ * (a ^ q)⁻¹ = a ^ q * (t₁ * a ^ (-q)) := by rw [hinv_q, mul_assoc]
        _ = a ^ q * (a ^ q * t₁) := by rw [hconj_zpow (-q), neg_neg]
        _ = a ^ (2 * q) * t₁ := by rw [← mul_assoc, ← zpow_add, two_mul]
    have hpr_q : posRoot S (hrefl (2 * q)) = -titsRep S (a ^ q) α := by
      have hc := posRoot_conj S ht₁ (a ^ q)
      have hpe : posRoot S (ht₁.conj (a ^ q)) = posRoot S (hrefl (2 * q)) := by
        apply posRoot_eq_of_formula S _ (posRoot_isPosRoot S (hrefl (2 * q)))
        intro v; rw [hconj_q]; exact titsRep_refl_eq S (hrefl (2 * q)) v
      rw [hpe] at hc
      rcases hc with h1 | h2
      · exfalso
        have hp := (posRoot_isPosRoot S (hrefl (2 * q))).2
        rw [h1] at hp
        exact not_isPos_of_isNeg hj1_neg hp
      · exact h2
    have hact_neg : IsNeg (titsRep S (a ^ p) (posRoot S (hrefl (2 * q)))) := by
      rw [hpr_q, map_neg, ← Module.End.mul_apply, ← map_mul, ← zpow_add]
      have hadd : p + q = -((j : ℤ) * p) := by dsimp [q]; push_cast; ring
      rw [hadd]
      change IsPos (- -titsRep S (a ^ (-((j : ℤ) * p))) α)
      rw [neg_neg]; exact hj_pos
    exact not_isPos_of_isNeg hact_neg (hall_pos (2 * q))
  · -- Non-injective orbit: ∃ d ≥ 1, titsRep S (a ^ (d * p)) α = α
    simp only [Function.Injective, not_forall] at hinj
    obtain ⟨m₁, m₂, hfeq, hmne⟩ := hinj
    have hex_d : ∃ d : ℕ, 0 < d ∧ titsRep S (a ^ ((d : ℤ) * p)) α = α := by
      rcases lt_or_gt_of_ne hmne with hlt | hgt
      · refine ⟨m₂ - m₁, by omega, ?_⟩
        apply titsRep_injective_apply S (a ^ ((m₁ : ℤ) * p))
        rw [← Module.End.mul_apply, ← map_mul, ← zpow_add]
        have : (m₁ : ℤ) * p + ((m₂ - m₁ : ℕ) : ℤ) * p = (m₂ : ℤ) * p := by
          rw [Nat.cast_sub (le_of_lt hlt)]; ring
        rw [this, hfeq]
      · refine ⟨m₁ - m₂, by omega, ?_⟩
        apply titsRep_injective_apply S (a ^ ((m₂ : ℤ) * p))
        rw [← Module.End.mul_apply, ← map_mul, ← zpow_add]
        have : (m₂ : ℤ) * p + ((m₁ - m₂ : ℕ) : ℤ) * p = (m₁ : ℤ) * p := by
          rw [Nat.cast_sub (le_of_lt hgt)]; ring
        rw [this, hfeq]
    obtain ⟨d, hd_pos, hd_fix⟩ := hex_d
    by_cases hc1 : 1 ≤ c ^ 2
    · -- Chebyshev formula shows a^n(α) has nonzero β-coefficient for all n ≥ 1, impossible!
      let Upair : ℕ → ℝ × ℝ := fun n =>
        Nat.rec (0, 1) (fun _ pq => (pq.2, (4 * c ^ 2 - 2) * pq.2 - pq.1)) n
      have hU_grow : ∀ n : ℕ, 0 ≤ (Upair n).1 ∧ (Upair n).1 + 1 ≤ (Upair n).2 := by
        intro n
        induction n with
        | zero => simp [Upair]
        | succ n ih =>
          dsimp [Upair] at ih ⊢
          constructor
          · linarith
          · nlinarith
      have hpow_form : ∀ n : ℕ,
          titsRep S (a ^ (n + 1)) α = ((4 * c ^ 2 - 1) * (Upair n).2 - (Upair n).1) • α -
            (2 * c * (Upair n).2) • β ∧
          titsRep S (a ^ (n + 1)) β = (2 * c * (Upair n).2) • α - ((Upair n).2 + (Upair n).1) • β := by
        intro n
        induction n with
        | zero =>
          dsimp [Upair]
          simp only [pow_one, mul_one, sub_zero, add_zero, one_smul]
          exact ⟨ha_α, ha_β⟩
        | succ n ih =>
          have h1 : a ^ (n + 1 + 1) = a * a ^ (n + 1) := pow_succ' a (n + 1)
          rw [h1, map_mul, Module.End.mul_apply, Module.End.mul_apply, ih.1, ih.2,
            map_sub, map_smul, map_smul, map_sub, map_smul, map_smul, ha_α, ha_β]
          dsimp [Upair]
          constructor
          · ext k; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
          · ext k; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      set N : ℕ := ((d : ℤ) * p).natAbs
      have hN_pos : 0 < N := Int.natAbs_pos.mpr (mul_ne_zero (by omega) hp0)
      have hfix_N : titsRep S (a ^ N) α = α := by
        rcases Int.natAbs_eq ((d : ℤ) * p) with hm | hm
        · rw [hm, zpow_natCast] at hd_fix; exact hd_fix
        · rw [hm, zpow_neg, zpow_natCast] at hd_fix
          have := congrArg (titsRep S (a ^ N)) hd_fix
          rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply] at this
          exact this.symm
      obtain ⟨n, hn⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
      rw [hn] at hfix_N
      have hcomb := (hpow_form n).1
      rw [hfix_N] at hcomb
      have hzero : (((4 * c ^ 2 - 1) * (Upair n).2 - (Upair n).1) - 1) • α +
          (-(2 * c * (Upair n).2)) • β = 0 := by
        ext k; have hk := congrFun hcomb k
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk ⊢
        linarith
      have hβ0 := (hlin _ _ hzero).2
      have hUpos : 0 < (Upair n).2 := by linarith [(hU_grow n).1, (hU_grow n).2]
      have hc_ne0 : c ≠ 0 := fun hc0 => by rw [hc0] at hc1; norm_num at hc1
      have hne0 : 2 * c * (Upair n).2 ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hc_ne0) hUpos.ne'
      exact hne0 (neg_eq_zero.mp hβ0)
    · -- c^2 < 1: B is positive definite on span{α, β}, a^p is a 2D rotation fixing a nonzero vector v!
      have hc_lt1 : c ^ 2 < 1 := not_le.mp hc1
      have hs_pos : 0 < Real.sqrt (1 - c ^ 2) := Real.sqrt_pos.mpr (by linarith)
      set s := Real.sqrt (1 - c ^ 2)
      have hs_sq : s ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (by linarith)
      -- Orthonormal basis e₁ = α, e₂ = (1/s) • (β - c • α) of P
      obtain ⟨e₁, he₁⟩ : ∃ v : ι → ℝ, v = α := ⟨_, rfl⟩
      obtain ⟨e₂, he₂⟩ : ∃ v : ι → ℝ, v = (1 / s) • (β - c • α) := ⟨_, rfl⟩
      have hBe₁e₁ : Bform M e₁ e₁ = 1 := by rw [he₁]; exact hBαα
      have hBe₁e₂ : Bform M e₁ e₂ = 0 := by
        rw [he₁, he₂, Bform_smul_right, Bform_sub_right, Bform_smul_right, hBαα]
        change (1 / s) * (c - c * 1) = 0; ring
      have hBe₂e₂ : Bform M e₂ e₂ = 1 := by
        rw [he₂, Bform_smul_left, Bform_smul_right, Bform_sub_left, Bform_sub_right, Bform_sub_right,
          Bform_smul_left, Bform_smul_right, Bform_smul_right, Bform_smul_left,
          hBββ, hBαα, hBβα]
        change (1 / s) * ((1 / s) * (1 - c * c - (c * c - c * (c * 1)))) = 1
        field_simp [hs_pos.ne']; linarith
      -- Action of a on (e₁, e₂) is a rotation!
      have ha_e₁ : titsRep S a e₁ = (2 * c ^ 2 - 1) • e₁ - (2 * c * s) • e₂ := by
        rw [he₁, he₂, ha_α]
        ext k; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        field_simp [hs_pos.ne']; ring
      have ha_e₂ : titsRep S a e₂ = (2 * c * s) • e₁ + (2 * c ^ 2 - 1) • e₂ := by
        rw [he₁, he₂, map_smul, map_sub, map_smul, ha_β, ha_α]
        ext k; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        field_simp [hs_pos.ne']
        linear_combination -(2 * c * α k) * hs_sq
      -- Action of a^m on (e₁, e₂) is a rotation [[p_m, -q_m], [q_m, p_m]] with p_m^2 + q_m^2 = 1
      have hrot_m : ∀ m : ℤ, ∃ pm qm : ℝ, pm ^ 2 + qm ^ 2 = 1 ∧
          titsRep S (a ^ m) e₁ = pm • e₁ - qm • e₂ ∧
          titsRep S (a ^ m) e₂ = qm • e₁ + pm • e₂ := by
        intro m
        induction m using Int.induction_on with
        | zero => exact ⟨1, 0, by norm_num, by simp, by simp⟩
        | succ n ih =>
          obtain ⟨pn, qn, hsq, h1, h2⟩ := ih
          refine ⟨pn * (2 * c ^ 2 - 1) - qn * (2 * c * s),
            pn * (2 * c * s) + qn * (2 * c ^ 2 - 1), ?_, ?_, ?_⟩
          · have hrot1 : (2 * c ^ 2 - 1) ^ 2 + (2 * c * s) ^ 2 = 1 := by
              linear_combination (4 * c ^ 2) * hs_sq
            calc (pn * (2 * c ^ 2 - 1) - qn * (2 * c * s)) ^ 2 +
                  (pn * (2 * c * s) + qn * (2 * c ^ 2 - 1)) ^ 2
                = (pn ^ 2 + qn ^ 2) * ((2 * c ^ 2 - 1) ^ 2 + (2 * c * s) ^ 2) := by ring
              _ = 1 := by rw [hsq, hrot1, mul_one]
          · rw [zpow_add_one, map_mul, Module.End.mul_apply, ha_e₁, map_sub, map_smul, map_smul, h1, h2]
            ext k; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
          · rw [zpow_add_one, map_mul, Module.End.mul_apply, ha_e₂, map_add, map_smul, map_smul, h1, h2]
            ext k; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
        | pred n ih =>
          obtain ⟨pn, qn, hsq, h1, h2⟩ := ih
          have ha_inv_e₁ : titsRep S a⁻¹ e₁ = (2 * c ^ 2 - 1) • e₁ + (2 * c * s) • e₂ := by
            apply titsRep_injective_apply S a
            rw [titsRep_apply_inv, map_add, map_smul, map_smul, ha_e₁, ha_e₂]
            ext k; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
            linear_combination -(4 * c ^ 2 * e₁ k) * hs_sq
          have ha_inv_e₂ : titsRep S a⁻¹ e₂ = -(2 * c * s) • e₁ + (2 * c ^ 2 - 1) • e₂ := by
            apply titsRep_injective_apply S a
            rw [titsRep_apply_inv, map_add, map_smul, map_smul, ha_e₁, ha_e₂]
            ext k; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
            linear_combination -(4 * c ^ 2 * e₂ k) * hs_sq
          have hsp : a ^ (-(n : ℤ) - 1) = a ^ (-(n : ℤ)) * a⁻¹ := by
            rw [← zpow_neg_one, ← zpow_add]; rfl
          refine ⟨pn * (2 * c ^ 2 - 1) + qn * (2 * c * s),
            -pn * (2 * c * s) + qn * (2 * c ^ 2 - 1), ?_, ?_, ?_⟩
          · have hrot1 : (2 * c ^ 2 - 1) ^ 2 + (2 * c * s) ^ 2 = 1 := by
              linear_combination (4 * c ^ 2) * hs_sq
            calc (pn * (2 * c ^ 2 - 1) + qn * (2 * c * s)) ^ 2 +
                  (-pn * (2 * c * s) + qn * (2 * c ^ 2 - 1)) ^ 2
                = (pn ^ 2 + qn ^ 2) * ((2 * c ^ 2 - 1) ^ 2 + (2 * c * s) ^ 2) := by ring
              _ = 1 := by rw [hsq, hrot1, mul_one]
          · rw [hsp, map_mul, Module.End.mul_apply, ha_inv_e₁, map_add, map_smul, map_smul, h1, h2]
            ext k; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
          · rw [hsp, map_mul, Module.End.mul_apply, ha_inv_e₂, map_add, map_smul, map_smul, h1, h2]
            ext k; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      -- Sum v = ∑_{j < d} a^(j*p) α is nonzero, in span{e₁, e₂}, and fixed by a^p!
      set v : ι → ℝ := ∑ j ∈ Finset.range d, titsRep S (a ^ ((j : ℤ) * p)) α
      have hv_ne : v ≠ 0 := by
        intro hv0
        have hpos_sum : IsPos v := by
          constructor
          · intro k; dsimp [v]; rw [Finset.sum_apply]
            exact Finset.sum_nonneg fun j _ => by
              rw [horb_pos j]; exact (posRoot_isPosRoot S (hrefl _)).2.1 k
          · intro h0
            have hex_pos : ∃ k₀ : ι, 0 < α k₀ := by
              by_contra hno'; push Not at hno'
              exact hα_root.2.2 (funext fun k => le_antisymm (hno' k) (hα_root.2.1 k))
            obtain ⟨k₀, hk₀⟩ := hex_pos
            have hk := congrFun h0 k₀
            dsimp [v] at hk
            rw [Finset.sum_apply] at hk
            have hlt : 0 < ∑ j ∈ Finset.range d, (titsRep S (a ^ ((j : ℤ) * p)) α) k₀ :=
              Finset.sum_pos' (fun j _ => by
                rw [horb_pos j]; exact (posRoot_isPosRoot S (hrefl _)).2.1 k₀)
                ⟨0, Finset.mem_range.mpr hd_pos, by simpa using hk₀⟩
            linarith
        exact hpos_sum.2 hv0
      have hv_fix : titsRep S (a ^ p) v = v := by
        dsimp [v]
        rw [map_sum]
        have hshift : ∑ j ∈ Finset.range d, titsRep S (a ^ p) (titsRep S (a ^ ((j : ℤ) * p)) α) =
            ∑ j ∈ Finset.range d, titsRep S (a ^ (((j + 1 : ℕ) : ℤ) * p)) α := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Module.End.mul_apply, ← map_mul, ← zpow_add]
          congr 2; push_cast; ring
        rw [hshift]
        have h1 := Finset.sum_range_succ (fun j => titsRep S (a ^ ((j : ℤ) * p)) α) d
        have h2 := Finset.sum_range_succ' (fun j => titsRep S (a ^ ((j : ℤ) * p)) α) d
        have h0 : titsRep S (a ^ (((0 : ℕ) : ℤ) * p)) α = α := by simp
        rw [hd_fix] at h1
        rw [h0] at h2
        ext k
        have h1k := congrFun h1 k
        have h2k := congrFun h2 k
        simp only [Pi.add_apply] at h1k h2k
        linarith
      have hv_span : ∃ x y : ℝ, v = x • e₁ + y • e₂ := by
        have hterm : ∀ j : ℕ, ∃ xj yj : ℝ, titsRep S (a ^ ((j : ℤ) * p)) α = xj • e₁ + yj • e₂ := by
          intro j
          obtain ⟨pj, qj, _, h1, _⟩ := hrot_m ((j : ℤ) * p)
          refine ⟨pj, -qj, ?_⟩
          rw [← he₁, h1]; ext k; simp; ring
        choose xf yf hxy using hterm
        refine ⟨∑ j ∈ Finset.range d, xf j, ∑ j ∈ Finset.range d, yf j, ?_⟩
        dsimp [v]
        simp_rw [hxy, Finset.sum_add_distrib, ← Finset.sum_smul]
      obtain ⟨xv, yv, hv_eq⟩ := hv_span
      have hxy_nz : xv ^ 2 + yv ^ 2 > 0 := by
        by_contra hle; push Not at hle
        have hx0 : xv = 0 := by nlinarith
        have hy0 : yv = 0 := by nlinarith
        rw [hx0, hy0, zero_smul, zero_smul, add_zero] at hv_eq
        exact hv_ne hv_eq
      obtain ⟨pp, qp, hsqp, hap_e₁, hap_e₂⟩ := hrot_m p
      have hfix_e : (pp * xv + qp * yv - xv) • e₁ + (-qp * xv + pp * yv - yv) • e₂ = 0 := by
        have h1 := hv_fix
        rw [hv_eq, map_add, map_smul, map_smul, hap_e₁, hap_e₂] at h1
        ext k; have hk := congrFun h1 k
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk ⊢
        linarith
      have hlin_e : ∀ r₁ r₂ : ℝ, r₁ • e₁ + r₂ • e₂ = 0 → r₁ = 0 ∧ r₂ = 0 := by
        intro r₁ r₂ h0
        have h1 : Bform M e₁ (r₁ • e₁ + r₂ • e₂) = 0 := by rw [h0, Bform_zero_right]
        have h2 : Bform M e₂ (r₁ • e₁ + r₂ • e₂) = 0 := by rw [h0, Bform_zero_right]
        rw [Bform_add_right, Bform_smul_right, Bform_smul_right, hBe₁e₁, hBe₁e₂] at h1
        rw [Bform_add_right, Bform_smul_right, Bform_smul_right, Bform_symm M e₂ e₁, hBe₁e₂, hBe₂e₂] at h2
        exact ⟨by linarith, by linarith⟩
      obtain ⟨heq1, heq2⟩ := hlin_e _ _ hfix_e
      have hpp1 : pp = 1 := by
        have hcomb : (pp - 1) * (xv ^ 2 + yv ^ 2) = 0 := by
          calc (pp - 1) * (xv ^ 2 + yv ^ 2)
              = (pp * xv + qp * yv - xv) * xv + (-qp * xv + pp * yv - yv) * yv := by ring
            _ = 0 := by rw [heq1, heq2]; ring
        exact sub_eq_zero.mp ((mul_eq_zero.mp hcomb).resolve_right hxy_nz.ne')
      have hqp0 : qp = 0 := by rw [hpp1] at hsqp; nlinarith
      have hap_fix_e₁ : titsRep S (a ^ p) e₁ = e₁ := by rw [hap_e₁, hpp1, hqp0]; simp
      have hap_fix_e₂ : titsRep S (a ^ p) e₂ = e₂ := by rw [hap_e₂, hpp1, hqp0]; simp
      -- Since a^p(w) - w ∈ span{e₁, e₂} for all w, and a^p preserves Bform and fixes e₁, e₂, a^p = 1!
      have hdiff_span : ∀ (m : ℤ) (w : ι → ℝ), ∃ r₁ r₂ : ℝ, titsRep S (a ^ m) w - w = r₁ • e₁ + r₂ • e₂ := by
        have hgen : ∀ u ∈ Subgroup.closure ({t₁, t₂} : Set W), ∀ w : ι → ℝ,
            ∃ r₁ r₂ : ℝ, titsRep S u w - w = r₁ • e₁ + r₂ • e₂ := by
          intro u hu
          induction hu using Subgroup.closure_induction with
          | mem x hx =>
            intro w
            rcases hx with rfl | rfl
            · refine ⟨-2 * Bform M α w, 0, ?_⟩
              rw [titsRep_refl_eq S ht₁, he₁]; ext k; simp; ring
            · refine ⟨-2 * Bform M β w * c, -2 * Bform M β w * s, ?_⟩
              rw [titsRep_refl_eq S ht₂, he₁, he₂]
              ext k; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              field_simp [hs_pos.ne']; ring
          | one => intro w; exact ⟨0, 0, by simp⟩
          | mul x y _ _ ihx ihy =>
            intro w
            obtain ⟨rx, sx, hx⟩ := ihx (titsRep S y w)
            obtain ⟨ry, sy, hy⟩ := ihy w
            refine ⟨rx + ry, sx + sy, ?_⟩
            rw [map_mul, Module.End.mul_apply]
            ext k
            have hxk := congrFun hx k
            have hyk := congrFun hy k
            simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hxk hyk ⊢
            linarith
          | inv x _ ihx =>
            intro w
            obtain ⟨rx, sx, hx⟩ := ihx (titsRep S x⁻¹ w)
            rw [titsRep_apply_inv] at hx
            refine ⟨-rx, -sx, ?_⟩
            ext k; have hxk := congrFun hx k
            simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hxk ⊢
            linarith
        intro m w
        have ha_mem : a ∈ Subgroup.closure ({t₁, t₂} : Set W) :=
          Subgroup.mul_mem _ (Subgroup.subset_closure (Or.inl rfl)) (Subgroup.subset_closure (Or.inr rfl))
        exact hgen (a ^ m) (Subgroup.zpow_mem _ ha_mem m) w
      have hap_id : a ^ p = 1 := by
        apply titsRep_injective S
        apply LinearMap.ext; intro w
        rw [map_one, Module.End.one_apply]
        obtain ⟨r₁, r₂, hr⟩ := hdiff_span p w
        have hB1 : Bform M e₁ (titsRep S (a ^ p) w - w) = 0 := by
          rw [Bform_sub_right]
          have := Bform_titsRep S (a ^ p) e₁ w
          rw [hap_fix_e₁] at this; linarith
        have hB2 : Bform M e₂ (titsRep S (a ^ p) w - w) = 0 := by
          rw [Bform_sub_right]
          have := Bform_titsRep S (a ^ p) e₂ w
          rw [hap_fix_e₂] at this; linarith
        rw [hr, Bform_add_right, Bform_smul_right, Bform_smul_right, hBe₁e₁, hBe₁e₂] at hB1
        rw [hr, Bform_add_right, Bform_smul_right, Bform_smul_right, Bform_symm M e₂ e₁, hBe₁e₂, hBe₂e₂] at hB2
        have hr1 : r₁ = 0 := by linarith
        have hr2 : r₂ = 0 := by linarith
        rw [hr1, hr2, zero_smul, zero_smul, add_zero] at hr
        exact sub_eq_zero.mp hr
      exact hp_ne hap_id

/-- Dihedral Peak Reduction Lemma: if `t₁ ≠ t₂` are reflections and `z, z*t₁, z*t₁*t₂` has a length peak
at `z*t₁`, then there exist reflections `t₁', t₂'` with the same product and generated subgroup such that
`S.length (z * t₁') < S.length (z * t₁)`. -/
lemma dihedral_peak_reduction {z t₁ t₂ : W}
    (ht₁ : S.IsReflection t₁) (ht₂ : S.IsReflection t₂) (hne : t₁ ≠ t₂)
    (hup : S.length z < S.length (z * t₁))
    (hdown : S.length (z * t₁ * t₂) < S.length (z * t₁)) :
    ∃ t₁' t₂' : W, S.IsReflection t₁' ∧ S.IsReflection t₂' ∧
      t₁' * t₂' = t₁ * t₂ ∧
      Subgroup.closure ({t₁', t₂'} : Set W) = Subgroup.closure ({t₁, t₂} : Set W) ∧
      S.length (z * t₁') < S.length (z * t₁) := by
  set a := t₁ * t₂
  set W' := Subgroup.closure ({t₁, t₂} : Set W)
  obtain ⟨hconj_zpow, hrefl, hW'_elem⟩ := dihedral_structure S ht₁ ht₂
  have ha_ne : a ≠ 1 := by
    intro h
    have : t₁ = t₂ := by
      calc t₁ = (t₁ * t₂) * t₂ := by rw [mul_assoc, ht₂.mul_self, mul_one]
        _ = t₂ := by rw [show t₁ * t₂ = 1 from h, one_mul]
    exact hne this
  have hmake : ∀ k : ℤ,
      S.IsReflection (a ^ k * t₁) ∧ S.IsReflection (a ^ k * t₂) ∧
      (a ^ k * t₁) * (a ^ k * t₂) = a ∧
      Subgroup.closure ({a ^ k * t₁, a ^ k * t₂} : Set W) = W' := by
    intro k
    have ht2' : a ^ k * t₂ = a ^ (k - 1) * t₁ := by
      have h1 : t₂ = a⁻¹ * t₁ := by
        dsimp [a]; rw [mul_inv_rev, ht₁.inv, ht₂.inv, mul_assoc, ht₁.mul_self, mul_one]
      rw [h1, ← mul_assoc, ← zpow_neg_one, ← zpow_add]; rfl
    have hprod : (a ^ k * t₁) * (a ^ k * t₂) = a := by
      calc (a ^ k * t₁) * (a ^ k * t₂) = a ^ k * (t₁ * a ^ k) * t₂ := by group
        _ = a ^ k * (a ^ (-k) * t₁) * t₂ := by rw [hconj_zpow k]
        _ = (a ^ k * a ^ (-k)) * (t₁ * t₂) := by group
        _ = a := by rw [← zpow_add, add_neg_cancel, zpow_zero, one_mul]
    refine ⟨hrefl k, ht2' ▸ hrefl (k - 1), hprod, le_antisymm ?_ ?_⟩
    · rw [Subgroup.closure_le]
      rintro x (rfl | rfl)
      · have ha_m : a ∈ W' := Subgroup.mul_mem _ (Subgroup.subset_closure (Or.inl rfl))
          (Subgroup.subset_closure (Or.inr rfl))
        exact Subgroup.mul_mem _ (Subgroup.zpow_mem _ ha_m k) (Subgroup.subset_closure (Or.inl rfl))
      · have ha_m : a ∈ W' := Subgroup.mul_mem _ (Subgroup.subset_closure (Or.inl rfl))
          (Subgroup.subset_closure (Or.inr rfl))
        exact Subgroup.mul_mem _ (Subgroup.zpow_mem _ ha_m k) (Subgroup.subset_closure (Or.inr rfl))
    · rw [Subgroup.closure_le]
      have hmem1 : a ^ k * t₁ ∈ Subgroup.closure ({a ^ k * t₁, a ^ k * t₂} : Set W) :=
        Subgroup.subset_closure (Or.inl rfl)
      have hmem2 : a ^ k * t₂ ∈ Subgroup.closure ({a ^ k * t₁, a ^ k * t₂} : Set W) :=
        Subgroup.subset_closure (Or.inr rfl)
      have ha_in : a ∈ Subgroup.closure ({a ^ k * t₁, a ^ k * t₂} : Set W) := by
        have hmul := Subgroup.mul_mem _ hmem1 hmem2
        rwa [hprod] at hmul
      rintro x (hx | hx)
      · rw [hx]
        have h1 : a ^ (-k) * (a ^ k * t₁) ∈ Subgroup.closure ({a ^ k * t₁, a ^ k * t₂} : Set W) :=
          Subgroup.mul_mem _ (Subgroup.zpow_mem _ ha_in (-k)) hmem1
        have heq1 : a ^ (-k) * (a ^ k * t₁) = t₁ := by
          rw [← mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, one_mul]
        rwa [heq1] at h1
      · rw [hx]
        have h2 : a ^ (-k) * (a ^ k * t₂) ∈ Subgroup.closure ({a ^ k * t₁, a ^ k * t₂} : Set W) :=
          Subgroup.mul_mem _ (Subgroup.zpow_mem _ ha_in (-k)) hmem2
        have heq2 : a ^ (-k) * (a ^ k * t₂) = t₂ := by
          rw [← mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, one_mul]
        rwa [heq2] at h2
  -- Pick minimal-length w₀ in z * W'
  have hex_len : ∃ n : ℕ, ∃ u ∈ W', S.length (z * u) = n := ⟨S.length z, 1, Subgroup.one_mem W', by simp⟩
  let n₀ := Nat.find hex_len
  obtain ⟨u₀, hu₀_mem, hu₀_len⟩ := Nat.find_spec hex_len
  set w₀ := z * u₀
  have hw₀_min : ∀ u ∈ W', S.length w₀ ≤ S.length (w₀ * u) := by
    intro u hu
    rw [hu₀_len]
    have : w₀ * u = z * (u₀ * u) := by dsimp [w₀]; group
    rw [this]
    exact Nat.find_min' hex_len ⟨u₀ * u, Subgroup.mul_mem _ hu₀_mem hu, rfl⟩
  set y := u₀⁻¹
  have hy_mem : y ∈ W' := Subgroup.inv_mem _ hu₀_mem
  have hz_eq : z = w₀ * y := by dsimp [w₀, y]; group
  -- w₀ sends every reflection root in W' to a positive root
  have hw₀_pos : ∀ k : ℤ, IsPos (titsRep S w₀ (posRoot S (hrefl k))) := by
    intro k
    have ha_m : a ∈ W' := Subgroup.mul_mem _ (Subgroup.subset_closure (Or.inl rfl))
      (Subgroup.subset_closure (Or.inr rfl))
    have hrk_mem : a ^ k * t₁ ∈ W' :=
      Subgroup.mul_mem _ (Subgroup.zpow_mem _ ha_m k) (Subgroup.subset_closure (Or.inl rfl))
    have hnot_inv : ¬ S.IsRightInversion w₀ (a ^ k * t₁) := by
      intro hinv
      exact Nat.not_lt.mpr (hw₀_min (a ^ k * t₁) hrk_mem) hinv.2
    rcases isRoot_isPos_or_isNeg S (isRoot_titsRep S (posRoot_isPosRoot S (hrefl k)).1 w₀) with hp | hn
    · exact hp
    · exact False.elim (hnot_inv ((isRightInversion_iff_isNeg S (hrefl k)).mpr hn))
  -- Split on whether y is even (a^m) or odd (a^m * t₁)
  rcases hW'_elem y hy_mem with ⟨m, hy_eq | hy_eq⟩
  · -- y = a^m (even): at least one of a^m or a^(m+1) is ≠ 1!
    rw [hy_eq] at hz_eq
    have hstep_even : ∀ (p : ℤ), a ^ p ≠ 1 → ∃ k : ℤ, S.length (w₀ * a ^ p * (a ^ k * t₁)) < S.length (w₀ * a ^ p) := by
      intro p hp_ne
      obtain ⟨k, hr, hneg⟩ := exists_neg_of_dihedral_even S ht₁ ht₂ hne hp_ne
      have hpr_eq : posRoot S hr = posRoot S (hrefl k) := by
        apply posRoot_eq_of_formula S hr (posRoot_isPosRoot S (hrefl k))
        intro v; exact titsRep_refl_eq S (hrefl k) v
      rw [hpr_eq] at hneg
      have hconj_rk : a ^ p * (a ^ k * t₁) * (a ^ p)⁻¹ = a ^ (k + 2 * p) * t₁ := by
        calc a ^ p * (a ^ k * t₁) * (a ^ p)⁻¹
            = a ^ p * a ^ k * (t₁ * a ^ (-p)) := by rw [zpow_neg]; group
          _ = a ^ p * a ^ k * (a ^ p * t₁) := by rw [hconj_zpow (-p), neg_neg]
          _ = a ^ (k + 2 * p) * t₁ := by rw [← mul_assoc, ← zpow_add, ← zpow_add]; congr 2; omega
      have hpr_conj : titsRep S (a ^ p) (posRoot S (hrefl k)) = -posRoot S (hrefl (k + 2 * p)) := by
        have hc := posRoot_conj S (hrefl k) (a ^ p)
        have hpe : posRoot S ((hrefl k).conj (a ^ p)) = posRoot S (hrefl (k + 2 * p)) := by
          apply posRoot_eq_of_formula S _ (posRoot_isPosRoot S (hrefl (k + 2 * p)))
          intro v; rw [hconj_rk]; exact titsRep_refl_eq S (hrefl (k + 2 * p)) v
        rw [hpe] at hc
        rcases hc with h1 | h2
        · exfalso
          have hp := (posRoot_isPosRoot S (hrefl (k + 2 * p))).2
          rw [h1] at hp
          exact not_isPos_of_isNeg hneg hp
        · rw [h2, neg_neg]
      have hw_neg : IsNeg (titsRep S (w₀ * a ^ p) (posRoot S (hrefl k))) := by
        rw [map_mul, Module.End.mul_apply, hpr_conj, map_neg]
        change IsPos (- -titsRep S w₀ (posRoot S (hrefl (k + 2 * p))))
        rw [neg_neg]; exact hw₀_pos (k + 2 * p)
      exact ⟨k, ((isRightInversion_iff_isNeg S (hrefl k)).mpr hw_neg).2⟩
    by_cases hm1 : a ^ m = 1
    · have hm1_ne : a ^ (m + 1) ≠ 1 := by rw [zpow_add_one, hm1, one_mul]; exact ha_ne
      obtain ⟨k, hlt⟩ := hstep_even (m + 1) hm1_ne
      obtain ⟨hr1, hr2, hpr, hcl⟩ := hmake (k + 1)
      refine ⟨a ^ (k + 1) * t₁, a ^ (k + 1) * t₂, hr1, hr2, hpr, hcl, ?_⟩
      have heq1 : z * (a ^ (k + 1) * t₁) = w₀ * a ^ (m + 1) * (a ^ k * t₁) := by
        have hexp : m + (k + 1) = m + 1 + k := by omega
        calc z * (a ^ (k + 1) * t₁) = w₀ * a ^ m * (a ^ (k + 1) * t₁) := by rw [hz_eq]
          _ = w₀ * (a ^ m * a ^ (k + 1)) * t₁ := by group
          _ = w₀ * a ^ (m + (k + 1)) * t₁ := by rw [← zpow_add]
          _ = w₀ * a ^ (m + 1 + k) * t₁ := by rw [hexp]
          _ = w₀ * (a ^ (m + 1) * a ^ k) * t₁ := by rw [zpow_add]
          _ = w₀ * a ^ (m + 1) * (a ^ k * t₁) := by group
      have heq2 : w₀ * a ^ (m + 1) = z * t₁ * t₂ := by
        calc w₀ * a ^ (m + 1) = (w₀ * a ^ m) * a := by rw [zpow_add_one, ← mul_assoc]
          _ = z * (t₁ * t₂) := by rw [← hz_eq]
          _ = z * t₁ * t₂ := by group
      rw [← heq1, heq2] at hlt
      exact lt_trans hlt hdown
    · obtain ⟨k, hlt⟩ := hstep_even m hm1
      obtain ⟨hr1, hr2, hpr, hcl⟩ := hmake k
      refine ⟨a ^ k * t₁, a ^ k * t₂, hr1, hr2, hpr, hcl, ?_⟩
      rw [← hz_eq] at hlt
      exact lt_trans hlt hup
  · -- y = a^m * t₁ (odd, already a reflection!): take t₁' = y, so z * t₁' = w₀!
    rw [hy_eq] at hz_eq hy_mem
    obtain ⟨hr1, hr2, hpr, hcl⟩ := hmake m
    refine ⟨a ^ m * t₁, a ^ m * t₂, hr1, hr2, hpr, hcl, ?_⟩
    have hzw : z * (a ^ m * t₁) = w₀ := by
      rw [hz_eq, mul_assoc, (hrefl m).mul_self, mul_one]
    rw [hzw]
    have hle : S.length w₀ ≤ S.length z := by
      rw [hz_eq]; exact hw₀_min (a ^ m * t₁) hy_mem
    exact lt_of_le_of_lt hle hup

/-- Sum of lengths of all prefixes of a list `ts` of elements in `W`. -/
noncomputable def prefixLenSum (ts : List W) : ℕ :=
  ∑ r ∈ Finset.range (ts.length + 1), S.length (ts.take r).prod

/-- If a list of reflections has strictly increasing prefix lengths and product `S.wordProd ω`
with `ω.Nodup`, then `ts.length = ω.length` and `closure ts = parab ω`. -/
lemma increasing_refl_prod_nodup :
    ∀ (ts : List W), (∀ t ∈ ts, S.IsReflection t) →
    (∀ r : ℕ, r < ts.length → S.length (ts.take r).prod < S.length (ts.take (r + 1)).prod) →
    ∀ (ω : List ι), ω.Nodup → ts.prod = S.wordProd ω →
      ts.length = ω.length ∧ Subgroup.closure {t : W | t ∈ ts} = parab S {x : ι | x ∈ ω} := by
  intro ts
  induction ts using List.reverseRecOn with
  | nil =>
    intro _ _ ω hnd hprod
    have hred := isReduced_of_nodup S hnd
    have hlen : ω.length = 0 := by
      rw [← hred.eq, ← hprod]; simp
    have hnil : ω = [] := List.eq_nil_of_length_eq_zero hlen
    subst hnil
    exact ⟨rfl, by simp [parab]⟩
  | append_singleton ts' t ih =>
    intro hts_ref hinc ω hnd hprod
    have ht_ref : S.IsReflection t := hts_ref t (by simp)
    have hts'_ref : ∀ u ∈ ts', S.IsReflection u := fun u hu => hts_ref u (by simp [hu])
    have hinc' : ∀ r : ℕ, r < ts'.length →
        S.length (ts'.take r).prod < S.length (ts'.take (r + 1)).prod := by
      intro r hr
      have h1 := hinc r (by simp; omega)
      have ht1 : (ts' ++ [t]).take r = ts'.take r := List.take_append_of_le_length (by omega)
      have ht2 : (ts' ++ [t]).take (r + 1) = ts'.take (r + 1) := List.take_append_of_le_length (by omega)
      rwa [ht1, ht2] at h1
    have hlt_last : S.length ts'.prod < S.length (S.wordProd ω) := by
      have h1 := hinc ts'.length (by simp)
      have ht1 : (ts' ++ [t]).take ts'.length = ts' := by simp
      have ht2 : (ts' ++ [t]).take (ts'.length + 1) = ts' ++ [t] := by simp
      rw [ht1, ht2, hprod] at h1
      exact h1
    have hprod_t : S.wordProd ω * t = ts'.prod := by
      rw [← hprod, List.prod_append, List.prod_singleton, mul_assoc, ht_ref.mul_self, mul_one]
    have hinv : S.IsRightInversion (S.wordProd ω) t := ⟨ht_ref, by rw [hprod_t]; exact hlt_last⟩
    have hneg := (isRightInversion_iff_isNeg S ht_ref).mp hinv
    obtain ⟨p, hp_lt, ht_get, herase⟩ := strong_exchange_of_isNeg S ω ht_ref hneg
    set ω' := ω.eraseIdx p
    have hnd' : ω'.Nodup := List.Nodup.eraseIdx p hnd
    have hprod' : ts'.prod = S.wordProd ω' := hprod_t.symm.trans herase
    obtain ⟨hlen', hcl'⟩ := ih hts'_ref hinc' ω' hnd' hprod'
    have hdrop_sub : ∀ x ∈ ω.drop (p + 1), x ∈ ω' := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      have hpj : p + 1 + j < ω.length := by
        have := List.length_drop (i := p + 1) (l := ω); omega
      have hget_drop : (ω.drop (p + 1))[j]'hj = ω[p + 1 + j]'hpj := List.getElem_drop
      rw [hget_drop]
      have hlen_er : (ω.eraseIdx p).length + 1 = ω.length := List.length_eraseIdx_add_one hp_lt
      have hpj_er : p + j < ω'.length := by dsimp [ω']; omega
      have hget_er : ω'[p + j]'hpj_er = ω[p + 1 + j]'hpj := by
        dsimp [ω']
        rw [List.getElem_eraseIdx_of_ge hpj_er (show p ≤ p + j by omega)]
        congr 1; omega
      rw [← hget_er]
      exact List.getElem_mem hpj_er
    have ht_formula : t = (S.wordProd (ω.drop (p + 1)))⁻¹ * S.simple (ω[p]'hp_lt) *
        S.wordProd (ω.drop (p + 1)) := by
      rw [ht_get, S.getD_rightInvSeq ω p]
      simp [hp_lt]
    have hword_drop_in_parab : S.wordProd (ω.drop (p + 1)) ∈ parab S {x : ι | x ∈ ω'} := by
      suffices ∀ L : List ι, (∀ x ∈ L, x ∈ ω') → S.wordProd L ∈ parab S {x : ι | x ∈ ω'} from
        this _ hdrop_sub
      intro L hL
      induction L with
      | nil => simp
      | cons a as iha =>
        rw [S.wordProd_cons]
        exact Subgroup.mul_mem _ (Subgroup.subset_closure ⟨a, hL a (by simp), rfl⟩)
          (iha fun x hx => hL x (by simp [hx]))
    have hparab_mono : parab S {x : ι | x ∈ ω'} ≤ parab S {x : ι | x ∈ ω} := by
      rw [parab, Subgroup.closure_le]
      rintro _ ⟨x, hx, rfl⟩
      exact Subgroup.subset_closure ⟨x, List.mem_of_mem_eraseIdx hx, rfl⟩
    constructor
    · have hler := List.length_eraseIdx_add_one hp_lt
      simp only [List.length_append, List.length_singleton, hlen']
      exact hler
    · apply le_antisymm
      · rw [Subgroup.closure_le]
        intro u hu
        simp only [Set.mem_setOf_eq, List.mem_append, List.mem_singleton] at hu
        rcases hu with hu' | rfl
        · exact hparab_mono (hcl' ▸ Subgroup.subset_closure hu')
        · rw [ht_formula]
          have hd_in : S.wordProd (ω.drop (p + 1)) ∈ parab S {x : ι | x ∈ ω} :=
            hparab_mono hword_drop_in_parab
          have hs_in : S.simple (ω[p]'hp_lt) ∈ parab S {x : ι | x ∈ ω} :=
            Subgroup.subset_closure ⟨ω[p]'hp_lt, List.getElem_mem hp_lt, rfl⟩
          exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hd_in) hs_in) hd_in
      · rw [parab, Subgroup.closure_le]
        rintro _ ⟨x, hx, rfl⟩
        have hcl_mono : Subgroup.closure {u : W | u ∈ ts'} ≤ Subgroup.closure {u : W | u ∈ ts' ++ [t]} :=
          Subgroup.closure_mono (fun u (hu : u ∈ ts') => List.mem_append_left [t] hu)
        obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hx
        by_cases hqp : q = p
        · subst hqp
          have hsimp_eq : S.simple (ω[q]'hq) = S.wordProd (ω.drop (q + 1)) * t *
              (S.wordProd (ω.drop (q + 1)))⁻¹ := by
            rw [ht_formula]; group
          rw [hsimp_eq]
          have hd_in : S.wordProd (ω.drop (q + 1)) ∈ Subgroup.closure {u : W | u ∈ ts' ++ [t]} :=
            hcl_mono (hcl'.symm ▸ hword_drop_in_parab)
          have ht_in : t ∈ Subgroup.closure {u : W | u ∈ ts' ++ [t]} :=
            Subgroup.subset_closure (by simp)
          exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hd_in ht_in) (Subgroup.inv_mem _ hd_in)
        · have hx_er : ω[q]'hq ∈ ω' := by
            dsimp [ω']
            rcases lt_or_gt_of_ne hqp with hlt | hgt
            · have hq' : q < (ω.eraseIdx p).length := by
                have := List.length_eraseIdx_add_one hp_lt; omega
              have he := List.getElem_eraseIdx_of_lt (l := ω) (i := p) (j := q) hq' hlt
              rw [← he]; exact List.getElem_mem hq'
            · have hq' : q - 1 < (ω.eraseIdx p).length := by
                have := List.length_eraseIdx_add_one hp_lt; omega
              have he := List.getElem_eraseIdx_of_ge (l := ω) (i := p) (j := q - 1) hq' (by omega)
              have hq1 : q - 1 + 1 = q := by omega
              have he' : (ω.eraseIdx p)[q - 1]'hq' = ω[q]'hq := by simpa [hq1] using he
              rw [← he']; exact List.getElem_mem hq'
          exact hcl_mono (hcl'.symm ▸ Subgroup.subset_closure ⟨ω[q]'hq, hx_er, rfl⟩)

/-- Main Section 4 theorem (BDSW14 Prop 2.2 at `x = 1`): any reflection factorization of a parabolic
Coxeter element `S.wordProd ω` (`ω.Nodup`) of length `≤ ω.length` has length `= ω.length`
and generates the standard parabolic subgroup `parab S {x | x ∈ ω}`. -/
theorem parabolic_coxeter_refl_gen
    {ω : List ι} (hnd : ω.Nodup) {ts : List W}
    (hts_ref : ∀ t ∈ ts, S.IsReflection t)
    (hts_len : ts.length ≤ ω.length)
    (hts_prod : ts.prod = S.wordProd ω) :
    ts.length = ω.length ∧ Subgroup.closure {t : W | t ∈ ts} = parab S {x : ι | x ∈ ω} := by
  suffices hmain : ∀ m : ℕ, ∀ K : ℕ, ∀ ts : List W,
      ts.length = m → prefixLenSum S ts = K →
      (∀ t ∈ ts, S.IsReflection t) → ts.length ≤ ω.length → ts.prod = S.wordProd ω →
      ts.length = ω.length ∧ Subgroup.closure {t : W | t ∈ ts} = parab S {x : ι | x ∈ ω} from
    hmain ts.length (prefixLenSum S ts) ts rfl rfl hts_ref hts_len hts_prod
  intro m
  induction m using Nat.strong_induction_on with
  | h m ihm =>
    intro K
    induction K using Nat.strong_induction_on with
    | h K ihK =>
      intro ts hm hK href hlen hprod
      -- Case 1: adjacent equal reflections cancel to length m - 2, impossible by ihm!
      by_cases hadj : ∃ i : ℕ, ∃ hi : i + 1 < ts.length, ts[i]'(by omega) = ts[i + 1]'hi
      · obtain ⟨i, hi, heq⟩ := hadj
        set ts' := ts.take i ++ ts.drop (i + 2)
        have hts'_len : ts'.length = m - 2 := by
          dsimp [ts']
          rw [List.length_append, List.length_take_of_le (by omega), List.length_drop]; omega
        have hts'_ref : ∀ u ∈ ts', S.IsReflection u := by
          intro u hu
          rcases List.mem_append.mp hu with h1 | h2
          · exact href u (List.mem_of_mem_take h1)
          · exact href u (List.mem_of_mem_drop h2)
        have hts'_prod : ts'.prod = S.wordProd ω := by
          have hsplit : ts = ts.take i ++ [ts[i]'(by omega), ts[i + 1]'hi] ++ ts.drop (i + 2) := by
            have h1 : ts = ts.take i ++ ts.drop i := (List.take_append_drop i ts).symm
            have h2 : ts.drop i = ts[i]'(by omega) :: ts.drop (i + 1) := List.drop_eq_getElem_cons (by omega)
            have h3 : ts.drop (i + 1) = ts[i + 1]'hi :: ts.drop (i + 2) := List.drop_eq_getElem_cons hi
            conv_lhs => rw [h1, h2, h3]
            simp
          rw [← hprod]
          conv_rhs => rw [hsplit]
          dsimp [ts']
          simp only [List.prod_append, List.prod_cons, List.prod_nil, mul_one, mul_assoc]
          rw [← heq, ← mul_assoc (ts[i]'(by omega)) (ts[i]'(by omega)),
            (href _ (List.getElem_mem (by omega))).mul_self, one_mul]
        have hres := ihm ts'.length (by omega) (prefixLenSum S ts') ts' rfl rfl
          hts'_ref (by omega) hts'_prod
        omega
      · -- Case 2: length peak at some i + 1
        by_cases hpeak : ∃ i : ℕ, i + 1 < ts.length ∧
            S.length (ts.take i).prod < S.length (ts.take (i + 1)).prod ∧
            S.length (ts.take (i + 2)).prod < S.length (ts.take (i + 1)).prod
        · obtain ⟨i, hi, hup, hdown⟩ := hpeak
          set z := (ts.take i).prod
          set t₁ := ts[i]'(by omega)
          set t₂ := ts[i + 1]'hi
          have ht₁ : S.IsReflection t₁ := href t₁ (List.getElem_mem _)
          have ht₂ : S.IsReflection t₂ := href t₂ (List.getElem_mem _)
          have hne : t₁ ≠ t₂ := fun h => hadj ⟨i, hi, h⟩
          have ht_i1 : (ts.take (i + 1)).prod = z * t₁ := by
            rw [List.take_succ_eq_append_getElem (by omega), List.prod_append, List.prod_singleton]
          have ht_i2 : (ts.take (i + 2)).prod = z * t₁ * t₂ := by
            rw [List.take_succ_eq_append_getElem hi, List.prod_append, List.prod_singleton, ht_i1]
          rw [ht_i1] at hup hdown
          rw [ht_i2] at hdown
          obtain ⟨t₁', t₂', ht₁', ht₂', hpr_eq, hcl_eq, hlt'⟩ :=
            dihedral_peak_reduction S ht₁ ht₂ hne hup hdown
          set ts' := ts.take i ++ [t₁', t₂'] ++ ts.drop (i + 2)
          have hsplit : ts = ts.take i ++ [t₁, t₂] ++ ts.drop (i + 2) := by
            have h1 : ts = ts.take i ++ ts.drop i := (List.take_append_drop i ts).symm
            have h2 : ts.drop i = t₁ :: ts.drop (i + 1) := List.drop_eq_getElem_cons (by omega)
            have h3 : ts.drop (i + 1) = t₂ :: ts.drop (i + 2) := List.drop_eq_getElem_cons hi
            conv_lhs => rw [h1, h2, h3]
            simp
          have hts'_len : ts'.length = m := by
            dsimp [ts']
            rw [List.length_append, List.length_append, List.length_take_of_le (by omega),
              List.length_drop]; simp; omega
          have hts'_ref : ∀ u ∈ ts', S.IsReflection u := by
            intro u hu
            dsimp [ts'] at hu
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
            rcases hu with (h1 | rfl | rfl) | h2
            · exact href u (List.mem_of_mem_take h1)
            · exact ht₁'
            · exact ht₂'
            · exact href u (List.mem_of_mem_drop h2)
          have hts'_prod : ts'.prod = S.wordProd ω := by
            rw [← hprod]
            conv_rhs => rw [hsplit]
            dsimp [ts']
            simp only [List.prod_append, List.prod_cons, List.prod_nil, mul_one, mul_assoc]
            rw [← mul_assoc t₁' t₂', hpr_eq, mul_assoc]
          have hts'_cl : Subgroup.closure {u : W | u ∈ ts'} = Subgroup.closure {u : W | u ∈ ts} := by
            have hset_eq : ∀ (A : Set W) (x y : W),
                Subgroup.closure (A ∪ {x, y}) = Subgroup.closure A ⊔ Subgroup.closure {x, y} :=
              fun A x y => Subgroup.closure_union A {x, y}
            have h1 : {u : W | u ∈ ts'} = ({u : W | u ∈ ts.take i ∨ u ∈ ts.drop (i + 2)} ∪ {t₁', t₂'}) := by
              ext u; dsimp [ts']; simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_insert_iff,
                Set.mem_singleton_iff, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
              tauto
            have h2 : {u : W | u ∈ ts} = ({u : W | u ∈ ts.take i ∨ u ∈ ts.drop (i + 2)} ∪ {t₁, t₂}) := by
              ext u; conv_lhs => rw [hsplit]
              simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_insert_iff,
                Set.mem_singleton_iff, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
              tauto
            rw [h1, h2, hset_eq, hset_eq, hcl_eq]
          have hK_lt : prefixLenSum S ts' < K := by
            rw [← hK]; unfold prefixLenSum
            rw [hts'_len, hm]
            refine Finset.sum_lt_sum ?_ ?_
            · intro r hr
              have hr_le : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
              by_cases hri : r ≤ i
              · have he1 : ts'.take r = ts.take r := by
                  dsimp [ts']
                  rw [List.append_assoc, List.take_append_of_le_length (by rw [List.length_take_of_le (by omega)]; exact hri),
                    List.take_take, min_eq_left hri]
                rw [he1]
              · by_cases hri1 : r = i + 1
                · subst hri1
                  have he1 : (ts'.take (i + 1)).prod = z * t₁' := by
                    dsimp [ts']
                    rw [List.append_assoc, List.take_append, List.length_take_of_le (by omega),
                      List.take_of_length_le (by rw [List.length_take_of_le (by omega)]; omega)]
                    have : i + 1 - i = 1 := by omega
                    rw [this]; simp [z]
                  rw [he1, ht_i1]; exact le_of_lt hlt'
                · have hge : i + 2 ≤ r := by omega
                  have he1 : (ts'.take r).prod = (ts.take r).prod := by
                    have htake_eq : ∀ (x y : W),
                        ((ts.take i ++ [x, y] ++ ts.drop (i + 2)).take r).prod =
                        (ts.take i).prod * (x * y) * ((ts.drop (i + 2)).take (r - (i + 2))).prod := by
                      intro x y
                      have hlen_l : (ts.take i ++ [x, y]).length = i + 2 := by
                        rw [List.length_append, List.length_take_of_le (by omega)]; simp
                      rw [List.take_append, hlen_l, List.take_of_length_le (by omega),
                        List.prod_append, List.prod_append]
                      simp [mul_assoc]
                    dsimp [ts']
                    conv_rhs => rw [hsplit]
                    rw [htake_eq t₁' t₂', htake_eq t₁ t₂, hpr_eq]
                  rw [he1]
            · refine ⟨i + 1, Finset.mem_range.mpr (by omega), ?_⟩
              have he1 : (ts'.take (i + 1)).prod = z * t₁' := by
                dsimp [ts']
                rw [List.append_assoc, List.take_append, List.length_take_of_le (by omega),
                  List.take_of_length_le (by rw [List.length_take_of_le (by omega)]; omega)]
                have : i + 1 - i = 1 := by omega
                rw [this]; simp [z]
              rw [he1, ht_i1]; exact hlt'
          obtain ⟨h1, h2⟩ := ihK (prefixLenSum S ts') hK_lt ts' hts'_len rfl hts'_ref (by omega) hts'_prod
          exact ⟨by omega, by rw [← hts'_cl]; exact h2⟩
        · -- Case 3: no peak ⇒ prefix lengths are strictly increasing!
          have hinc : ∀ r : ℕ, r < ts.length →
              S.length (ts.take r).prod < S.length (ts.take (r + 1)).prod := by
            intro r
            induction r with
            | zero =>
              intro hr
              have hne0 : S.length (ts.take 1).prod ≠ S.length (ts.take 0).prod := by
                rw [List.take_succ_eq_append_getElem hr, List.prod_append, List.prod_singleton]
                exact (href _ (List.getElem_mem hr)).length_mul_left_ne _
              have h0 : S.length (ts.take 0).prod = 0 := by simp
              show S.length (ts.take 0).prod < S.length (ts.take 1).prod
              omega
            | succ r ihr =>
              intro hr
              have hprev := ihr (by omega)
              have hne_s : S.length (ts.take (r + 2)).prod ≠ S.length (ts.take (r + 1)).prod := by
                rw [List.take_succ_eq_append_getElem hr, List.prod_append, List.prod_singleton]
                exact (href _ (List.getElem_mem hr)).length_mul_left_ne _
              have hnot_lt : ¬ S.length (ts.take (r + 2)).prod < S.length (ts.take (r + 1)).prod :=
                fun hlt => hpeak ⟨r, hr, hprev, hlt⟩
              show S.length (ts.take (r + 1)).prod < S.length (ts.take (r + 2)).prod
              omega
          exact increasing_refl_prod_nodup S ts href hinc ω hnd hprod

end DihedralAndHurwitz

/-! ## Section 5: Outward Roots & Maximal Parabolic Rigidity -/

section OutwardAndRigidity

open scoped Classical

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {W : Type*} [Group W]
variable {M : CoxeterMatrix ι} (S : CoxeterSystem M W)

/-- A root `α` is outward for `c` if `c^m α` is positive for all sufficiently large `m : ℕ`
and `c^(-m) α` is negative for all sufficiently large `m : ℕ`. -/
def IsOutward (c : W) (α : ι → ℝ) : Prop :=
  IsRoot S α ∧
  (∃ N : ℕ, ∀ m : ℕ, N ≤ m → IsPos (titsRep S (c ^ (m : ℤ)) α)) ∧
  (∃ N : ℕ, ∀ m : ℕ, N ≤ m → IsNeg (titsRep S (c ^ (-(m : ℤ))) α))

/-- Any element `g` commuting with `c` preserves `IsOutward S c`. -/
lemma isOutward_of_comm {c g : W} (hcomm : c * g = g * c) {α : ι → ℝ} (hα : IsOutward S c α) :
    IsOutward S c (titsRep S g α) := by
  rcases hα with ⟨hroot, ⟨Np, hNp⟩, ⟨Nn, hNn⟩⟩
  have hcomm_zpow : ∀ m : ℤ, c ^ m * g = g * c ^ m := fun m =>
    (Commute.zpow_left hcomm m).eq
  -- The orbit `m ↦ c^m α` on ℤ is injective because sign flips between +∞ and -∞
  have hinj : Function.Injective (fun m : ℤ => titsRep S (c ^ m) α) := by
    intro m₁ m₂ heq
    by_contra hne
    have hex_d : ∃ d : ℕ, 0 < d ∧ titsRep S (c ^ (d : ℤ)) α = α := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine ⟨(m₂ - m₁).natAbs, Int.natAbs_pos.mpr (by omega), ?_⟩
        have hd : ((m₂ - m₁).natAbs : ℤ) = m₂ - m₁ := Int.natAbs_of_nonneg (by omega)
        rw [hd]
        apply titsRep_injective_apply S (c ^ m₁)
        rw [← Module.End.mul_apply, ← map_mul, ← zpow_add, show m₁ + (m₂ - m₁) = m₂ by omega]
        exact heq.symm
      · refine ⟨(m₁ - m₂).natAbs, Int.natAbs_pos.mpr (by omega), ?_⟩
        have hd : ((m₁ - m₂).natAbs : ℤ) = m₁ - m₂ := Int.natAbs_of_nonneg (by omega)
        rw [hd]
        apply titsRep_injective_apply S (c ^ m₂)
        rw [← Module.End.mul_apply, ← map_mul, ← zpow_add, show m₂ + (m₁ - m₂) = m₁ by omega]
        exact heq
    obtain ⟨d, hd_pos, hd_fix⟩ := hex_d
    have hfix_mul : ∀ k : ℕ, titsRep S (c ^ ((k * d : ℕ) : ℤ)) α = α ∧
        titsRep S (c ^ (-((k * d : ℕ) : ℤ))) α = α := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        constructor
        · have hsp : c ^ ((((k + 1) * d : ℕ) : ℤ)) = c ^ (d : ℤ) * c ^ ((k * d : ℕ) : ℤ) := by
            rw [← zpow_add]; congr 1; push_cast; ring
          rw [hsp, map_mul, Module.End.mul_apply, ih.1, hd_fix]
        · have hsp : c ^ (-(((k + 1) * d : ℕ) : ℤ)) = c ^ (-(d : ℤ)) * c ^ (-((k * d : ℕ) : ℤ)) := by
            rw [← zpow_add]; congr 1; push_cast; ring
          have hinv_fix : titsRep S (c ^ (-(d : ℤ))) α = α := by
            apply titsRep_injective_apply S (c ^ (d : ℤ))
            rw [← Module.End.mul_apply, ← map_mul, ← zpow_add, add_neg_cancel, zpow_zero,
              map_one, Module.End.one_apply, hd_fix]
          rw [hsp, map_mul, Module.End.mul_apply, ih.2, hinv_fix]
    set k := Np + Nn + 1
    have hkd_p : Np ≤ k * d := le_trans (by omega) (Nat.le_mul_of_pos_right k hd_pos)
    have hkd_n : Nn ≤ k * d := le_trans (by omega) (Nat.le_mul_of_pos_right k hd_pos)
    have hp := hNp (k * d) hkd_p
    have hn := hNn (k * d) hkd_n
    rw [(hfix_mul k).1] at hp
    rw [(hfix_mul k).2] at hn
    exact not_isPos_of_isNeg hn hp
  -- Finiteness of positive roots sent to negative by `g`
  obtain ⟨ω, hred, hprod⟩ := S.exists_isReduced g
  have hfin_pos_flip : {m : ℕ | Np ≤ m ∧ IsNeg (titsRep S g (titsRep S (c ^ (m : ℤ)) α))}.Finite := by
    have hsub : (fun m : ℕ => titsRep S (c ^ (m : ℤ)) α) ''
        {m : ℕ | Np ≤ m ∧ IsNeg (titsRep S g (titsRep S (c ^ (m : ℤ)) α))} ⊆
        (fun t => if ht : S.IsReflection t then posRoot S ht else 0) '' {t | t ∈ S.rightInvSeq ω} := by
      rintro v ⟨m, ⟨hm_ge, hm_neg⟩, rfl⟩
      have hpr_m : IsPosRoot S (titsRep S (c ^ (m : ℤ)) α) := ⟨isRoot_titsRep S hroot _, hNp m hm_ge⟩
      obtain ⟨t, ht, hsign⟩ := refl_of_root S hpr_m.1
      have hpr_eq : posRoot S ht = titsRep S (c ^ (m : ℤ)) α := by
        rcases hsign with h1 | h2
        · exact h1
        · exfalso
          have hp := (posRoot_isPosRoot S ht).2
          rw [h2] at hp; exact not_isPos_of_isNeg hp hpr_m.2
      have hinv : S.IsRightInversion (S.wordProd ω) t := by
        rw [← hprod]; exact (isRightInversion_iff_isNeg S ht).mpr (hpr_eq.symm ▸ hm_neg)
      have hmem := (mem_rightInvSeq_iff_isRightInversion S hred).mpr hinv
      exact ⟨t, hmem, by dsimp only; rw [dif_pos ht, hpr_eq]⟩
    have hinj_nat : Function.Injective (fun m : ℕ => titsRep S (c ^ (m : ℤ)) α) := fun m₁ m₂ h =>
      Int.ofNat.inj (hinj h)
    exact (((List.finite_toSet (S.rightInvSeq ω)).image _).subset hsub).of_finite_image hinj_nat.injOn
  have hfin_neg_flip : {m : ℕ | Nn ≤ m ∧ IsPos (titsRep S g (titsRep S (c ^ (-(m : ℤ))) α))}.Finite := by
    have hsub : (fun m : ℕ => -titsRep S (c ^ (-(m : ℤ))) α) ''
        {m : ℕ | Nn ≤ m ∧ IsPos (titsRep S g (titsRep S (c ^ (-(m : ℤ))) α))} ⊆
        (fun t => if ht : S.IsReflection t then posRoot S ht else 0) '' {t | t ∈ S.rightInvSeq ω} := by
      rintro v ⟨m, ⟨hm_ge, hm_pos⟩, rfl⟩
      have hpr_m : IsPosRoot S (-titsRep S (c ^ (-(m : ℤ))) α) :=
        ⟨isRoot_neg S (isRoot_titsRep S hroot _), hNn m hm_ge⟩
      obtain ⟨t, ht, hsign⟩ := refl_of_root S hpr_m.1
      have hpr_eq : posRoot S ht = -titsRep S (c ^ (-(m : ℤ))) α := by
        rcases hsign with h1 | h2
        · exact h1
        · exfalso
          have hp := (posRoot_isPosRoot S ht).2
          rw [h2] at hp; exact not_isPos_of_isNeg hp hpr_m.2
      have hneg_g : IsNeg (titsRep S g (posRoot S ht)) := by
        rw [hpr_eq, map_neg]; change IsPos (- -titsRep S g _); rw [neg_neg]; exact hm_pos
      have hinv : S.IsRightInversion (S.wordProd ω) t := by
        rw [← hprod]; exact (isRightInversion_iff_isNeg S ht).mpr hneg_g
      have hmem := (mem_rightInvSeq_iff_isRightInversion S hred).mpr hinv
      exact ⟨t, hmem, by dsimp only; rw [dif_pos ht, hpr_eq]⟩
    have hinj_neg : Function.Injective (fun m : ℕ => -titsRep S (c ^ (-(m : ℤ))) α) := fun m₁ m₂ h => by
      have h1 : titsRep S (c ^ (-(m₁ : ℤ))) α = titsRep S (c ^ (-(m₂ : ℤ))) α := neg_inj.mp h
      have h2 := hinj h1
      omega
    exact (((List.finite_toSet (S.rightInvSeq ω)).image _).subset hsub).of_finite_image hinj_neg.injOn
  refine ⟨isRoot_titsRep S hroot g, ?_, ?_⟩
  · obtain ⟨B, hB⟩ := hfin_pos_flip.bddAbove
    refine ⟨max Np (B + 1), fun m hm => ?_⟩
    have hcomm_eq : titsRep S (c ^ (m : ℤ)) (titsRep S g α) =
        titsRep S g (titsRep S (c ^ (m : ℤ)) α) := by
      rw [← Module.End.mul_apply, ← map_mul, hcomm_zpow (m : ℤ), map_mul, Module.End.mul_apply]
    rw [hcomm_eq]
    have hr := isRoot_titsRep S (isRoot_titsRep S hroot (c ^ (m : ℤ))) g
    rcases isRoot_isPos_or_isNeg S hr with hp | hn
    · exact hp
    · exfalso
      have hmem : m ∈ {m : ℕ | Np ≤ m ∧ IsNeg (titsRep S g (titsRep S (c ^ (m : ℤ)) α))} :=
        ⟨le_trans (le_max_left _ _) hm, hn⟩
      have hle := hB hmem
      have : B + 1 ≤ m := le_trans (le_max_right _ _) hm
      omega
  · obtain ⟨B, hB⟩ := hfin_neg_flip.bddAbove
    refine ⟨max Nn (B + 1), fun m hm => ?_⟩
    have hcomm_eq : titsRep S (c ^ (-(m : ℤ))) (titsRep S g α) =
        titsRep S g (titsRep S (c ^ (-(m : ℤ))) α) := by
      rw [← Module.End.mul_apply, ← map_mul, hcomm_zpow (-(m : ℤ)), map_mul, Module.End.mul_apply]
    rw [hcomm_eq]
    have hr := isRoot_titsRep S (isRoot_titsRep S hroot (c ^ (-(m : ℤ)))) g
    rcases isRoot_isPos_or_isNeg S hr with hp | hn
    · exfalso
      have hmem : m ∈ {m : ℕ | Nn ≤ m ∧ IsPos (titsRep S g (titsRep S (c ^ (-(m : ℤ))) α))} :=
        ⟨le_trans (le_max_left _ _) hm, hp⟩
      have hle := hB hmem
      have : B + 1 ≤ m := le_trans (le_max_right _ _) hm
      omega
    · exact hn

/-- If `c = S.wordProd (a :: rest)` is straight, then `stdBasis a` is outward for `c`. -/
lemma isOutward_stdBasis_head {a : ι} {rest : List ι}
    (hstr : ∀ m : ℤ, S.length ((S.wordProd (a :: rest)) ^ m) = m.natAbs * (a :: rest).length) :
    IsOutward S (S.wordProd (a :: rest)) (stdBasis a) := by
  set c := S.wordProd (a :: rest)
  refine ⟨isRoot_stdBasis S a, ⟨0, fun m _ => ?_⟩, ⟨1, fun m hm => ?_⟩⟩
  · rw [titsRep_isPos_iff_not_isRightDescent, S.isRightDescent_iff]
    have hmul : c ^ ((m + 1 : ℕ) : ℤ) = c ^ (m : ℤ) * S.simple a * S.wordProd rest := by
      rw [show ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 by push_cast; ring, zpow_add_one]
      dsimp [c]; rw [S.wordProd_cons, mul_assoc]
    have htri : S.length (c ^ ((m + 1 : ℕ) : ℤ)) ≤
        S.length (c ^ (m : ℤ) * S.simple a) + S.length (S.wordProd rest) := by
      rw [hmul]; exact S.length_mul_le _ _
    have h1 := hstr ((m + 1 : ℕ) : ℤ)
    have h2 := hstr (m : ℤ)
    have h3 : S.length (S.wordProd rest) ≤ rest.length := S.length_wordProd_le rest
    simp only [Int.natAbs_natCast, List.length_cons] at h1 h2
    rw [Nat.add_mul, one_mul] at h1
    omega
  · rw [titsRep_isNeg_iff_isRightDescent, S.isRightDescent_iff]
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 1 := ⟨m - 1, by omega⟩
    have hcinv : c⁻¹ * S.simple a = (S.wordProd rest)⁻¹ := by
      dsimp [c]; rw [S.wordProd_cons, mul_inv_rev, S.inv_simple, mul_assoc, S.simple_mul_simple_self, mul_one]
    have hmul : c ^ (-((k + 1 : ℕ) : ℤ)) * S.simple a = c ^ (-(k : ℤ)) * (S.wordProd rest)⁻¹ := by
      have hsp : c ^ (-((k + 1 : ℕ) : ℤ)) = c ^ (-(k : ℤ)) * c⁻¹ := by
        rw [← zpow_neg_one, ← zpow_add]; congr 1; push_cast; ring
      rw [hsp, mul_assoc, hcinv]
    have htri : S.length (c ^ (-((k + 1 : ℕ) : ℤ)) * S.simple a) ≤
        S.length (c ^ (-(k : ℤ))) + S.length (S.wordProd rest)⁻¹ := by
      rw [hmul]; exact S.length_mul_le _ _
    have hlow : S.length (c ^ (-((k + 1 : ℕ) : ℤ))) ≤
        S.length (c ^ (-((k + 1 : ℕ) : ℤ)) * S.simple a) + 1 := by
      calc S.length (c ^ (-((k + 1 : ℕ) : ℤ)))
          = S.length (c ^ (-((k + 1 : ℕ) : ℤ)) * S.simple a * S.simple a) := by
              rw [mul_assoc, S.simple_mul_simple_self, mul_one]
        _ ≤ S.length (c ^ (-((k + 1 : ℕ) : ℤ)) * S.simple a) + S.length (S.simple a) := S.length_mul_le _ _
        _ = S.length (c ^ (-((k + 1 : ℕ) : ℤ)) * S.simple a) + 1 := by rw [S.length_simple]
    have h1 := hstr (-((k + 1 : ℕ) : ℤ))
    have h2 := hstr (-(k : ℤ))
    have h3 : S.length (S.wordProd rest)⁻¹ ≤ rest.length := by
      rw [S.length_inv]; exact S.length_wordProd_le rest
    simp only [Int.natAbs_neg, Int.natAbs_natCast, List.length_cons] at h1 h2
    rw [Nat.add_mul, one_mul] at h1
    omega

/-- Every outward root of `c = S.wordProd word` (`word.Nodup`) lies in the `⟨c⟩`-orbit of one of
the positive roots of `S.leftInvSeq word`. -/
lemma exists_zpow_mem_leftInvSeq_of_isOutward {word : List ι} (hnd : word.Nodup)
    {α : ι → ℝ} (hα : IsOutward S (S.wordProd word) α) :
    ∃ k : ℤ, ∃ j : ℕ, ∃ hj : j < word.length,
      titsRep S ((S.wordProd word) ^ k) α =
        titsRep S (S.wordProd (word.take j)) (stdBasis (word[j]'hj)) := by
  set c := S.wordProd word
  rcases hα with ⟨hroot, ⟨Np, hNp⟩, ⟨Nn, hNn⟩⟩
  have hex_flip : ∃ k : ℤ,
      IsNeg (titsRep S (c ^ (k - 1)) α) ∧ IsPos (titsRep S (c ^ k) α) := by
    suffices ∀ d : ℕ, IsPos (titsRep S (c ^ ((d : ℤ) - (Nn : ℤ))) α) →
        ∃ k : ℤ, IsNeg (titsRep S (c ^ (k - 1)) α) ∧ IsPos (titsRep S (c ^ k) α) by
      refine this (Np + Nn) ?_
      have heq : ((Np + Nn : ℕ) : ℤ) - (Nn : ℤ) = (Np : ℤ) := by push_cast; ring
      rw [heq]; exact hNp Np le_rfl
    intro d
    induction d with
    | zero =>
      intro hpos
      have hneg := hNn Nn le_rfl
      simp only [Nat.cast_zero, zero_sub] at hpos
      exact False.elim (not_isPos_of_isNeg hneg hpos)
    | succ d ihd =>
      intro hpos
      have hr := isRoot_titsRep S hroot (c ^ ((d : ℤ) - (Nn : ℤ)))
      rcases isRoot_isPos_or_isNeg S hr with hp | hn
      · exact ihd hp
      · refine ⟨((d + 1 : ℕ) : ℤ) - (Nn : ℤ), ?_, hpos⟩
        have heq : (((d + 1 : ℕ) : ℤ) - (Nn : ℤ)) - 1 = (d : ℤ) - (Nn : ℤ) := by push_cast; ring
        rw [heq]; exact hn
  obtain ⟨k, hk_neg, hk_pos⟩ := hex_flip
  set β := titsRep S (c ^ k) α
  have hβ_pos : IsPosRoot S β := ⟨isRoot_titsRep S hroot _, hk_pos⟩
  obtain ⟨t, ht, hsign⟩ := refl_of_root S hβ_pos.1
  have hpr : posRoot S ht = β := by
    rcases hsign with h1 | h2
    · exact h1
    · exfalso
      have hp := (posRoot_isPosRoot S ht).2
      rw [h2] at hp; exact not_isPos_of_isNeg hp hβ_pos.2
  have hcinv_neg : IsNeg (titsRep S c⁻¹ (posRoot S ht)) := by
    rw [hpr]; dsimp [β]
    rw [← Module.End.mul_apply, ← map_mul, ← zpow_neg_one, ← zpow_add,
      show -1 + k = k - 1 by omega]
    exact hk_neg
  have hlinv : S.IsLeftInversion (S.wordProd word) t :=
    S.isRightInversion_inv_iff.mp ((isRightInversion_iff_isNeg S ht).mpr hcinv_neg)
  have hred := isReduced_of_nodup S hnd
  have hmem := (mem_leftInvSeq_iff_isLeftInversion S hred).mpr hlinv
  obtain ⟨j, hj_lis, hj_eq⟩ := List.getElem_of_mem hmem
  have hj : j < word.length := by simpa using hj_lis
  refine ⟨k, j, hj, ?_⟩
  rw [← posRoot_getElem_leftInvSeq S hred hj]
  change β = posRoot S (S.isReflection_of_mem_leftInvSeq word (List.getElem_mem hj_lis))
  rw [← hpr]
  apply posRoot_eq_of_formula S ht (posRoot_isPosRoot S _)
  intro v; rw [← hj_eq]; exact titsRep_refl_eq S _ v

/-- If a positive root `α` has `α a = 0`, then its reflection lies in `parab S {x | x ≠ a}`. -/
lemma refl_mem_parab_of_coord_zero {a : ι} {t : W} (ht : S.IsReflection t)
    (h0 : posRoot S ht a = 0) : t ∈ parab S {x : ι | x ≠ a} := by
  suffices ∀ n : ℕ, ∀ t : W, ∀ ht : S.IsReflection t, S.length t = n →
      posRoot S ht a = 0 → t ∈ parab S {x : ι | x ≠ a} from
    this (S.length t) t ht rfl h0
  intro n
  induction n using Nat.strong_induction_on with
  | h n ihn =>
    intro t ht hn hta0
    have ht_ne1 : t ≠ 1 := by
      intro h1; have hodd := ht.odd_length; rw [h1, S.length_one] at hodd
      exact Nat.not_odd_zero hodd
    obtain ⟨j, hj_desc⟩ := S.exists_rightDescent_of_ne_one ht_ne1
    have hja : j ≠ a := by
      intro h
      subst h
      have hneg := (titsRep_isNeg_iff_isRightDescent S t j).mpr hj_desc
      have hle := (isNeg_iff_forall_nonpos.mp hneg).1 j
      rw [titsRep_refl_eq S ht] at hle
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, stdBasis, Pi.single_eq_same,
        hta0, mul_zero, sub_zero] at hle
      linarith
    by_cases hts : t = S.simple j
    · rw [hts]; exact Subgroup.subset_closure ⟨j, hja, rfl⟩
    · set α := posRoot S ht
      have hα_ne : α ≠ stdBasis j := fun h => hts (posRoot_inj S ht (S.isReflection_simple j) (by rw [posRoot_simple]; exact h))
      have hneg_j : IsNeg (titsRep S t (stdBasis j)) :=
        (titsRep_isNeg_iff_isRightDescent S t j).mpr hj_desc
      set β := -titsRep S t (stdBasis j)
      have hβ_pos : IsPosRoot S β := ⟨isRoot_neg S (isRoot_titsRep S (isRoot_stdBasis S j) t), hneg_j⟩
      have hβ_ne : β ≠ stdBasis j := by
        intro hβeq
        have htj : titsRep S t (stdBasis j) = -stdBasis j := by
          dsimp [β] at hβeq; exact neg_eq_iff_eq_neg.mp hβeq
        rw [titsRep_refl_eq S ht] at htj
        have hprop : (2 * Bform M α (stdBasis j)) • α = (2 : ℝ) • stdBasis j := by
          ext k; have hk := congrFun htj k
          simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hk ⊢
          linarith
        have hBne : Bform M α (stdBasis j) ≠ 0 := by
          intro hB0; rw [hB0, mul_zero, zero_smul] at hprop
          have := congrFun hprop j; simp [stdBasis] at this
        have hα_eq : α = (1 / Bform M α (stdBasis j)) • stdBasis j := by
          ext k; have hk := congrFun hprop k
          simp only [Pi.smul_apply, smul_eq_mul] at hk ⊢
          field_simp [hBne]; linarith
        have hsq : (1 / Bform M α (stdBasis j)) ^ 2 = 1 := by
          have h1 : Bform M α α = 1 := isRoot_Bform_self S (posRoot_isPosRoot S ht).1
          rw [hα_eq, Bform_smul_left, Bform_smul_right, Bform_stdBasis, Bmat_diag] at h1
          linarith
        have hpos_c : 0 ≤ 1 / Bform M α (stdBasis j) := by
          have h1 : 0 ≤ α j := (posRoot_isPosRoot S ht).2.1 j
          rw [hα_eq] at h1; simpa [stdBasis] using h1
        have hc1 : 1 / Bform M α (stdBasis j) = 1 := by nlinarith
        rw [hc1, one_smul] at hα_eq
        exact hα_ne hα_eq
      have hnot_neg_β : ¬ IsNeg (reflLin M j β) := by
        intro hn; exact hβ_ne ((reflLin_isNeg_iff S hβ_pos).mp hn)
      have hpos_rβ : IsPos (reflLin M j β) := by
        have hr : IsRoot S (reflLin M j β) := by
          rw [← titsRep_simple S j]; exact isRoot_titsRep S hβ_pos.1 (S.simple j)
        rcases isRoot_isPos_or_isNeg S hr with hp | hn
        · exact hp
        · exact False.elim (hnot_neg_β hn)
      have hld_ts : S.IsLeftDescent (t * S.simple j) j := by
        rw [← S.isRightDescent_inv_iff, ← titsRep_isNeg_iff_isRightDescent S]
        rw [mul_inv_rev, S.inv_simple, ht.inv, map_mul, Module.End.mul_apply, titsRep_simple]
        have heq : reflLin M j (titsRep S t (stdBasis j)) = -reflLin M j β := by
          dsimp [β]; rw [map_neg, neg_neg]
        rw [heq]; change IsPos (- -reflLin M j β); rw [neg_neg]; exact hpos_rβ
      set t' := S.simple j * t * S.simple j
      have ht'_ref : S.IsReflection t' := by
        have : t' = S.simple j * t * (S.simple j)⁻¹ := by simp [t']
        rw [this]; exact ht.conj (S.simple j)
      have hlen_t' : S.length t' < n := by
        have h1 : S.length (t * S.simple j) + 1 = S.length t := S.isRightDescent_iff.mp hj_desc
        have h2 : S.length (S.simple j * (t * S.simple j)) + 1 = S.length (t * S.simple j) :=
          S.isLeftDescent_iff.mp hld_ts
        have heq_t' : t' = S.simple j * (t * S.simple j) := by dsimp [t']; group
        rw [heq_t']; omega
      have hpr_t' : posRoot S ht'_ref = reflLin M j α := by
        have hpos_rα : IsPos (reflLin M j α) := by
          have hr : IsRoot S (reflLin M j α) := by
            rw [← titsRep_simple S j]; exact isRoot_titsRep S (posRoot_isPosRoot S ht).1 (S.simple j)
          rcases isRoot_isPos_or_isNeg S hr with hp | hn
          · exact hp
          · exact False.elim (hα_ne ((reflLin_isNeg_iff S (posRoot_isPosRoot S ht)).mp hn))
        have hconj_eq : t' = S.simple j * t * (S.simple j)⁻¹ := by simp [t']
        have hc := posRoot_conj S ht (S.simple j)
        rw [titsRep_simple] at hc
        have hpe : posRoot S ht'_ref = posRoot S (ht.conj (S.simple j)) := by
          apply posRoot_eq_of_formula S ht'_ref (posRoot_isPosRoot S _)
          intro v; rw [hconj_eq]; exact titsRep_refl_eq S (ht.conj (S.simple j)) v
        rw [hpe]
        rcases hc with h1 | h2
        · exact h1
        · exfalso
          have hp := (posRoot_isPosRoot S (ht.conj (S.simple j))).2
          rw [h2] at hp; exact not_isPos_of_isNeg hp hpos_rα
      have ht'a0 : posRoot S ht'_ref a = 0 := by
        rw [hpr_t', reflLin_apply]
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, stdBasis, Pi.single_eq_of_ne hja.symm,
          mul_zero, sub_zero]
        exact hta0
      have ht'_mem : t' ∈ parab S {x : ι | x ≠ a} := ihn (S.length t') hlen_t' t' ht'_ref rfl ht'a0
      have hsj_mem : S.simple j ∈ parab S {x : ι | x ≠ a} := Subgroup.subset_closure ⟨j, hja, rfl⟩
      have ht_back : t = S.simple j * t' * S.simple j := by
        dsimp [t']
        calc t = (S.simple j * S.simple j) * t * (S.simple j * S.simple j) := by
              rw [S.simple_mul_simple_self, one_mul, mul_one]
          _ = S.simple j * (S.simple j * t * S.simple j) * S.simple j := by group
      rw [ht_back]
      exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hsj_mem ht'_mem) hsj_mem

/-- Maximal Parabolic Rigidity: in an infinite irreducible Coxeter system, if `h` conjugates
the maximal parabolic `parab S {x | x ≠ a}` onto `parab S {x | x ≠ b}`, then `a = b` and
`h ∈ parab S {x | x ≠ a}`. -/
theorem max_parab_rigidity [Infinite W] (hirr : IsIrreducible M)
    {a b : ι} {h : W}
    (hconj : ∀ w : W, w ∈ parab S {x : ι | x ≠ a} ↔ h * w * h⁻¹ ∈ parab S {x : ι | x ≠ b}) :
    a = b ∧ h ∈ parab S {x : ι | x ≠ a} := by
  set I : Set ι := {x : ι | x ≠ a}
  set J : Set ι := {x : ι | x ≠ b}
  have hex_len : ∃ n : ℕ, ∃ u ∈ parab S I, S.length (h * u) = n :=
    ⟨S.length h, 1, Subgroup.one_mem _, by simp⟩
  obtain ⟨u₀, hu₀_mem, hu₀_len⟩ := Nat.find_spec hex_len
  set w₀ := h * u₀
  have hw₀_min : ∀ u ∈ parab S I, S.length w₀ ≤ S.length (w₀ * u) := by
    intro u hu
    rw [hu₀_len]
    have : w₀ * u = h * (u₀ * u) := by dsimp [w₀]; group
    rw [this]
    exact Nat.find_min' hex_len ⟨u₀ * u, Subgroup.mul_mem _ hu₀_mem hu, rfl⟩
  have hw₀_conj : ∀ w : W, w ∈ parab S I ↔ w₀ * w * w₀⁻¹ ∈ parab S J := by
    intro w
    have heq : w₀ * w * w₀⁻¹ = h * (u₀ * w * u₀⁻¹) * h⁻¹ := by dsimp [w₀]; group
    rw [heq, ← hconj]
    constructor
    · intro hw; exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hu₀_mem hw) (Subgroup.inv_mem _ hu₀_mem)
    · intro hw'
      have : w = u₀⁻¹ * (u₀ * w * u₀⁻¹) * u₀ := by group
      rw [this]
      exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hu₀_mem) hw') hu₀_mem
  have hw₀_pos_I : ∀ i ∈ I, IsPos (titsRep S w₀ (stdBasis i)) := by
    intro i hi
    rw [titsRep_isPos_iff_not_isRightDescent, S.isRightDescent_iff]
    have := hw₀_min (S.simple i) (Subgroup.subset_closure ⟨i, hi, rfl⟩)
    omega
  have hw₀inv_pos_J : ∀ j ∈ J, IsPos (titsRep S w₀⁻¹ (stdBasis j)) := by
    intro j hj
    rw [titsRep_isPos_iff_not_isRightDescent, S.isRightDescent_inv_iff, S.isLeftDescent_iff]
    have hconj_in : w₀⁻¹ * S.simple j * w₀ ∈ parab S I := by
      rw [hw₀_conj]
      have : w₀ * (w₀⁻¹ * S.simple j * w₀) * w₀⁻¹ = S.simple j := by group
      rw [this]; exact Subgroup.subset_closure ⟨j, hj, rfl⟩
    have hmul : S.simple j * w₀ = w₀ * (w₀⁻¹ * S.simple j * w₀) := by group
    rw [hmul]; have := hw₀_min _ hconj_in; omega
  -- w₀ maps each stdBasis i (i ∈ I) to some stdBasis j (j ∈ J)
  have hw₀_perm : ∀ i ∈ I, ∃ j ∈ J, titsRep S w₀ (stdBasis i) = stdBasis j := by
    intro i hi
    set α := titsRep S w₀ (stdBasis i)
    have hα_pos : IsPosRoot S α := ⟨⟨w₀, i, rfl⟩, hw₀_pos_I i hi⟩
    have ht_ref : S.IsReflection (w₀ * S.simple i * w₀⁻¹) := (S.isReflection_simple i).conj w₀
    have ht_inJ : w₀ * S.simple i * w₀⁻¹ ∈ parab S J :=
      (hw₀_conj (S.simple i)).mp (Subgroup.subset_closure ⟨i, hi, rfl⟩)
    have hα_pr : posRoot S ht_ref = α := by
      have hc := posRoot_conj S (S.isReflection_simple i) w₀
      rw [posRoot_simple] at hc
      rcases hc with h1 | h2
      · exact h1
      · exfalso
        have hp := (posRoot_isPosRoot S ht_ref).2
        rw [h2] at hp; exact not_isPos_of_isNeg hp hα_pos.2
    have hαb0 : α b = 0 := by
      have hfix := mem_parab_coord_invariant S ht_inJ (show b ∉ J from fun h => h rfl) α
      rw [titsRep_refl_eq S ht_ref, hα_pr, isRoot_Bform_self S hα_pos.1] at hfix
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_one] at hfix
      linarith
    have hex_j : ∃ j : ι, 0 < α j := by
      by_contra hno; push Not at hno
      exact hα_pos.2.2 (funext fun k => le_antisymm (hno k) (hα_pos.2.1 k))
    obtain ⟨j₀, hj₀_pos⟩ := hex_j
    have hj₀J : j₀ ∈ J := fun h => by subst h; linarith
    have hdecomp : stdBasis i = ∑ j : ι, α j • titsRep S w₀⁻¹ (stdBasis j) := by
      have h1 : α = ∑ j : ι, α j • stdBasis j := by ext k; simp [stdBasis, Pi.single_apply]
      have h2 := congrArg (titsRep S w₀⁻¹) h1
      dsimp [α] at h2
      rw [titsRep_inv_apply, map_sum] at h2
      simpa only [map_smul] using h2
    have hterm_nn : ∀ j k : ι, 0 ≤ (α j • titsRep S w₀⁻¹ (stdBasis j)) k := by
      intro j k
      by_cases hjb : j = b
      · subst hjb; simp [hαb0]
      · simp only [Pi.smul_apply, smul_eq_mul]
        exact mul_nonneg (hα_pos.2.1 j) ((hw₀inv_pos_J j hjb).1 k)
    have hother0 : ∀ k : ι, k ≠ i → (titsRep S w₀⁻¹ (stdBasis j₀)) k = 0 := by
      intro k hki
      have hk := congrFun hdecomp k
      rw [Finset.sum_apply] at hk
      have hstd0 : stdBasis i k = 0 := Pi.single_eq_of_ne hki 1
      rw [hstd0] at hk
      have hterm0 : (α j₀ • titsRep S w₀⁻¹ (stdBasis j₀)) k = 0 := by
        have hsplit := Finset.add_sum_erase Finset.univ
          (fun j => (α j • titsRep S w₀⁻¹ (stdBasis j)) k) (Finset.mem_univ j₀)
        have hrest : 0 ≤ ∑ j ∈ Finset.univ.erase j₀, (α j • titsRep S w₀⁻¹ (stdBasis j)) k :=
          Finset.sum_nonneg fun j _ => hterm_nn j k
        have hnn := hterm_nn j₀ k
        linarith
      simp only [Pi.smul_apply, smul_eq_mul] at hterm0
      exact (mul_eq_zero.mp hterm0).resolve_left hj₀_pos.ne'
    have hwj_eq : titsRep S w₀⁻¹ (stdBasis j₀) =
        ((titsRep S w₀⁻¹ (stdBasis j₀)) i) • stdBasis i := by
      ext k
      by_cases hki : k = i
      · subst hki; simp [stdBasis]
      · rw [hother0 k hki]; simp [stdBasis, hki]
    have hsq : ((titsRep S w₀⁻¹ (stdBasis j₀)) i) ^ 2 = 1 := by
      have := isRoot_Bform_self S ⟨w₀⁻¹, j₀, rfl⟩
      rw [hwj_eq, Bform_smul_left, Bform_smul_right, Bform_stdBasis, Bmat_diag] at this
      linarith
    have hnn_i : 0 ≤ (titsRep S w₀⁻¹ (stdBasis j₀)) i := (hw₀inv_pos_J j₀ hj₀J).1 i
    have hi1 : (titsRep S w₀⁻¹ (stdBasis j₀)) i = 1 := by nlinarith
    rw [hi1, one_smul] at hwj_eq
    refine ⟨j₀, hj₀J, ?_⟩
    have := congrArg (titsRep S w₀) hwj_eq
    rw [titsRep_apply_inv] at this
    exact this.symm
  by_cases hw₀1 : w₀ = 1
  · have hab : a = b := by
      by_contra hne
      obtain ⟨j, hjJ, hjeq⟩ := hw₀_perm b (Ne.symm hne)
      rw [hw₀1, map_one, Module.End.one_apply] at hjeq
      have := congrFun hjeq b
      simp [stdBasis, Pi.single_apply] at this
      have hjb : b = j := by by_contra hc; simp [hc] at this
      exact hjJ hjb.symm
    have hh_mem : h ∈ parab S I := by
      have : h = u₀⁻¹ := by
        have := congrArg (· * u₀⁻¹) hw₀1
        simpa [w₀, mul_assoc] using this
      rw [this]; exact Subgroup.inv_mem _ hu₀_mem
    exact ⟨hab, hh_mem⟩
  · -- w₀ ≠ 1 implies W is finite, contradicting [Infinite W]!
    exfalso
    obtain ⟨i₀, hi₀_desc⟩ := S.exists_rightDescent_of_ne_one hw₀1
    have hi₀a : i₀ = a := by
      by_contra hne
      have hp := hw₀_pos_I i₀ hne
      exact not_isPos_of_isNeg ((titsRep_isNeg_iff_isRightDescent S w₀ i₀).mpr hi₀_desc) hp
    subst hi₀a
    have hneg_a : IsNeg (titsRep S w₀ (stdBasis i₀)) :=
      (titsRep_isNeg_iff_isRightDescent S w₀ i₀).mpr hi₀_desc
    have hwa_b_neg : (titsRep S w₀ (stdBasis i₀)) b < 0 := by
      have hle := (isNeg_iff_forall_nonpos.mp hneg_a).1 b
      by_contra hge; push Not at hge
      have h0 : (titsRep S w₀ (stdBasis i₀)) b = 0 := le_antisymm hle hge
      set γ := -titsRep S w₀ (stdBasis i₀)
      have hγ_pos : IsPos γ := hneg_a
      have hγb0 : γ b = 0 := by dsimp [γ]; simp [h0]
      have hdecomp : -stdBasis i₀ = ∑ j : ι, γ j • titsRep S w₀⁻¹ (stdBasis j) := by
        have h1 : γ = ∑ j : ι, γ j • stdBasis j := by ext k; simp [stdBasis, Pi.single_apply]
        have h2 := congrArg (titsRep S w₀⁻¹) h1
        conv_lhs at h2 => dsimp [γ]
        rw [map_neg, titsRep_inv_apply, map_sum] at h2
        simpa only [map_smul] using h2
      have hsum_nn : 0 ≤ (∑ j : ι, γ j • titsRep S w₀⁻¹ (stdBasis j)) i₀ := by
        rw [Finset.sum_apply]
        refine Finset.sum_nonneg fun j _ => ?_
        by_cases hjb : j = b
        · subst hjb; simp [hγb0]
        · simp only [Pi.smul_apply, smul_eq_mul]
          exact mul_nonneg (hγ_pos.1 j) ((hw₀inv_pos_J j hjb).1 i₀)
      have hi0 := congrFun hdecomp i₀
      have hstd : (-stdBasis i₀) i₀ = -1 := by simp [stdBasis]
      rw [hstd] at hi0
      linarith
    -- Define Φ_ext = {α | IsPosRoot S α ∧ 0 < α i₀} and show it is finite!
    set Φ_ext : Set (ι → ℝ) := {α : ι → ℝ | IsPosRoot S α ∧ 0 < α i₀}
    obtain ⟨ω₀, hred₀, hprod₀⟩ := S.exists_isReduced w₀
    have hΦ_ext_fin : Φ_ext.Finite := by
      have hsub : Φ_ext ⊆
          (fun t => if ht : S.IsReflection t then posRoot S ht else 0) '' {t | t ∈ S.rightInvSeq ω₀} := by
        rintro α ⟨hα_pr, hα_pos_a⟩
        have hwα_b : (titsRep S w₀ α) b < 0 := by
          have h1 : α = ∑ k : ι, α k • stdBasis k := by ext r; simp [stdBasis, Pi.single_apply]
          have h2 : titsRep S w₀ α = ∑ k : ι, α k • titsRep S w₀ (stdBasis k) := by
            conv_lhs => rw [h1, map_sum]
            refine Finset.sum_congr rfl fun k _ => map_smul _ _ _
          rw [h2, Finset.sum_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
          have hrest0 : ∑ k ∈ Finset.univ.erase i₀, (α k • titsRep S w₀ (stdBasis k)) b = 0 := by
            refine Finset.sum_eq_zero fun k hk => ?_
            obtain ⟨j, hjJ, hjeq⟩ := hw₀_perm k (Finset.mem_erase.mp hk).1
            rw [hjeq]; simp [stdBasis, Pi.single_eq_of_ne (Ne.symm hjJ)]
          rw [hrest0, add_zero]
          simp only [Pi.smul_apply, smul_eq_mul]
          exact mul_neg_of_pos_of_neg hα_pos_a hwa_b_neg
        have hwα_neg : IsNeg (titsRep S w₀ α) := by
          rcases isRoot_isPos_or_isNeg S (isRoot_titsRep S hα_pr.1 w₀) with hp | hn
          · linarith [hp.1 b]
          · exact hn
        obtain ⟨t, ht, hsign⟩ := refl_of_root S hα_pr.1
        have hpr_eq : posRoot S ht = α := by
          rcases hsign with h1 | h2
          · exact h1
          · exfalso; have hp := (posRoot_isPosRoot S ht).2
            rw [h2] at hp; exact not_isPos_of_isNeg hp hα_pr.2
        have hinv : S.IsRightInversion (S.wordProd ω₀) t := by
          rw [← hprod₀]; exact (isRightInversion_iff_isNeg S ht).mpr (hpr_eq.symm ▸ hwα_neg)
        have hmem := (mem_rightInvSeq_iff_isRightInversion S hred₀).mpr hinv
        exact ⟨t, hmem, by dsimp only; rw [dif_pos ht, hpr_eq]⟩
      exact ((List.finite_toSet (S.rightInvSeq ω₀)).image _).subset hsub
    -- Any u ∈ parab S I preserves Φ_ext; and if u fixes all of Φ_ext, then u = 1!
    have hparab_pres : ∀ u : parab S I, ∀ α ∈ Φ_ext, titsRep S u.1 α ∈ Φ_ext := by
      rintro ⟨u, hu⟩ α ⟨hα_pr, hαa⟩
      have hcoord : (titsRep S u α) i₀ = α i₀ := mem_parab_coord_invariant S hu (fun h => h rfl) α
      have hpos_u : IsPos (titsRep S u α) := by
        rcases isRoot_isPos_or_isNeg S (isRoot_titsRep S hα_pr.1 u) with hp | hn
        · exact hp
        · linarith [(isNeg_iff_forall_nonpos.mp hn).1 i₀]
      exact ⟨⟨isRoot_titsRep S hα_pr.1 u, hpos_u⟩, by linarith⟩
    have hspan_all : ∀ u ∈ parab S I, (∀ α ∈ Φ_ext, titsRep S u α = α) → u = 1 := by
      intro u hu hfix
      -- Induct on BFS shells Reach d from i₀ to show stdBasis y is fixed for every y ∈ Reach d
      let Reach : ℕ → Finset ι := fun d =>
        Nat.rec {i₀} (fun _ R => R ∪ Finset.univ.filter (fun y => ∃ x ∈ R, CoxAdj M x y)) d
      have hmono : ∀ d, Reach d ⊆ Reach (d + 1) := fun d => Finset.subset_union_left
      have hi0_mem : ∀ d, i₀ ∈ Reach d := fun d => by
        induction d with
        | zero => simp [Reach]
        | succ d ih => exact hmono d ih
      have hstep_full : ∀ d, Reach d = Reach (d + 1) → Reach d = Finset.univ := by
        intro d heq
        rcases Classical.em (Reach d = Finset.univ) with h | hne
        · exact h
        · exfalso
          set A : Set ι := {y : ι | y ∈ Reach d}
          have hne_set : A ≠ Set.univ := fun h =>
            hne (Finset.eq_univ_iff_forall.mpr fun y => by change y ∈ A; rw [h]; exact Set.mem_univ y)
          obtain ⟨x, hx, y, hy, hM⟩ := hirr A ⟨i₀, hi0_mem d⟩ hne_set
          have hy_in : y ∈ Reach (d + 1) :=
            Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx, fun h => hy (h ▸ hx), hM⟩)
          rw [← heq] at hy_in; exact hy hy_in
      have hcard_grow : ∀ d, Reach d = Finset.univ ∨ d + 1 ≤ (Reach d).card := by
        intro d
        induction d with
        | zero => right; simp [Reach]
        | succ d ih =>
          rcases ih with hfull | hge
          · left; exact Finset.eq_univ_iff_forall.mpr fun y => hmono d (hfull ▸ Finset.mem_univ y)
          · rcases Classical.em (Reach d = Reach (d + 1)) with heqR | hneR
            · left; rw [← heqR]; exact hstep_full d heqR
            · right
              have hss : Reach d ⊂ Reach (d + 1) := Finset.ssubset_iff_subset_ne.mpr ⟨hmono d, hneR⟩
              have hlt := Finset.card_lt_card hss; omega
      have hfull_n : Reach (Fintype.card ι) = Finset.univ := by
        rcases hcard_grow (Fintype.card ι) with h | hge
        · exact h
        · have := Finset.card_le_univ (Reach (Fintype.card ι)); omega
      have hreach_prop : ∀ d : ℕ, ∀ y ∈ Reach d,
          (∃ β ∈ Φ_ext, 0 < β y ∧ ∀ z : ι, β z ≠ 0 → z ∈ Reach d) ∧
          titsRep S u (stdBasis y) = stdBasis y := by
        intro d
        induction d with
        | zero =>
          intro y hy
          have hyi : y = i₀ := by simpa [Reach] using hy
          subst hyi
          have hstd_ext : stdBasis y ∈ Φ_ext := ⟨isPosRoot_stdBasis S y, by simp [stdBasis]⟩
          refine ⟨⟨stdBasis y, hstd_ext, by simp [stdBasis], fun z hz => ?_⟩, hfix _ hstd_ext⟩
          have : z = y := by by_contra hne; exact hz (Pi.single_eq_of_ne hne 1)
          subst this; simp [Reach]
        | succ d ih =>
          intro y hy
          rcases Classical.em (y ∈ Reach d) with hy_old | hy_old
          · obtain ⟨⟨β, hβ_ext, hβy, hβ_supp⟩, hfix_y⟩ := ih y hy_old
            exact ⟨⟨β, hβ_ext, hβy, fun z hz => hmono d (hβ_supp z hz)⟩, hfix_y⟩
          · have hy_new : y ∈ Finset.univ.filter (fun y => ∃ x ∈ Reach d, CoxAdj M x y) := by
              rcases Finset.mem_union.mp hy with h1 | h2
              · exact False.elim (hy_old h1)
              · exact h2
            obtain ⟨_, x, hx_d, hxy⟩ := Finset.mem_filter.mp hy_new
            obtain ⟨⟨β, hβ_ext, hβx, hβ_supp⟩, _⟩ := ih x hx_d
            have hβy0 : β y = 0 := by
              by_contra hne0; exact hy_old (hβ_supp y hne0)
            have hy_ne_i0 : y ≠ i₀ := fun h => hy_old (h ▸ hi0_mem d)
            have hByβ_neg : Bform M (stdBasis y) β < 0 := by
              rw [Bform_stdBasis_left, ← Finset.add_sum_erase _ _ (Finset.mem_univ y),
                Bmat_diag, one_mul, hβy0, zero_add]
              have hx_er : x ∈ Finset.univ.erase y := Finset.mem_erase.mpr ⟨hxy.1, Finset.mem_univ x⟩
              rw [← Finset.add_sum_erase _ _ hx_er]
              have hterm_x : Bmat M y x * β x < 0 :=
                mul_neg_of_neg_of_pos (Bmat_neg_of_ne_two M hxy.1.symm (by rw [M.symmetric]; exact hxy.2)) hβx
              have hrest_le : ∑ z ∈ (Finset.univ.erase y).erase x, Bmat M y z * β z ≤ 0 :=
                Finset.sum_nonpos fun z hz =>
                  mul_nonpos_of_nonpos_of_nonneg
                    (Bmat_nonpos_of_ne M (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1.symm)
                    (hβ_ext.1.2.1 z)
              linarith
            set β' := reflLin M y β
            have hβ'_root : IsRoot S β' := by
              dsimp [β']; rw [← titsRep_simple S y]; exact isRoot_titsRep S hβ_ext.1.1 (S.simple y)
            have hβ'y_pos : 0 < β' y := by
              dsimp [β']; rw [reflLin_apply]
              have hstd1 : stdBasis y y = 1 := by simp [stdBasis]
              simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hβy0, hstd1, mul_one, zero_sub]
              linarith
            have hβ'_pos : IsPos β' := by
              rcases isRoot_isPos_or_isNeg S hβ'_root with hp | hn
              · exact hp
              · linarith [(isNeg_iff_forall_nonpos.mp hn).1 y]
            have hβ'i0 : β' i₀ = β i₀ := by
              dsimp [β']; rw [reflLin_apply]
              simp [stdBasis, Pi.single_eq_of_ne hy_ne_i0.symm]
            have hβ'_ext : β' ∈ Φ_ext := ⟨⟨hβ'_root, hβ'_pos⟩, by linarith [hβ_ext.2]⟩
            have hβ'_supp : ∀ z : ι, β' z ≠ 0 → z ∈ Reach (d + 1) := by
              intro z hz
              by_cases hzy : z = y
              · subst hzy; exact hy
              · have hβz : β z ≠ 0 := by
                  dsimp [β'] at hz; rw [reflLin_apply] at hz
                  simpa [stdBasis, Pi.single_eq_of_ne hzy] using hz
                exact hmono d (hβ_supp z hβz)
            have hfix_y : titsRep S u (stdBasis y) = stdBasis y := by
              set c0 : ℝ := -2 * Bform M (stdBasis y) β
              have hc0_pos : 0 < c0 := by dsimp [c0]; linarith
              have hstd_eq : stdBasis y = (1 / c0) • (β' - β) := by
                have hBne : Bform M (stdBasis y) β ≠ 0 := hByβ_neg.ne
                ext k; dsimp [β', c0]; rw [reflLin_apply]
                simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
                field_simp [hBne]; ring
              rw [hstd_eq, map_smul, map_sub, hfix β' hβ'_ext, hfix β hβ_ext]
            exact ⟨⟨β', hβ'_ext, hβ'y_pos, hβ'_supp⟩, hfix_y⟩
      apply titsRep_injective S
      apply LinearMap.ext; intro v
      rw [map_one, Module.End.one_apply]
      have hv : v = ∑ y : ι, v y • stdBasis y := by ext k; simp [stdBasis, Pi.single_apply]
      conv_lhs => rw [hv, map_sum]
      conv_rhs => rw [hv]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [map_smul, (hreach_prop (Fintype.card ι) y (hfull_n ▸ Finset.mem_univ y)).2]
    -- Map parab S I injectively into the finite type (Φ_ext → Φ_ext)
    haveI : Finite Φ_ext := hΦ_ext_fin.to_subtype
    let φ : parab S I → (Φ_ext → Φ_ext) := fun u ⟨α, hα⟩ => ⟨titsRep S u.1 α, hparab_pres u α hα⟩
    have hφ_inj : Function.Injective φ := by
      rintro ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ heq
      apply Subtype.ext
      have hfix : ∀ α ∈ Φ_ext, titsRep S (u₁⁻¹ * u₂) α = α := by
        intro α hα
        have h1 : titsRep S u₁ α = titsRep S u₂ α := congrArg Subtype.val (congrFun heq ⟨α, hα⟩)
        rw [map_mul, Module.End.mul_apply, ← h1, titsRep_inv_apply]
      have h1 : u₁⁻¹ * u₂ = 1 := hspan_all (u₁⁻¹ * u₂) (Subgroup.mul_mem _ (Subgroup.inv_mem _ hu₁) hu₂) hfix
      exact (inv_mul_eq_one.mp h1)
    have hfin_parab : Finite (parab S I) := Finite.of_injective φ hφ_inj
    -- Now every positive root is either in Φ_ext (finite) or has α i₀ = 0 (reflection in finite parab S I)!
    have hfin_zero : {α : ι → ℝ | IsPosRoot S α ∧ α i₀ = 0}.Finite := by
      have hsub : {α : ι → ℝ | IsPosRoot S α ∧ α i₀ = 0} ⊆
          (fun u : parab S I => if ht : S.IsReflection u.1 then posRoot S ht else 0) '' Set.univ := by
        rintro α ⟨hα_pr, hα0⟩
        obtain ⟨t, ht, hsign⟩ := refl_of_root S hα_pr.1
        have hpr_eq : posRoot S ht = α := by
          rcases hsign with h1 | h2
          · exact h1
          · exfalso; have hp := (posRoot_isPosRoot S ht).2
            rw [h2] at hp; exact not_isPos_of_isNeg hp hα_pr.2
        have ht_in : t ∈ parab S I := refl_mem_parab_of_coord_zero S ht (hpr_eq.symm ▸ hα0)
        exact ⟨⟨t, ht_in⟩, Set.mem_univ _, by dsimp only; rw [dif_pos ht, hpr_eq]⟩
      exact ((Set.finite_univ (α := parab S I)).image _).subset hsub
    have hpos_fin : {α : ι → ℝ | IsPosRoot S α}.Finite := by
      refine (hΦ_ext_fin.union hfin_zero).subset fun α hα => ?_
      rcases eq_or_lt_of_le (hα.2.1 i₀) with h0 | hpos
      · exact Or.inr ⟨hα, h0.symm⟩
      · exact Or.inl ⟨hα, hpos⟩
    have hfinW : Finite W := (finite_iff_posRoots_finite S).mpr hpos_fin
    exact not_finite W

end OutwardAndRigidity

/-! ## Section 6: Main Rank Induction and Final Theorem -/

section MainInduction

open scoped Classical

/-- If `u ∈ parab S K` (`a ∉ K`) fixes `stdBasis a` in the Tits representation, then `u` lies in
the parabolic subgroup generated by the elements of `K` commuting with `a`. -/
lemma mem_parab_comm_of_fix_stdBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Type*} [Group W] {M : CoxeterMatrix ι} (S : CoxeterSystem M W)
    {K : Set ι} {a : ι} (ha : a ∉ K) {u : W} (hu : u ∈ parab S K)
    (hfix : titsRep S u (stdBasis a) = stdBasis a) :
    u ∈ parab S {y : ι | y ∈ K ∧ M a y = 2} := by
  suffices hmain : ∀ n : ℕ, ∀ ω : List ι, ω.length = n → S.IsReduced ω →
      S.wordProd ω ∈ parab S K → titsRep S (S.wordProd ω) (stdBasis a) = stdBasis a →
      S.wordProd ω ∈ parab S {y : ι | y ∈ K ∧ M a y = 2} by
    obtain ⟨ω, hred, hprod⟩ := S.exists_isReduced u
    rw [hprod] at hu hfix ⊢
    exact hmain ω.length ω rfl hred hu hfix
  intro n
  induction n with
  | zero =>
    intro ω hlen _ _ _
    rw [List.eq_nil_of_length_eq_zero hlen, S.wordProd_nil]
    exact Subgroup.one_mem _
  | succ n ih =>
    intro ω hlen hred huK hfix_ω
    have hne : ω ≠ [] := fun h => by simp [h] at hlen
    set ω' := ω.dropLast
    set y := ω.getLast hne
    have hsplit : ω = ω' ++ [y] := (List.dropLast_append_getLast hne).symm
    have hlen' : ω'.length = n := by
      have := congrArg List.length hsplit
      simp only [List.length_append, List.length_singleton] at this
      omega
    have hsubK : ∀ x ∈ ω, x ∈ K := mem_parab_reduced_word_subset S huK hred rfl
    have hyK : y ∈ K := hsubK y (by rw [hsplit]; simp)
    have hya : y ≠ a := fun h => ha (h ▸ hyK)
    have hred' : S.IsReduced ω' := by
      have ht := hred.take ω'.length
      rw [hsplit, List.take_left] at ht
      exact ht
    have hu_eq : S.wordProd ω = S.wordProd ω' * S.simple y := by
      rw [hsplit, S.wordProd_append, S.wordProd_singleton]
    have hu_mul : S.wordProd ω * S.simple y = S.wordProd ω' := by
      rw [hu_eq, mul_assoc, S.simple_mul_simple_self, mul_one]
    have hrd : S.IsRightDescent (S.wordProd ω) y := by
      rw [S.isRightDescent_iff, hu_mul, hred'.eq, hred.eq, hlen, hlen']
    have hneg : IsNeg (titsRep S (S.wordProd ω) (stdBasis y)) :=
      (titsRep_isNeg_iff_isRightDescent S (S.wordProd ω) y).mpr hrd
    set β := -titsRep S (S.wordProd ω) (stdBasis y)
    have hβ_pos : IsPos β := hneg
    have hβa : β a = 0 := by
      have hcoord := mem_parab_coord_invariant S huK ha (stdBasis y)
      have hstd0 : stdBasis y a = 0 := Pi.single_eq_of_ne hya.symm 1
      dsimp [β]; simp [hcoord, hstd0]
    have hB_eq : Bmat M a y = -Bform M (stdBasis a) β := by
      calc Bmat M a y = Bform M (stdBasis a) (stdBasis y) := (Bform_stdBasis M a y).symm
        _ = Bform M (titsRep S (S.wordProd ω) (stdBasis a)) (titsRep S (S.wordProd ω) (stdBasis y)) :=
            (Bform_titsRep S (S.wordProd ω) _ _).symm
        _ = Bform M (stdBasis a) (-β) := by rw [hfix_ω]; simp [β]
        _ = -Bform M (stdBasis a) β := Bform_neg_right M _ _
    have hBform_le : Bform M (stdBasis a) β ≤ 0 := by
      rw [Bform_stdBasis_left]
      refine Finset.sum_nonpos fun z _ => ?_
      by_cases hza : z = a
      · subst hza; simp [hβa]
      · exact mul_nonpos_of_nonpos_of_nonneg (Bmat_nonpos_of_ne M (Ne.symm hza)) (hβ_pos.1 z)
    have hBay_le : Bmat M a y ≤ 0 := Bmat_nonpos_of_ne M hya.symm
    have hMay2 : M a y = 2 := (Bmat_eq_zero_iff M).mp (by linarith)
    have hsy_fix : titsRep S (S.simple y) (stdBasis a) = stdBasis a := by
      rw [titsRep_simple, reflLin_stdBasis, Bmat_symm, Bmat_eq_zero_of_two M hMay2]
      simp
    have hu'_fix : titsRep S (S.wordProd ω') (stdBasis a) = stdBasis a := by
      rw [← hu_mul, map_mul, Module.End.mul_apply, hsy_fix, hfix_ω]
    have hu'K : S.wordProd ω' ∈ parab S K := by
      rw [← hu_mul]
      exact Subgroup.mul_mem _ huK (Subgroup.subset_closure ⟨y, hyK, rfl⟩)
    have hu'_in := ih ω' hlen' hred' hu'K hu'_fix
    rw [hu_eq]
    exact Subgroup.mul_mem _ hu'_in (Subgroup.subset_closure ⟨y, ⟨hyK, hMay2⟩, rfl⟩)

/-- Coercing a `parabCoxeterSystem` word product back into `W` equals `S.wordProd (L.map Subtype.val)`. -/
lemma parabCoxeterSystem_wordProd {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Type*} [Group W] {M : CoxeterMatrix ι} (S : CoxeterSystem M W)
    (I : Set ι) (L : List I) :
    ((parabCoxeterSystem S I).wordProd L).1 = S.wordProd (L.map Subtype.val) := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    rw [CoxeterSystem.wordProd_cons, List.map_cons, S.wordProd_cons, Subgroup.coe_mul,
      parabCoxeterSystem_simple, ih]

/-- Membership in `parab S (Subtype.val '' J')` pulls back to `parab (parabCoxeterSystem S I) J'`. -/
lemma mem_parab_sub_of_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Type*} [Group W] {M : CoxeterMatrix ι} (S : CoxeterSystem M W)
    (I : Set ι) (J' : Set I) (w : parab S I)
    (hw : w.1 ∈ parab S (Subtype.val '' J')) :
    w ∈ parab (parabCoxeterSystem S I) J' := by
  have hex : ∀ x ∈ parab S (Subtype.val '' J'),
      ∃ u ∈ parab (parabCoxeterSystem S I) J', u.1 = x := by
    intro x hx
    induction hx using Subgroup.closure_induction with
    | mem y hy =>
      rcases hy with ⟨z, ⟨j, hj, rfl⟩, rfl⟩
      exact ⟨(parabCoxeterSystem S I).simple j,
        Subgroup.subset_closure ⟨j, hj, rfl⟩, parabCoxeterSystem_simple S I j⟩
    | one => exact ⟨1, Subgroup.one_mem _, rfl⟩
    | mul x y _ _ ihx ihy =>
      rcases ihx with ⟨ux, hux, rfl⟩; rcases ihy with ⟨uy, huy, rfl⟩
      exact ⟨ux * uy, Subgroup.mul_mem _ hux huy, rfl⟩
    | inv x _ ihx =>
      rcases ihx with ⟨ux, hux, rfl⟩
      exact ⟨ux⁻¹, Subgroup.inv_mem _ hux, rfl⟩
  obtain ⟨u, hu, hu_eq⟩ := hex w.1 hw
  have hwu : w = u := Subtype.ext hu_eq.symm
  rw [hwu]; exact hu

/-- Main theorem by strong induction on the rank `n = Fintype.card ι`:
in every irreducible finite-rank Coxeter system, the centralizer of any Coxeter element `c`
equals `Subgroup.zpowers c`, and no nontrivial power of `c` lies in any proper standard parabolic subgroup. -/
theorem main_ind.{u, v} :
    ∀ n : ℕ,
      ∀ (ι : Type u) [Fintype ι] [DecidableEq ι] [Nonempty ι]
        (W : Type v) [Group W] (M : CoxeterMatrix ι) (S : CoxeterSystem M W),
        Fintype.card ι = n →
        IsIrreducible M →
        ∀ word : List ι, word.Nodup → (∀ i : ι, i ∈ word) →
          Subgroup.centralizer ({S.wordProd word} : Set W) = Subgroup.zpowers (S.wordProd word) ∧
          (∀ J : Set ι, J ≠ Set.univ → ∀ k : ℤ,
            (S.wordProd word) ^ k ∈ parab S J → (S.wordProd word) ^ k = 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro ι _ _ _ W _ M S hcard hirr word hnd hcov
    have hcard_pos : 0 < n := hcard ▸ Fintype.card_pos
    by_cases hn1 : n = 1
    · -- Rank 1 case: W = {1, s_a}
      obtain ⟨a⟩ := ‹Nonempty ι›
      have hall_a : ∀ i : ι, i = a := fun i =>
        Fintype.card_le_one_iff.mp (by omega) i a
      have hlen1 : word.length = 1 := by
        have h1 : word.toFinset = Finset.univ := by
          ext i; simp [hcov i]
        have h2 := List.toFinset_card_of_nodup hnd
        rw [h1, Finset.card_univ, hcard, hn1] at h2
        exact h2.symm
      have hword_eq : word = [a] := by
        cases word with
        | nil => simp at hlen1
        | cons x xs =>
          simp only [List.length_cons, Nat.add_eq_right] at hlen1
          rw [List.eq_nil_of_length_eq_zero hlen1, hall_a x]
      rw [hword_eq, S.wordProd_singleton]
      have hW_elem : ∀ w : W, w = 1 ∨ w = S.simple a := by
        intro w
        induction w using S.simple_induction_left with
        | one => exact Or.inl rfl
        | mul_simple_left w i ihw =>
          rw [hall_a i]
          rcases ihw with rfl | rfl
          · exact Or.inr (mul_one _)
          · exact Or.inl (S.simple_mul_simple_self a)
      constructor
      · ext g
        constructor
        · intro _
          rcases hW_elem g with rfl | rfl
          · exact ⟨0, zpow_zero _⟩
          · exact ⟨1, zpow_one _⟩
        · rintro ⟨k, rfl⟩ y hy
          rw [Set.mem_singleton_iff] at hy; subst hy
          exact (Commute.zpow_right (Commute.refl (S.simple a)) k).eq
      · intro J hJ k hck
        have hJempty : J = ∅ := by
          ext i
          simp only [Set.mem_empty_iff_false, iff_false]
          intro hi
          apply hJ
          ext j
          simp only [Set.mem_univ, iff_true]
          rw [hall_a j, ← hall_a i]; exact hi
        rw [hJempty] at hck
        have hbot : parab S (∅ : Set ι) = ⊥ := by
          unfold parab; simp
        rw [hbot] at hck
        exact Subgroup.mem_bot.mp hck
    · -- Rank ≥ 2: split into finite vs infinite W
      have hn2 : 2 ≤ Fintype.card ι := by omega
      rcases finite_or_infinite W with hfin | hinf
      · haveI := hfin
        exact finite_irred_centralizer_and_pow S hirr hn2 word hnd hcov
      · haveI := hinf
        obtain ⟨hred_rep, hstr⟩ := speyer_straight_of_infinite_irred S hirr word hnd hcov
        set c := S.wordProd word
        -- Part B: no nontrivial power of c lies in a proper parabolic subgroup
        have hpartB : ∀ J : Set ι, J ≠ Set.univ → ∀ k : ℤ, c ^ k ∈ parab S J → c ^ k = 1 := by
          intro J hJ k hck
          by_cases hk0 : k = 0
          · subst hk0; simp
          · exfalso
            have hex_out : ∃ j₀ : ι, j₀ ∉ J := by
              by_contra hall; push Not at hall
              exact hJ (Set.eq_univ_iff_forall.mpr hall)
            obtain ⟨j₀, hj₀⟩ := hex_out
            set m := k.natAbs
            have hm_pos : 0 < m := Int.natAbs_pos.mpr hk0
            have hcm_in : c ^ m ∈ parab S J := by
              rcases Int.natAbs_eq k with hk | hk
              · have : c ^ m = c ^ k := by
                  conv_rhs => rw [hk]
                  rw [zpow_natCast]
                rw [this]; exact hck
              · have : c ^ m = (c ^ k)⁻¹ := by
                  conv_rhs => rw [hk]
                  rw [zpow_neg, zpow_natCast, inv_inv]
                rw [this]; exact Subgroup.inv_mem _ hck
            have hpow_flat : S.wordProd (List.replicate m word).flatten = c ^ m := by
              have hgen : ∀ r : ℕ, S.wordProd (List.replicate r word).flatten = c ^ r := by
                intro r
                induction r with
                | zero => simp
                | succ r ihr =>
                  rw [List.replicate_succ, List.flatten_cons, S.wordProd_append, ihr, pow_succ']
              exact hgen m
            have hred_m := hred_rep m
            rw [← hpow_flat] at hcm_in
            have hsub := mem_parab_reduced_word_subset S hcm_in hred_m rfl
            have hj₀_mem : j₀ ∈ (List.replicate m word).flatten := by
              rw [List.mem_flatten]
              exact ⟨word, List.mem_replicate.mpr ⟨hm_pos.ne', rfl⟩, hcov j₀⟩
            exact hj₀ (hsub j₀ hj₀_mem)
        -- Part A: Subgroup.centralizer {c} = Subgroup.zpowers c
        refine ⟨?_, hpartB⟩
        have hword_len : word.length = Fintype.card ι := by
          have h1 : word.toFinset = Finset.univ := by ext i; simp [hcov i]
          have h2 := List.toFinset_card_of_nodup hnd
          rw [h1, Finset.card_univ] at h2
          exact h2.symm
        obtain ⟨a, rest, hword_cons⟩ : ∃ a rest, word = a :: rest := by
          cases h : word with
          | nil => simp [h] at hword_len; omega
          | cons a rest => exact ⟨a, rest, rfl⟩
        subst hword_cons
        have ha_not_rest : a ∉ rest := (List.nodup_cons.mp hnd).1
        have hrest_nd : rest.Nodup := (List.nodup_cons.mp hnd).2
        have hmem_rest_iff : ∀ x : ι, x ∈ rest ↔ x ≠ a := fun x => by
          constructor
          · intro hx hxa; subst hxa; exact ha_not_rest hx
          · intro hxa
            rcases List.mem_cons.mp (hcov x) with rfl | hx
            · exact False.elim (hxa rfl)
            · exact hx
        ext g
        constructor
        · intro hg
          have hcomm_g : c * g = g * c := hg c rfl
          -- 1. Outwardness of stdBasis a and titsRep S g (stdBasis a)
          have hout_a : IsOutward S c (stdBasis a) := isOutward_stdBasis_head S hstr
          have hout_ga : IsOutward S c (titsRep S g (stdBasis a)) :=
            isOutward_of_comm S hcomm_g hout_a
          obtain ⟨m, j, hj, hmj⟩ := exists_zpow_mem_leftInvSeq_of_isOutward S hnd hout_ga
          set h := c ^ m * g
          have hcomm_h : c * h = h * c := by
            dsimp [h]
            calc c * (c ^ m * g) = (c * c ^ m) * g := by group
              _ = (c ^ m * c) * g := by rw [(Commute.zpow_right (Commute.refl c) m).eq]
              _ = c ^ m * (c * g) := by group
              _ = c ^ m * (g * c) := by rw [hcomm_g]
              _ = (c ^ m * g) * c := by group
          have hh_std : titsRep S h (stdBasis a) =
              titsRep S (S.wordProd ((a :: rest).take j)) (stdBasis ((a :: rest)[j]'hj)) := by
            dsimp [h]; rw [map_mul, Module.End.mul_apply]; exact hmj
          -- 2. Identify h * S.simple a * h⁻¹ with (S.leftInvSeq (a :: rest))[j]
          have hred_w := isReduced_of_nodup S hnd
          have hj_lis : j < (S.leftInvSeq (a :: rest)).length := by simpa using hj
          set tj := (S.leftInvSeq (a :: rest))[j]'hj_lis
          have htj_ref : S.IsReflection tj :=
            S.isReflection_of_mem_leftInvSeq (a :: rest) (List.getElem_mem hj_lis)
          have hpr_tj : posRoot S htj_ref = titsRep S h (stdBasis a) := by
            rw [hh_std]; exact posRoot_getElem_leftInvSeq S hred_w hj
          have hha_ref : S.IsReflection (h * S.simple a * h⁻¹) := (S.isReflection_simple a).conj h
          have hha_eq_tj : h * S.simple a * h⁻¹ = tj := by
            apply posRoot_inj S hha_ref htj_ref
            rw [hpr_tj]
            rcases posRoot_conj S (S.isReflection_simple a) h with h1 | h2
            · rw [posRoot_simple] at h1; exact h1
            · exfalso
              rw [posRoot_simple] at h2
              have hp := (posRoot_isPosRoot S hha_ref).2
              have hp2 := (posRoot_isPosRoot S htj_ref).2
              rw [h2] at hp; rw [hpr_tj] at hp2
              exact not_isPos_of_isNeg hp hp2
          -- 3. Show tj * c = S.wordProd ((a :: rest).eraseIdx j)
          have herase_split : ∀ (L : List ι) (k : ℕ), L.eraseIdx k = L.take k ++ L.drop (k + 1) := by
            intro L
            induction L with
            | nil => intro k; simp
            | cons x xs ihL =>
              intro k
              cases k with
              | zero => simp
              | succ k => simp [ihL k]
          have htj_c : tj * c = S.wordProd ((a :: rest).eraseIdx j) := by
            have hget : tj = S.wordProd ((a :: rest).take j) * S.simple ((a :: rest)[j]'hj) *
                (S.wordProd ((a :: rest).take j))⁻¹ := S.getElem_leftInvSeq (a :: rest) j hj
            have hdecomp : a :: rest =
                (a :: rest).take j ++ [(a :: rest)[j]'hj] ++ (a :: rest).drop (j + 1) := by
              rw [← List.take_succ_eq_append_getElem hj, List.take_append_drop]
            have hc_eq : c = S.wordProd ((a :: rest).take j) * S.simple ((a :: rest)[j]'hj) *
                S.wordProd ((a :: rest).drop (j + 1)) := by
              dsimp [c]; conv_lhs => rw [hdecomp]
              rw [S.wordProd_append, S.wordProd_append, S.wordProd_singleton]
            rw [hget, hc_eq, herase_split, S.wordProd_append]
            calc S.wordProd ((a :: rest).take j) * S.simple ((a :: rest)[j]'hj) *
                  (S.wordProd ((a :: rest).take j))⁻¹ *
                  (S.wordProd ((a :: rest).take j) * S.simple ((a :: rest)[j]'hj) *
                    S.wordProd ((a :: rest).drop (j + 1)))
                = S.wordProd ((a :: rest).take j) *
                  (S.simple ((a :: rest)[j]'hj) * S.simple ((a :: rest)[j]'hj)) *
                  S.wordProd ((a :: rest).drop (j + 1)) := by group
              _ = S.wordProd ((a :: rest).take j) * S.wordProd ((a :: rest).drop (j + 1)) := by
                  rw [S.simple_mul_simple_self, mul_one]
          -- 4. Apply parabolic_coxeter_refl_gen to ts = rest.map (h * s_x * h⁻¹)
          set ts : List W := rest.map (fun x => h * S.simple x * h⁻¹)
          have hts_ref : ∀ t ∈ ts, S.IsReflection t := by
            intro t ht
            rcases List.mem_map.mp ht with ⟨x, _, rfl⟩
            exact (S.isReflection_simple x).conj h
          have hts_prod : ts.prod = S.wordProd ((a :: rest).eraseIdx j) := by
            have hmap_prod : ∀ L : List ι,
                (L.map (fun x => h * S.simple x * h⁻¹)).prod = h * S.wordProd L * h⁻¹ := by
              intro L
              induction L with
              | nil => simp
              | cons x xs ihL =>
                rw [List.map_cons, List.prod_cons, ihL, S.wordProd_cons]; group
            rw [hmap_prod]
            have hrest_eq : S.wordProd rest = S.simple a * c := by
              dsimp [c]; rw [S.wordProd_cons, ← mul_assoc, S.simple_mul_simple_self, one_mul]
            have hhc : h * c * h⁻¹ = c := by rw [← hcomm_h]; group
            rw [hrest_eq]
            calc h * (S.simple a * c) * h⁻¹ = (h * S.simple a * h⁻¹) * (h * c * h⁻¹) := by group
              _ = tj * c := by rw [hha_eq_tj, hhc]
              _ = S.wordProd ((a :: rest).eraseIdx j) := htj_c
          have hts_len : ts.length ≤ ((a :: rest).eraseIdx j).length := by
            rw [List.length_map, List.length_eraseIdx_of_lt hj, List.length_cons]; omega
          have hcl_eq := (parabolic_coxeter_refl_gen S (hnd.eraseIdx j) hts_ref hts_len hts_prod).2
          -- 5. Show h conjugates parab S {x | x ≠ a} onto parab S {x | x ≠ (a :: rest)[j]}
          have herase_set : {x : ι | x ∈ (a :: rest).eraseIdx j} = {x : ι | x ≠ (a :: rest)[j]'hj} := by
            ext x
            change x ∈ (a :: rest).eraseIdx j ↔ x ≠ (a :: rest)[j]'hj
            constructor
            · intro hx hxeq
              subst hxeq
              obtain ⟨p, hp, hpeq⟩ := List.getElem_of_mem hx
              by_cases hlt : p < j
              · have he := List.getElem_eraseIdx_of_lt (l := a :: rest) (i := j) (j := p) hp hlt
                rw [hpeq] at he
                have := (List.Nodup.getElem_inj_iff hnd).mp he.symm
                omega
              · have he := List.getElem_eraseIdx_of_ge (l := a :: rest) (i := j) (j := p) hp (by omega)
                rw [hpeq] at he
                have := (List.Nodup.getElem_inj_iff hnd).mp he.symm
                omega
            · intro hne
              obtain ⟨q, hq, hqeq⟩ := List.getElem_of_mem (hcov x)
              have hqj : q ≠ j := fun h => hne (by subst h; exact hqeq.symm)
              rw [← hqeq]
              rcases lt_or_gt_of_ne hqj with hlt | hgt
              · have hq' : q < ((a :: rest).eraseIdx j).length := by
                  have := List.length_eraseIdx_add_one hj; omega
                rw [← List.getElem_eraseIdx_of_lt (l := a :: rest) (i := j) (j := q) hq' hlt]
                exact List.getElem_mem hq'
              · have hq' : q - 1 < ((a :: rest).eraseIdx j).length := by
                  have := List.length_eraseIdx_add_one hj; omega
                have he := List.getElem_eraseIdx_of_ge (l := a :: rest) (i := j) (j := q - 1) hq' (by omega)
                have hq1 : q - 1 + 1 = q := by omega
                have he' : ((a :: rest).eraseIdx j)[q - 1]'hq' = (a :: rest)[q]'hq := by simpa [hq1] using he
                rw [← he']; exact List.getElem_mem hq'
          have hconj_parab : ∀ w : W, w ∈ parab S {x : ι | x ≠ a} ↔
              h * w * h⁻¹ ∈ parab S {x : ι | x ≠ (a :: rest)[j]'hj} := by
            intro w
            rw [← herase_set, ← hcl_eq]
            constructor
            · intro hw
              induction hw using Subgroup.closure_induction with
              | mem u hu =>
                rcases hu with ⟨x, hxa, rfl⟩
                exact Subgroup.subset_closure (List.mem_map.mpr ⟨x, (hmem_rest_iff x).mpr hxa, rfl⟩)
              | one => simp [Subgroup.one_mem]
              | mul u v _ _ ihu ihv =>
                have : h * (u * v) * h⁻¹ = (h * u * h⁻¹) * (h * v * h⁻¹) := by group
                rw [this]; exact Subgroup.mul_mem _ ihu ihv
              | inv u _ ihu =>
                have : h * u⁻¹ * h⁻¹ = (h * u * h⁻¹)⁻¹ := by group
                rw [this]; exact Subgroup.inv_mem _ ihu
            · intro hw
              have hback : ∀ u ∈ Subgroup.closure {t : W | t ∈ ts},
                  h⁻¹ * u * h ∈ parab S {x : ι | x ≠ a} := by
                intro u hu
                induction hu using Subgroup.closure_induction with
                | mem t ht =>
                  rcases List.mem_map.mp ht with ⟨x, hx_rest, rfl⟩
                  have : h⁻¹ * (h * S.simple x * h⁻¹) * h = S.simple x := by group
                  rw [this]
                  exact Subgroup.subset_closure ⟨x, (hmem_rest_iff x).mp hx_rest, rfl⟩
                | one => simp [Subgroup.one_mem]
                | mul u v _ _ ihu ihv =>
                  have : h⁻¹ * (u * v) * h = (h⁻¹ * u * h) * (h⁻¹ * v * h) := by group
                  rw [this]; exact Subgroup.mul_mem _ ihu ihv
                | inv u _ ihu =>
                  have : h⁻¹ * u⁻¹ * h = (h⁻¹ * u * h)⁻¹ := by group
                  rw [this]; exact Subgroup.inv_mem _ ihu
              have hres := hback (h * w * h⁻¹) hw
              have hcancel : h⁻¹ * (h * w * h⁻¹) * h = w := by group
              rw [hcancel] at hres; exact hres
          -- 6. Apply Maximal Parabolic Rigidity!
          obtain ⟨haj, hh_parab⟩ := max_parab_rigidity S hirr hconj_parab
          have hj0 : j = 0 := by
            cases j with
            | zero => rfl
            | succ k =>
              exfalso
              have hmem : a ∈ rest := by
                have hk : k < rest.length := by simp at hj; omega
                have hget : (a :: rest)[k + 1]'hj = rest[k]'hk := rfl
                rw [haj, hget]; exact List.getElem_mem hk
              exact ha_not_rest hmem
          have hh_fix_a : titsRep S h (stdBasis a) = stdBasis a := by
            subst hj0
            simpa using hh_std
          have hh_comm_sa : h * S.simple a = S.simple a * h := by
            have htj0 : tj = S.simple a := by
              have hget := S.getElem_leftInvSeq (a :: rest) j hj
              subst hj0; simpa using hget
            have h1 : h * S.simple a * h⁻¹ = S.simple a := hha_eq_tj.trans htj0
            calc h * S.simple a = (h * S.simple a * h⁻¹) * h := by group
              _ = S.simple a * h := by rw [h1]
          have hh_comm_rest : h * S.wordProd rest = S.wordProd rest * h := by
            have hrest_eq : S.wordProd rest = S.simple a * c := by
              dsimp [c]; rw [S.wordProd_cons, ← mul_assoc, S.simple_mul_simple_self, one_mul]
            rw [hrest_eq]
            calc h * (S.simple a * c) = (h * S.simple a) * c := by group
              _ = (S.simple a * h) * c := by rw [hh_comm_sa]
              _ = S.simple a * (h * c) := by group
              _ = S.simple a * (c * h) := by rw [← hcomm_h]
              _ = (S.simple a * c) * h := by group
          -- 7. Show h = 1 via two-set component split A = Comp x₀, B = I \ A!
          have hh1 : h = 1 := by
            by_contra hh_ne1
            obtain ⟨ωh, hred_h, hprod_h⟩ := S.exists_isReduced h
            have hωh_ne : ωh ≠ [] := fun hnil => hh_ne1 (by rw [hprod_h, hnil, S.wordProd_nil])
            obtain ⟨x₀, ωh', hωh_eq⟩ := List.exists_cons_of_ne_nil hωh_ne
            set I : Set ι := {x : ι | x ≠ a}
            have hx₀I : x₀ ∈ I :=
              mem_parab_reduced_word_subset S hh_parab hred_h hprod_h.symm x₀ (by rw [hωh_eq]; simp)
            let AdjI : ι → ι → Prop := fun x y => x ∈ I ∧ y ∈ I ∧ CoxAdj M x y
            let CompRel : ι → ι → Prop := Relation.ReflTransGen AdjI
            have hComp_symm : ∀ x y : ι, CompRel x y → CompRel y x := by
              intro x y hxy
              induction hxy with
              | refl => exact Relation.ReflTransGen.refl
              | tail _ hstep ihs =>
                exact Relation.ReflTransGen.head ⟨hstep.2.1, hstep.1, coxAdj_symm hstep.2.2⟩ ihs
            set A : Set ι := {y : ι | CompRel x₀ y}
            set B : Set ι := {y : ι | y ∈ I ∧ ¬ CompRel x₀ y}
            have hx₀A : x₀ ∈ A := Relation.ReflTransGen.refl
            have hA_sub_I : ∀ y ∈ A, y ∈ I := by
              intro y hy
              induction hy with
              | refl => exact hx₀I
              | tail _ hstep _ => exact hstep.2.1
            have ha_not_A : a ∉ A := fun h => hA_sub_I a h rfl
            have hAB_M : ∀ x ∈ A, ∀ y ∈ B, M x y = 2 := by
              intro x hx y hy
              by_contra hne2
              have hxy : x ≠ y := fun heq => hy.2 (heq ▸ hx)
              exact hy.2 (Relation.ReflTransGen.tail hx ⟨hA_sub_I x hx, hy.1, hxy, hne2⟩)
            have hAB_comm : ∀ u ∈ parab S A, ∀ v ∈ parab S B, u * v = v * u := by
              intro u hu
              induction hu using Subgroup.closure_induction with
              | mem s hs =>
                rcases hs with ⟨x, hx, rfl⟩
                intro v hv
                induction hv using Subgroup.closure_induction with
                | mem t ht =>
                  rcases ht with ⟨y, hy, rfl⟩
                  exact simple_comm_of_two S (hAB_M x hx y hy)
                | one => simp
                | mul v₁ v₂ _ _ ih1 ih2 =>
                  calc S.simple x * (v₁ * v₂) = (S.simple x * v₁) * v₂ := by group
                    _ = (v₁ * S.simple x) * v₂ := by rw [ih1]
                    _ = v₁ * (S.simple x * v₂) := by group
                    _ = v₁ * (v₂ * S.simple x) := by rw [ih2]
                    _ = (v₁ * v₂) * S.simple x := by group
                | inv v₁ _ ih1 =>
                  have : S.simple x * v₁⁻¹ = v₁⁻¹ * S.simple x := by
                    have h1 : v₁ * (S.simple x * v₁⁻¹) * v₁ = v₁ * (v₁⁻¹ * S.simple x) * v₁ := by
                      calc v₁ * (S.simple x * v₁⁻¹) * v₁ = v₁ * S.simple x := by group
                        _ = S.simple x * v₁ := ih1.symm
                        _ = v₁ * (v₁⁻¹ * S.simple x) * v₁ := by group
                    exact mul_left_cancel (mul_right_cancel h1)
                  exact this
              | one => intro v _; simp
              | mul u₁ u₂ _ _ ih1 ih2 =>
                intro v hv
                calc u₁ * u₂ * v = u₁ * (u₂ * v) := by group
                  _ = u₁ * (v * u₂) := by rw [ih2 v hv]
                  _ = (u₁ * v) * u₂ := by group
                  _ = (v * u₁) * u₂ := by rw [ih1 v hv]
                  _ = v * (u₁ * u₂) := by group
              | inv u₁ _ ih1 =>
                intro v hv
                have h1 : u₁ * (u₁⁻¹ * v) * u₁ = u₁ * (v * u₁⁻¹) * u₁ := by
                  calc u₁ * (u₁⁻¹ * v) * u₁ = v * u₁ := by group
                    _ = u₁ * v := (ih1 v hv).symm
                    _ = u₁ * (v * u₁⁻¹) * u₁ := by group
                exact mul_left_cancel (mul_right_cancel h1)
            have hAB_disj : ∀ z : W, z ∈ parab S A → z ∈ parab S B → z = 1 := by
              intro z hzA hzB
              obtain ⟨ωz, hred_z, hprod_z⟩ := S.exists_isReduced z
              cases hωz : ωz with
              | nil => rw [hprod_z, hωz, S.wordProd_nil]
              | cons y ys =>
                exfalso
                rw [hωz] at hred_z hprod_z
                have hyA : y ∈ A := mem_parab_reduced_word_subset S hzA hred_z hprod_z.symm y (by simp)
                have hyB : y ∈ B := mem_parab_reduced_word_subset S hzB hred_z hprod_z.symm y (by simp)
                exact hyB.2 hyA
            -- Factor h = hA * hB
            have hfactor_I : ∀ w ∈ parab S I, ∃ wA ∈ parab S A, ∃ wB ∈ parab S B, w = wA * wB := by
              intro w hw
              induction hw using Subgroup.closure_induction with
              | mem s hs =>
                rcases hs with ⟨x, hxI, rfl⟩
                by_cases hxA : x ∈ A
                · exact ⟨S.simple x, Subgroup.subset_closure ⟨x, hxA, rfl⟩, 1, Subgroup.one_mem _, (mul_one _).symm⟩
                · exact ⟨1, Subgroup.one_mem _, S.simple x, Subgroup.subset_closure ⟨x, ⟨hxI, hxA⟩, rfl⟩, (one_mul _).symm⟩
              | one => exact ⟨1, Subgroup.one_mem _, 1, Subgroup.one_mem _, (mul_one _).symm⟩
              | mul w₁ w₂ _ _ ih1 ih2 =>
                rcases ih1 with ⟨w₁A, hw₁A, w₁B, hw₁B, rfl⟩
                rcases ih2 with ⟨w₂A, hw₂A, w₂B, hw₂B, rfl⟩
                refine ⟨w₁A * w₂A, Subgroup.mul_mem _ hw₁A hw₂A, w₁B * w₂B, Subgroup.mul_mem _ hw₁B hw₂B, ?_⟩
                calc w₁A * w₁B * (w₂A * w₂B) = w₁A * (w₁B * w₂A) * w₂B := by group
                  _ = w₁A * (w₂A * w₁B) * w₂B := by rw [← hAB_comm w₂A hw₂A w₁B hw₁B]
                  _ = w₁A * w₂A * (w₁B * w₂B) := by group
              | inv w₁ _ ih1 =>
                rcases ih1 with ⟨w₁A, hw₁A, w₁B, hw₁B, rfl⟩
                refine ⟨w₁A⁻¹, Subgroup.inv_mem _ hw₁A, w₁B⁻¹, Subgroup.inv_mem _ hw₁B, ?_⟩
                rw [mul_inv_rev, hAB_comm w₁A⁻¹ (Subgroup.inv_mem _ hw₁A) w₁B⁻¹ (Subgroup.inv_mem _ hw₁B)]
            obtain ⟨hA, hhA, hB, hhB, hh_fac⟩ := hfactor_I h hh_parab
            -- Factor S.wordProd rest = cA * cB
            set restA := rest.filter (fun x => decide (x ∈ A))
            set restB := rest.filter (fun x => !decide (x ∈ A))
            set cA := S.wordProd restA
            set cB := S.wordProd restB
            have hrest_fac : S.wordProd rest = cA * cB := by
              have hsplit_L : ∀ L : List ι, (∀ x ∈ L, x ∈ I) →
                  S.wordProd L = S.wordProd (L.filter (fun x => decide (x ∈ A))) *
                    S.wordProd (L.filter (fun x => !decide (x ∈ A))) := by
                intro L
                induction L with
                | nil => intro _; simp
                | cons x xs ihL =>
                  intro hL
                  have hxI : x ∈ I := hL x (by simp)
                  have hxsI : ∀ y ∈ xs, y ∈ I := fun y hy => hL y (by simp [hy])
                  rw [S.wordProd_cons, ihL hxsI]
                  by_cases hxA : x ∈ A
                  · simp [List.filter_cons, hxA, S.wordProd_cons, mul_assoc]
                  · have hxB : x ∈ B := ⟨hxI, hxA⟩
                    have hcomm_xA : S.simple x * S.wordProd (xs.filter (fun y => decide (y ∈ A))) =
                        S.wordProd (xs.filter (fun y => decide (y ∈ A))) * S.simple x := by
                      apply simple_comm_wordProd S
                      intro y hy
                      have hyA : y ∈ A := of_decide_eq_true (List.mem_filter.mp hy).2
                      rw [M.symmetric]; exact hAB_M y hyA x hxB
                    simp only [List.filter_cons, decide_eq_false hxA, Bool.not_false, Bool.false_eq_true,
                      ↓reduceIte, S.wordProd_cons]
                    calc S.simple x * (S.wordProd (xs.filter (fun y => decide (y ∈ A))) *
                          S.wordProd (xs.filter (fun y => !decide (y ∈ A))))
                        = (S.simple x * S.wordProd (xs.filter (fun y => decide (y ∈ A)))) *
                          S.wordProd (xs.filter (fun y => !decide (y ∈ A))) := by group
                      _ = (S.wordProd (xs.filter (fun y => decide (y ∈ A))) * S.simple x) *
                          S.wordProd (xs.filter (fun y => !decide (y ∈ A))) := by rw [hcomm_xA]
                      _ = S.wordProd (xs.filter (fun y => decide (y ∈ A))) *
                          (S.simple x * S.wordProd (xs.filter (fun y => !decide (y ∈ A)))) := by group
              exact hsplit_L rest fun x hx => (hmem_rest_iff x).mp hx
            have hcA_mem : cA ∈ parab S A := by
              have hgen : ∀ L : List ι, (∀ x ∈ L, x ∈ A) → S.wordProd L ∈ parab S A := by
                intro L
                induction L with
                | nil => intro _; exact Subgroup.one_mem _
                | cons x xs ihL =>
                  intro hL; rw [S.wordProd_cons]
                  exact Subgroup.mul_mem _ (Subgroup.subset_closure ⟨x, hL x (by simp), rfl⟩)
                    (ihL fun y hy => hL y (by simp [hy]))
              exact hgen restA fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2
            have hcB_mem : cB ∈ parab S B := by
              have hgen : ∀ L : List ι, (∀ x ∈ L, x ∈ B) → S.wordProd L ∈ parab S B := by
                intro L
                induction L with
                | nil => intro _; exact Subgroup.one_mem _
                | cons x xs ihL =>
                  intro hL; rw [S.wordProd_cons]
                  exact Subgroup.mul_mem _ (Subgroup.subset_closure ⟨x, hL x (by simp), rfl⟩)
                    (ihL fun y hy => hL y (by simp [hy]))
              exact hgen restB fun x hx => by
                have hx' := List.mem_filter.mp hx
                have hxA : x ∉ A := by simpa using hx'.2
                exact ⟨(hmem_rest_iff x).mp hx'.1, hxA⟩
            -- Commutativity projects onto the A-component: hA * cA = cA * hA
            have hhA_comm_cA : hA * cA = cA * hA := by
              have h1 : (hA * cA) * (hB * cB) = (cA * hA) * (cB * hB) := by
                calc (hA * cA) * (hB * cB) = hA * (cA * hB) * cB := by group
                  _ = hA * (hB * cA) * cB := by rw [hAB_comm cA hcA_mem hB hhB]
                  _ = (hA * hB) * (cA * cB) := by group
                  _ = h * S.wordProd rest := by rw [← hh_fac, ← hrest_fac]
                  _ = S.wordProd rest * h := hh_comm_rest
                  _ = (cA * cB) * (hA * hB) := by rw [hh_fac, hrest_fac]
                  _ = cA * (cB * hA) * hB := by group
                  _ = cA * (hA * cB) * hB := by rw [← hAB_comm hA hhA cB hcB_mem]
                  _ = (cA * hA) * (cB * hB) := by group
              have h2 : (cA * hA)⁻¹ * (hA * cA) = (cB * hB) * (hB * cB)⁻¹ := by
                calc (cA * hA)⁻¹ * (hA * cA) = (cA * hA)⁻¹ * ((hA * cA) * (hB * cB)) * (hB * cB)⁻¹ := by group
                  _ = (cA * hA)⁻¹ * ((cA * hA) * (cB * hB)) * (hB * cB)⁻¹ := by rw [h1]
                  _ = (cB * hB) * (hB * cB)⁻¹ := by group
              have h3 : (cA * hA)⁻¹ * (hA * cA) = 1 :=
                hAB_disj _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.mul_mem _ hcA_mem hhA))
                  (Subgroup.mul_mem _ hhA hcA_mem))
                  (h2 ▸ Subgroup.mul_mem _ (Subgroup.mul_mem _ hcB_mem hhB)
                    (Subgroup.inv_mem _ (Subgroup.mul_mem _ hhB hcB_mem)))
              exact (inv_mul_eq_one.mp h3).symm
            -- hA fixes stdBasis a!
            have hhA_fix_a : titsRep S hA (stdBasis a) = stdBasis a := by
              have hA_fix_B : ∀ u ∈ parab S A, ∀ y ∈ B, titsRep S u (stdBasis y) = stdBasis y := by
                intro u hu
                induction hu using Subgroup.closure_induction with
                | mem s hs =>
                  rcases hs with ⟨x, hx, rfl⟩
                  intro y hy
                  rw [titsRep_simple, reflLin_stdBasis, Bmat_eq_zero_of_two M (hAB_M x hx y hy)]
                  simp
                | one => intro y _; simp
                | mul u₁ u₂ _ _ ih1 ih2 =>
                  intro y hy; rw [map_mul, Module.End.mul_apply, ih2 y hy, ih1 y hy]
                | inv u₁ _ ih1 =>
                  intro y hy
                  apply titsRep_injective_apply S u₁
                  rw [titsRep_apply_inv, ih1 y hy]
              set δA := titsRep S hA (stdBasis a) - stdBasis a
              set δB := titsRep S hB (stdBasis a) - stdBasis a
              have hδA_supp : ∀ z : ι, z ∉ A → δA z = 0 := fun z hz => by
                dsimp [δA]; simp [mem_parab_coord_invariant S hhA hz (stdBasis a)]
              have hδB_supp : ∀ z : ι, z ∉ B → δB z = 0 := fun z hz => by
                dsimp [δB]; simp [mem_parab_coord_invariant S hhB hz (stdBasis a)]
              have hhA_fix_δB : titsRep S hA δB = δB := by
                have hv : δB = ∑ z : ι, δB z • stdBasis z := by ext k; simp [stdBasis, Pi.single_apply]
                conv_lhs => rw [hv, map_sum]
                conv_rhs => rw [hv]
                refine Finset.sum_congr rfl fun z _ => ?_
                rw [map_smul]
                by_cases hzB : z ∈ B
                · rw [hA_fix_B hA hhA z hzB]
                · rw [hδB_supp z hzB, zero_smul, zero_smul]
              have hsum0 : δA + δB = 0 := by
                have h1 : stdBasis a = titsRep S hA (stdBasis a + δB) := by
                  have hsb : stdBasis a + δB = titsRep S hB (stdBasis a) := by dsimp [δB]; abel
                  rw [hsb, ← Module.End.mul_apply, ← map_mul, ← hh_fac, hh_fix_a]
                rw [map_add, hhA_fix_δB] at h1
                ext k
                have hk := congrFun h1 k
                dsimp [δA, δB] at hk ⊢
                linarith
              ext z
              by_cases hzA : z ∈ A
              · have hzB : z ∉ B := fun h => h.2 hzA
                have hk := congrFun hsum0 z
                simp only [Pi.add_apply, Pi.zero_apply, hδB_supp z hzB, add_zero] at hk
                dsimp [δA] at hk; linarith
              · have hk := hδA_supp z hzA
                dsimp [δA] at hk; linarith
            -- Apply IH to (A, parab S A, restrictMatrix M A, parabCoxeterSystem S A)
            letI : Fintype A := Fintype.ofFinite A
            letI : DecidableEq A := Classical.decEq A
            haveI : Nonempty A := ⟨⟨x₀, hx₀A⟩⟩
            have hcardA_lt : Fintype.card A < n := by
              rw [← hcard]
              have hss : Finset.univ.image (Subtype.val : A → ι) ⊂ Finset.univ := by
                rw [Finset.ssubset_iff_subset_ne]
                refine ⟨Finset.subset_univ _, fun heq => ?_⟩
                have ha_in : a ∈ Finset.univ.image (Subtype.val : A → ι) := by rw [heq]; exact Finset.mem_univ a
                rcases Finset.mem_image.mp ha_in with ⟨⟨y, hy⟩, _, hy_eq⟩
                exact ha_not_A (hy_eq ▸ hy)
              have hlt := Finset.card_lt_card hss
              rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ, Finset.card_univ] at hlt
              exact hlt
            have hirrA : IsIrreducible (restrictMatrix M A) := by
              intro U hUne hUuniv
              obtain ⟨u₀, hu₀U⟩ := hUne
              have hex_out : ∃ v₀ : A, v₀ ∉ U := by
                by_contra hall; push Not at hall
                exact hUuniv (Set.eq_univ_iff_forall.mpr hall)
              obtain ⟨v₀, hv₀U⟩ := hex_out
              have hpath : CompRel u₀.1 v₀.1 :=
                Relation.ReflTransGen.trans (hComp_symm x₀ u₀.1 u₀.2) v₀.2
              have hstep_find : ∀ p q : ι, CompRel p q →
                  ∀ hp : p ∈ A, ∀ hq : q ∈ A, ⟨p, hp⟩ ∈ U → ⟨q, hq⟩ ∉ U →
                  ∃ i ∈ U, ∃ j ∉ U, restrictMatrix M A i j ≠ 2 := by
                intro p q hpq
                induction hpq with
                | refl => intro hp hq h1 h2; exact False.elim (h2 h1)
                | @tail r q hpr hrq ihp =>
                  intro hp hq hpU hqU
                  have hrA : r ∈ A := Relation.ReflTransGen.trans hp hpr
                  by_cases hrU : ⟨r, hrA⟩ ∈ U
                  · exact ⟨⟨r, hrA⟩, hrU, ⟨q, hq⟩, hqU, hrq.2.2.2⟩
                  · exact ihp hp hrA hpU hrU
              exact hstep_find u₀.1 v₀.1 hpath u₀.2 v₀.2 hu₀U hv₀U
            set wordA : List A := rest.filterMap (fun x => if hx : x ∈ A then some ⟨x, hx⟩ else none)
            have hwordA_map : wordA.map Subtype.val = restA := by
              have hgen : ∀ L : List ι,
                  (L.filterMap (fun x => if hx : x ∈ A then some ⟨x, hx⟩ else none)).map Subtype.val =
                  L.filter (fun x => decide (x ∈ A)) := by
                intro L
                induction L with
                | nil => simp
                | cons x xs ihL =>
                  by_cases hxA : x ∈ A
                  · simp [List.filterMap_cons, List.filter_cons, hxA, ihL]
                  · simp [List.filterMap_cons, List.filter_cons, hxA, ihL]
              exact hgen rest
            have hwordA_nd : wordA.Nodup := by
              have hnd_filt : restA.Nodup := hrest_nd.filter _
              rw [← hwordA_map] at hnd_filt
              exact List.Nodup.of_map Subtype.val hnd_filt
            have hwordA_cov : ∀ y : A, y ∈ wordA := by
              intro ⟨y, hyA⟩
              rw [List.mem_filterMap]
              exact ⟨y, (hmem_rest_iff y).mpr (hA_sub_I y hyA), by simp [hyA]⟩
            obtain ⟨hIH_cent, hIH_pow⟩ :=
              ih (Fintype.card A) hcardA_lt A (parab S A) (restrictMatrix M A)
                (parabCoxeterSystem S A) rfl hirrA wordA hwordA_nd hwordA_cov
            have hcA_sub : ((parabCoxeterSystem S A).wordProd wordA).1 = cA := by
              rw [parabCoxeterSystem_wordProd, hwordA_map]
            have hhA_cent : (⟨hA, hhA⟩ : parab S A) ∈
                Subgroup.centralizer ({(parabCoxeterSystem S A).wordProd wordA} : Set (parab S A)) := by
              intro y hy
              rw [Set.mem_singleton_iff] at hy; subst hy
              apply Subtype.ext
              rw [Subgroup.coe_mul, Subgroup.coe_mul, hcA_sub]
              exact hhA_comm_cA.symm
            rw [hIH_cent] at hhA_cent
            rcases hhA_cent with ⟨kA, hkA⟩
            dsimp only at hkA
            have hhA_comm_parab : hA ∈ parab S {y : ι | y ∈ A ∧ M a y = 2} :=
              mem_parab_comm_of_fix_stdBasis S ha_not_A hhA hhA_fix_a
            set J' : Set A := {y : A | M a y.1 = 2}
            have hJ'_img : Subtype.val '' J' = {y : ι | y ∈ A ∧ M a y = 2} := by
              ext y; constructor
              · rintro ⟨⟨z, hzA⟩, hzJ, rfl⟩; exact ⟨hzA, hzJ⟩
              · rintro ⟨hyA, hyM⟩; exact ⟨⟨y, hyA⟩, hyM, rfl⟩
            have hhA_in_J' : (⟨hA, hhA⟩ : parab S A) ∈ parab (parabCoxeterSystem S A) J' :=
              mem_parab_sub_of_mem S A J' ⟨hA, hhA⟩ (hJ'_img.symm ▸ hhA_comm_parab)
            have hJ'_ne : J' ≠ Set.univ := by
              have hA_ne_univ : A ≠ Set.univ := fun h => ha_not_A (by rw [h]; exact Set.mem_univ a)
              obtain ⟨x, hxA, y, hyA, hMxy⟩ := hirr A ⟨x₀, hx₀A⟩ hA_ne_univ
              have hya : y = a := by
                by_contra hne
                exact hMxy (hAB_M x hxA y ⟨hne, hyA⟩)
              subst hya
              intro huniv
              have hmem : (⟨x, hxA⟩ : A) ∈ J' := by rw [huniv]; exact Set.mem_univ _
              change M y x = 2 at hmem
              rw [M.symmetric] at hmem
              exact hMxy hmem
            have hkA_one : ((parabCoxeterSystem S A).wordProd wordA) ^ kA = 1 :=
              hIH_pow J' hJ'_ne kA (hkA.symm ▸ hhA_in_J')
            have hhA1 : hA = 1 := by
              have h1 : (⟨hA, hhA⟩ : parab S A) = 1 := hkA.symm.trans hkA_one
              exact congrArg Subtype.val h1
            have hh_in_B : h ∈ parab S B := by
              rw [hh_fac, hhA1, one_mul]; exact hhB
            have hx₀B : x₀ ∈ B :=
              mem_parab_reduced_word_subset S hh_in_B hred_h hprod_h.symm x₀ (by rw [hωh_eq]; simp)
            exact hx₀B.2 hx₀A
          -- 8. Conclude g = c ^ (-m) ∈ Subgroup.zpowers c
          refine ⟨-m, ?_⟩
          dsimp only
          have h1 : c ^ m * g = 1 := hh1
          calc c ^ (-m) = (c ^ m)⁻¹ := zpow_neg c m
            _ = (c ^ m)⁻¹ * (c ^ m * g) := by rw [h1, mul_one]
            _ = g := by group
        · rintro ⟨k, rfl⟩ y hy
          rw [Set.mem_singleton_iff] at hy; subst hy
          exact (Commute.zpow_right (Commute.refl c) k).eq

end MainInduction

end MO323233

theorem OMA.solution : type_of% @OMA.S_mo_323233.main := by
  intro ι _ _ W _ M S hirr word hnd hcov
  letI : Fintype ι := Fintype.ofFinite ι
  letI : DecidableEq ι := Classical.decEq ι
  exact (MO323233.main_ind (Fintype.card ι) ι W M S rfl hirr word hnd hcov).1
