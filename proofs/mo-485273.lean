import OMAStatements.S_mo_485273

namespace OMA.P_mo_485273

noncomputable section

open scoped BigOperators
open Matrix Filter Topology
open OMA.S_mo_485273

/-! ### Section 1: Inner product, reflections, and signed permutation matrices -/

section BasicVectors

variable {n : ℕ}

lemma perm_apply_inv (σ : Equiv.Perm (Fin n)) (x : Fin n) : σ (σ⁻¹ x) = x :=
  σ.apply_symm_apply x

lemma perm_inv_apply (σ : Equiv.Perm (Fin n)) (x : Fin n) : σ⁻¹ (σ x) = x :=
  σ.symm_apply_apply x

def dot (v w : Fin n → ℝ) : ℝ := ∑ i : Fin n, v i * w i

def normSq (v : Fin n → ℝ) : ℝ := dot v v

lemma dot_comm (v w : Fin n → ℝ) : dot v w = dot w v := by
  unfold dot
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma dot_add_left (u v w : Fin n → ℝ) : dot (u + v) w = dot u w + dot v w := by
  simp only [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma dot_add_right (u v w : Fin n → ℝ) : dot u (v + w) = dot u v + dot u w := by
  simp only [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma dot_sub_left (u v w : Fin n → ℝ) : dot (u - v) w = dot u w - dot v w := by
  simp only [dot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

lemma dot_sub_right (u v w : Fin n → ℝ) : dot u (v - w) = dot u v - dot u w := by
  simp only [dot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma dot_smul_left (c : ℝ) (v w : Fin n → ℝ) : dot (c • v) w = c * dot v w := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

lemma dot_smul_right (c : ℝ) (v w : Fin n → ℝ) : dot v (c • w) = c * dot v w := by
  rw [dot_comm, dot_smul_left, dot_comm]

lemma dot_neg_left (v w : Fin n → ℝ) : dot (-v) w = -dot v w := by
  simp only [dot, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

lemma dot_neg_right (v w : Fin n → ℝ) : dot v (-w) = -dot v w := by
  simp only [dot, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

lemma dot_zero_left (w : Fin n → ℝ) : dot 0 w = 0 := by
  simp [dot]

lemma dot_zero_right (v : Fin n → ℝ) : dot v 0 = 0 := by
  simp [dot]

lemma dot_sum_left {ι : Type*} (s : Finset ι) (f : ι → Fin n → ℝ) (w : Fin n → ℝ) :
    dot (∑ k ∈ s, f k) w = ∑ k ∈ s, dot (f k) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dot_zero_left]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, dot_add_left, ih, Finset.sum_insert ha]

lemma dot_sum_right {ι : Type*} (s : Finset ι) (v : Fin n → ℝ) (f : ι → Fin n → ℝ) :
    dot v (∑ k ∈ s, f k) = ∑ k ∈ s, dot v (f k) := by
  rw [dot_comm, dot_sum_left]
  exact Finset.sum_congr rfl fun k _ => dot_comm _ _

lemma normSq_nonneg (v : Fin n → ℝ) : 0 ≤ normSq v := by
  unfold normSq dot
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

lemma normSq_eq_zero_iff (v : Fin n → ℝ) : normSq v = 0 ↔ v = 0 := by
  constructor
  · intro h
    unfold normSq dot at h
    funext i
    have hi : v i * v i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg (v j)).mp h i (Finset.mem_univ i)
    exact mul_self_eq_zero.mp hi
  · rintro rfl
    simp [normSq, dot]

lemma normSq_add (v w : Fin n → ℝ) :
    normSq (v + w) = normSq v + 2 * dot v w + normSq w := by
  unfold normSq
  rw [dot_add_left, dot_add_right, dot_add_right, dot_comm w v]
  ring

lemma normSq_sub (v w : Fin n → ℝ) :
    normSq (v - w) = normSq v - 2 * dot v w + normSq w := by
  unfold normSq
  rw [dot_sub_left, dot_sub_right, dot_sub_right, dot_comm w v]
  ring

lemma normSq_smul (c : ℝ) (v : Fin n → ℝ) : normSq (c • v) = c ^ 2 * normSq v := by
  unfold normSq
  rw [dot_smul_left, dot_smul_right]
  ring

lemma normSq_neg (v : Fin n → ℝ) : normSq (-v) = normSq v := by
  unfold normSq
  rw [dot_neg_left, dot_neg_right, neg_neg]

lemma mem_orth_iff {A : Matrix (Fin n) (Fin n) ℝ} :
    A ∈ Matrix.orthogonalGroup (Fin n) ℝ ↔ A * Aᵀ = 1 := by
  rw [Matrix.mem_unitaryGroup_iff]
  simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]

lemma mem_orth_iff' {A : Matrix (Fin n) (Fin n) ℝ} :
    A ∈ Matrix.orthogonalGroup (Fin n) ℝ ↔ Aᵀ * A = 1 := by
  rw [Matrix.mem_unitaryGroup_iff']
  simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]

lemma orth_val_mul_transpose (g : Matrix.orthogonalGroup (Fin n) ℝ) :
    g.1 * g.1ᵀ = 1 :=
  mem_orth_iff.mp g.2

lemma orth_transpose_mul_val (g : Matrix.orthogonalGroup (Fin n) ℝ) :
    g.1ᵀ * g.1 = 1 :=
  mem_orth_iff'.mp g.2

lemma orth_inv_val (g : Matrix.orthogonalGroup (Fin n) ℝ) :
    (g⁻¹ : Matrix.orthogonalGroup (Fin n) ℝ).1 = g.1ᵀ := by
  rfl

lemma dot_mulVec_orth (g : Matrix.orthogonalGroup (Fin n) ℝ) (v w : Fin n → ℝ) :
    dot (g.1.mulVec v) (g.1.mulVec w) = dot v w := by
  have h1 : dot (g.1.mulVec v) (g.1.mulVec w) = dot v ((g.1ᵀ * g.1).mulVec w) := by
    simp only [dot, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply]
    have hL : ∑ i : Fin n, (∑ j : Fin n, g.1 i j * v j) * (∑ k : Fin n, g.1 i k * w k) =
        ∑ j : Fin n, ∑ k : Fin n, ∑ i : Fin n, (g.1 i j * v j) * (g.1 i k * w k) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
    have hR : ∑ j : Fin n, v j * ∑ k : Fin n, (∑ i : Fin n, g.1 i j * g.1 i k) * w k =
        ∑ j : Fin n, ∑ k : Fin n, ∑ i : Fin n, v j * (g.1 i j * g.1 i k * w k) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
    rw [hL, hR]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
      Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [h1, orth_transpose_mul_val, Matrix.one_mulVec]

lemma normSq_mulVec_orth (g : Matrix.orthogonalGroup (Fin n) ℝ) (v : Fin n → ℝ) :
    normSq (g.1.mulVec v) = normSq v :=
  dot_mulVec_orth g v v

def stdBasis (i : Fin n) : Fin n → ℝ := fun j => if j = i then 1 else 0

lemma dot_stdBasis_right (v : Fin n → ℝ) (i : Fin n) : dot v (stdBasis i) = v i := by
  simp [dot, stdBasis]

lemma dot_stdBasis_left (i : Fin n) (v : Fin n → ℝ) : dot (stdBasis i) v = v i := by
  rw [dot_comm, dot_stdBasis_right]

lemma normSq_stdBasis (i : Fin n) : normSq (stdBasis i) = 1 := by
  simp [normSq, dot_stdBasis_right, stdBasis]

lemma dot_stdBasis_stdBasis (i j : Fin n) :
    dot (stdBasis i) (stdBasis j) = if i = j then 1 else 0 := by
  rw [dot_stdBasis_right]
  simp only [stdBasis, eq_comm]

lemma mulVec_stdBasis (A : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    A.mulVec (stdBasis j) = fun i => A i j := by
  funext i
  simp [Matrix.mulVec, dotProduct, stdBasis]

def reflMat (u : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  1 - (2 : ℝ) • Matrix.of (fun i j => u i * u j)

lemma reflMat_apply (u : Fin n → ℝ) (i j : Fin n) :
    reflMat u i j = (if i = j then 1 else 0) - 2 * (u i * u j) := by
  simp [reflMat, Matrix.one_apply]

lemma reflMat_transpose (u : Fin n → ℝ) : (reflMat u)ᵀ = reflMat u := by
  ext i j
  simp only [Matrix.transpose_apply, reflMat_apply, eq_comm, mul_comm (u j) (u i)]

lemma reflMat_mulVec (u v : Fin n → ℝ) :
    (reflMat u).mulVec v = v - (2 * dot u v) • u := by
  funext i
  simp only [Matrix.mulVec, dotProduct, reflMat_apply, sub_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, dot]
  congr 1
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma reflMat_mul_self {u : Fin n → ℝ} (hu : normSq u = 1) :
    reflMat u * reflMat u = 1 := by
  ext i j
  have hmv : (reflMat u * reflMat u).mulVec (stdBasis j) = stdBasis j := by
    rw [← Matrix.mulVec_mulVec, reflMat_mulVec, reflMat_mulVec, dot_sub_right, dot_smul_right]
    have hns : dot u u = 1 := hu
    rw [hns]
    funext k
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have := congr_fun hmv i
  rw [mulVec_stdBasis] at this
  simpa [Matrix.one_apply, stdBasis] using this

lemma reflMat_mem_orth {u : Fin n → ℝ} (hu : normSq u = 1) :
    reflMat u ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  rw [mem_orth_iff, reflMat_transpose, reflMat_mul_self hu]

def reflOrth (u : Fin n → ℝ) (hu : normSq u = 1) : Matrix.orthogonalGroup (Fin n) ℝ :=
  ⟨reflMat u, reflMat_mem_orth hu⟩

lemma reflOrth_val (u : Fin n → ℝ) (hu : normSq u = 1) :
    (reflOrth u hu).1 = reflMat u := rfl

lemma reflOrth_neg {u : Fin n → ℝ} (hu : normSq u = 1) :
    reflOrth (-u) (by rwa [normSq_neg]) = reflOrth u hu := by
  apply Subtype.ext
  ext i j
  simp [reflOrth_val, reflMat_apply]

lemma reflOrth_conj (g : Matrix.orthogonalGroup (Fin n) ℝ) {u : Fin n → ℝ} (hu : normSq u = 1) :
    g * reflOrth u hu * g⁻¹ = reflOrth (g.1.mulVec u) (by rwa [normSq_mulVec_orth]) := by
  apply Subtype.ext
  change g.1 * reflMat u * g.1ᵀ = reflMat (g.1.mulVec u)
  ext i j
  have hmv : (g.1 * reflMat u * g.1ᵀ).mulVec (stdBasis j) =
      (reflMat (g.1.mulVec u)).mulVec (stdBasis j) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, reflMat_mulVec,
      Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, orth_val_mul_transpose,
      Matrix.one_mulVec, reflMat_mulVec]
    have hdot : dot u (g.1ᵀ.mulVec (stdBasis j)) = dot (g.1.mulVec u) (stdBasis j) := by
      have h := dot_mulVec_orth g u (g.1ᵀ.mulVec (stdBasis j))
      rw [Matrix.mulVec_mulVec, orth_val_mul_transpose, Matrix.one_mulVec] at h
      exact h.symm
    rw [hdot]
  have := congr_fun hmv i
  simpa [mulVec_stdBasis] using this

lemma reflMat_eq_iff {u v : Fin n → ℝ} (hu : normSq u = 1) (hv : normSq v = 1) :
    reflMat u = reflMat v ↔ u = v ∨ u = -v := by
  constructor
  · intro h
    have hmv : (reflMat u).mulVec u = (reflMat v).mulVec u := by rw [h]
    rw [reflMat_mulVec, reflMat_mulVec] at hmv
    have huu : dot u u = 1 := hu
    rw [huu] at hmv
    have hlin : u = (dot v u) • v := by
      funext i
      have hi := congr_fun hmv i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
      linarith
    have hsq : (dot v u) ^ 2 = 1 := by
      have h1 : normSq u = normSq ((dot v u) • v) := congr_arg normSq hlin
      rw [hu, normSq_smul, hv, mul_one] at h1
      exact h1.symm
    rcases sq_eq_one_iff.mp hsq with h1 | h1
    · left
      rw [hlin, h1, one_smul]
    · right
      rw [hlin, h1, neg_one_smul]
  · rintro (rfl | rfl)
    · rfl
    · ext i j; simp [reflMat_apply]

def signDiag (k : Fin n) : Matrix.orthogonalGroup (Fin n) ℝ :=
  reflOrth (stdBasis k) (normSq_stdBasis k)

lemma signDiag_apply (k i j : Fin n) :
    (signDiag k).1 i j = if i = j then (if i = k then -1 else 1) else 0 := by
  simp only [signDiag, reflOrth_val, reflMat_apply, stdBasis]
  by_cases hij : i = j
  · subst hij
    by_cases hik : i = k
    · subst hik; simp; norm_num
    · simp [hik]
  · by_cases hik : i = k
    · subst hik; have hjk : j ≠ i := Ne.symm hij; simp [hij, hjk]
    · simp [hij, hik]

lemma signDiag_mem_signedPerms (k : Fin n) : signDiag k ∈ signedPerms n := by
  intro i j
  rw [signDiag_apply]
  split_ifs <;> simp

lemma signDiag_mulVec (k : Fin n) (v : Fin n → ℝ) (i : Fin n) :
    (signDiag k).1.mulVec v i = if i = k then -v i else v i := by
  simp only [signDiag, reflOrth_val, reflMat_mulVec, dot_stdBasis_left, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, stdBasis]
  by_cases hik : i = k
  · subst hik; simp; ring
  · simp [hik]

def swapUnit (i j : Fin n) : Fin n → ℝ :=
  (1 / Real.sqrt 2) • (stdBasis i - stdBasis j)

lemma normSq_swapUnit {i j : Fin n} (hij : i ≠ j) : normSq (swapUnit i j) = 1 := by
  unfold swapUnit
  rw [normSq_smul, normSq_sub, normSq_stdBasis, normSq_stdBasis, dot_stdBasis_stdBasis, if_neg hij]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [div_pow, one_pow, h2]
  norm_num

def swapMat (i j : Fin n) (hij : i ≠ j) : Matrix.orthogonalGroup (Fin n) ℝ :=
  reflOrth (swapUnit i j) (normSq_swapUnit hij)

lemma swapMat_apply {i j : Fin n} (hij : i ≠ j) (a b : Fin n) :
    (swapMat i j hij).1 a b = if a = Equiv.swap i j b then 1 else 0 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hhalf : 2 * (1 / Real.sqrt 2 * (1 / Real.sqrt 2)) = 1 := by
    have : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / (Real.sqrt 2 ^ 2) := by ring
    rw [this, hsq]; norm_num
  have hprod : ∀ x y : ℝ, 2 * ((1 / Real.sqrt 2 * x) * (1 / Real.sqrt 2 * y)) = x * y := by
    intro x y
    calc 2 * ((1 / Real.sqrt 2 * x) * (1 / Real.sqrt 2 * y))
        = (2 * (1 / Real.sqrt 2 * (1 / Real.sqrt 2))) * (x * y) := by ring
      _ = x * y := by rw [hhalf, one_mul]
  change (if a = b then (1 : ℝ) else 0) - 2 * ((1 / Real.sqrt 2 * (stdBasis i a - stdBasis j a)) *
      (1 / Real.sqrt 2 * (stdBasis i b - stdBasis j b))) = if a = Equiv.swap i j b then 1 else 0
  rw [hprod]
  simp only [stdBasis]
  by_cases hai : a = i
  · subst hai
    by_cases hbi : b = a
    · subst hbi; simp [hij, Equiv.swap_apply_left]
    · by_cases hbj : b = j
      · subst hbj; simp [hij, Ne.symm hij, Equiv.swap_apply_right]
      · simp [hij, hbi, hbj, Equiv.swap_apply_of_ne_of_ne hbi hbj, Ne.symm hbi]
  · by_cases haj : a = j
    · subst haj
      by_cases hbi : b = i
      · subst hbi; simp [hij, Ne.symm hij, Equiv.swap_apply_left]
      · by_cases hbj : b = a
        · subst hbj; simp [Ne.symm hij, Equiv.swap_apply_right]
        · simp [Ne.symm hij, hbi, hbj, Equiv.swap_apply_of_ne_of_ne hbi hbj, Ne.symm hbj]
    · by_cases hbi : b = i
      · subst hbi; simp [hai, haj, Equiv.swap_apply_left]
      · by_cases hbj : b = j
        · subst hbj; simp [hai, haj, Equiv.swap_apply_right]
        · simp [hai, haj, hbi, hbj, Equiv.swap_apply_of_ne_of_ne hbi hbj]

lemma swapMat_mem_signedPerms {i j : Fin n} (hij : i ≠ j) :
    swapMat i j hij ∈ signedPerms n := by
  intro a b
  rw [swapMat_apply hij]
  split_ifs <;> simp

def signedPermMat (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool) :
    Matrix.orthogonalGroup (Fin n) ℝ :=
  ⟨Matrix.of (fun i j => if i = σ j then (if ε j then 1 else -1) else 0), by
    rw [mem_orth_iff]
    ext i k
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    calc ∑ j : Fin n, (if i = σ j then (if ε j then (1 : ℝ) else -1) else 0) *
            (if k = σ j then (if ε j then 1 else -1) else 0)
        = ∑ j : Fin n, if j = σ⁻¹ i then
            (if k = σ j then (if ε j then (1 : ℝ) else -1) * (if ε j then 1 else -1) else 0)
          else 0 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            have hiff : i = σ j ↔ j = σ⁻¹ i := by
              constructor
              · intro h; rw [h, perm_inv_apply]
              · intro h; rw [h, perm_apply_inv]
            by_cases h : i = σ j
            · rw [if_pos h, if_pos (hiff.mp h)]
              split_ifs <;> simp
            · rw [if_neg h, if_neg (mt hiff.mpr h)]; simp
      _ = if k = i then (if ε (σ⁻¹ i) then (1 : ℝ) else -1) * (if ε (σ⁻¹ i) then 1 else -1)
          else 0 := by
            simp [perm_apply_inv]
      _ = if i = k then 1 else 0 := by
            by_cases hik : i = k
            · subst hik; cases ε (σ⁻¹ i) <;> simp
            · rw [if_neg hik, if_neg (Ne.symm hik)]⟩

lemma signedPermMat_apply (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool) (i j : Fin n) :
    (signedPermMat σ ε).1 i j = if i = σ j then (if ε j then 1 else -1) else 0 := rfl

lemma signedPermMat_mem_signedPerms (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool) :
    signedPermMat σ ε ∈ signedPerms n := by
  intro i j
  rw [signedPermMat_apply]
  split_ifs <;> simp

lemma signedPermMat_mulVec (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool) (v : Fin n → ℝ) (i : Fin n) :
    (signedPermMat σ ε).1.mulVec v i = (if ε (σ⁻¹ i) then 1 else -1) * v (σ⁻¹ i) := by
  simp only [Matrix.mulVec, dotProduct, signedPermMat_apply]
  have hcongr : ∑ j : Fin n, (if i = σ j then (if ε j then (1 : ℝ) else -1) else 0) * v j =
      ∑ j : Fin n, if j = σ⁻¹ i then (if ε j then (1 : ℝ) else -1) * v j else 0 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have hiff : i = σ j ↔ j = σ⁻¹ i := by
      constructor
      · intro h; rw [h, perm_inv_apply]
      · intro h; rw [h, perm_apply_inv]
    by_cases h : i = σ j
    · rw [if_pos h, if_pos (hiff.mp h)]
    · rw [if_neg h, if_neg (mt hiff.mpr h), zero_mul]
  rw [hcongr]
  simp

def permMat (σ : Equiv.Perm (Fin n)) : Matrix.orthogonalGroup (Fin n) ℝ :=
  signedPermMat σ (fun _ => true)

lemma permMat_apply (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    (permMat σ).1 i j = if i = σ j then 1 else 0 := by
  simp [permMat, signedPermMat_apply]

lemma permMat_mem_signedPerms (σ : Equiv.Perm (Fin n)) : permMat σ ∈ signedPerms n :=
  signedPermMat_mem_signedPerms σ _

lemma permMat_one : permMat (1 : Equiv.Perm (Fin n)) = 1 := by
  apply Subtype.ext
  ext i j
  change (permMat (1 : Equiv.Perm (Fin n))).1 i j = (1 : Matrix (Fin n) (Fin n) ℝ) i j
  rw [permMat_apply, Matrix.one_apply]
  simp only [Equiv.Perm.coe_one, id_eq]
  by_cases h : i = j <;> simp [h]

lemma permMat_mul (σ τ : Equiv.Perm (Fin n)) :
    permMat (σ * τ) = permMat σ * permMat τ := by
  apply Subtype.ext
  ext i j
  change (permMat (σ * τ)).1 i j = ((permMat σ).1 * (permMat τ).1) i j
  simp only [Matrix.mul_apply, permMat_apply, Equiv.Perm.coe_mul, Function.comp_apply]
  have hsum : ∑ k : Fin n, (if i = σ k then (1 : ℝ) else 0) * (if k = τ j then 1 else 0) =
      ∑ k : Fin n, if k = τ j then (if i = σ k then (1 : ℝ) else 0) else 0 := by
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> simp
  rw [hsum, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true]
  by_cases h : i = σ (τ j) <;> simp [h]

lemma permMat_swap {i j : Fin n} (hij : i ≠ j) :
    permMat (Equiv.swap i j) = swapMat i j hij := by
  apply Subtype.ext
  ext a b
  rw [permMat_apply, swapMat_apply hij]

lemma signedPermMat_injective :
    Function.Injective (fun p : Equiv.Perm (Fin n) × (Fin n → Bool) => signedPermMat p.1 p.2) := by
  rintro ⟨σ₁, ε₁⟩ ⟨σ₂, ε₂⟩ h
  have h1 : ∀ i j, (signedPermMat σ₁ ε₁).1 i j = (signedPermMat σ₂ ε₂).1 i j := fun i j => by
    exact congr_fun (congr_fun (congr_arg Subtype.val h) i) j
  have hσ : σ₁ = σ₂ := by
    ext j
    have hj := h1 (σ₁ j) j
    simp only [signedPermMat_apply, if_true] at hj
    by_contra hne
    have hne' : σ₁ j ≠ σ₂ j := fun heq => hne (congr_arg Fin.val heq)
    rw [if_neg hne'] at hj
    cases hε : ε₁ j <;> simp [hε] at hj
  subst hσ
  have hε : ε₁ = ε₂ := by
    funext j
    have hj := h1 (σ₁ j) j
    simp only [signedPermMat_apply, if_true] at hj
    cases h1j : ε₁ j <;> cases h2j : ε₂ j
    · rfl
    · simp [h1j, h2j] at hj; norm_num at hj
    · simp [h1j, h2j] at hj; norm_num at hj
    · rfl
  subst hε
  rfl

lemma mem_signedPerms_iff_exists (g : Matrix.orthogonalGroup (Fin n) ℝ) :
    g ∈ signedPerms n ↔
      ∃ (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool), g = signedPermMat σ ε := by
  constructor
  · intro hg
    have hcol : ∀ j : Fin n, ∃! i : Fin n, g.1 i j ≠ 0 := by
      intro j
      have hsum : ∑ i : Fin n, (g.1 i j) ^ 2 = 1 := by
        have h := congr_fun (congr_fun (orth_transpose_mul_val g) j) j
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h
        simpa [sq] using h
      have hsq : ∀ i : Fin n, (g.1 i j) ^ 2 = if g.1 i j ≠ 0 then 1 else 0 := by
        intro i
        rcases hg i j with h0 | h1 | hm1
        · simp [h0]
        · simp [h1]
        · simp [hm1]
      have hcard : (Finset.univ.filter fun i : Fin n => g.1 i j ≠ 0).card = 1 := by
        have hc : ((Finset.univ.filter fun i : Fin n => g.1 i j ≠ 0).card : ℝ) = 1 := by
          rw [Finset.card_filter, Nat.cast_sum]
          simpa [hsq] using hsum
        exact_mod_cast hc
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcard
      refine ⟨i, ?_, ?_⟩
      · have : i ∈ Finset.univ.filter fun i : Fin n => g.1 i j ≠ 0 := by rw [hi]; simp
        exact (Finset.mem_filter.mp this).2
      · intro i' hi'
        have : i' ∈ Finset.univ.filter fun i : Fin n => g.1 i j ≠ 0 :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi'⟩
        rw [hi] at this
        exact Finset.mem_singleton.mp this
    choose f hf_ne hf_uniq using hcol
    have hfinj : Function.Injective f := by
      intro j₁ j₂ hfeq
      by_contra hne
      have horth := congr_fun (congr_fun (orth_transpose_mul_val g) j₁) j₂
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, if_neg hne] at horth
      have hsum : ∑ i : Fin n, g.1 i j₁ * g.1 i j₂ = g.1 (f j₁) j₁ * g.1 (f j₁) j₂ := by
        rw [Finset.sum_eq_single (f j₁)]
        · intro i _ hi
          have h0 : g.1 i j₁ = 0 := by
            by_contra hnz
            exact hi (hf_uniq j₁ i hnz)
          simp [h0]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum, hfeq] at horth
      have h1 : g.1 (f j₂) j₁ ≠ 0 := by rw [← hfeq]; exact hf_ne j₁
      exact mul_ne_zero h1 (hf_ne j₂) horth
    let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
    let ε : Fin n → Bool := fun j => decide (g.1 (f j) j = 1)
    refine ⟨σ, ε, ?_⟩
    apply Subtype.ext
    ext i j
    rw [signedPermMat_apply]
    change g.1 i j = if i = f j then (if decide (g.1 (f j) j = 1) then 1 else -1) else 0
    by_cases hi : i = f j
    · subst hi
      rw [if_pos rfl]
      rcases hg (f j) j with h0 | h1 | hm1
      · exact absurd h0 (hf_ne j)
      · simp [h1]
      · simp [hm1]
    · rw [if_neg hi]
      by_contra hnz
      exact hi (hf_uniq j i hnz)
  · rintro ⟨σ, ε, rfl⟩
    exact signedPermMat_mem_signedPerms σ ε

lemma signedPerms_one_mem : (1 : Matrix.orthogonalGroup (Fin n) ℝ) ∈ signedPerms n := by
  intro i j
  change (1 : Matrix (Fin n) (Fin n) ℝ) i j = 0 ∨ (1 : Matrix (Fin n) (Fin n) ℝ) i j = 1 ∨
    (1 : Matrix (Fin n) (Fin n) ℝ) i j = -1
  simp only [Matrix.one_apply]
  split_ifs <;> simp

lemma signedPerms_inv_mem {g : Matrix.orthogonalGroup (Fin n) ℝ} (hg : g ∈ signedPerms n) :
    g⁻¹ ∈ signedPerms n := by
  intro i j
  rw [orth_inv_val, Matrix.transpose_apply]
  exact hg j i

lemma signedPerms_mul_mem {g h : Matrix.orthogonalGroup (Fin n) ℝ}
    (hg : g ∈ signedPerms n) (hh : h ∈ signedPerms n) :
    g * h ∈ signedPerms n := by
  obtain ⟨σ₁, ε₁, rfl⟩ := (mem_signedPerms_iff_exists g).mp hg
  obtain ⟨σ₂, ε₂, rfl⟩ := (mem_signedPerms_iff_exists h).mp hh
  rw [mem_signedPerms_iff_exists]
  refine ⟨σ₁ * σ₂, fun j => !(xor (ε₁ (σ₂ j)) (ε₂ j)), ?_⟩
  apply Subtype.ext
  ext i j
  change ((signedPermMat σ₁ ε₁).1 * (signedPermMat σ₂ ε₂).1) i j = _
  simp only [Matrix.mul_apply, signedPermMat_apply, Equiv.Perm.coe_mul, Function.comp_apply]
  have hsum : ∑ k : Fin n,
      (if i = σ₁ k then (if ε₁ k then (1 : ℝ) else -1) else 0) *
      (if k = σ₂ j then (if ε₂ j then 1 else -1) else 0) =
      (if i = σ₁ (σ₂ j) then (if ε₁ (σ₂ j) then (1 : ℝ) else -1) else 0) *
      (if ε₂ j then 1 else -1) := by
    rw [Finset.sum_eq_single (σ₂ j)]
    · simp
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum]
  by_cases hi : i = σ₁ (σ₂ j)
  · simp only [hi, if_true]
    cases ε₁ (σ₂ j) <;> cases ε₂ j <;> simp
  · simp [hi]

lemma signedPerms_finite : (signedPerms n).Finite := by
  have heq : signedPerms n =
      Set.range (fun p : Equiv.Perm (Fin n) × (Fin n → Bool) => signedPermMat p.1 p.2) := by
    ext g
    rw [mem_signedPerms_iff_exists]
    simp only [Set.mem_range, Prod.exists]
    tauto
  rw [heq]
  exact Set.finite_range _

lemma signedPerms_card : Nat.card (signedPerms n) = 2 ^ n * n.factorial := by
  let e : Equiv.Perm (Fin n) × (Fin n → Bool) ≃ signedPerms n :=
    Equiv.ofBijective
      (fun p => ⟨signedPermMat p.1 p.2, signedPermMat_mem_signedPerms p.1 p.2⟩)
      ⟨fun p q h => signedPermMat_injective (congr_arg Subtype.val h),
       fun ⟨g, hg⟩ => by
         obtain ⟨σ, ε, rfl⟩ := (mem_signedPerms_iff_exists g).mp hg
         exact ⟨(σ, ε), rfl⟩⟩
  rw [← Nat.card_congr e, Nat.card_prod]
  simp only [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_pi, Fintype.card_bool,
    Fintype.card_fin, Finset.prod_const, Finset.card_univ]
  ring

lemma diagSign_mem_closure (ε : Fin n → Bool)
    {H : Subgroup (Matrix.orthogonalGroup (Fin n) ℝ)}
    (hsign : ∀ k : Fin n, signDiag k ∈ H) :
    signedPermMat 1 ε ∈ H := by
  have hprod : ∀ s : Finset (Fin n),
      signedPermMat 1 (fun j => if j ∈ s then ε j else true) ∈ H := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      have : signedPermMat (1 : Equiv.Perm (Fin n)) (fun _ => true) = 1 := permMat_one
      simpa [this] using H.one_mem
    | insert a s ha ih =>
      by_cases hea : ε a = true
      · convert ih using 2
        funext j
        by_cases hja : j = a
        · subst hja; simp [ha, hea]
        · simp [hja]
      · have hea' : ε a = false := by cases h : ε a <;> simp_all
        let f_s : Fin n → Bool := fun j => if j ∈ s then ε j else true
        let f_ins : Fin n → Bool := fun j => if j ∈ insert a s then ε j else true
        have hmul : signDiag a * signedPermMat 1 f_s = signedPermMat 1 f_ins := by
          apply Subtype.ext
          ext i j
          change ((signDiag a).1 * (signedPermMat 1 f_s).1) i j = (signedPermMat 1 f_ins).1 i j
          simp only [Matrix.mul_apply, signDiag_apply, signedPermMat_apply, Equiv.Perm.coe_one,
            id_eq, f_s, f_ins]
          rw [Finset.sum_eq_single i]
          · by_cases hij : i = j
            · subst hij
              by_cases hia : i = a
              · subst hia; simp [ha, hea']
              · simp [hia]
            · simp [hij]
          · intro k _ hki; simp [Ne.symm hki]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [← hmul]
        exact H.mul_mem (hsign a) ih
  simpa using hprod Finset.univ

lemma permMat_mem_closure (σ : Equiv.Perm (Fin n))
    {H : Subgroup (Matrix.orthogonalGroup (Fin n) ℝ)}
    (hswap : ∀ (i j : Fin n) (hij : i ≠ j), swapMat i j hij ∈ H) :
    permMat σ ∈ H := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one => rw [permMat_one]; exact H.one_mem
  | swap_mul f x y hxy ih =>
    rw [permMat_mul, permMat_swap hxy]
    exact H.mul_mem (hswap x y hxy) ih

lemma signedPerms_subset_of_refls {H : Subgroup (Matrix.orthogonalGroup (Fin n) ℝ)}
    (hsign : ∀ k : Fin n, signDiag k ∈ H)
    (hswap : ∀ (i j : Fin n) (hij : i ≠ j), swapMat i j hij ∈ H) :
    signedPerms n ⊆ (H : Set (Matrix.orthogonalGroup (Fin n) ℝ)) := by
  intro g hg
  obtain ⟨σ, ε, rfl⟩ := (mem_signedPerms_iff_exists g).mp hg
  have hfac : signedPermMat σ ε = permMat σ * signedPermMat 1 ε := by
    apply Subtype.ext
    ext i j
    change (signedPermMat σ ε).1 i j = ((permMat σ).1 * (signedPermMat 1 ε).1) i j
    simp only [Matrix.mul_apply, permMat_apply, signedPermMat_apply, Equiv.Perm.coe_one, id_eq]
    rw [Finset.sum_eq_single j]
    · by_cases hi : i = σ j <;> simp [hi]
    · intro k _ hkj; simp [hkj]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [SetLike.mem_coe, hfac]
  exact H.mul_mem (permMat_mem_closure σ hswap) (diagSign_mem_closure ε hsign)

end BasicVectors

/-! ### Section 2: Non-maximality for n = 4 via the 24-cell stabilizer -/

section DimFour

def V24 : Set (Fin 4 → ℝ) :=
  {v | (∃ i : Fin 4, v = stdBasis i ∨ v = -stdBasis i) ∨
       (∀ i : Fin 4, v i = (1 : ℝ) / 2 ∨ v i = -(1 : ℝ) / 2)}

lemma V24_finite : V24.Finite := by
  have h1 : {v : Fin 4 → ℝ | ∃ i : Fin 4, v = stdBasis i ∨ v = -stdBasis i}.Finite := by
    have hsub : {v : Fin 4 → ℝ | ∃ i : Fin 4, v = stdBasis i ∨ v = -stdBasis i} ⊆
        Set.range (fun p : Fin 4 × Bool => if p.2 then stdBasis p.1 else -stdBasis p.1) := by
      rintro v ⟨i, rfl | rfl⟩
      · exact ⟨(i, true), by simp⟩
      · exact ⟨(i, false), by simp⟩
    exact (Set.finite_range _).subset hsub
  have h2 : {v : Fin 4 → ℝ | ∀ i : Fin 4, v i = (1 : ℝ) / 2 ∨ v i = -(1 : ℝ) / 2}.Finite := by
    have hsub : {v : Fin 4 → ℝ | ∀ i : Fin 4, v i = (1 : ℝ) / 2 ∨ v i = -(1 : ℝ) / 2} ⊆
        Set.range (fun ε : Fin 4 → Bool => fun i => if ε i then (1 : ℝ) / 2 else -(1 : ℝ) / 2) := by
      intro v hv
      refine ⟨fun i => decide (v i = (1 : ℝ) / 2), ?_⟩
      funext i
      rcases hv i with h | h
      · simp [h]
      · simp [h]; norm_num
    exact (Set.finite_range _).subset hsub
  exact h1.union h2

def K4 : Subgroup (Matrix.orthogonalGroup (Fin 4) ℝ) where
  carrier := {g | ∀ v ∈ V24, g.1.mulVec v ∈ V24}
  one_mem' v hv := by simpa using hv
  mul_mem' {a b} ha hb v hv := by
    change (a.1 * b.1).mulVec v ∈ V24
    rw [← Matrix.mulVec_mulVec]
    exact ha _ (hb v hv)
  inv_mem' {g} hg v hv := by
    have hinj : Set.InjOn (g.1.mulVec) V24 := by
      intro u _ w _ huw
      have := congr_arg (g.1ᵀ.mulVec) huw
      rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, orth_transpose_mul_val,
        Matrix.one_mulVec, Matrix.one_mulVec] at this
    classical
    let S := V24_finite.toFinset
    have hmaps : ∀ u ∈ S, g.1.mulVec u ∈ S := fun u hu =>
      V24_finite.mem_toFinset.mpr (hg u (V24_finite.mem_toFinset.mp hu))
    have hinjS : Set.InjOn (g.1.mulVec) (S : Set (Fin 4 → ℝ)) := by
      intro u hu w hw
      exact hinj (V24_finite.mem_toFinset.mp hu) (V24_finite.mem_toFinset.mp hw)
    have himg : S.image (g.1.mulVec) = S := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro x hx
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
        exact hmaps u hu
      · rw [Finset.card_image_of_injOn hinjS]
    have hvS : v ∈ S.image (g.1.mulVec) := by
      rw [himg]; exact V24_finite.mem_toFinset.mpr hv
    obtain ⟨w, hwS, hgw⟩ := Finset.mem_image.mp hvS
    have hw : w ∈ V24 := V24_finite.mem_toFinset.mp hwS
    have hinv : g⁻¹.1.mulVec v = w := by
      rw [orth_inv_val, ← hgw, Matrix.mulVec_mulVec, orth_transpose_mul_val, Matrix.one_mulVec]
    rwa [hinv]

lemma isClosed_K4 : IsClosed (K4 : Set (Matrix.orthogonalGroup (Fin 4) ℝ)) := by
  have heq : (K4 : Set (Matrix.orthogonalGroup (Fin 4) ℝ)) =
      ⋂ v ∈ V24, (fun g : Matrix.orthogonalGroup (Fin 4) ℝ => g.1.mulVec v) ⁻¹' V24 := by
    ext g
    simp [K4]
  rw [heq]
  refine isClosed_biInter fun v _ => V24_finite.isClosed.preimage ?_
  refine continuous_pi fun i => ?_
  simp only [Matrix.mulVec, dotProduct]
  refine continuous_finset_sum _ fun j _ => ?_
  have hcont : Continuous (fun g : Matrix.orthogonalGroup (Fin 4) ℝ => g.1 i j) := by
    have h1 : Continuous (fun M : Matrix (Fin 4) (Fin 4) ℝ => M i j) :=
      (continuous_apply j).comp (continuous_apply i : Continuous fun M : Fin 4 → Fin 4 → ℝ => M i)
    exact h1.comp continuous_subtype_val
  exact hcont.mul continuous_const

lemma signedPerms_subset_K4 :
    signedPerms 4 ⊆ (K4 : Set (Matrix.orthogonalGroup (Fin 4) ℝ)) := by
  intro g hg
  obtain ⟨σ, ε, rfl⟩ := (mem_signedPerms_iff_exists g).mp hg
  intro v hv
  rcases hv with ⟨i, rfl | rfl⟩ | hhalf
  · left
    refine ⟨σ i, ?_⟩
    cases hε : ε i
    · right
      funext k
      rw [signedPermMat_mulVec]
      by_cases hk : k = σ i
      · subst hk; simp [stdBasis, perm_inv_apply, hε]
      · have hk' : σ⁻¹ k ≠ i := fun h => hk (by rw [← h, perm_apply_inv])
        simp only [stdBasis, if_neg hk, if_neg hk', mul_zero, Pi.neg_apply, neg_zero]
    · left
      funext k
      rw [signedPermMat_mulVec]
      by_cases hk : k = σ i
      · subst hk; simp [stdBasis, perm_inv_apply, hε]
      · have hk' : σ⁻¹ k ≠ i := fun h => hk (by rw [← h, perm_apply_inv])
        simp only [stdBasis, if_neg hk, if_neg hk', mul_zero, Pi.neg_apply, neg_zero]
  · left
    refine ⟨σ i, ?_⟩
    cases hε : ε i
    · left
      funext k
      rw [signedPermMat_mulVec]
      by_cases hk : k = σ i
      · subst hk; simp [stdBasis, perm_inv_apply, hε]
      · have hk' : σ⁻¹ k ≠ i := fun h => hk (by rw [← h, perm_apply_inv])
        simp only [stdBasis, if_neg hk, if_neg hk', mul_zero, Pi.neg_apply, neg_zero]
    · right
      funext k
      rw [signedPermMat_mulVec]
      by_cases hk : k = σ i
      · subst hk; simp [stdBasis, perm_inv_apply, hε]
      · have hk' : σ⁻¹ k ≠ i := fun h => hk (by rw [← h, perm_apply_inv])
        simp only [stdBasis, if_neg hk, if_neg hk', mul_zero, Pi.neg_apply, neg_zero]
  · right
    intro k
    rw [signedPermMat_mulVec]
    rcases hhalf (σ⁻¹ k) with h | h <;> cases hε : ε (σ⁻¹ k)
    · right; simp only [h, hε, ite_false]; norm_num
    · left; simp only [h, hε, ite_true]; norm_num
    · left; simp only [h, hε, ite_false]; norm_num
    · right; simp only [h, hε, ite_true]; norm_num

def halfVec4 : Fin 4 → ℝ := fun _ => (1 : ℝ) / 2

lemma normSq_halfVec4 : normSq halfVec4 = 1 := by
  simp [normSq, dot, halfVec4]
  norm_num

def R4 : Matrix.orthogonalGroup (Fin 4) ℝ := reflOrth halfVec4 normSq_halfVec4

lemma R4_mem_K4 : R4 ∈ K4 := by
  intro v hv
  change (reflMat halfVec4).mulVec v ∈ V24
  rw [reflMat_mulVec]
  rcases hv with ⟨i, rfl | rfl⟩ | hhalf
  · right
    intro k
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, dot_stdBasis_right, halfVec4, stdBasis]
    split_ifs <;> norm_num
  · right
    intro k
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, dot_neg_right, dot_stdBasis_right,
      Pi.neg_apply, halfVec4, stdBasis]
    split_ifs <;> norm_num
  · have hdot : dot halfVec4 v = (v 0 + v 1 + v 2 + v 3) / 2 := by
      simp [dot, halfVec4, Fin.sum_univ_four]; ring
    have h0 := hhalf 0; have h1 := hhalf 1; have h2 := hhalf 2; have h3 := hhalf 3
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;>
      rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
    · right; intro k; fin_cases k <;> simp [hdot, halfVec4, h0, h1, h2, h3] <;> norm_num
    · left; refine ⟨3, Or.inr ?_⟩; funext k; fin_cases k <;>
        simp [hdot, halfVec4, stdBasis, h0, h1, h2, h3] <;> norm_num
    · left; refine ⟨2, Or.inr ?_⟩; funext k; fin_cases k <;>
        simp [hdot, halfVec4, stdBasis, h0, h1, h2, h3] <;> norm_num
    · right; intro k; fin_cases k <;> simp [hdot, halfVec4, h0, h1, h2, h3] <;> norm_num
    · left; refine ⟨1, Or.inr ?_⟩; funext k; fin_cases k <;>
        simp [hdot, halfVec4, stdBasis, h0, h1, h2, h3] <;> norm_num
    · right; intro k; fin_cases k <;> simp [hdot, halfVec4, h0, h1, h2, h3] <;> norm_num
    · right; intro k; fin_cases k <;> simp [hdot, halfVec4, h0, h1, h2, h3] <;> norm_num
    · left; refine ⟨0, Or.inl ?_⟩; funext k; fin_cases k <;>
        simp [hdot, halfVec4, stdBasis, h0, h1, h2, h3] <;> norm_num
    · left; refine ⟨0, Or.inr ?_⟩; funext k; fin_cases k <;>
        simp [hdot, halfVec4, stdBasis, h0, h1, h2, h3] <;> norm_num
    · right; intro k; fin_cases k <;> simp [hdot, halfVec4, h0, h1, h2, h3] <;> norm_num
    · right; intro k; fin_cases k <;> simp [hdot, halfVec4, h0, h1, h2, h3] <;> norm_num
    · left; refine ⟨1, Or.inl ?_⟩; funext k; fin_cases k <;>
        simp [hdot, halfVec4, stdBasis, h0, h1, h2, h3] <;> norm_num
    · right; intro k; fin_cases k <;> simp [hdot, halfVec4, h0, h1, h2, h3] <;> norm_num
    · left; refine ⟨2, Or.inl ?_⟩; funext k; fin_cases k <;>
        simp [hdot, halfVec4, stdBasis, h0, h1, h2, h3] <;> norm_num
    · left; refine ⟨3, Or.inl ?_⟩; funext k; fin_cases k <;>
        simp [hdot, halfVec4, stdBasis, h0, h1, h2, h3] <;> norm_num
    · right; intro k; fin_cases k <;> simp [hdot, halfVec4, h0, h1, h2, h3] <;> norm_num

lemma R4_not_mem_signedPerms : R4 ∉ signedPerms 4 := by
  intro h
  have h00 := h 0 0
  simp only [R4, reflOrth_val, reflMat_apply, halfVec4, if_true] at h00
  norm_num at h00

def rot345 : Matrix.orthogonalGroup (Fin 4) ℝ :=
  ⟨!![3 / 5, -4 / 5, 0, 0;
      4 / 5,  3 / 5, 0, 0;
      0,      0,     1, 0;
      0,      0,     0, 1], by
    rw [mem_orth_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num⟩

lemma rot345_not_mem_K4 : rot345 ∉ K4 := by
  intro h
  have hv : rot345.1.mulVec (stdBasis 0) ∈ V24 := h (stdBasis 0) (Or.inl ⟨0, Or.inl rfl⟩)
  have hval : rot345.1.mulVec (stdBasis 0) 0 = 3 / 5 := by
    simp [rot345, Matrix.mulVec, dotProduct, stdBasis]
  rcases hv with ⟨i, heq | heq⟩ | hhalf
  · have := congr_fun heq 0
    rw [hval] at this
    fin_cases i <;> simp [stdBasis] at this <;> norm_num at this
  · have := congr_fun heq 0
    rw [hval] at this
    fin_cases i <;> simp [stdBasis] at this <;> norm_num at this
  · have := hhalf 0
    rw [hval] at this
    norm_num at this

lemma not_maximal_four :
    ¬ (∀ K : Subgroup (Matrix.orthogonalGroup (Fin 4) ℝ),
      IsClosed (K : Set (Matrix.orthogonalGroup (Fin 4) ℝ)) →
      signedPerms 4 ⊆ (K : Set (Matrix.orthogonalGroup (Fin 4) ℝ)) →
        (K : Set (Matrix.orthogonalGroup (Fin 4) ℝ)) = signedPerms 4 ∨ K = ⊤) := by
  intro hmax
  rcases hmax K4 isClosed_K4 signedPerms_subset_K4 with heq | htop
  · apply R4_not_mem_signedPerms
    rw [← heq]
    exact R4_mem_K4
  · apply rot345_not_mem_K4
    rw [htop]
    trivial

end DimFour

/-! ### Section 3: Infinite closed subgroup containing signedPerms is O(n) -/

section InfiniteCase

open scoped Matrix.Norms.Operator

variable {n : ℕ}

lemma orthogonalGroup_entry_abs_le_one (g : Matrix.orthogonalGroup (Fin n) ℝ) (i j : Fin n) :
    |g.1 i j| ≤ 1 := by
  have hsum : ∑ k : Fin n, (g.1 i k) ^ 2 = 1 := by
    have h := congr_fun (congr_fun (orth_val_mul_transpose g) i) i
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h
    simpa [sq] using h
  have hle : (g.1 i j) ^ 2 ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (fun k _ => sq_nonneg (g.1 i k)) (Finset.mem_univ j)
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (g.1 i j)]

lemma orthogonalGroup_isCompact_range :
    IsCompact (Set.range (Subtype.val : Matrix.orthogonalGroup (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)) := by
  have hbox : IsCompact
      (Set.univ.pi fun _ : Fin n => Set.univ.pi fun _ : Fin n => Set.Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hclosed : IsClosed
      (Set.range (Subtype.val : Matrix.orthogonalGroup (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)) := by
    have heq : Set.range (Subtype.val : Matrix.orthogonalGroup (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) =
        (fun A : Matrix (Fin n) (Fin n) ℝ => A * Aᵀ) ⁻¹' {1} := by
      ext A
      simp [mem_orth_iff]
    rw [heq]
    exact isClosed_singleton.preimage (continuous_id.matrix_mul continuous_id.matrix_transpose)
  refine hbox.of_isClosed_subset hclosed ?_
  rintro A ⟨g, rfl⟩ i _ j _
  exact abs_le.mp (orthogonalGroup_entry_abs_le_one g i j)

lemma exists_seq_tendsto_one
    {K : Subgroup (Matrix.orthogonalGroup (Fin n) ℝ)}
    (hinf : (K : Set (Matrix.orthogonalGroup (Fin n) ℝ)).Infinite) :
    ∃ g : ℕ → Matrix.orthogonalGroup (Fin n) ℝ,
      (∀ m, g m ∈ K) ∧ (∀ m, g m ≠ 1) ∧ Tendsto g atTop (𝓝 1) := by
  let emb : ℕ ↪ (K : Set (Matrix.orthogonalGroup (Fin n) ℝ)) := hinf.natEmbedding
  let a : ℕ → Matrix (Fin n) (Fin n) ℝ := fun m => (emb m).1.1
  have ha_mem : ∀ m, a m ∈
      Set.range (Subtype.val : Matrix.orthogonalGroup (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) :=
    fun m => ⟨(emb m).1, rfl⟩
  haveI : FirstCountableTopology (Matrix (Fin n) (Fin n) ℝ) :=
    inferInstanceAs (FirstCountableTopology (Fin n → Fin n → ℝ))
  obtain ⟨L, hLmem, φ, hφmono, hφlim⟩ := orthogonalGroup_isCompact_range.tendsto_subseq ha_mem
  obtain ⟨gL, rfl⟩ := hLmem
  let b : ℕ → Matrix.orthogonalGroup (Fin n) ℝ := fun m => (emb (φ m)).1
  have hb_lim : Tendsto b atTop (𝓝 gL) := by
    rw [tendsto_subtype_rng]
    exact hφlim
  refine ⟨fun m => (b m)⁻¹ * b (m + 1), ?_, ?_, ?_⟩
  · intro m
    exact K.mul_mem (K.inv_mem (emb (φ m)).2) (emb (φ (m + 1))).2
  · intro m hEq
    dsimp only at hEq
    have hbEq : b m = b (m + 1) := by
      calc b m = b m * 1 := (mul_one _).symm
        _ = b m * ((b m)⁻¹ * b (m + 1)) := by rw [hEq]
        _ = b (m + 1) := by rw [← mul_assoc, mul_inv_cancel, one_mul]
    have hemb : emb (φ m) = emb (φ (m + 1)) := Subtype.ext hbEq
    have hφeq : φ m = φ (m + 1) := emb.injective hemb
    exact Nat.ne_of_lt (hφmono (Nat.lt_succ_self m)) hφeq
  · have hlim_inv : Tendsto (fun m => (b m)⁻¹) atTop (𝓝 gL⁻¹) := by
      rw [tendsto_subtype_rng]
      change Tendsto (fun m => (b m).1ᵀ) atTop (𝓝 gL.1ᵀ)
      exact continuous_id.matrix_transpose.continuousAt.tendsto.comp hφlim
    have hlim_shift : Tendsto (fun m => b (m + 1)) atTop (𝓝 gL) :=
      hb_lim.comp (tendsto_add_atTop_nat 1)
    have hlim_mul : Tendsto (fun m => (b m)⁻¹ * b (m + 1)) atTop (𝓝 (gL⁻¹ * gL)) := by
      rw [tendsto_subtype_rng]
      change Tendsto (fun m => (b m)⁻¹.1 * (b (m + 1)).1) atTop (𝓝 (gL⁻¹.1 * gL.1))
      exact (tendsto_subtype_rng.mp hlim_inv).mul (tendsto_subtype_rng.mp hlim_shift)
    simpa [inv_mul_cancel] using hlim_mul

lemma norm_one_matrix_eq_one (hn : 0 < n) :
    ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ = 1 := by
  rw [Matrix.linfty_opNorm_def]
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hrow : ∀ i : Fin n, ∑ j : Fin n, ‖(1 : Matrix (Fin n) (Fin n) ℝ) i j‖₊ = 1 := by
    intro i
    rw [Finset.sum_eq_single i]
    · simp [Matrix.one_apply]
    · intro j _ hji; simp [Matrix.one_apply, Ne.symm hji]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hrow]
  rw [Finset.sup_const hne]
  rfl

lemma norm_matrix_pow_le (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ) (j : ℕ) :
    ‖A ^ j‖ ≤ ‖A‖ ^ j := by
  induction j with
  | zero => simp [norm_one_matrix_eq_one hn]
  | succ j ih =>
    rw [pow_succ, pow_succ]
    calc ‖A ^ j * A‖ ≤ ‖A ^ j‖ * ‖A‖ := norm_mul_le _ _
      _ ≤ ‖A‖ ^ j * ‖A‖ := mul_le_mul_of_nonneg_right ih (norm_nonneg A)

lemma one_sub_prod_le {k : ℕ} (hk : 0 < k) :
    ∀ j : ℕ, j ≤ k →
      0 ≤ (∏ r ∈ Finset.range j, (1 - (r : ℝ) / (k : ℝ))) ∧
      (∏ r ∈ Finset.range j, (1 - (r : ℝ) / (k : ℝ))) ≤ 1 ∧
      1 - (∏ r ∈ Finset.range j, (1 - (r : ℝ) / (k : ℝ))) ≤ (j : ℝ) ^ 2 / (k : ℝ) := by
  intro j
  induction j with
  | zero =>
    intro _
    simp
  | succ j ih =>
    intro hjk
    obtain ⟨h0, h1, hdiff⟩ := ih (Nat.le_of_succ_le hjk)
    rw [Finset.prod_range_succ]
    set P := ∏ r ∈ Finset.range j, (1 - (r : ℝ) / (k : ℝ))
    have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hjkR : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.le_of_succ_le hjk
    have hj_div_nonneg : 0 ≤ (j : ℝ) / (k : ℝ) := div_nonneg (Nat.cast_nonneg j) (le_of_lt hkpos)
    have hj_div_le : (j : ℝ) / (k : ℝ) ≤ 1 := (div_le_one hkpos).mpr hjkR
    refine ⟨mul_nonneg h0 (by linarith), ?_, ?_⟩
    · calc P * (1 - (j : ℝ) / (k : ℝ)) ≤ 1 * 1 :=
            mul_le_mul h1 (by linarith) (by linarith) (by norm_num)
        _ = 1 := one_mul 1
    · have hstep : 1 - P * (1 - (j : ℝ) / (k : ℝ)) = (1 - P) + P * ((j : ℝ) / (k : ℝ)) := by ring
      rw [hstep]
      have hPmul : P * ((j : ℝ) / (k : ℝ)) ≤ (j : ℝ) / (k : ℝ) := by
        nlinarith [h1, hj_div_nonneg]
      have hsq : (j : ℝ) ^ 2 + (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ) ^ 2 := by
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) j]
      calc (1 - P) + P * ((j : ℝ) / (k : ℝ))
          ≤ (j : ℝ) ^ 2 / (k : ℝ) + (j : ℝ) / (k : ℝ) := add_le_add hdiff hPmul
        _ = ((j : ℝ) ^ 2 + (j : ℝ)) / (k : ℝ) := by ring
        _ ≤ ((j + 1 : ℕ) : ℝ) ^ 2 / (k : ℝ) := div_le_div_of_nonneg_right hsq (le_of_lt hkpos)

lemma choose_div_pow_eq (k j : ℕ) (hk : 0 < k) (hjk : j ≤ k) :
    ((k.choose j : ℝ) / (k : ℝ) ^ j) =
      ((j.factorial : ℝ)⁻¹) * ∏ r ∈ Finset.range j, (1 - (r : ℝ) / (k : ℝ)) := by
  have hkpos : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
  have hfact : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hdesc : ∀ m : ℕ, m ≤ k →
      (k.descFactorial m : ℝ) = ∏ r ∈ Finset.range m, ((k : ℝ) - (r : ℝ)) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hmk
      rw [Nat.descFactorial_succ, Finset.prod_range_succ, Nat.cast_mul, ← ih (Nat.le_of_succ_le hmk)]
      have hsub : ((k - m : ℕ) : ℝ) = (k : ℝ) - (m : ℝ) :=
        Nat.cast_sub (Nat.le_of_succ_le hmk)
      rw [hsub, mul_comm]
  have hprod : (∏ r ∈ Finset.range j, (1 - (r : ℝ) / (k : ℝ))) =
      (∏ r ∈ Finset.range j, ((k : ℝ) - (r : ℝ))) / (k : ℝ) ^ j := by
    have h1 : ∀ r ∈ Finset.range j, 1 - (r : ℝ) / (k : ℝ) = ((k : ℝ) - (r : ℝ)) / (k : ℝ) := by
      intro r _; field_simp [hkpos]
    rw [Finset.prod_congr rfl h1, Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
  have hch : (k.choose j : ℝ) * (j.factorial : ℝ) = (k.descFactorial j : ℝ) := by
    have hnat := Nat.descFactorial_eq_factorial_mul_choose k j
    rw [mul_comm] at hnat
    exact_mod_cast hnat.symm
  rw [hprod, ← hdesc j hjk, ← hch]
  field_simp [hkpos, hfact]

lemma nat_sq_le_four_pow (j : ℕ) : (j : ℝ) ^ 2 ≤ (4 : ℝ) ^ j := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    have h1 : (j : ℝ) ≤ (4 : ℝ) ^ j := by
      have : (j : ℕ) ≤ 4 ^ j := le_of_lt (Nat.lt_pow_self (by norm_num : 1 < 4))
      exact_mod_cast this
    have hge1 : (1 : ℝ) ≤ (4 : ℝ) ^ j := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4)
    have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    push_cast
    rw [pow_succ (4 : ℝ)]
    nlinarith [ih, h1, hge1, hj0]

lemma fact_mul_fact_le_fact_add (a b : ℕ) :
    a.factorial * b.factorial ≤ (a + b).factorial := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)
  have hpos : 1 ≤ (a + b).choose a := Nat.choose_pos (Nat.le_add_right a b)
  have hsub : a + b - a = b := by omega
  rw [hsub] at h1
  calc a.factorial * b.factorial
      = 1 * (a.factorial * b.factorial) := (one_mul _).symm
    _ ≤ (a + b).choose a * (a.factorial * b.factorial) :=
        Nat.mul_le_mul_right _ hpos
    _ = (a + b).factorial := by rw [← mul_assoc]; exact h1

lemma tendsto_one_add_pow_exp (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℝ)
    (E : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (k : ℕ → ℕ)
    (hk_top : Tendsto k atTop atTop)
    (hE : Tendsto (fun m => (k m : ℝ) • E m) atTop (𝓝 A)) :
    Tendsto (fun m => (1 + E m) ^ k m) atTop (𝓝 (NormedSpace.exp A)) := by
  set B : ℕ → Matrix (Fin n) (Fin n) ℝ := fun m => (k m : ℝ) • E m
  have hexpB : Tendsto (fun m => NormedSpace.exp (B m)) atTop (𝓝 (NormedSpace.exp A)) :=
    (NormedSpace.exp_continuous.tendsto A).comp hE
  suffices hdiff : Tendsto (fun m => ‖NormedSpace.exp (B m) - (1 + E m) ^ k m‖) atTop (𝓝 0) by
    have hsub : Tendsto (fun m => NormedSpace.exp (B m) - (1 + E m) ^ k m) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr hdiff
    have hrec : (fun m => (1 + E m) ^ k m) =
        fun m => NormedSpace.exp (B m) - (NormedSpace.exp (B m) - (1 + E m) ^ k m) := by
      funext m; abel
    rw [hrec]
    simpa using hexpB.sub hsub
  set M : ℝ := ‖A‖ + 1
  have hMpos : 0 < M := by positivity
  have hB_bdd : ∀ᶠ m in atTop, ‖B m‖ ≤ M := by
    have hnorm : Tendsto (fun m => ‖B m‖) atTop (𝓝 ‖A‖) :=
      (continuous_norm.tendsto A).comp hE
    filter_upwards [hnorm.eventually (gt_mem_nhds (by linarith : ‖A‖ < M))] with m hm
    exact le_of_lt hm
  have hk_pos : ∀ᶠ m in atTop, 0 < k m := hk_top.eventually (Filter.eventually_gt_atTop 0)
  have hbound : ∀ᶠ m in atTop,
      ‖NormedSpace.exp (B m) - (1 + E m) ^ k m‖ ≤
        (1 / (k m : ℝ)) * Real.exp (4 * M) +
        (M ^ (k m + 1) / ((k m + 1).factorial : ℝ)) * Real.exp M := by
    filter_upwards [hB_bdd, hk_pos] with m hBm hkm
    have hkRne : (k m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hkm)
    have hkRpos : (0 : ℝ) < (k m : ℝ) := Nat.cast_pos.mpr hkm
    have hEB : E m = ((k m : ℝ)⁻¹) • B m := by
      simp only [B, inv_smul_smul₀ hkRne]
    have hpow : (1 + E m) ^ k m =
        ∑ j ∈ Finset.range (k m + 1),
          ((j.factorial : ℝ)⁻¹ * ∏ r ∈ Finset.range j, (1 - (r : ℝ) / (k m : ℝ))) •
            (B m) ^ j := by
      rw [hEB, add_comm, (Commute.one_right _).add_pow]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjk : j ≤ k m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [one_pow, mul_one, smul_pow, ← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      have hcoef : ((k m).choose j : ℝ) * ((k m : ℝ)⁻¹) ^ j =
          (j.factorial : ℝ)⁻¹ * ∏ r ∈ Finset.range j, (1 - (r : ℝ) / (k m : ℝ)) := by
        rw [inv_pow, ← div_eq_mul_inv]
        exact choose_div_pow_eq (k m) j hkm hjk
      rw [hcoef]
    have hexp_split : NormedSpace.exp (B m) =
        (∑ j ∈ Finset.range (k m + 1), (j.factorial : ℝ)⁻¹ • (B m) ^ j) +
        ∑' j : ℕ, ((j + (k m + 1)).factorial : ℝ)⁻¹ • (B m) ^ (j + (k m + 1)) := by
      rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
      exact (NormedSpace.expSeries_summable' (𝕂 := ℝ) (B m)).sum_add_tsum_nat_add (k m + 1) |>.symm
    have hsplit : NormedSpace.exp (B m) - (1 + E m) ^ k m =
        (∑ j ∈ Finset.range (k m + 1),
          ((j.factorial : ℝ)⁻¹ * (1 - ∏ r ∈ Finset.range j, (1 - (r : ℝ) / (k m : ℝ)))) •
            (B m) ^ j) +
        ∑' j : ℕ, ((j + (k m + 1)).factorial : ℝ)⁻¹ • (B m) ^ (j + (k m + 1)) := by
      rw [hexp_split, hpow, add_sub_right_comm, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← sub_smul]
      congr 1
      ring
    rw [hsplit]
    refine le_trans (norm_add_le _ _) (add_le_add ?_ ?_)
    · calc ‖∑ j ∈ Finset.range (k m + 1),
            ((j.factorial : ℝ)⁻¹ * (1 - ∏ r ∈ Finset.range j, (1 - (r : ℝ) / (k m : ℝ)))) •
              (B m) ^ j‖
          ≤ ∑ j ∈ Finset.range (k m + 1),
            ‖((j.factorial : ℝ)⁻¹ * (1 - ∏ r ∈ Finset.range j, (1 - (r : ℝ) / (k m : ℝ)))) •
              (B m) ^ j‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.range (k m + 1),
            (1 / (k m : ℝ)) * ((4 * M) ^ j / (j.factorial : ℝ)) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hjk : j ≤ k m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            obtain ⟨_, hP1, hPdiff⟩ := one_sub_prod_le hkm j hjk
            rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (by positivity) (by linarith))]
            have hBj : ‖(B m) ^ j‖ ≤ M ^ j :=
              le_trans (norm_matrix_pow_le hn (B m) j) (pow_le_pow_left₀ (norm_nonneg _) hBm j)
            calc (j.factorial : ℝ)⁻¹ * (1 - ∏ r ∈ Finset.range j, (1 - (r : ℝ) / (k m : ℝ))) *
                  ‖(B m) ^ j‖
                ≤ (j.factorial : ℝ)⁻¹ * ((j : ℝ) ^ 2 / (k m : ℝ)) * M ^ j := by
                  gcongr
              _ ≤ (j.factorial : ℝ)⁻¹ * ((4 : ℝ) ^ j / (k m : ℝ)) * M ^ j := by
                  have := nat_sq_le_four_pow j
                  gcongr
              _ = (1 / (k m : ℝ)) * ((4 * M) ^ j / (j.factorial : ℝ)) := by
                  rw [mul_pow]; ring
        _ = (1 / (k m : ℝ)) * ∑ j ∈ Finset.range (k m + 1), (4 * M) ^ j / (j.factorial : ℝ) := by
            rw [← Finset.mul_sum]
        _ ≤ (1 / (k m : ℝ)) * Real.exp (4 * M) := by
            have hsum_le : ∑ j ∈ Finset.range (k m + 1), (4 * M) ^ j / (j.factorial : ℝ) ≤
                Real.exp (4 * M) := by
              rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
              exact (Real.summable_pow_div_factorial (4 * M)).sum_le_tsum _
                (fun j _ => by positivity)
            exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
    · have hsumm_tail : Summable fun j : ℕ =>
          ‖((j + (k m + 1)).factorial : ℝ)⁻¹ • (B m) ^ (j + (k m + 1))‖ :=
        (NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) (B m)).comp_injective
          (add_left_injective (k m + 1))
      have hsumm_rhs : Summable fun j : ℕ =>
          (M ^ (k m + 1) / ((k m + 1).factorial : ℝ)) * (M ^ j / (j.factorial : ℝ)) :=
        (Real.summable_pow_div_factorial M).mul_left _
      calc ‖∑' j : ℕ, ((j + (k m + 1)).factorial : ℝ)⁻¹ • (B m) ^ (j + (k m + 1))‖
          ≤ ∑' j : ℕ, ‖((j + (k m + 1)).factorial : ℝ)⁻¹ • (B m) ^ (j + (k m + 1))‖ :=
            norm_tsum_le_tsum_norm hsumm_tail
        _ ≤ ∑' j : ℕ, (M ^ (k m + 1) / ((k m + 1).factorial : ℝ)) * (M ^ j / (j.factorial : ℝ)) := by
            refine hsumm_tail.tsum_le_tsum (fun j => ?_) hsumm_rhs
            rw [norm_smul, Real.norm_of_nonneg (by positivity)]
            have hBj : ‖(B m) ^ (j + (k m + 1))‖ ≤ M ^ (j + (k m + 1)) :=
              le_trans (norm_matrix_pow_le hn (B m) _) (pow_le_pow_left₀ (norm_nonneg _) hBm _)
            have hfact_mul : (j.factorial : ℝ) * ((k m + 1).factorial : ℝ) ≤
                ((j + (k m + 1)).factorial : ℝ) := by
              exact_mod_cast fact_mul_fact_le_fact_add j (k m + 1)
            have hinv_le : ((j + (k m + 1)).factorial : ℝ)⁻¹ ≤
                ((j.factorial : ℝ) * ((k m + 1).factorial : ℝ))⁻¹ :=
              inv_anti₀ (by positivity) hfact_mul
            calc ((j + (k m + 1)).factorial : ℝ)⁻¹ * ‖(B m) ^ (j + (k m + 1))‖
                ≤ ((j.factorial : ℝ) * ((k m + 1).factorial : ℝ))⁻¹ * M ^ (j + (k m + 1)) := by
                  gcongr
              _ = (M ^ (k m + 1) / ((k m + 1).factorial : ℝ)) * (M ^ j / (j.factorial : ℝ)) := by
                  rw [pow_add, mul_inv]; ring
        _ = (M ^ (k m + 1) / ((k m + 1).factorial : ℝ)) * Real.exp M := by
            rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have hrhs_lim : Tendsto (fun m =>
      (1 / (k m : ℝ)) * Real.exp (4 * M) +
      (M ^ (k m + 1) / ((k m + 1).factorial : ℝ)) * Real.exp M) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m => (1 / (k m : ℝ)) * Real.exp (4 * M)) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_atTop_nhds_zero_nat.comp hk_top).mul_const (Real.exp (4 * M))
    have h2 : Tendsto (fun m => (M ^ (k m + 1) / ((k m + 1).factorial : ℝ)) * Real.exp M)
        atTop (𝓝 0) := by
      have hterm : Tendsto (fun j : ℕ => M ^ j / (j.factorial : ℝ)) atTop (𝓝 0) :=
        (Real.summable_pow_div_factorial M).tendsto_atTop_zero
      have hcomp := hterm.comp ((tendsto_add_atTop_nat 1).comp hk_top)
      simpa using hcomp.mul_const (Real.exp M)
    simpa using h1.add h2
  exact squeeze_zero' (Eventually.of_forall fun m => norm_nonneg _) hbound hrhs_lim

lemma exp_mem_orth_of_skew {Y : Matrix (Fin n) (Fin n) ℝ} (hY : Yᵀ = -Y) :
    NormedSpace.exp Y ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  rw [mem_orth_iff, ← Matrix.exp_transpose, hY,
    ← Matrix.exp_add_of_commute Y (-Y) (Commute.neg_right (Commute.refl Y)),
    add_neg_cancel, NormedSpace.exp_zero]

lemma norm_exp_sub_one_sub_le (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖NormedSpace.exp A - 1 - A‖ ≤ ‖A‖ ^ 2 * Real.exp ‖A‖ := by
  have hsplit : NormedSpace.exp A =
      (∑ j ∈ Finset.range 2, (j.factorial : ℝ)⁻¹ • A ^ j) +
      ∑' j : ℕ, ((j + 2).factorial : ℝ)⁻¹ • A ^ (j + 2) := by
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
    exact (NormedSpace.expSeries_summable' (𝕂 := ℝ) A).sum_add_tsum_nat_add 2 |>.symm
  have hhead : ∑ j ∈ Finset.range 2, (j.factorial : ℝ)⁻¹ • A ^ j = 1 + A := by
    simp [Finset.sum_range_succ]
  have hsub : NormedSpace.exp A - 1 - A =
      ∑' j : ℕ, ((j + 2).factorial : ℝ)⁻¹ • A ^ (j + 2) := by
    rw [hsplit, hhead]; abel
  rw [hsub]
  have hsumm : Summable fun j : ℕ => ‖((j + 2).factorial : ℝ)⁻¹ • A ^ (j + 2)‖ :=
    (NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) A).comp_injective (add_left_injective 2)
  have hsumm_rhs : Summable fun j : ℕ => ‖A‖ ^ 2 * (‖A‖ ^ j / (j.factorial : ℝ)) :=
    (Real.summable_pow_div_factorial ‖A‖).mul_left _
  calc ‖∑' j : ℕ, ((j + 2).factorial : ℝ)⁻¹ • A ^ (j + 2)‖
      ≤ ∑' j : ℕ, ‖((j + 2).factorial : ℝ)⁻¹ • A ^ (j + 2)‖ := norm_tsum_le_tsum_norm hsumm
    _ ≤ ∑' j : ℕ, ‖A‖ ^ 2 * (‖A‖ ^ j / (j.factorial : ℝ)) := by
        refine hsumm.tsum_le_tsum (fun j => ?_) hsumm_rhs
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        have hAj : ‖A ^ (j + 2)‖ ≤ ‖A‖ ^ (j + 2) := norm_matrix_pow_le hn A (j + 2)
        have hf : (j.factorial : ℝ) ≤ ((j + 2).factorial : ℝ) := by
          exact_mod_cast Nat.factorial_le (by omega)
        have hinv : ((j + 2).factorial : ℝ)⁻¹ ≤ (j.factorial : ℝ)⁻¹ :=
          inv_anti₀ (by positivity) hf
        calc ((j + 2).factorial : ℝ)⁻¹ * ‖A ^ (j + 2)‖
            ≤ (j.factorial : ℝ)⁻¹ * ‖A‖ ^ (j + 2) := by gcongr
          _ = ‖A‖ ^ 2 * (‖A‖ ^ j / (j.factorial : ℝ)) := by rw [pow_add]; ring
    _ = ‖A‖ ^ 2 * Real.exp ‖A‖ := by
        rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

def InLieAlg (K : Subgroup (Matrix.orthogonalGroup (Fin n) ℝ))
    (Y : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Yᵀ = -Y ∧ ∀ t : ℝ, ∃ g ∈ K, g.1 = NormedSpace.exp (t • Y)

lemma exists_nonzero_tangent (hn : 0 < n)
    {K : Subgroup (Matrix.orthogonalGroup (Fin n) ℝ)}
    (hKclosed : IsClosed (K : Set (Matrix.orthogonalGroup (Fin n) ℝ)))
    (hinf : (K : Set (Matrix.orthogonalGroup (Fin n) ℝ)).Infinite) :
    ∃ X : Matrix (Fin n) (Fin n) ℝ, X ≠ 0 ∧ InLieAlg K X := by
  obtain ⟨g, hgK, hgne, hglim⟩ := exists_seq_tendsto_one hinf
  let r : ℕ → ℝ := fun m => ‖(g m).1 - 1‖
  have hrpos : ∀ m, 0 < r m := fun m => by
    apply norm_pos_iff.mpr
    intro h0
    exact hgne m (Subtype.ext (sub_eq_zero.mp h0))
  have hrlim : Tendsto r atTop (𝓝 0) := by
    have hsub : Tendsto (fun m => (g m).1 - 1) atTop (𝓝 (1 - 1)) :=
      (tendsto_subtype_rng.mp hglim).sub tendsto_const_nhds
    rw [sub_self] at hsub
    simpa [r] using tendsto_zero_iff_norm_tendsto_zero.mp hsub
  let u : ℕ → Matrix (Fin n) (Fin n) ℝ := fun m => (r m)⁻¹ • ((g m).1 - 1)
  have hunorm : ∀ m, u m ∈ Metric.sphere (0 : Matrix (Fin n) (Fin n) ℝ) 1 := by
    intro m
    simp only [Metric.mem_sphere, dist_zero_right, u, norm_smul, Real.norm_of_nonneg
      (inv_nonneg.mpr (le_of_lt (hrpos m)))]
    exact inv_mul_cancel₀ (ne_of_gt (hrpos m))
  haveI : FirstCountableTopology (Matrix (Fin n) (Fin n) ℝ) :=
    inferInstanceAs (FirstCountableTopology (Fin n → Fin n → ℝ))
  obtain ⟨X, hXsphere, φ, hφmono, hφlim⟩ :=
    (isCompact_sphere (0 : Matrix (Fin n) (Fin n) ℝ) 1).tendsto_subseq hunorm
  have hXnorm : ‖X‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hXsphere
  have hXne : X ≠ 0 := by intro h; simp [h] at hXnorm
  have hXskew : Xᵀ = -X := by
    have hrel : ∀ m, (u (φ m))ᵀ + u (φ m) + r (φ m) • ((u (φ m))ᵀ * u (φ m)) = 0 := by
      intro m
      have hrm : r (φ m) ≠ 0 := ne_of_gt (hrpos (φ m))
      have hgval : (g (φ m)).1 = 1 + r (φ m) • u (φ m) := by
        simp [u, smul_inv_smul₀ hrm]
      have horth : (1 + r (φ m) • u (φ m))ᵀ * (1 + r (φ m) • u (φ m)) = 1 := by
        rw [← hgval]; exact orth_transpose_mul_val (g (φ m))
      have hexp : (1 + r (φ m) • u (φ m))ᵀ * (1 + r (φ m) • u (φ m)) =
          1 + r (φ m) • ((u (φ m))ᵀ + u (φ m) + r (φ m) • ((u (φ m))ᵀ * u (φ m))) := by
        simp only [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul,
          Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
          Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul]
        abel
      have hsub : r (φ m) • ((u (φ m))ᵀ + u (φ m) + r (φ m) • ((u (φ m))ᵀ * u (φ m))) = 0 := by
        have h1 : 1 + r (φ m) • ((u (φ m))ᵀ + u (φ m) + r (φ m) • ((u (φ m))ᵀ * u (φ m))) = 1 :=
          hexp.symm.trans horth
        exact add_left_cancel (a := (1 : Matrix (Fin n) (Fin n) ℝ)) (by simpa using h1)
      exact (smul_eq_zero.mp hsub).resolve_left hrm
    have hlim : Tendsto (fun m => (u (φ m))ᵀ + u (φ m) + r (φ m) • ((u (φ m))ᵀ * u (φ m)))
        atTop (𝓝 (Xᵀ + X + (0 : ℝ) • (Xᵀ * X))) := by
      have hT : Tendsto (fun m => (u (φ m))ᵀ) atTop (𝓝 Xᵀ) :=
        continuous_id.matrix_transpose.continuousAt.tendsto.comp hφlim
      have hrφ : Tendsto (fun m => r (φ m)) atTop (𝓝 0) :=
        hrlim.comp hφmono.tendsto_atTop
      exact (hT.add hφlim).add (hrφ.smul (hT.mul hφlim))
    have hzero : Xᵀ + X + (0 : ℝ) • (Xᵀ * X) = 0 :=
      tendsto_nhds_unique hlim (by simp only [hrel]; exact tendsto_const_nhds)
    rw [zero_smul, add_zero] at hzero
    exact eq_neg_of_add_eq_zero_left hzero
  refine ⟨X, hXne, hXskew, ?_⟩
  have hnonneg : ∀ t : ℝ, 0 ≤ t → ∃ h ∈ K, h.1 = NormedSpace.exp (t • X) := by
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0
      exact ⟨1, K.one_mem, by simp [NormedSpace.exp_zero]⟩
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      let k : ℕ → ℕ := fun m => Nat.floor (t / r (φ m)) + 1
      have hrφ : Tendsto (fun m => r (φ m)) atTop (𝓝 0) :=
        hrlim.comp hφmono.tendsto_atTop
      have hdiv_top : Tendsto (fun m => t / r (φ m)) atTop atTop := by
        have hinv : Tendsto (fun m => (r (φ m))⁻¹) atTop atTop :=
          tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            hrφ (Eventually.of_forall fun m => hrpos (φ m)))
        simpa [div_eq_mul_inv] using hinv.const_mul_atTop htpos
      have hk_top : Tendsto k atTop atTop := by
        refine Filter.tendsto_atTop.mpr fun b => ?_
        filter_upwards [hdiv_top.eventually (Filter.eventually_ge_atTop (b : ℝ))] with m hm
        have h1 : b ≤ Nat.floor (t / r (φ m)) := Nat.le_floor hm
        exact le_trans h1 (Nat.le_succ _)
      have hkr_lim : Tendsto (fun m => (k m : ℝ) * r (φ m)) atTop (𝓝 t) := by
        have hlow : ∀ m, t ≤ (k m : ℝ) * r (φ m) := by
          intro m
          have h1 : t / r (φ m) < (k m : ℝ) := by
            simp only [k, Nat.cast_add, Nat.cast_one]
            exact Nat.lt_floor_add_one _
          exact le_of_lt ((div_lt_iff₀ (hrpos (φ m))).mp h1)
        have hhi : ∀ m, (k m : ℝ) * r (φ m) ≤ t + r (φ m) := by
          intro m
          have h1 : (Nat.floor (t / r (φ m)) : ℝ) ≤ t / r (φ m) :=
            Nat.floor_le (div_nonneg ht (le_of_lt (hrpos (φ m))))
          have h2 : (Nat.floor (t / r (φ m)) : ℝ) * r (φ m) ≤ t :=
            (le_div_iff₀ (hrpos (φ m))).mp h1
          simp only [k, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
          linarith
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (by simpa using tendsto_const_nhds.add hrφ) hlow hhi
      have hE : Tendsto (fun m => (k m : ℝ) • ((g (φ m)).1 - 1)) atTop (𝓝 (t • X)) := by
        have heq : (fun m => (k m : ℝ) • ((g (φ m)).1 - 1)) =
            fun m => ((k m : ℝ) * r (φ m)) • u (φ m) := by
          funext m
          simp only [u, smul_smul, mul_assoc, mul_inv_cancel₀ (ne_of_gt (hrpos (φ m))), mul_one]
        rw [heq]
        exact hkr_lim.smul hφlim
      have hpow_lim : Tendsto (fun m => ((g (φ m)) ^ k m).1) atTop (𝓝 (NormedSpace.exp (t • X))) := by
        have heq : (fun m => ((g (φ m)) ^ k m).1) = fun m => (1 + ((g (φ m)).1 - 1)) ^ k m := by
          funext m
          simp only [add_sub_cancel]
          rfl
        rw [heq]
        exact tendsto_one_add_pow_exp hn (t • X) (fun m => (g (φ m)).1 - 1) k hk_top hE
      let target : Matrix.orthogonalGroup (Fin n) ℝ :=
        ⟨NormedSpace.exp (t • X), exp_mem_orth_of_skew (by rw [Matrix.transpose_smul, hXskew, smul_neg])⟩
      have hpow_lim_orth : Tendsto (fun m => (g (φ m)) ^ k m) atTop (𝓝 target) := by
        rw [tendsto_subtype_rng]
        exact hpow_lim
      exact ⟨target, hKclosed.mem_of_tendsto hpow_lim_orth
        (Eventually.of_forall fun m => K.pow_mem (hgK (φ m)) (k m)), rfl⟩
  intro t
  by_cases ht : 0 ≤ t
  · exact hnonneg t ht
  · obtain ⟨h, hhK, hhval⟩ := hnonneg (-t) (by linarith)
    refine ⟨h⁻¹, K.inv_mem hhK, ?_⟩
    rw [orth_inv_val, hhval, ← Matrix.exp_transpose, Matrix.transpose_smul, hXskew,
      smul_neg, neg_smul, neg_neg]

lemma inLieAlg_smul {K : Subgroup (Matrix.orthogonalGroup (Fin n) ℝ)}
    {Y : Matrix (Fin n) (Fin n) ℝ} (hY : InLieAlg K Y) (c : ℝ) :
    InLieAlg K (c • Y) := by
  refine ⟨by rw [Matrix.transpose_smul, hY.1, smul_neg], fun t => ?_⟩
  obtain ⟨g, hgK, hgval⟩ := hY.2 (t * c)
  exact ⟨g, hgK, by rw [hgval, smul_smul]⟩

lemma inLieAlg_conj {K : Subgroup (Matrix.orthogonalGroup (Fin n) ℝ)}
    {Y : Matrix (Fin n) (Fin n) ℝ} (hY : InLieAlg K Y)
    {b : Matrix.orthogonalGroup (Fin n) ℝ} (hb : b ∈ K) :
    InLieAlg K (b.1 * Y * b.1ᵀ) := by
  have hskew : (b.1 * Y * b.1ᵀ)ᵀ = -(b.1 * Y * b.1ᵀ) := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hY.1]
    simp [Matrix.mul_assoc]
  refine ⟨hskew, fun t => ?_⟩
  obtain ⟨g, hgK, hgval⟩ := hY.2 t
  refine ⟨b * g * b⁻¹, K.mul_mem (K.mul_mem hb hgK) (K.inv_mem hb), ?_⟩
  have hunit : IsUnit b.1 :=
    ⟨⟨b.1, b.1ᵀ, orth_val_mul_transpose b, orth_transpose_mul_val b⟩, rfl⟩
  have hinv_eq : b.1⁻¹ = b.1ᵀ := Matrix.inv_eq_right_inv (orth_val_mul_transpose b)
  change b.1 * g.1 * b.1ᵀ = NormedSpace.exp (t • (b.1 * Y * b.1ᵀ))
  rw [hgval, ← hinv_eq, ← Matrix.exp_conj b.1 (t • Y) hunit]
  congr 1
  simp [Matrix.mul_smul, Matrix.smul_mul]

lemma inLieAlg_add (hn : 0 < n) {K : Subgroup (Matrix.orthogonalGroup (Fin n) ℝ)}
    (hKclosed : IsClosed (K : Set (Matrix.orthogonalGroup (Fin n) ℝ)))
    {Y Z : Matrix (Fin n) (Fin n) ℝ} (hY : InLieAlg K Y) (hZ : InLieAlg K Z) :
    InLieAlg K (Y + Z) := by
  have hskew : (Y + Z)ᵀ = -(Y + Z) := by
    rw [Matrix.transpose_add, hY.1, hZ.1, neg_add]
  refine ⟨hskew, fun t => ?_⟩
  let h : ℕ → ℝ := fun m => t / ((m + 1 : ℕ) : ℝ)
  let A_m : ℕ → Matrix (Fin n) (Fin n) ℝ := fun m => NormedSpace.exp (h m • Y)
  let B_m : ℕ → Matrix (Fin n) (Fin n) ℝ := fun m => NormedSpace.exp (h m • Z)
  let E : ℕ → Matrix (Fin n) (Fin n) ℝ := fun m => A_m m * B_m m - 1
  have hlim_E : Tendsto (fun m => ((m + 1 : ℕ) : ℝ) • E m) atTop (𝓝 (t • (Y + Z))) := by
    suffices hdiff : Tendsto (fun m => ‖((m + 1 : ℕ) : ℝ) • E m - t • (Y + Z)‖) atTop (𝓝 0) by
      have h0 := tendsto_zero_iff_norm_tendsto_zero.mpr hdiff
      have hsum : Tendsto (fun m => (((m + 1 : ℕ) : ℝ) • E m - t • (Y + Z)) + t • (Y + Z))
          atTop (𝓝 (0 + t • (Y + Z))) := h0.add tendsto_const_nhds
      simpa [sub_add_cancel] using hsum
    let C : ℝ := (‖Y‖ ^ 2 * Real.exp (|t| * ‖Y‖) + ‖Z‖ ^ 2 * Real.exp (|t| * ‖Z‖) +
      ‖Y‖ * ‖Z‖ + ‖Y‖ * ‖Z‖ ^ 2 * Real.exp (|t| * ‖Z‖) +
      ‖Y‖ ^ 2 * Real.exp (|t| * ‖Y‖) * ‖Z‖ +
      ‖Y‖ ^ 2 * Real.exp (|t| * ‖Y‖) * (‖Z‖ ^ 2 * Real.exp (|t| * ‖Z‖))) *
      (|t| ^ 2 + |t| ^ 3 + |t| ^ 4)
    have hbound : ∀ m : ℕ, ‖((m + 1 : ℕ) : ℝ) • E m - t • (Y + Z)‖ ≤
        (1 / ((m + 1 : ℕ) : ℝ)) * C := by
      intro m
      set mR : ℝ := ((m + 1 : ℕ) : ℝ)
      have hmpos : 0 < mR := Nat.cast_pos.mpr (Nat.succ_pos m)
      have hmge1 : 1 ≤ mR := by
        dsimp only [mR]
        have : (1 : ℕ) ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
        exact_mod_cast this
      have hmh : mR * h m = t := mul_div_cancel₀ t (ne_of_gt hmpos)
      have h_abs : |h m| = |t| / mR := by
        change |t / mR| = |t| / mR
        rw [abs_div, abs_of_pos hmpos]
      have h_le_t : |h m| ≤ |t| := by
        rw [h_abs]
        exact div_le_self (abs_nonneg t) hmge1
      set RY := A_m m - 1 - h m • Y
      set RZ := B_m m - 1 - h m • Z
      have hA_eq : A_m m = 1 + h m • Y + RY := by simp [RY]
      have hB_eq : B_m m = 1 + h m • Z + RZ := by simp [RZ]
      have hRY : ‖RY‖ ≤ |h m| ^ 2 * (‖Y‖ ^ 2 * Real.exp (|t| * ‖Y‖)) := by
        have h1 := norm_exp_sub_one_sub_le hn (h m • Y)
        rw [norm_smul, Real.norm_eq_abs, mul_pow] at h1
        have hexp_le : Real.exp (|h m| * ‖Y‖) ≤ Real.exp (|t| * ‖Y‖) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h_le_t (norm_nonneg Y))
        calc ‖RY‖ ≤ |h m| ^ 2 * ‖Y‖ ^ 2 * Real.exp (|h m| * ‖Y‖) := h1
          _ ≤ |h m| ^ 2 * ‖Y‖ ^ 2 * Real.exp (|t| * ‖Y‖) := by gcongr
          _ = |h m| ^ 2 * (‖Y‖ ^ 2 * Real.exp (|t| * ‖Y‖)) := by ring
      have hRZ : ‖RZ‖ ≤ |h m| ^ 2 * (‖Z‖ ^ 2 * Real.exp (|t| * ‖Z‖)) := by
        have h1 := norm_exp_sub_one_sub_le hn (h m • Z)
        rw [norm_smul, Real.norm_eq_abs, mul_pow] at h1
        have hexp_le : Real.exp (|h m| * ‖Z‖) ≤ Real.exp (|t| * ‖Z‖) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h_le_t (norm_nonneg Z))
        calc ‖RZ‖ ≤ |h m| ^ 2 * ‖Z‖ ^ 2 * Real.exp (|h m| * ‖Z‖) := h1
          _ ≤ |h m| ^ 2 * ‖Z‖ ^ 2 * Real.exp (|t| * ‖Z‖) := by gcongr
          _ = |h m| ^ 2 * (‖Z‖ ^ 2 * Real.exp (|t| * ‖Z‖)) := by ring
      have hE_eq : E m - h m • (Y + Z) =
          RY + RZ + (h m • Y) * (h m • Z) + (h m • Y) * RZ + RY * (h m • Z) + RY * RZ := by
        simp only [E, hA_eq, hB_eq, smul_add, add_mul, mul_add, one_mul, mul_one]
        abel
      have hdiff_eq : mR • E m - t • (Y + Z) = mR • (E m - h m • (Y + Z)) := by
        symm
        rw [smul_sub, smul_smul, hmh]
      rw [hdiff_eq, hE_eq, norm_smul, Real.norm_of_nonneg (le_of_lt hmpos)]
      set cY := ‖Y‖ ^ 2 * Real.exp (|t| * ‖Y‖)
      set cZ := ‖Z‖ ^ 2 * Real.exp (|t| * ‖Z‖)
      have hcY : 0 ≤ cY := by positivity
      have hcZ : 0 ≤ cZ := by positivity
      have hYZ : ‖(h m • Y) * (h m • Z)‖ ≤ |h m| ^ 2 * (‖Y‖ * ‖Z‖) := by
        calc ‖(h m • Y) * (h m • Z)‖ ≤ ‖h m • Y‖ * ‖h m • Z‖ := norm_mul_le _ _
          _ = (|h m| * ‖Y‖) * (|h m| * ‖Z‖) := by simp [norm_smul]
          _ = |h m| ^ 2 * (‖Y‖ * ‖Z‖) := by ring
      have hYRZ : ‖(h m • Y) * RZ‖ ≤ |h m| ^ 3 * (‖Y‖ * cZ) := by
        calc ‖(h m • Y) * RZ‖ ≤ ‖h m • Y‖ * ‖RZ‖ := norm_mul_le _ _
          _ ≤ (|h m| * ‖Y‖) * (|h m| ^ 2 * cZ) := by
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left hRZ (by positivity)
          _ = |h m| ^ 3 * (‖Y‖ * cZ) := by ring
      have hRYZ : ‖RY * (h m • Z)‖ ≤ |h m| ^ 3 * (cY * ‖Z‖) := by
        calc ‖RY * (h m • Z)‖ ≤ ‖RY‖ * ‖h m • Z‖ := norm_mul_le _ _
          _ ≤ (|h m| ^ 2 * cY) * (|h m| * ‖Z‖) := by
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right hRY (by positivity)
          _ = |h m| ^ 3 * (cY * ‖Z‖) := by ring
      have hRYRZ : ‖RY * RZ‖ ≤ |h m| ^ 4 * (cY * cZ) := by
        calc ‖RY * RZ‖ ≤ ‖RY‖ * ‖RZ‖ := norm_mul_le _ _
          _ ≤ (|h m| ^ 2 * cY) * (|h m| ^ 2 * cZ) := mul_le_mul hRY hRZ (norm_nonneg _) (by positivity)
          _ = |h m| ^ 4 * (cY * cZ) := by ring
      have hsum_le : ‖RY + RZ + (h m • Y) * (h m • Z) + (h m • Y) * RZ + RY * (h m • Z) + RY * RZ‖ ≤
          |h m| ^ 2 * (cY + cZ + ‖Y‖ * ‖Z‖) + |h m| ^ 3 * (‖Y‖ * cZ + cY * ‖Z‖) +
          |h m| ^ 4 * (cY * cZ) := by
        have h1 := norm_add_le (RY + RZ + (h m • Y) * (h m • Z) + (h m • Y) * RZ + RY * (h m • Z)) (RY * RZ)
        have h2 := norm_add_le (RY + RZ + (h m • Y) * (h m • Z) + (h m • Y) * RZ) (RY * (h m • Z))
        have h3 := norm_add_le (RY + RZ + (h m • Y) * (h m • Z)) ((h m • Y) * RZ)
        have h4 := norm_add_le (RY + RZ) ((h m • Y) * (h m • Z))
        have h5 := norm_add_le RY RZ
        linarith
      have hm2 : mR * |h m| ^ 2 ≤ (1 / mR) * |t| ^ 2 := by
        rw [h_abs, div_pow]; field_simp [ne_of_gt hmpos]; exact le_refl _
      have hm3 : mR * |h m| ^ 3 ≤ (1 / mR) * |t| ^ 3 := by
        rw [h_abs, div_pow]
        have hle : |t| ^ 3 / mR ^ 2 ≤ |t| ^ 3 / mR := by
          apply div_le_div_of_nonneg_left (by positivity) hmpos
          nlinarith
        calc mR * (|t| ^ 3 / mR ^ 3) = |t| ^ 3 / mR ^ 2 := by field_simp [ne_of_gt hmpos]
          _ ≤ |t| ^ 3 / mR := hle
          _ = (1 / mR) * |t| ^ 3 := by ring
      have hm4 : mR * |h m| ^ 4 ≤ (1 / mR) * |t| ^ 4 := by
        rw [h_abs, div_pow]
        have hle : |t| ^ 4 / mR ^ 3 ≤ |t| ^ 4 / mR := by
          apply div_le_div_of_nonneg_left (by positivity) hmpos
          nlinarith [sq_nonneg mR]
        calc mR * (|t| ^ 4 / mR ^ 4) = |t| ^ 4 / mR ^ 3 := by field_simp [ne_of_gt hmpos]
          _ ≤ |t| ^ 4 / mR := hle
          _ = (1 / mR) * |t| ^ 4 := by ring
      have hCsplit :
          (1 / mR) * |t| ^ 2 * (cY + cZ + ‖Y‖ * ‖Z‖) +
          (1 / mR) * |t| ^ 3 * (‖Y‖ * cZ + cY * ‖Z‖) +
          (1 / mR) * |t| ^ 4 * (cY * cZ) ≤ (1 / mR) * C := by
        set S := cY + cZ + ‖Y‖ * ‖Z‖ + ‖Y‖ * cZ + cY * ‖Z‖ + cY * cZ
        have h1 : cY + cZ + ‖Y‖ * ‖Z‖ ≤ S := by
          have : 0 ≤ ‖Y‖ * cZ := by positivity
          have : 0 ≤ cY * ‖Z‖ := by positivity
          have : 0 ≤ cY * cZ := by positivity
          linarith
        have h2 : ‖Y‖ * cZ + cY * ‖Z‖ ≤ S := by
          have : 0 ≤ cY := hcY; have : 0 ≤ cZ := hcZ
          have : 0 ≤ ‖Y‖ * ‖Z‖ := by positivity
          have : 0 ≤ cY * cZ := by positivity
          linarith
        have h3 : cY * cZ ≤ S := by
          have : 0 ≤ cY := hcY; have : 0 ≤ cZ := hcZ
          have : 0 ≤ ‖Y‖ * ‖Z‖ := by positivity
          have : 0 ≤ ‖Y‖ * cZ := by positivity
          have : 0 ≤ cY * ‖Z‖ := by positivity
          linarith
        have hS_eq : C = S * (|t| ^ 2 + |t| ^ 3 + |t| ^ 4) := by
          dsimp only [C, S, cY, cZ]; ring
        rw [hS_eq]
        have hinv_nn : 0 ≤ 1 / mR := by positivity
        have ht2 : 0 ≤ (1 / mR) * |t| ^ 2 := by positivity
        have ht3 : 0 ≤ (1 / mR) * |t| ^ 3 := by positivity
        have ht4 : 0 ≤ (1 / mR) * |t| ^ 4 := by positivity
        calc (1 / mR) * |t| ^ 2 * (cY + cZ + ‖Y‖ * ‖Z‖) +
              (1 / mR) * |t| ^ 3 * (‖Y‖ * cZ + cY * ‖Z‖) +
              (1 / mR) * |t| ^ 4 * (cY * cZ)
            ≤ (1 / mR) * |t| ^ 2 * S + (1 / mR) * |t| ^ 3 * S + (1 / mR) * |t| ^ 4 * S := by
              gcongr
          _ = (1 / mR) * (S * (|t| ^ 2 + |t| ^ 3 + |t| ^ 4)) := by ring
      calc mR * ‖RY + RZ + (h m • Y) * (h m • Z) + (h m • Y) * RZ + RY * (h m • Z) + RY * RZ‖
          ≤ mR * (|h m| ^ 2 * (cY + cZ + ‖Y‖ * ‖Z‖) + |h m| ^ 3 * (‖Y‖ * cZ + cY * ‖Z‖) +
              |h m| ^ 4 * (cY * cZ)) := mul_le_mul_of_nonneg_left hsum_le (le_of_lt hmpos)
        _ = (mR * |h m| ^ 2) * (cY + cZ + ‖Y‖ * ‖Z‖) + (mR * |h m| ^ 3) * (‖Y‖ * cZ + cY * ‖Z‖) +
            (mR * |h m| ^ 4) * (cY * cZ) := by ring
        _ ≤ (1 / mR) * |t| ^ 2 * (cY + cZ + ‖Y‖ * ‖Z‖) +
            (1 / mR) * |t| ^ 3 * (‖Y‖ * cZ + cY * ‖Z‖) +
            (1 / mR) * |t| ^ 4 * (cY * cZ) := by gcongr
        _ ≤ (1 / mR) * C := hCsplit
    have hrhs : Tendsto (fun m : ℕ => (1 / ((m + 1 : ℕ) : ℝ)) * C) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using h1.mul_const C
    exact squeeze_zero (fun m => norm_nonneg _) hbound hrhs
  have hpow_lim := tendsto_one_add_pow_exp hn (t • (Y + Z)) E (fun m => m + 1)
    (tendsto_add_atTop_nat 1) hlim_E
  choose gY hgYK hgYval using fun m => hY.2 (h m)
  choose gZ hgZK hgZval using fun m => hZ.2 (h m)
  let seq : ℕ → Matrix.orthogonalGroup (Fin n) ℝ := fun m => (gY m * gZ m) ^ (m + 1)
  let target : Matrix.orthogonalGroup (Fin n) ℝ :=
    ⟨NormedSpace.exp (t • (Y + Z)), exp_mem_orth_of_skew (by rw [Matrix.transpose_smul, hskew, smul_neg])⟩
  have hseq_lim : Tendsto seq atTop (𝓝 target) := by
    rw [tendsto_subtype_rng]
    have heq : (fun m => (seq m).1) = fun m => (1 + E m) ^ (m + 1) := by
      funext m
      change ((gY m).1 * (gZ m).1) ^ (m + 1) = (1 + (A_m m * B_m m - 1)) ^ (m + 1)
      rw [hgYval m, hgZval m, add_sub_cancel]
    rw [heq]
    exact hpow_lim
  exact ⟨target, hKclosed.mem_of_tendsto hseq_lim
    (Eventually.of_forall fun m => K.pow_mem (K.mul_mem (hgYK m) (hgZK m)) (m + 1)), rfl⟩

def skewBasis (i j : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun a b => (if a = i ∧ b = j then 1 else 0) - (if a = j ∧ b = i then 1 else 0)

lemma skewBasis_transpose (i j : Fin n) : (skewBasis i j)ᵀ = -skewBasis i j := by
  ext a b
  simp only [Matrix.transpose_apply, Matrix.neg_apply, skewBasis, Matrix.of_apply, and_comm]
  ring

lemma skewBasis_mem_inLieAlg (hn : 0 < n)
    {K : Subgroup (Matrix.orthogonalGroup (Fin n) ℝ)}
    (hKclosed : IsClosed (K : Set (Matrix.orthogonalGroup (Fin n) ℝ)))
    (hB : signedPerms n ⊆ (K : Set (Matrix.orthogonalGroup (Fin n) ℝ)))
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : InLieAlg K X) (hXne : X ≠ 0) :
    ∀ i j : Fin n, i ≠ j → InLieAlg K (skewBasis i j) := by
  have hex : ∃ i₀ j₀ : Fin n, X i₀ j₀ ≠ 0 := by
    by_contra h
    push_neg at h
    exact hXne (Matrix.ext fun i j => h i j)
  obtain ⟨i₀, j₀, hXij⟩ := hex
  have hij₀ : i₀ ≠ j₀ := by
    intro heq
    subst heq
    have hdiag := congr_fun (congr_fun hX.1 i₀) i₀
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at hdiag
    exact hXij (by linarith)
  have hY1 : InLieAlg K (X + (-1 : ℝ) • ((signDiag i₀).1 * X * (signDiag i₀).1ᵀ)) :=
    inLieAlg_add hn hKclosed hX (inLieAlg_smul (inLieAlg_conj hX (hB (signDiag_mem_signedPerms i₀))) (-1))
  set Y1 := X + (-1 : ℝ) • ((signDiag i₀).1 * X * (signDiag i₀).1ᵀ)
  have hY2 : InLieAlg K (Y1 + (-1 : ℝ) • ((signDiag j₀).1 * Y1 * (signDiag j₀).1ᵀ)) :=
    inLieAlg_add hn hKclosed hY1 (inLieAlg_smul (inLieAlg_conj hY1 (hB (signDiag_mem_signedPerms j₀))) (-1))
  set Y2 := Y1 + (-1 : ℝ) • ((signDiag j₀).1 * Y1 * (signDiag j₀).1ᵀ)
  have hsign_conj : ∀ (k : Fin n) (M : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n),
      ((signDiag k).1 * M * (signDiag k).1ᵀ) a b =
      (if a = k then -1 else 1) * M a b * (if b = k then -1 else 1) := by
    intro k M a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, signDiag_apply]
    rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single a]
      · simp
      · intro c _ hca; simp [Ne.symm hca]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro c _ hcb; simp [Ne.symm hcb]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hY2_eq : Y2 = (4 * X i₀ j₀) • skewBasis i₀ j₀ := by
    ext a b
    simp only [Y2, Y1, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hsign_conj,
      skewBasis, Matrix.of_apply]
    have hXji : X j₀ i₀ = -X i₀ j₀ := by
      have h1 := congr_fun (congr_fun hX.1 i₀) j₀
      simp only [Matrix.transpose_apply, Matrix.neg_apply] at h1
      exact h1
    rcases eq_or_ne a i₀ with rfl | hai
    · rcases eq_or_ne b j₀ with rfl | hbj
      · simp only [if_true, hij₀, Ne.symm hij₀, if_false, and_self, and_false]; ring
      · rcases eq_or_ne b a with rfl | hbi
        · simp only [if_true, hij₀, Ne.symm hij₀, if_false, and_false, false_and]; ring
        · simp only [if_true, hij₀, Ne.symm hij₀, hbj, hbi, if_false, and_false, false_and]; ring
    · rcases eq_or_ne a j₀ with rfl | haj
      · rcases eq_or_ne b i₀ with rfl | hbi
        · simp only [if_true, hij₀, Ne.symm hij₀, if_false, and_self, and_false, false_and, hXji]; ring
        · rcases eq_or_ne b a with rfl | hbj
          · simp only [if_true, hij₀, Ne.symm hij₀, if_false, and_false, false_and]; ring
          · simp only [if_true, hij₀, Ne.symm hij₀, hbi, hbj, if_false, and_false, false_and]; ring
      · rcases eq_or_ne b i₀ with rfl | hbi
        · simp only [hai, haj, hij₀, Ne.symm hij₀, if_true, if_false, false_and]; ring
        · rcases eq_or_ne b j₀ with rfl | hbj
          · simp only [hai, haj, hij₀, Ne.symm hij₀, if_true, if_false, false_and]; ring
          · simp only [hai, haj, hbi, hbj, if_false, false_and]; ring
  have hbase : InLieAlg K (skewBasis i₀ j₀) := by
    have hscaled := inLieAlg_smul hY2 (4 * X i₀ j₀)⁻¹
    rw [hY2_eq, smul_smul, inv_mul_cancel₀ (mul_ne_zero (by norm_num) hXij), one_smul] at hscaled
    exact hscaled
  intro i j hij
  have hex_perm : ∃ σ : Equiv.Perm (Fin n), σ i₀ = i ∧ σ j₀ = j := by
    let σ₁ : Equiv.Perm (Fin n) := Equiv.swap i₀ i
    let σ₂ : Equiv.Perm (Fin n) := Equiv.swap (σ₁ j₀) j
    refine ⟨σ₂ * σ₁, ?_, ?_⟩
    · simp only [Equiv.Perm.coe_mul, Function.comp_apply, σ₁, Equiv.swap_apply_left, σ₂]
      have hne1 : i ≠ Equiv.swap i₀ i j₀ := by
        intro h
        have h2 : Equiv.swap i₀ i i₀ = Equiv.swap i₀ i j₀ := by
          rw [Equiv.swap_apply_left]; exact h
        exact hij₀ ((Equiv.swap i₀ i).injective h2)
      exact Equiv.swap_apply_of_ne_of_ne hne1 hij
    · simp only [Equiv.Perm.coe_mul, Function.comp_apply, σ₂, Equiv.swap_apply_left]
  obtain ⟨σ, hσi, hσj⟩ := hex_perm
  have hconj := inLieAlg_conj hbase (hB (permMat_mem_signedPerms σ))
  have hmat_eq : (permMat σ).1 * skewBasis i₀ j₀ * (permMat σ).1ᵀ = skewBasis i j := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, permMat_apply, skewBasis, Matrix.of_apply]
    have hsum1 : ∀ c : Fin n,
        ∑ d : Fin n, (if a = σ d then (1 : ℝ) else 0) *
          ((if d = i₀ ∧ c = j₀ then 1 else 0) - (if d = j₀ ∧ c = i₀ then 1 else 0)) =
        (if a = σ i₀ ∧ c = j₀ then 1 else 0) - (if a = σ j₀ ∧ c = i₀ then 1 else 0) := by
      intro c
      rw [Finset.sum_eq_single (σ⁻¹ a)]
      · rw [perm_apply_inv, if_pos rfl, one_mul]
        have hi : σ⁻¹ a = i₀ ↔ a = σ i₀ := by
          constructor
          · intro h; rw [← h, perm_apply_inv]
          · intro h; rw [h, perm_inv_apply]
        have hj : σ⁻¹ a = j₀ ↔ a = σ j₀ := by
          constructor
          · intro h; rw [← h, perm_apply_inv]
          · intro h; rw [h, perm_inv_apply]
        rw [if_congr (and_congr hi Iff.rfl) rfl rfl, if_congr (and_congr hj Iff.rfl) rfl rfl]
      · intro d _ hd
        have hne : a ≠ σ d := fun h => hd (by rw [h, perm_inv_apply])
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hsum1]
    rw [Finset.sum_eq_single (σ⁻¹ b)]
    · rw [perm_apply_inv, if_pos rfl, mul_one]
      have hi : σ⁻¹ b = i₀ ↔ b = σ i₀ := by
        constructor
        · intro h; rw [← h, perm_apply_inv]
        · intro h; rw [h, perm_inv_apply]
      have hj : σ⁻¹ b = j₀ ↔ b = σ j₀ := by
        constructor
        · intro h; rw [← h, perm_apply_inv]
        · intro h; rw [h, perm_inv_apply]
      rw [if_congr (and_congr Iff.rfl hj) rfl rfl, if_congr (and_congr Iff.rfl hi) rfl rfl, hσi, hσj]
    · intro c _ hc
      have hne : b ≠ σ c := fun h => hc (by rw [h, perm_inv_apply])
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rwa [hmat_eq] at hconj

def givensMat (i j : Fin n) (θ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun a b =>
    if a = i ∧ b = i then Real.cos θ
    else if a = j ∧ b = j then Real.cos θ
    else if a = i ∧ b = j then Real.sin θ
    else if a = j ∧ b = i then -Real.sin θ
    else if a = b then 1 else 0

lemma exp_smul_skewBasis_eq_givensMat {i j : Fin n} (hij : i ≠ j) (θ : ℝ) :
    NormedSpace.exp (θ • skewBasis i j) = givensMat i j θ := by
  let J := skewBasis i j
  let P : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun a b => if (a = i ∧ b = i) ∨ (a = j ∧ b = j) then 1 else 0
  have hJ2 : J * J = -P := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.neg_apply, J, P, skewBasis, Matrix.of_apply]
    have hsum : ∑ k : Fin n,
        ((if a = i ∧ k = j then (1 : ℝ) else 0) - (if a = j ∧ k = i then 1 else 0)) *
        ((if k = i ∧ b = j then 1 else 0) - (if k = j ∧ b = i then 1 else 0)) =
        (if a = i ∧ b = i then (-1 : ℝ) else 0) + (if a = j ∧ b = j then (-1 : ℝ) else 0) := by
      have h1 : ∀ k : Fin n,
          ((if a = i ∧ k = j then (1 : ℝ) else 0) - (if a = j ∧ k = i then 1 else 0)) *
          ((if k = i ∧ b = j then 1 else 0) - (if k = j ∧ b = i then 1 else 0)) =
          (if k = j then (if a = i ∧ b = i then (-1 : ℝ) else 0) else 0) +
          (if k = i then (if a = j ∧ b = j then (-1 : ℝ) else 0) else 0) := by
        intro k
        by_cases hkj : k = j <;> by_cases hki : k = i
        · exfalso; exact hij (hki.symm.trans hkj)
        · by_cases hai : a = i <;> by_cases hbi : b = i <;>
            simp [hkj, hki, hai, hbi, hij, Ne.symm hij]
        · by_cases haj : a = j <;> by_cases hbj : b = j <;>
            simp [hkj, hki, haj, hbj, hij, Ne.symm hij]
        · simp [hkj, hki]
      simp_rw [h1, Finset.sum_add_distrib]
      simp
    rw [hsum]
    by_cases hai : a = i
    · subst hai
      by_cases hbi : b = a
      · subst hbi; simp [hij]
      · by_cases hbj : b = j
        · subst hbj; simp [hij, Ne.symm hij]
        · simp [hij, hbi, hbj]
    · by_cases haj : a = j
      · subst haj
        by_cases hbi : b = i
        · subst hbi; simp [hij, Ne.symm hij]
        · by_cases hbj : b = a
          · subst hbj; simp [Ne.symm hij]
          · simp [Ne.symm hij, hbi, hbj]
      · by_cases hbi : b = i
        · subst hbi; simp [hai, haj]
        · by_cases hbj : b = j
          · subst hbj; simp [hai, haj]
          · simp [hai, haj, hbi, hbj]
  have hPJ : P * J = J := by
    ext a b
    simp only [Matrix.mul_apply, J, P, skewBasis, Matrix.of_apply]
    have h1 : ∀ k : Fin n,
        (if a = i ∧ k = i ∨ a = j ∧ k = j then (1 : ℝ) else 0) *
        ((if k = i ∧ b = j then 1 else 0) - (if k = j ∧ b = i then 1 else 0)) =
        (if k = i then (if a = i ∧ b = j then (1 : ℝ) else 0) else 0) -
        (if k = j then (if a = j ∧ b = i then (1 : ℝ) else 0) else 0) := by
      intro k
      by_cases hki : k = i <;> by_cases hkj : k = j
      · exfalso; exact hij (hki.symm.trans hkj)
      · by_cases hai : a = i <;> by_cases hbj : b = j <;>
          simp [hki, hkj, hai, hbj, hij, Ne.symm hij]
      · by_cases haj : a = j <;> by_cases hbi : b = i <;>
          simp [hki, hkj, haj, hbi, hij, Ne.symm hij]
      · simp [hki, hkj]
    simp_rw [h1, Finset.sum_sub_distrib]
    simp
  have hpow : ∀ k : ℕ,
      J ^ (2 * k + 2) = ((-1 : ℝ) ^ (k + 1)) • P ∧
      J ^ (2 * k + 1) = ((-1 : ℝ) ^ k) • J := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, by simp⟩
      simp [pow_two, hJ2]
    | succ k ih =>
      obtain ⟨heven, hodd⟩ := ih
      have hodd' : J ^ (2 * (k + 1) + 1) = ((-1 : ℝ) ^ (k + 1)) • J := by
        rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by omega, pow_succ, heven, Matrix.smul_mul, hPJ]
      have heven' : J ^ (2 * (k + 1) + 2) = ((-1 : ℝ) ^ (k + 2)) • P := by
        rw [show 2 * (k + 1) + 2 = (2 * (k + 1) + 1) + 1 by omega, pow_succ, hodd',
          Matrix.smul_mul, hJ2, smul_neg, ← neg_one_smul ℝ, smul_smul]
        congr 1; ring
      exact ⟨heven', hodd'⟩
  have hexp_hs : HasSum (fun m : ℕ => (m.factorial : ℝ)⁻¹ • (θ • J) ^ m)
      (NormedSpace.exp (θ • J)) := by
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
    exact (NormedSpace.expSeries_summable' (𝕂 := ℝ) (θ • J)).hasSum
  have hcos_hs : HasSum (fun k : ℕ => (-1 : ℝ) ^ k * θ ^ (2 * k) / ((2 * k).factorial : ℝ))
      (Real.cos θ) := by
    have h := Complex.hasSum_cos (θ : ℂ)
    have hre := Complex.reCLM.hasSum h
    have hfun : (fun k : ℕ => Complex.reCLM ((-1 : ℂ) ^ k * (θ : ℂ) ^ (2 * k) / ((2 * k).factorial : ℂ))) =
        fun k : ℕ => (-1 : ℝ) ^ k * θ ^ (2 * k) / ((2 * k).factorial : ℝ) := by
      funext k
      simp only [Complex.reCLM_apply]
      have : ((-1 : ℂ) ^ k * (θ : ℂ) ^ (2 * k) / ((2 * k).factorial : ℂ)) =
          (((-1 : ℝ) ^ k * θ ^ (2 * k) / ((2 * k).factorial : ℝ) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [this, Complex.ofReal_re]
    have hval : Complex.reCLM (Complex.cos (θ : ℂ)) = Real.cos θ := by
      simp only [Complex.reCLM_apply, ← Complex.ofReal_cos, Complex.ofReal_re]
    rwa [hfun, hval] at hre
  have hsin_hs : HasSum (fun k : ℕ => (-1 : ℝ) ^ k * θ ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ))
      (Real.sin θ) := by
    have h := Complex.hasSum_sin (θ : ℂ)
    have hre := Complex.reCLM.hasSum h
    have hfun : (fun k : ℕ => Complex.reCLM ((-1 : ℂ) ^ k * (θ : ℂ) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℂ))) =
        fun k : ℕ => (-1 : ℝ) ^ k * θ ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) := by
      funext k
      simp only [Complex.reCLM_apply]
      have : ((-1 : ℂ) ^ k * (θ : ℂ) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℂ)) =
          (((-1 : ℝ) ^ k * θ ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [this, Complex.ofReal_re]
    have hval : Complex.reCLM (Complex.sin (θ : ℂ)) = Real.sin θ := by
      simp only [Complex.reCLM_apply, ← Complex.ofReal_sin, Complex.ofReal_re]
    rwa [hfun, hval] at hre
  have hcos_sub_hs : HasSum
      (fun k : ℕ => (-1 : ℝ) ^ (k + 1) * θ ^ (2 * k + 2) / ((2 * k + 2).factorial : ℝ))
      (Real.cos θ - 1) := by
    have hshift := (hasSum_nat_add_iff' 1).mpr hcos_hs
    simpa [Finset.sum_range_one, mul_add] using hshift
  have htarget_eq : givensMat i j θ = 1 + (Real.cos θ - 1) • P + Real.sin θ • J := by
    ext a b
    simp only [givensMat, P, J, skewBasis, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.of_apply, smul_eq_mul]
    by_cases hai : a = i
    · subst hai
      by_cases hbi : b = a
      · subst hbi; simp [hij]
      · by_cases hbj : b = j
        · subst hbj; simp [hij, Ne.symm hij]
        · simp [hij, hbi, hbj]
    · by_cases haj : a = j
      · subst haj
        by_cases hbi : b = i
        · subst hbi; simp [hij, Ne.symm hij]
        · by_cases hbj : b = a
          · subst hbj; simp [Ne.symm hij]
          · simp [Ne.symm hij, hbi, hbj]
      · by_cases hbi : b = i
        · subst hbi; simp [hai, haj]
        · by_cases hbj : b = j
          · subst hbj; simp [hai, haj]
          · simp [hai, haj, hbi, hbj]
  ext a b
  rw [htarget_eq]
  have heval_cont : Continuous (fun M : Matrix (Fin n) (Fin n) ℝ => M a b) :=
    (continuous_apply b).comp (continuous_apply a : Continuous fun M : Fin n → Fin n → ℝ => M a)
  let ev : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
    { toLinearMap :=
        { toFun := fun M => M a b
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      cont := heval_cont }
  have hs_lhs : HasSum (fun m : ℕ => ((m.factorial : ℝ)⁻¹ • (θ • J) ^ m) a b)
      (NormedSpace.exp (θ • J) a b) := ev.hasSum hexp_hs
  have hs_rhs : HasSum (fun m : ℕ => ((m.factorial : ℝ)⁻¹ • (θ • J) ^ m) a b)
      ((1 + (Real.cos θ - 1) • P + Real.sin θ • J) a b) := by
    have hsplit_ev : ∀ m : ℕ, ((m.factorial : ℝ)⁻¹ • (θ • J) ^ m) a b =
        (if m = 0 then (1 : Matrix (Fin n) (Fin n) ℝ) a b else 0) +
        (if Even m ∧ 0 < m then ((-1 : ℝ) ^ (m / 2) * θ ^ m / (m.factorial : ℝ)) * P a b else 0) +
        (if Odd m then ((-1 : ℝ) ^ (m / 2) * θ ^ m / (m.factorial : ℝ)) * J a b else 0) := by
      intro m
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · cases k with
        | zero => simp
        | succ k =>
          have h2k : k + 1 + (k + 1) = 2 * k + 2 := by omega
          have hdiv : (2 * k + 2) / 2 = k + 1 := by omega
          rw [h2k, smul_pow, (hpow k).1, smul_smul, smul_smul]
          have hne0 : 2 * k + 2 ≠ 0 := by omega
          have hev : Even (2 * k + 2) := ⟨k + 1, by omega⟩
          have hnodd : ¬ Odd (2 * k + 2) := by
            rw [Nat.not_odd_iff_even]; exact hev
          simp only [hne0, if_false, zero_add, hev, Nat.succ_pos, and_self, if_true, hdiv,
            hnodd, add_zero, Matrix.smul_apply, smul_eq_mul]
          ring
      · have hdiv : (2 * k + 1) / 2 = k := by omega
        have hne0 : 2 * k + 1 ≠ 0 := by omega
        have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
        have hnev : ¬ Even (2 * k + 1) := by
          rw [Nat.not_even_iff_odd]; exact hodd
        rw [smul_pow, (hpow k).2, smul_smul, smul_smul]
        simp only [hne0, if_false, hnev, false_and, add_zero, zero_add, hodd, if_true, hdiv,
          Matrix.smul_apply, smul_eq_mul]
        ring
    simp_rw [hsplit_ev]
    have hs0 : HasSum (fun m : ℕ => if m = 0 then (1 : Matrix (Fin n) (Fin n) ℝ) a b else 0)
        ((1 : Matrix (Fin n) (Fin n) ℝ) a b) := hasSum_ite_eq 0 _
    have hs_even : HasSum
        (fun m : ℕ => if Even m ∧ 0 < m then ((-1 : ℝ) ^ (m / 2) * θ ^ m / (m.factorial : ℝ)) * P a b else 0)
        ((Real.cos θ - 1) * P a b) := by
      have hmul := hcos_sub_hs.mul_right (P a b)
      have hinj : Function.Injective (fun k : ℕ => 2 * k + 2) := by
        intro x y (h : 2 * x + 2 = 2 * y + 2); omega
      refine (hinj.hasSum_iff ?_).mp ?_
      · intro m hm
        split_ifs with h
        · exfalso
          obtain ⟨⟨r, hr⟩, hpos⟩ := h
          exact hm ⟨r - 1, show 2 * (r - 1) + 2 = m by omega⟩
        · rfl
      · have hfun : (fun k : ℕ =>
            if Even (2 * k + 2) ∧ 0 < 2 * k + 2 then
              ((-1 : ℝ) ^ ((2 * k + 2) / 2) * θ ^ (2 * k + 2) / ((2 * k + 2).factorial : ℝ)) * P a b
            else 0) =
            fun k : ℕ => (-1 : ℝ) ^ (k + 1) * θ ^ (2 * k + 2) / ((2 * k + 2).factorial : ℝ) * P a b := by
          funext k
          have hev : Even (2 * k + 2) := ⟨k + 1, by omega⟩
          have hdiv : (2 * k + 2) / 2 = k + 1 := by omega
          simp [hev, hdiv]
        simpa only [Function.comp_def, hfun] using hmul
    have hs_odd : HasSum
        (fun m : ℕ => if Odd m then ((-1 : ℝ) ^ (m / 2) * θ ^ m / (m.factorial : ℝ)) * J a b else 0)
        (Real.sin θ * J a b) := by
      have hmul := hsin_hs.mul_right (J a b)
      have hinj : Function.Injective (fun k : ℕ => 2 * k + 1) := by
        intro x y (h : 2 * x + 1 = 2 * y + 1); omega
      refine (hinj.hasSum_iff ?_).mp ?_
      · intro m hm
        split_ifs with h
        · exfalso
          obtain ⟨r, rfl⟩ := h
          exact hm ⟨r, rfl⟩
        · rfl
      · have hfun : (fun k : ℕ =>
            if Odd (2 * k + 1) then
              ((-1 : ℝ) ^ ((2 * k + 1) / 2) * θ ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) * J a b
            else 0) =
            fun k : ℕ => (-1 : ℝ) ^ k * θ ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) * J a b := by
          funext k
          have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
          have hdiv : (2 * k + 1) / 2 = k := by omega
          simp [hodd, hdiv]
        simpa only [Function.comp_def, hfun] using hmul
    simpa [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using (hs0.add hs_even).add hs_odd
  exact hs_lhs.unique hs_rhs

lemma exists_cos_sin_of_sq_add_sq {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) :
    ∃ θ : ℝ, Real.cos θ = a ∧ Real.sin θ = b := by
  have ha1 : -1 ≤ a := by nlinarith [sq_nonneg b]
  have ha2 : a ≤ 1 := by nlinarith [sq_nonneg b]
  by_cases hb : 0 ≤ b
  · refine ⟨Real.arccos a, Real.cos_arccos ha1 ha2, ?_⟩
    rw [Real.sin_arccos]
    have hsq : 1 - a ^ 2 = b ^ 2 := by linarith
    rw [hsq, Real.sqrt_sq hb]
  · refine ⟨-Real.arccos a, by rw [Real.cos_neg, Real.cos_arccos ha1 ha2], ?_⟩
    rw [Real.sin_neg, Real.sin_arccos]
    have hsq : 1 - a ^ 2 = b ^ 2 := by linarith
    rw [hsq, Real.sqrt_sq_eq_abs, abs_of_neg (lt_of_not_ge hb), neg_neg]

lemma givens_mulVec_apply {i j : Fin n} (hij : i ≠ j) (θ : ℝ) (M : Matrix (Fin n) (Fin n) ℝ)
    (a c : Fin n) :
    (givensMat i j θ * M) a c =
      if a = i then Real.cos θ * M i c + Real.sin θ * M j c
      else if a = j then -Real.sin θ * M i c + Real.cos θ * M j c
      else M a c := by
  simp only [Matrix.mul_apply, givensMat, Matrix.of_apply]
  by_cases hai : a = i
  · subst hai
    rw [if_pos rfl]
    have h1 : ∀ k : Fin n,
        (if a = a ∧ k = a then Real.cos θ
         else if a = j ∧ k = j then Real.cos θ
         else if a = a ∧ k = j then Real.sin θ
         else if a = j ∧ k = a then -Real.sin θ
         else if a = k then 1 else 0) * M k c =
        (if k = a then Real.cos θ * M k c else 0) + (if k = j then Real.sin θ * M k c else 0) := by
      intro k
      by_cases hka : k = a <;> by_cases hkj : k = j
      · exfalso; exact hij (hka.symm.trans hkj)
      · subst hka; simp [hij]
      · subst hkj; simp [hij, Ne.symm hij]
      · simp [hka, hkj, Ne.symm hka]
    rw [Finset.sum_congr rfl fun k _ => h1 k, Finset.sum_add_distrib]
    simp
  · by_cases haj : a = j
    · subst haj
      rw [if_neg hai, if_pos rfl]
      have h1 : ∀ k : Fin n,
          (if a = i ∧ k = i then Real.cos θ
           else if a = a ∧ k = a then Real.cos θ
           else if a = i ∧ k = a then Real.sin θ
           else if a = a ∧ k = i then -Real.sin θ
           else if a = k then 1 else 0) * M k c =
          (if k = i then -Real.sin θ * M k c else 0) + (if k = a then Real.cos θ * M k c else 0) := by
        intro k
        by_cases hki : k = i <;> by_cases hka : k = a
        · exfalso; exact hai (hka.symm.trans hki)
        · subst hki; simp [hai, Ne.symm hai]
        · subst hka; simp [hai, Ne.symm hai]
        · simp [hki, hka, Ne.symm hka]
      rw [Finset.sum_congr rfl fun k _ => h1 k, Finset.sum_add_distrib]
      simp
    · rw [if_neg hai, if_neg haj]
      rw [Finset.sum_eq_single a]
      · simp [hai, haj]
      · intro k _ hka; simp [hai, haj, Ne.symm hka]
      · intro h; exact absurd (Finset.mem_univ _) h

lemma infinite_eq_top (hn : 3 ≤ n)
    {K : Subgroup (Matrix.orthogonalGroup (Fin n) ℝ)}
    (hKclosed : IsClosed (K : Set (Matrix.orthogonalGroup (Fin n) ℝ)))
    (hB : signedPerms n ⊆ (K : Set (Matrix.orthogonalGroup (Fin n) ℝ)))
    (hinf : (K : Set (Matrix.orthogonalGroup (Fin n) ℝ)).Infinite) :
    K = ⊤ := by
  have hn0 : 0 < n := by omega
  obtain ⟨X, hXne, hXlie⟩ := exists_nonzero_tangent hn0 hKclosed hinf
  have hskew_mem := skewBasis_mem_inLieAlg hn0 hKclosed hB hXlie hXne
  have hgivens_mem : ∀ (i j : Fin n) (hij : i ≠ j) (θ : ℝ),
      ∃ G : Matrix.orthogonalGroup (Fin n) ℝ, G ∈ K ∧ G.1 = givensMat i j θ := by
    intro i j hij θ
    obtain ⟨G, hGK, hGval⟩ := (hskew_mem i j hij).2 θ
    exact ⟨G, hGK, by rw [hGval, exp_smul_skewBasis_eq_givensMat hij θ]⟩
  rw [eq_top_iff]
  intro g _
  have hind : ∀ k : ℕ, k ≤ n →
      ∃ h ∈ K, ∀ (a b : Fin n), b.1 < k → (h * g).1 a b = if a = b then 1 else 0 := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨1, K.one_mem, fun _ b hb => absurd hb (Nat.not_lt_zero _)⟩
    | succ k ih =>
      intro hkn
      obtain ⟨h₀, hh₀K, hh₀⟩ := ih (Nat.le_of_succ_le hkn)
      let kf : Fin n := ⟨k, hkn⟩
      have hinner : ∀ m : ℕ, k + 1 ≤ m → m ≤ n →
          ∃ h ∈ K,
            (∀ (a b : Fin n), b.1 < k → (h * g).1 a b = if a = b then 1 else 0) ∧
            (∀ (a : Fin n), k < a.1 → a.1 < m → (h * g).1 a kf = 0) := by
        intro m hkm
        induction m with
        | zero => omega
        | succ m ihm =>
          intro hmn
          by_cases hmk : m = k
          · subst hmk
            exact ⟨h₀, hh₀K, hh₀, fun a h1 h2 => by omega⟩
          · obtain ⟨h₁, hh₁K, hh₁cols, hh₁zero⟩ := ihm (by omega) (Nat.le_of_succ_le hmn)
            let mf : Fin n := ⟨m, hmn⟩
            have hkm_ne : kf ≠ mf := by
              intro heq; exact hmk (congr_arg Fin.val heq).symm
            set a0 := (h₁ * g).1 kf kf
            set b0 := (h₁ * g).1 mf kf
            by_cases hb0 : b0 = 0
            · refine ⟨h₁, hh₁K, hh₁cols, fun a ha1 ha2 => ?_⟩
              by_cases ham : a.1 = m
              · have ham' : a = mf := Fin.ext ham
                rw [ham']; exact hb0
              · exact hh₁zero a ha1 (by omega)
            · set r := Real.sqrt (a0 ^ 2 + b0 ^ 2)
              have hrpos : 0 < r := Real.sqrt_pos.mpr (by positivity)
              have hsq : (a0 / r) ^ 2 + (b0 / r) ^ 2 = 1 := by
                have hr2 : r ^ 2 = a0 ^ 2 + b0 ^ 2 := Real.sq_sqrt (by positivity)
                field_simp [ne_of_gt hrpos]; linarith [hr2]
              obtain ⟨θ, hcos, hsin⟩ := exists_cos_sin_of_sq_add_sq hsq
              obtain ⟨G, hGK, hGeq⟩ := hgivens_mem kf mf hkm_ne θ
              refine ⟨G * h₁, K.mul_mem hGK hh₁K, ?_, ?_⟩
              · intro a b hb
                rw [mul_assoc]
                change (G.1 * (h₁ * g).1) a b = if a = b then 1 else 0
                rw [hGeq, givens_mulVec_apply hkm_ne]
                have hk_b : kf ≠ b := fun h => by subst h; exact Nat.lt_irrefl _ hb
                have hm_b : mf ≠ b := fun h => by have : m = b.1 := congr_arg Fin.val h; omega
                have hkf0 : (h₁ * g).1 kf b = 0 := by rw [hh₁cols kf b hb, if_neg hk_b]
                have hmf0 : (h₁ * g).1 mf b = 0 := by rw [hh₁cols mf b hb, if_neg hm_b]
                by_cases hak : a = kf
                · subst hak; rw [if_pos rfl, if_neg hk_b, hkf0, hmf0]; ring
                · by_cases ham : a = mf
                  · subst ham; rw [if_neg hak, if_pos rfl, if_neg hm_b, hkf0, hmf0]; ring
                  · rw [if_neg hak, if_neg ham]; exact hh₁cols a b hb
              · intro a ha1 ha2
                rw [mul_assoc]
                change (G.1 * (h₁ * g).1) a kf = 0
                rw [hGeq, givens_mulVec_apply hkm_ne]
                have hak : a ≠ kf := fun h => by subst h; exact Nat.lt_irrefl _ ha1
                rw [if_neg hak]
                by_cases ham : a = mf
                · subst ham
                  rw [if_pos rfl, hcos, hsin]
                  change -(b0 / r) * a0 + (a0 / r) * b0 = 0
                  ring
                · rw [if_neg ham]
                  have ham' : a.1 < m := by
                    have : a.1 ≠ m := fun h => ham (Fin.ext h)
                    omega
                  exact hh₁zero a ha1 ham'
      obtain ⟨h₁, hh₁K, hh₁cols, hh₁zero⟩ := hinner n (by omega) le_rfl
      have hh₁above : ∀ a : Fin n, a.1 < k → (h₁ * g).1 a kf = 0 := by
        intro a hak
        have hne : a ≠ kf := fun h => by subst h; exact Nat.lt_irrefl _ hak
        have horth := congr_fun (congr_fun (orth_transpose_mul_val (h₁ * g)) a) kf
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, if_neg hne] at horth
        have hsum : ∑ c : Fin n, (h₁ * g).1 c a * (h₁ * g).1 c kf = (h₁ * g).1 a kf := by
          rw [Finset.sum_eq_single a]
          · rw [hh₁cols a a hak, if_pos rfl, one_mul]
          · intro c _ hca
            rw [hh₁cols c a hak, if_neg hca, zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
        rwa [hsum] at horth
      have hh₁off : ∀ a : Fin n, a ≠ kf → (h₁ * g).1 a kf = 0 := by
        intro a hak
        rcases lt_trichotomy a.1 k with hlt | heq | hgt
        · exact hh₁above a hlt
        · exact absurd (Fin.ext heq) hak
        · exact hh₁zero a hgt a.2
      have hdiag_sq : ((h₁ * g).1 kf kf) ^ 2 = 1 := by
        have hsum := congr_fun (congr_fun (orth_transpose_mul_val (h₁ * g)) kf) kf
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at hsum
        rw [Finset.sum_eq_single kf] at hsum
        · simpa [sq] using hsum
        · intro a _ ha; rw [hh₁off a ha, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      rcases sq_eq_one_iff.mp hdiag_sq with hpos | hneg
      · refine ⟨h₁, hh₁K, fun a b hb => ?_⟩
        by_cases hbk : b.1 < k
        · exact hh₁cols a b hbk
        · have hbeq : b = kf := Fin.ext (by dsimp only [kf]; omega)
          subst hbeq
          by_cases ha : a = kf
          · subst ha; simp [hpos]
          · simp [ha, hh₁off a ha]
      · refine ⟨signDiag kf * h₁, K.mul_mem (hB (signDiag_mem_signedPerms kf)) hh₁K, fun a b hb => ?_⟩
        rw [mul_assoc]
        change ((signDiag kf).1 * (h₁ * g).1) a b = if a = b then 1 else 0
        have hsmul : ((signDiag kf).1 * (h₁ * g).1) a b =
            if a = kf then -(h₁ * g).1 a b else (h₁ * g).1 a b := by
          simp only [Matrix.mul_apply, signDiag_apply]
          rw [Finset.sum_eq_single a]
          · by_cases ha : a = kf <;> simp [ha]
          · intro c _ hca; simp [Ne.symm hca]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsmul]
        by_cases hbk : b.1 < k
        · by_cases ha : a = kf
          · subst ha
            have hne : kf ≠ b := fun h => by subst h; exact Nat.lt_irrefl _ hbk
            rw [if_pos rfl, hh₁cols kf b hbk, if_neg hne, neg_zero]
          · rw [if_neg ha]; exact hh₁cols a b hbk
        · have hbeq : b = kf := Fin.ext (by dsimp only [kf]; omega)
          subst hbeq
          by_cases ha : a = kf
          · subst ha; simp [hneg]
          · simp [ha, hh₁off a ha]
  obtain ⟨h, hhK, hh⟩ := hind n le_rfl
  have hhg : h * g = 1 := by
    apply Subtype.ext
    ext a b
    simpa [Matrix.one_apply] using hh a b b.2
  have hg_eq : g = h⁻¹ := by
    calc g = h⁻¹ * (h * g) := by rw [← mul_assoc, inv_mul_cancel, one_mul]
      _ = h⁻¹ * 1 := by rw [hhg]
      _ = h⁻¹ := mul_one _
  rw [hg_eq]
  exact K.inv_mem hhK

end InfiniteCase

/-! ### Section 4A: Finite subgroup root system, simple roots, and dihedral angles -/

section FiniteRoots

variable {n : ℕ}

def rootSet (K : Subgroup (Matrix.orthogonalGroup (Fin n) ℝ)) : Set (Fin n → ℝ) :=
  {u | ∃ hu : normSq u = 1, reflOrth u hu ∈ K}

lemma rootSet_normSq {K : Subgroup (Matrix.orthogonalGroup (Fin n) ℝ)}
    {u : Fin n → ℝ} (hu : u ∈ rootSet K) : normSq u = 1 :=
  hu.1

lemma rootSet_neg_mem {K : Subgroup (Matrix.orthogonalGroup (Fin n) ℝ)}
    {u : Fin n → ℝ} (hu : u ∈ rootSet K) : -u ∈ rootSet K := by
  obtain ⟨h1, h2⟩ := hu
  refine ⟨by rwa [normSq_neg], ?_⟩
  rw [reflOrth_neg]
  exact h2

lemma rootSet_mulVec_mem {K : Subgroup (Matrix.orthogonalGroup (Fin n) ℝ)}
    {g : Matrix.orthogonalGroup (Fin n) ℝ} (hg : g ∈ K)
    {u : Fin n → ℝ} (hu : u ∈ rootSet K) : g.1.mulVec u ∈ rootSet K := by
  obtain ⟨h1, h2⟩ := hu
  refine ⟨by rwa [normSq_mulVec_orth], ?_⟩
  rw [← reflOrth_conj g h1]
  exact K.mul_mem (K.mul_mem hg h2) (K.inv_mem hg)

lemma rootSet_refl_mem {K : Subgroup (Matrix.orthogonalGroup (Fin n) ℝ)}
    {u v : Fin n → ℝ} (hu : u ∈ rootSet K) (hv : v ∈ rootSet K) :
    (reflMat u).mulVec v ∈ rootSet K :=
  rootSet_mulVec_mem hu.2 hv

lemma rootSet_finite {K : Subgroup (Matrix.orthogonalGroup (Fin n) ℝ)}
    (hfin : (K : Set (Matrix.orthogonalGroup (Fin n) ℝ)).Finite) :
    (rootSet K).Finite := by
  have hsub : rootSet K ⊆ ⋃ g ∈ (K : Set (Matrix.orthogonalGroup (Fin n) ℝ)),
      {u : Fin n → ℝ | ∃ hu : normSq u = 1, reflOrth u hu = g} := by
    rintro u ⟨hu, hg⟩
    exact Set.mem_biUnion hg ⟨hu, rfl⟩
  refine (hfin.biUnion fun g _ => ?_).subset hsub
  by_cases hne : ∃ u₀ : Fin n → ℝ, ∃ hu₀ : normSq u₀ = 1, reflOrth u₀ hu₀ = g
  · obtain ⟨u₀, hu₀, rfl⟩ := hne
    have hpair : {u : Fin n → ℝ | ∃ hu : normSq u = 1, reflOrth u hu = reflOrth u₀ hu₀} ⊆
        ({u₀, -u₀} : Set (Fin n → ℝ)) := by
      rintro u ⟨hu, heq⟩
      have hm : reflMat u = reflMat u₀ := congr_arg Subtype.val heq
      rcases (reflMat_eq_iff hu hu₀).mp hm with rfl | rfl
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
    exact ((Set.finite_singleton (-u₀)).insert u₀).subset hpair
  · push_neg at hne
    have hemp : {u : Fin n → ℝ | ∃ hu : normSq u = 1, reflOrth u hu = g} = ∅ := by
      ext u; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hu, heq⟩; exact hne u hu heq
    rw [hemp]
    exact Set.finite_empty

def twoRoot (i j : Fin n) (s₁ s₂ : Bool) : Fin n → ℝ :=
  (1 / Real.sqrt 2) • ((if s₁ then (1 : ℝ) else -1) • stdBasis i +
    (if s₂ then (1 : ℝ) else -1) • stdBasis j)

lemma twoRoot_apply (i j : Fin n) (s₁ s₂ : Bool) (r : Fin n) :
    twoRoot i j s₁ s₂ r =
      (1 / Real.sqrt 2) * ((if s₁ then (1 : ℝ) else -1) * (if r = i then 1 else 0) +
        (if s₂ then (1 : ℝ) else -1) * (if r = j then 1 else 0)) := by
  simp only [twoRoot, Pi.smul_apply, Pi.add_apply, smul_eq_mul, stdBasis]

lemma normSq_twoRoot {i j : Fin n} (hij : i ≠ j) (s₁ s₂ : Bool) :
    normSq (twoRoot i j s₁ s₂) = 1 := by
  unfold twoRoot
  rw [normSq_smul, normSq_add, normSq_smul, normSq_smul, normSq_stdBasis, normSq_stdBasis,
    dot_smul_left, dot_smul_right, dot_stdBasis_stdBasis, if_neg hij]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [div_pow, one_pow, hsq]
  cases s₁ <;> cases s₂ <;> norm_num

def ΦB (n : ℕ) : Set (Fin n → ℝ) :=
  {u | (∃ i : Fin n, u = stdBasis i ∨ u = -stdBasis i) ∨
       (∃ i j : Fin n, i ≠ j ∧ ∃ s₁ s₂ : Bool, u = twoRoot i j s₁ s₂)}

lemma ΦB_subset_rootSet {K : Subgroup (Matrix.orthogonalGroup (Fin n) ℝ)}
    (hB : signedPerms n ⊆ (K : Set (Matrix.orthogonalGroup (Fin n) ℝ))) :
    ΦB n ⊆ rootSet K := by
  rintro u (⟨i, rfl | rfl⟩ | ⟨i, j, hij, s₁, s₂, rfl⟩)
  · exact ⟨normSq_stdBasis i, hB (signDiag_mem_signedPerms i)⟩
  · exact rootSet_neg_mem ⟨normSq_stdBasis i, hB (signDiag_mem_signedPerms i)⟩
  · have hswap : swapUnit i j ∈ rootSet K :=
      ⟨normSq_swapUnit hij, hB (swapMat_mem_signedPerms hij)⟩
    let ε : Fin n → Bool := fun k => if k = i then s₁ else if k = j then !s₂ else true
    have hb : signedPermMat 1 ε ∈ K := hB (signedPermMat_mem_signedPerms 1 ε)
    have heq : (signedPermMat 1 ε).1.mulVec (swapUnit i j) = twoRoot i j s₁ s₂ := by
      funext k
      rw [signedPermMat_mulVec]
      simp only [inv_one, Equiv.Perm.coe_one, ε, swapUnit, twoRoot,
        Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul, stdBasis]
      by_cases hki : k = i
      · subst hki; simp [hij]
      · by_cases hkj : k = j
        · subst hkj; cases s₂ <;> simp [hki]
        · simp [hki, hkj]
    rw [← heq]
    exact rootSet_mulVec_mem hb hswap

lemma reflOrth_mem_signedPerms_imp_mem_ΦB {u : Fin n → ℝ} (hu : normSq u = 1)
    (hmem : reflOrth u hu ∈ signedPerms n) : u ∈ ΦB n := by
  have hsq_mem : ∀ i : Fin n, (u i) ^ 2 = 0 ∨ (u i) ^ 2 = 1 / 2 ∨ (u i) ^ 2 = 1 := by
    intro i
    have hdiag := hmem i i
    rw [reflOrth_val, reflMat_apply, if_pos rfl] at hdiag
    rcases hdiag with h0 | h1 | hm1
    · right; left; nlinarith
    · left; nlinarith
    · right; right; nlinarith
  have hsum : ∑ i : Fin n, (u i) ^ 2 = 1 := by
    simpa [normSq, dot, sq] using hu
  by_cases h1 : ∃ i : Fin n, (u i) ^ 2 = 1
  · obtain ⟨i, hi⟩ := h1
    left
    have hzero : ∀ j : Fin n, j ≠ i → u j = 0 := by
      intro j hji
      have hle : (u i) ^ 2 + (u j) ^ 2 ≤ ∑ k : Fin n, (u k) ^ 2 := by
        have hpair : ({i, j} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
        have hsum_pair := Finset.sum_le_sum_of_subset_of_nonneg hpair
          (fun k _ _ => sq_nonneg (u k))
        rwa [Finset.sum_pair (Ne.symm hji)] at hsum_pair
      have hj0 : (u j) ^ 2 = 0 := by nlinarith [sq_nonneg (u j)]
      exact sq_eq_zero_iff.mp hj0
    rcases sq_eq_one_iff.mp hi with hpos | hneg
    · refine ⟨i, Or.inl ?_⟩
      funext k
      by_cases hk : k = i
      · subst hk; simp [stdBasis, hpos]
      · simp [stdBasis, hk, hzero k hk]
    · refine ⟨i, Or.inr ?_⟩
      funext k
      by_cases hk : k = i
      · subst hk; simp [stdBasis, hneg]
      · simp [stdBasis, hk, hzero k hk]
  · push_neg at h1
    have hhalf : ∀ i : Fin n, (u i) ^ 2 = if u i ≠ 0 then (1 : ℝ) / 2 else 0 := by
      intro i
      rcases hsq_mem i with h0 | hh | h1'
      · have : u i = 0 := sq_eq_zero_iff.mp h0
        simp [this]
      · have hne : u i ≠ 0 := by intro h; rw [h] at hh; norm_num at hh
        simp [hne, hh]
      · exact absurd h1' (h1 i)
    have hcard : (Finset.univ.filter fun i : Fin n => u i ≠ 0).card = 2 := by
      have hc : ((Finset.univ.filter fun i : Fin n => u i ≠ 0).card : ℝ) * ((1 : ℝ) / 2) = 1 := by
        rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
        simp_rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
        have hcongr : ∑ i : Fin n, (if u i ≠ 0 then (1 : ℝ) else 0) * ((1 : ℝ) / 2) =
            ∑ i : Fin n, (u i) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hhalf i]
          split_ifs <;> ring
        rw [hcongr, hsum]
      have hc2 : ((Finset.univ.filter fun i : Fin n => u i ≠ 0).card : ℝ) = 2 := by linarith
      exact_mod_cast hc2
    obtain ⟨i, j, hij, hfilt⟩ := Finset.card_eq_two.mp hcard
    have hi_mem : i ∈ Finset.univ.filter fun k : Fin n => u k ≠ 0 := by rw [hfilt]; simp
    have hj_mem : j ∈ Finset.univ.filter fun k : Fin n => u k ≠ 0 := by rw [hfilt]; simp
    have hi_ne : u i ≠ 0 := (Finset.mem_filter.mp hi_mem).2
    have hj_ne : u j ≠ 0 := (Finset.mem_filter.mp hj_mem).2
    have hi_sq : (u i) ^ 2 = 1 / 2 := by rw [hhalf i, if_pos hi_ne]
    have hj_sq : (u j) ^ 2 = 1 / 2 := by rw [hhalf j, if_pos hj_ne]
    have hval_pm : ∀ x : ℝ, x ^ 2 = 1 / 2 → ∃ s : Bool, x = (if s then (1 : ℝ) else -1) / Real.sqrt 2 := by
      intro x hx
      have hsq2 : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
        rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
      have hdiff : (x - 1 / Real.sqrt 2) * (x + 1 / Real.sqrt 2) = 0 := by linarith
      rcases mul_eq_zero.mp hdiff with hm | hp
      · exact ⟨true, by rw [if_pos rfl]; linarith⟩
      · exact ⟨false, by simp only [Bool.false_eq_true, ↓reduceIte, neg_div]; linarith⟩
    right
    obtain ⟨s₁, hi_v⟩ := hval_pm (u i) hi_sq
    obtain ⟨s₂, hj_v⟩ := hval_pm (u j) hj_sq
    refine ⟨i, j, hij, s₁, s₂, ?_⟩
    funext k
    simp only [twoRoot, Pi.smul_apply, Pi.add_apply, smul_eq_mul, stdBasis]
    by_cases hki : k = i
    · subst hki
      rw [if_pos rfl, if_neg hij, mul_one, mul_zero, add_zero, hi_v]
      cases s₁ <;> simp [div_eq_mul_inv, mul_comm]
    · by_cases hkj : k = j
      · subst hkj
        rw [if_neg hki, if_pos rfl, mul_zero, zero_add, mul_one, hj_v]
        cases s₂ <;> simp [div_eq_mul_inv, mul_comm]
      · have hk0 : u k = 0 := by
          by_contra hknz
          have hkm : k ∈ ({i, j} : Finset (Fin n)) := by
            rw [← hfilt]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hknz⟩
          simp [hki, hkj] at hkm
        simp [hki, hkj, hk0]

lemma eq_signedPerms_of_rootSet_eq_ΦB (hn : 3 ≤ n)
    {K : Subgroup (Matrix.orthogonalGroup (Fin n) ℝ)}
    (hfin : (K : Set (Matrix.orthogonalGroup (Fin n) ℝ)).Finite)
    (hB : signedPerms n ⊆ (K : Set (Matrix.orthogonalGroup (Fin n) ℝ)))
    (hΦeq : rootSet K = ΦB n) :
    (K : Set (Matrix.orthogonalGroup (Fin n) ℝ)) = signedPerms n := by
  apply Set.Subset.antisymm _ hB
  intro g hg
  have hcol_type1 : ∀ k : Fin n, ∃ i : Fin n,
      g.1.mulVec (stdBasis k) = stdBasis i ∨ g.1.mulVec (stdBasis k) = -stdBasis i := by
    intro k
    have hv_mem : g.1.mulVec (stdBasis k) ∈ ΦB n := by
      rw [← hΦeq]
      exact rootSet_mulVec_mem hg (ΦB_subset_rootSet hB (Or.inl ⟨k, Or.inl rfl⟩))
    rcases hv_mem with h1 | ⟨i, j, hij, s₁, s₂, hv_eq⟩
    · exact h1
    · exfalso
      let f0 : Fin n := ⟨0, by omega⟩
      let f1 : Fin n := ⟨1, by omega⟩
      let f2 : Fin n := ⟨2, by omega⟩
      have hf01 : f0 ≠ f1 := by intro h; have := congr_arg Fin.val h; dsimp [f0, f1] at this; omega
      have hf02 : f0 ≠ f2 := by intro h; have := congr_arg Fin.val h; dsimp [f0, f2] at this; omega
      have hf12 : f1 ≠ f2 := by intro h; have := congr_arg Fin.val h; dsimp [f1, f2] at this; omega
      -- Build a signed permutation b mapping twoRoot i j s₁ s₂ to twoRoot f0 f1 true true
      have hex_perm : ∃ σ : Equiv.Perm (Fin n), σ i = f0 ∧ σ j = f1 := by
        let σ₁ : Equiv.Perm (Fin n) := Equiv.swap i f0
        let σ₂ : Equiv.Perm (Fin n) := Equiv.swap (σ₁ j) f1
        refine ⟨σ₂ * σ₁, ?_, ?_⟩
        · simp only [Equiv.Perm.coe_mul, Function.comp_apply, σ₁, Equiv.swap_apply_left, σ₂]
          have hne1 : f0 ≠ Equiv.swap i f0 j := by
            intro h
            have h2 : Equiv.swap i f0 i = Equiv.swap i f0 j := by
              rw [Equiv.swap_apply_left]; exact h
            exact hij ((Equiv.swap i f0).injective h2)
          exact Equiv.swap_apply_of_ne_of_ne hne1 hf01
        · simp only [Equiv.Perm.coe_mul, Function.comp_apply, σ₂, Equiv.swap_apply_left]
      obtain ⟨σ, hσi, hσj⟩ := hex_perm
      let ε : Fin n → Bool := fun r => if r = i then s₁ else if r = j then s₂ else true
      let b : Matrix.orthogonalGroup (Fin n) ℝ := signedPermMat σ ε
      have hbK : b ∈ K := hB (signedPermMat_mem_signedPerms σ ε)
      let τ : Equiv.Perm (Fin n) := Equiv.swap f0 k
      let h : Matrix.orthogonalGroup (Fin n) ℝ := b * g * permMat τ
      have hhK : h ∈ K := K.mul_mem (K.mul_mem hbK hg) (hB (permMat_mem_signedPerms τ))
      have hh_e0 : h.1.mulVec (stdBasis f0) = twoRoot f0 f1 true true := by
        have hτ : (permMat τ).1.mulVec (stdBasis f0) = stdBasis k := by
          funext r
          rw [permMat, signedPermMat_mulVec]
          simp only [ite_true, one_mul, stdBasis, τ]
          have hiff : (Equiv.swap f0 k)⁻¹ r = f0 ↔ r = k := by
            constructor
            · intro hr
              have := congr_arg (Equiv.swap f0 k) hr
              rw [perm_apply_inv, Equiv.swap_apply_left] at this
              exact this
            · intro hr
              rw [hr]
              have : (Equiv.swap f0 k)⁻¹ (Equiv.swap f0 k f0) = f0 := perm_inv_apply _ _
              simpa [Equiv.swap_apply_left] using this
          by_cases hr : r = k
          · rw [if_pos (hiff.mpr hr), if_pos hr]
          · rw [if_neg (mt hiff.mp hr), if_neg hr]
        have hstep : h.1.mulVec (stdBasis f0) = b.1.mulVec (twoRoot i j s₁ s₂) := by
          change (b.1 * g.1 * (permMat τ).1).mulVec (stdBasis f0) = _
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hτ, hv_eq]
        rw [hstep]
        funext r
        rw [signedPermMat_mulVec]
        simp only [twoRoot_apply]
        by_cases hrf0 : r = f0
        · subst hrf0
          have hinv : σ⁻¹ f0 = i := by rw [← hσi, perm_inv_apply]
          rw [hinv]
          have hε : ε i = s₁ := by simp [ε]
          rw [hε]
          cases s₁ <;> simp [hij, hf01]
        · by_cases hrf1 : r = f1
          · subst hrf1
            have hinv : σ⁻¹ f1 = j := by rw [← hσj, perm_inv_apply]
            rw [hinv]
            have hε : ε j = s₂ := by simp [ε, Ne.symm hij]
            rw [hε]
            cases s₂ <;> simp [Ne.symm hij, hrf0]
          · have hinv_i : σ⁻¹ r ≠ i := fun hr => hrf0 (by rw [← hσi, ← hr, perm_apply_inv])
            have hinv_j : σ⁻¹ r ≠ j := fun hr => hrf1 (by rw [← hσj, ← hr, perm_apply_inv])
            have hε : ε (σ⁻¹ r) = true := by simp only [ε, if_neg hinv_i, if_neg hinv_j]
            rw [hε, if_neg hinv_i, if_neg hinv_j, if_neg hrf0, if_neg hrf1]
            ring
      -- Count orthogonal roots to stdBasis f0 vs twoRoot f0 f1 true true inside Φfin
      classical
      let Φfin : Finset (Fin n → ℝ) := (rootSet_finite hfin).toFinset
      have hmem_Φ : ∀ w, w ∈ Φfin ↔ w ∈ ΦB n := fun w => by
        rw [Set.Finite.mem_toFinset, hΦeq]
      let A := Φfin.filter (fun w => dot (stdBasis f0) w = 0)
      let B := Φfin.filter (fun w => dot (twoRoot f0 f1 true true) w = 0)
      have hcard_eq : A.card = B.card := by
        refine Finset.card_bij (fun w _ => h.1.mulVec w) ?_ ?_ ?_
        · intro w hw
          obtain ⟨hwΦ, hwdot⟩ := Finset.mem_filter.mp hw
          refine Finset.mem_filter.mpr ⟨?_, ?_⟩
          · rw [Set.Finite.mem_toFinset]
            exact rootSet_mulVec_mem hhK ((Set.Finite.mem_toFinset _).mp hwΦ)
          · rw [← hh_e0, dot_mulVec_orth, hwdot]
        · intro w₁ _ w₂ _ heq
          have := congr_arg (h.1ᵀ.mulVec) heq
          rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, orth_transpose_mul_val,
            Matrix.one_mulVec, Matrix.one_mulVec] at this
        · intro w hw
          obtain ⟨hwΦ, hwdot⟩ := Finset.mem_filter.mp hw
          refine ⟨h⁻¹.1.mulVec w, Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
          · rw [Set.Finite.mem_toFinset]
            exact rootSet_mulVec_mem (K.inv_mem hhK) ((Set.Finite.mem_toFinset _).mp hwΦ)
          · have h1 := dot_mulVec_orth h (stdBasis f0) (h⁻¹.1.mulVec w)
            rw [hh_e0, orth_inv_val, Matrix.mulVec_mulVec, orth_val_mul_transpose,
              Matrix.one_mulVec] at h1
            rw [orth_inv_val, ← h1, hwdot]
          · rw [orth_inv_val, Matrix.mulVec_mulVec, orth_val_mul_transpose, Matrix.one_mulVec]
      let B1 := Φfin.filter (fun w => w f0 = 0 ∧ w f1 = 0)
      have hB_le : B.card ≤ B1.card + 2 := by
        have hsub : B ⊆ B1 ∪ {twoRoot f0 f1 true false, twoRoot f0 f1 false true} := by
          intro w hw
          obtain ⟨hwΦ, hwdot⟩ := Finset.mem_filter.mp hw
          have hsum0 : w f0 + w f1 = 0 := by
            have hd : dot (twoRoot f0 f1 true true) w = (1 / Real.sqrt 2) * (w f0 + w f1) := by
              simp only [twoRoot, dot_smul_left, dot_add_left, ite_true, one_smul, dot_stdBasis_left]
            rw [hd] at hwdot
            exact (mul_eq_zero.mp hwdot).resolve_left
              (one_div_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num)))
          have h2ne : (1 : ℝ) / Real.sqrt 2 ≠ 0 :=
            one_div_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num))
          rcases (hmem_Φ w).mp hwΦ with ⟨a, rfl | rfl⟩ | ⟨a, b', hab, t₁, t₂, rfl⟩
          · have ha0 : a ≠ f0 := by
              intro h; subst h; simp [stdBasis, Ne.symm hf01] at hsum0
            have ha1 : a ≠ f1 := by
              intro h; subst h; simp [stdBasis, hf01] at hsum0
            exact Finset.mem_union_left _ (Finset.mem_filter.mpr
              ⟨hwΦ, by simp [stdBasis, Ne.symm ha0, Ne.symm ha1]⟩)
          · have ha0 : a ≠ f0 := by
              intro h; subst h; simp [stdBasis, Ne.symm hf01] at hsum0
            have ha1 : a ≠ f1 := by
              intro h; subst h; simp [stdBasis, hf01] at hsum0
            exact Finset.mem_union_left _ (Finset.mem_filter.mpr
              ⟨hwΦ, by simp [stdBasis, Ne.symm ha0, Ne.symm ha1]⟩)
          · by_cases ha0 : a = f0
            · subst ha0
              by_cases hb1 : b' = f1
              · subst hb1
                have hne_t : t₁ ≠ t₂ := by
                  intro heq; subst heq
                  simp only [twoRoot_apply, if_pos rfl, if_neg hf01, if_neg (Ne.symm hf01)] at hsum0
                  cases t₁ <;> simp [h2ne] at hsum0 <;> norm_num at hsum0
                refine Finset.mem_union_right _ ?_
                cases t₁ <;> cases t₂
                · exact absurd rfl hne_t
                · simp
                · simp
                · exact absurd rfl hne_t
              · exfalso
                simp only [twoRoot_apply, if_pos rfl, if_neg hab, if_neg (Ne.symm hf01),
                  if_neg (Ne.symm hb1), mul_one, mul_zero, add_zero, zero_add] at hsum0
                cases t₁ <;> simp [h2ne] at hsum0
            · by_cases ha1 : a = f1
              · subst ha1
                by_cases hb0 : b' = f0
                · subst hb0
                  have hne_t : t₁ ≠ t₂ := by
                    intro heq; subst heq
                    simp only [twoRoot_apply, if_pos rfl, if_neg hf01, if_neg (Ne.symm hf01)] at hsum0
                    cases t₁ <;> simp [h2ne] at hsum0 <;> norm_num at hsum0
                  refine Finset.mem_union_right _ ?_
                  cases t₁ <;> cases t₂
                  · exact absurd rfl hne_t
                  · simp only [Finset.mem_insert, Finset.mem_singleton]
                    left
                    funext r; simp only [twoRoot_apply]
                    by_cases hr0 : r = f0 <;> by_cases hr1 : r = f1 <;> simp [hr0, hr1] <;> ring
                  · simp only [Finset.mem_insert, Finset.mem_singleton]
                    right
                    funext r; simp only [twoRoot_apply]
                    by_cases hr0 : r = f0 <;> by_cases hr1 : r = f1 <;> simp [hr0, hr1] <;> ring
                  · exact absurd rfl hne_t
                · exfalso
                  simp only [twoRoot_apply, if_pos rfl, if_neg hf01, if_neg (Ne.symm hb0),
                    if_neg hab, mul_one, mul_zero, add_zero, zero_add] at hsum0
                  cases t₁ <;> simp [h2ne] at hsum0
              · by_cases hb0 : b' = f0
                · subst hb0
                  exfalso
                  simp only [twoRoot_apply, if_pos rfl, if_neg (Ne.symm ha0), if_neg (Ne.symm ha1),
                    if_neg (Ne.symm hf01), mul_one, mul_zero, add_zero, zero_add] at hsum0
                  cases t₂ <;> simp [h2ne] at hsum0
                · by_cases hb1 : b' = f1
                  · subst hb1
                    exfalso
                    simp only [twoRoot_apply, if_pos rfl, if_neg (Ne.symm ha0), if_neg (Ne.symm ha1),
                      if_neg hf01, mul_one, mul_zero, add_zero, zero_add] at hsum0
                    cases t₂ <;> simp [h2ne] at hsum0
                  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
                      ⟨hwΦ, by simp only [twoRoot_apply, if_neg (Ne.symm ha0), if_neg (Ne.symm ha1),
                        if_neg (Ne.symm hb0), if_neg (Ne.symm hb1), mul_zero, add_zero, and_self]⟩)
        calc B.card ≤ (B1 ∪ {twoRoot f0 f1 true false, twoRoot f0 f1 false true}).card :=
              Finset.card_le_card hsub
          _ ≤ B1.card + ({twoRoot f0 f1 true false, twoRoot f0 f1 false true} : Finset _).card :=
              Finset.card_union_le _ _
          _ ≤ B1.card + 2 := Nat.add_le_add_left (Finset.card_le_two) _
      let w1 : Fin n → ℝ := stdBasis f1
      let w2 : Fin n → ℝ := -stdBasis f1
      let w3 : Fin n → ℝ := twoRoot f1 f2 true true
      have hA_ge : B1.card + 3 ≤ A.card := by
        have hsub : B1 ∪ {w1, w2, w3} ⊆ A := by
          intro w hw
          rcases Finset.mem_union.mp hw with hwB1 | hw3
          · obtain ⟨hwΦ, hw0, _⟩ := Finset.mem_filter.mp hwB1
            exact Finset.mem_filter.mpr ⟨hwΦ, by rw [dot_stdBasis_left, hw0]⟩
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hw3
            rcases hw3 with rfl | rfl | rfl
            · exact Finset.mem_filter.mpr
                ⟨(hmem_Φ w1).mpr (Or.inl ⟨f1, Or.inl rfl⟩), by simp [w1, dot_stdBasis_left, stdBasis, hf01]⟩
            · exact Finset.mem_filter.mpr
                ⟨(hmem_Φ w2).mpr (Or.inl ⟨f1, Or.inr rfl⟩), by simp [w2, dot_stdBasis_left, stdBasis, hf01]⟩
            · exact Finset.mem_filter.mpr
                ⟨(hmem_Φ w3).mpr (Or.inr ⟨f1, f2, hf12, true, true, rfl⟩),
                 by simp [w3, twoRoot, dot_stdBasis_left, stdBasis, hf01, hf02]⟩
        have hdisj : Disjoint B1 {w1, w2, w3} := by
          rw [Finset.disjoint_right]
          intro w hw hwB1
          have hw1 : w f1 = 0 := (Finset.mem_filter.mp hwB1).2.2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl
          · simp [w1, stdBasis] at hw1
          · simp [w2, stdBasis] at hw1
          · simp only [w3, twoRoot, Pi.smul_apply, Pi.add_apply, smul_eq_mul, stdBasis,
              if_true, if_neg hf12, mul_zero, add_zero, one_mul, mul_one] at hw1
            exact one_div_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num)) hw1
        have hw12 : w1 ≠ w2 := by
          intro h; have := congr_fun h f1; simp [w1, w2, stdBasis] at this; norm_num at this
        have hw13 : w1 ≠ w3 := by
          intro h; have := congr_fun h f2
          simp only [w1, w3, twoRoot, Pi.smul_apply, Pi.add_apply, smul_eq_mul, stdBasis,
            if_true, if_neg (Ne.symm hf12), mul_zero, zero_add, one_mul, mul_one] at this
          exact one_div_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num)) this.symm
        have hw23 : w2 ≠ w3 := by
          intro h; have := congr_fun h f2
          simp only [w2, w3, twoRoot, Pi.neg_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
            stdBasis, if_true, if_neg (Ne.symm hf12), mul_zero, zero_add, one_mul, mul_one, neg_zero] at this
          exact one_div_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num)) this.symm
        have hcard3 : ({w1, w2, w3} : Finset (Fin n → ℝ)).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hw23]
          · simp [hw12, hw13]
        calc B1.card + 3 = (B1 ∪ {w1, w2, w3}).card := by
              rw [Finset.card_union_of_disjoint hdisj, hcard3]
          _ ≤ A.card := Finset.card_le_card hsub
      omega
  intro i j
  obtain ⟨r, hr | hr⟩ := hcol_type1 j
  · have hij := congr_fun hr i
    rw [mulVec_stdBasis] at hij
    dsimp only at hij
    rw [hij]
    simp only [stdBasis]
    split_ifs <;> simp
  · have hij := congr_fun hr i
    rw [mulVec_stdBasis] at hij
    dsimp only at hij
    rw [hij]
    simp only [Pi.neg_apply, stdBasis]
    split_ifs <;> simp

lemma exists_generic_t (Φ : Finset (Fin n → ℝ)) (hΦ : ∀ u ∈ Φ, normSq u = 1) :
    ∃ t : Fin n → ℝ, ∀ u ∈ Φ, dot u t ≠ 0 := by
  classical
  let P : (Fin n → ℝ) → Polynomial ℝ := fun u =>
    ∑ i : Fin n, Polynomial.C (u i) * Polynomial.X ^ (i : ℕ)
  have hPne : ∀ u ∈ Φ, P u ≠ 0 := by
    intro u hu h0
    have hu_nz : u ≠ 0 := by
      intro hz; have := hΦ u hu; rw [hz, normSq, dot_zero_left] at this; norm_num at this
    have hex : ∃ i : Fin n, u i ≠ 0 := by
      by_contra h; push_neg at h; exact hu_nz (funext h)
    obtain ⟨i, hi⟩ := hex
    have hcoeff : (P u).coeff i.1 = u i := by
      simp only [P, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        have hne : i.1 ≠ j.1 := fun h => hji (Fin.ext h.symm)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h0, Polynomial.coeff_zero] at hcoeff
    exact hi hcoeff.symm
  let bad : Finset ℝ := Φ.biUnion fun u => (P u).roots.toFinset
  obtain ⟨c, _, hc⟩ := Set.Infinite.exists_notMem_finset (Set.infinite_univ (α := ℝ)) bad
  refine ⟨fun i => c ^ (i : ℕ), fun u hu => ?_⟩
  have heval : dot u (fun i => c ^ (i : ℕ)) = (P u).eval c := by
    simp [dot, P, Polynomial.eval_finset_sum]
  rw [heval]
  intro hroot
  apply hc
  exact Finset.mem_biUnion.mpr ⟨u, hu, Multiset.mem_toFinset.mpr
    ((Polynomial.mem_roots (hPne u hu)).mpr hroot)⟩

def InCone (S : Finset (Fin n → ℝ)) (v : Fin n → ℝ) : Prop :=
  ∃ c : (Fin n → ℝ) → ℝ, (∀ α ∈ S, 0 ≤ c α) ∧ v = ∑ α ∈ S, c α • α

lemma inCone_self {S : Finset (Fin n → ℝ)} {v : Fin n → ℝ} (hv : v ∈ S) : InCone S v := by
  classical
  refine ⟨fun α => if α = v then 1 else 0, fun α _ => by dsimp only; split_ifs <;> norm_num, ?_⟩
  rw [Finset.sum_eq_single v]
  · simp
  · intro α _ hne; simp [hne]
  · intro h; exact absurd hv h

lemma inCone_trans {S T : Finset (Fin n → ℝ)} (hST : ∀ v ∈ S, InCone T v)
    {w : Fin n → ℝ} (hw : InCone S w) : InCone T w := by
  classical
  obtain ⟨c, hc0, rfl⟩ := hw
  choose d hd0 hdeq using fun v (hv : v ∈ S) => hST v hv
  let d' : (Fin n → ℝ) → (Fin n → ℝ) → ℝ := fun v α => if hv : v ∈ S then d v hv α else 0
  refine ⟨fun α => ∑ v ∈ S, c v * d' v α, fun α hα => ?_, ?_⟩
  · refine Finset.sum_nonneg fun v hv => mul_nonneg (hc0 v hv) ?_
    simp only [d', dif_pos hv]
    exact hd0 v hv α hα
  · calc ∑ v ∈ S, c v • v
        = ∑ v ∈ S, c v • ∑ α ∈ T, d' v α • α := by
          refine Finset.sum_congr rfl fun v hv => ?_
          congr 1
          conv_lhs => rw [hdeq v hv]
          refine Finset.sum_congr rfl fun α _ => ?_
          simp only [d', dif_pos hv]
      _ = ∑ v ∈ S, ∑ α ∈ T, (c v * d' v α) • α := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [smul_smul]
      _ = ∑ α ∈ T, (∑ v ∈ S, c v * d' v α) • α := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.sum_smul]

lemma exists_simple_system
    {K : Subgroup (Matrix.orthogonalGroup (Fin n) ℝ)}
    (hfin : (K : Set (Matrix.orthogonalGroup (Fin n) ℝ)).Finite)
    (hB : signedPerms n ⊆ (K : Set (Matrix.orthogonalGroup (Fin n) ℝ))) :
    ∃ (t : Fin n → ℝ) (A : Finset (Fin n → ℝ)),
      (∀ u ∈ rootSet K, dot u t ≠ 0) ∧
      (∀ α ∈ A, α ∈ rootSet K ∧ 0 < dot α t) ∧
      (∀ u ∈ rootSet K, 0 < dot u t → InCone A u) ∧
      (∀ α ∈ A, ¬ InCone (A.erase α) α) ∧
      (∀ α ∈ A, ∀ β ∈ A, α ≠ β → ∀ a b : ℝ, 0 < a → 0 < b →
        ∀ w ∈ rootSet K, w ≠ a • α - b • β) ∧
      (∀ α ∈ A, ∀ β ∈ A, α ≠ β → dot α β ≤ 0) ∧
      (∀ c : (Fin n → ℝ) → ℝ, ∑ α ∈ A, c α • α = 0 → ∀ α ∈ A, c α = 0) ∧
      A.card = n := by
  classical
  let Φfin : Finset (Fin n → ℝ) := (rootSet_finite hfin).toFinset
  have hΦmem : ∀ u, u ∈ Φfin ↔ u ∈ rootSet K := fun u => Set.Finite.mem_toFinset _
  obtain ⟨t, ht⟩ := exists_generic_t Φfin (fun u hu => rootSet_normSq ((hΦmem u).mp hu))
  have ht' : ∀ u ∈ rootSet K, dot u t ≠ 0 := fun u hu => ht u ((hΦmem u).mpr hu)
  let Φpos : Finset (Fin n → ℝ) := Φfin.filter (fun u => 0 < dot u t)
  have hΦpos_mem : ∀ u, u ∈ Φpos ↔ u ∈ rootSet K ∧ 0 < dot u t := by
    intro u; simp [Φpos, hΦmem]
  let F : Finset (Finset (Fin n → ℝ)) :=
    Φpos.powerset.filter (fun S => ∀ u ∈ Φpos, InCone S u)
  have hΦpos_F : Φpos ∈ F := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), fun u hu => inCone_self hu⟩
  obtain ⟨A, hAF, hAmin⟩ := Finset.exists_min_image F Finset.card ⟨Φpos, hΦpos_F⟩
  have hAsub : A ⊆ Φpos := Finset.mem_powerset.mp (Finset.mem_filter.mp hAF).1
  have hAcone : ∀ u ∈ rootSet K, 0 < dot u t → InCone A u := fun u hu hpos =>
    (Finset.mem_filter.mp hAF).2 u ((hΦpos_mem u).mpr ⟨hu, hpos⟩)
  have hAel : ∀ α ∈ A, α ∈ rootSet K ∧ 0 < dot α t := fun α hα => (hΦpos_mem α).mp (hAsub hα)
  have hA_not_erase : ∀ α ∈ A, ¬ InCone (A.erase α) α := by
    intro α hα hcone
    have hA_in : ∀ v ∈ A, InCone (A.erase α) v := by
      intro v hv
      by_cases hveq : v = α
      · rwa [hveq]
      · exact inCone_self (Finset.mem_erase.mpr ⟨hveq, hv⟩)
    have herase_F : A.erase α ∈ F := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        (Finset.Subset.trans (Finset.erase_subset α A) hAsub), fun u hu =>
          inCone_trans hA_in ((Finset.mem_filter.mp hAF).2 u hu)⟩
    have hle := hAmin (A.erase α) herase_F
    have hlt := Finset.card_erase_lt_of_mem hα
    omega
  -- Key no-positive-relation lemma
  have hno_rel : ∀ α ∈ A, ∀ β ∈ A, α ≠ β → ∀ a b : ℝ, 0 < a → 0 < b →
      ∀ w ∈ rootSet K, w ≠ a • α - b • β := by
    have hone_side : ∀ α ∈ A, ∀ β ∈ A, α ≠ β → ∀ a b : ℝ, 0 < a → 0 < b →
        ∀ w ∈ rootSet K, 0 < dot w t → w ≠ a • α - b • β := by
      intro α hα β hβ hαβ a b ha hb w hw hwpos hweq
      obtain ⟨d, hd0, hdsum⟩ := hAcone w hw hwpos
      have hrel : (a - d α) • α =
          ∑ γ ∈ A.erase α, (if γ = β then b + d β else d γ) • γ := by
        have hβ_er : β ∈ A.erase α := Finset.mem_erase.mpr ⟨Ne.symm hαβ, hβ⟩
        have hsplit : ∑ γ ∈ A, d γ • γ = d α • α + ∑ γ ∈ A.erase α, d γ • γ :=
          (Finset.add_sum_erase A (fun γ => d γ • γ) hα).symm
        have hrhs : ∑ γ ∈ A.erase α, (if γ = β then b + d β else d γ) • γ =
            b • β + ∑ γ ∈ A.erase α, d γ • γ := by
          rw [← Finset.add_sum_erase (A.erase α) (fun γ => (if γ = β then b + d β else d γ) • γ) hβ_er,
            ← Finset.add_sum_erase (A.erase α) (fun γ => d γ • γ) hβ_er]
          have hrest_eq : ∑ γ ∈ (A.erase α).erase β, (if γ = β then b + d β else d γ) • γ =
              ∑ γ ∈ (A.erase α).erase β, d γ • γ := by
            refine Finset.sum_congr rfl fun γ hγ => ?_
            rw [if_neg (Finset.mem_erase.mp hγ).1]
          rw [if_pos rfl, add_smul, add_assoc, hrest_eq]
        rw [hrhs]
        have h1 : a • α - b • β = d α • α + ∑ γ ∈ A.erase α, d γ • γ := by
          rw [← hweq, hdsum, hsplit]
        funext i
        have hi := congr_fun h1 i
        simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hi ⊢
        linarith
      by_cases hpos : 0 < a - d α
      · apply hA_not_erase α hα
        refine ⟨fun γ => (a - d α)⁻¹ * (if γ = β then b + d β else d γ), fun γ hγ => ?_, ?_⟩
        · refine mul_nonneg (inv_nonneg.mpr (le_of_lt hpos)) ?_
          split_ifs
          · linarith [hd0 β hβ]
          · exact hd0 γ (Finset.mem_of_mem_erase hγ)
        · have hscale := congr_arg (fun v : Fin n → ℝ => (a - d α)⁻¹ • v) hrel
          simp only [smul_smul, inv_mul_cancel₀ (ne_of_gt hpos), one_smul, Finset.smul_sum] at hscale
          exact hscale
      · have hle0 : a - d α ≤ 0 := not_lt.mp hpos
        have hdot_eq := congr_arg (fun v => dot v t) hrel
        rw [dot_smul_left, dot_sum_left] at hdot_eq
        have hLle : (a - d α) * dot α t ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hle0 (le_of_lt (hAel α hα).2)
        have hβ_er : β ∈ A.erase α := Finset.mem_erase.mpr ⟨Ne.symm hαβ, hβ⟩
        have hRgt : 0 < ∑ γ ∈ A.erase α, dot ((if γ = β then b + d β else d γ) • γ) t := by
          rw [← Finset.add_sum_erase _ _ hβ_er]
          have hterm : 0 < dot ((if β = β then b + d β else d β) • β) t := by
            rw [if_pos rfl, dot_smul_left]
            exact mul_pos (by linarith [hd0 β hβ]) (hAel β hβ).2
          have hrest : 0 ≤ ∑ γ ∈ (A.erase α).erase β,
              dot ((if γ = β then b + d β else d γ) • γ) t := by
            refine Finset.sum_nonneg fun γ hγ => ?_
            rw [dot_smul_left]
            refine mul_nonneg ?_ (le_of_lt (hAel γ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hγ))).2)
            split_ifs
            · linarith [hd0 β hβ]
            · exact hd0 γ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hγ))
          linarith
        linarith
    intro α hα β hβ hαβ a b ha hb w hw hweq
    rcases lt_or_gt_of_ne (ht' w hw) with hneg | hpos
    · have hnw_pos : 0 < dot (-w) t := by rw [dot_neg_left]; linarith
      have hnweq : -w = b • β - a • α := by rw [hweq]; abel
      exact hone_side β hβ α hα (Ne.symm hαβ) b a hb ha (-w) (rootSet_neg_mem hw) hnw_pos hnweq
    · exact hone_side α hα β hβ hαβ a b ha hb w hw hpos hweq
  -- Pairwise non-positive inner products
  have hdot_le : ∀ α ∈ A, ∀ β ∈ A, α ≠ β → dot α β ≤ 0 := by
    intro α hα β hβ hαβ
    by_contra hpos
    push_neg at hpos
    let w := -(reflMat α).mulVec β
    have hw : w ∈ rootSet K := rootSet_neg_mem (rootSet_refl_mem (hAel α hα).1 (hAel β hβ).1)
    have hweq : w = (2 * dot α β) • α - (1 : ℝ) • β := by
      simp only [w, reflMat_mulVec, one_smul]; abel
    exact hno_rel α hα β hβ hαβ (2 * dot α β) 1 (by linarith) zero_lt_one w hw hweq
  -- Linear independence of A
  have hlin : ∀ c : (Fin n → ℝ) → ℝ, ∑ α ∈ A, c α • α = 0 → ∀ α ∈ A, c α = 0 := by
    intro c hsum
    let cp : (Fin n → ℝ) → ℝ := fun α => max (c α) 0
    let cm : (Fin n → ℝ) → ℝ := fun α => max (-c α) 0
    have hsplit : ∀ α, c α = cp α - cm α := fun α => by
      simp only [cp, cm]
      by_cases h : 0 ≤ c α
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [max_eq_right (le_of_not_ge h), max_eq_left (by linarith)]; ring
    have heq_sum : ∑ α ∈ A, cp α • α = ∑ α ∈ A, cm α • α := by
      have hsub : ∑ α ∈ A, cp α • α - ∑ α ∈ A, cm α • α = 0 := by
        rw [← Finset.sum_sub_distrib]
        simpa only [← sub_smul, ← hsplit] using hsum
      exact sub_eq_zero.mp hsub
    set u := ∑ α ∈ A, cp α • α
    have hns_le : normSq u ≤ 0 := by
      have hns_eq : normSq u = dot (∑ α ∈ A, cm α • α) (∑ β ∈ A, cp β • β) := by
        change dot (∑ α ∈ A, cp α • α) (∑ β ∈ A, cp β • β) = _
        congr 1
      rw [hns_eq, dot_sum_left]
      refine Finset.sum_nonpos fun α hα => ?_
      rw [dot_sum_right]
      refine Finset.sum_nonpos fun β hβ => ?_
      rw [dot_smul_left, dot_smul_right]
      by_cases hαβ : α = β
      · subst hαβ
        have hzero : cm α * cp α = 0 := by
          simp only [cm, cp]
          by_cases h : 0 ≤ c α
          · rw [max_eq_right (by linarith), zero_mul]
          · rw [max_eq_right (le_of_not_ge h), mul_zero]
        rw [← mul_assoc, hzero, zero_mul]
      · have hcm0 : 0 ≤ cm α := le_max_right _ _
        have hcp0 : 0 ≤ cp β := le_max_right _ _
        have hd : dot α β ≤ 0 := hdot_le α hα β hβ hαβ
        nlinarith [mul_nonneg hcm0 hcp0]
    have hu0 : u = 0 := (normSq_eq_zero_iff u).mp (le_antisymm hns_le (normSq_nonneg u))
    have hcp_zero : ∀ α ∈ A, cp α = 0 := by
      have hd0 : ∑ α ∈ A, cp α * dot α t = 0 := by
        have := congr_arg (fun v => dot v t) hu0
        rw [dot_zero_left] at this
        simpa [u, dot_sum_left, dot_smul_left] using this
      intro α hα
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun γ hγ =>
        mul_nonneg (le_max_right _ _) (le_of_lt (hAel γ hγ).2)).mp hd0 α hα
      exact (mul_eq_zero.mp hterm).resolve_right (ne_of_gt (hAel α hα).2)
    have hcm_zero : ∀ α ∈ A, cm α = 0 := by
      have hu0' : ∑ α ∈ A, cm α • α = 0 := by rwa [← heq_sum]
      have hd0 : ∑ α ∈ A, cm α * dot α t = 0 := by
        have := congr_arg (fun v => dot v t) hu0'
        rw [dot_zero_left] at this
        simpa [dot_sum_left, dot_smul_left] using this
      intro α hα
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun γ hγ =>
        mul_nonneg (le_max_right _ _) (le_of_lt (hAel γ hγ).2)).mp hd0 α hα
      exact (mul_eq_zero.mp hterm).resolve_right (ne_of_gt (hAel α hα).2)
    intro α hα
    rw [hsplit α, hcp_zero α hα, hcm_zero α hα, sub_self]
  -- Cardinality of A is n (linearly independent and spans Fin n → ℝ)
  have hcard : A.card = n := by
    have hli : LinearIndependent ℝ (fun α : A => (α : Fin n → ℝ)) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg α
      let c : (Fin n → ℝ) → ℝ := fun v => if hv : v ∈ A then g ⟨v, hv⟩ else 0
      have hc_sum : ∑ v ∈ A, c v • v = 0 := by
        rw [← Finset.sum_coe_sort A (fun v => c v • v)]
        convert hg using 1
        refine Finset.sum_congr rfl fun x _ => ?_
        simp [c, x.2]
      have h0 := hlin c hc_sum α.1 α.2
      simpa [c, α.2] using h0
    have hspan : ⊤ ≤ Submodule.span ℝ (Set.range (fun α : A => (α : Fin n → ℝ))) := by
      intro v _
      have hv_eq : v = ∑ i : Fin n, v i • stdBasis i := by
        funext j; simp [stdBasis, Finset.sum_apply]
      rw [hv_eq]
      refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
      have he_mem : stdBasis i ∈ rootSet K := ΦB_subset_rootSet hB (Or.inl ⟨i, Or.inl rfl⟩)
      have hcone_mem : ∀ w ∈ rootSet K, 0 < dot w t →
          w ∈ Submodule.span ℝ (Set.range (fun α : A => (α : Fin n → ℝ))) := by
        intro w hw hpos
        obtain ⟨c, _, rfl⟩ := hAcone w hw hpos
        refine Submodule.sum_mem _ fun α hα => Submodule.smul_mem _ _ ?_
        exact Submodule.subset_span ⟨⟨α, hα⟩, rfl⟩
      rcases lt_or_gt_of_ne (ht' (stdBasis i) he_mem) with hneg | hpos
      · have hm := hcone_mem (-stdBasis i) (rootSet_neg_mem he_mem) (by rw [dot_neg_left]; linarith)
        simpa using Submodule.neg_mem _ hm
      · exact hcone_mem (stdBasis i) he_mem hpos
    let b := Module.Basis.mk hli hspan
    have hfr := Module.finrank_eq_card_basis b
    rw [Module.finrank_fin_fun] at hfr
    simpa [Fintype.card_coe] using hfr.symm
  exact ⟨t, A, ht', hAel, hAcone, hA_not_erase, hno_rel, hdot_le, hlin, hcard⟩

lemma dot_simple_eq_neg_cos_pi_div
    {K : Subgroup (Matrix.orthogonalGroup (Fin n) ℝ)}
    (hfin : (K : Set (Matrix.orthogonalGroup (Fin n) ℝ)).Finite)
    {A : Finset (Fin n → ℝ)}
    (hAel : ∀ α ∈ A, α ∈ rootSet K)
    (hno_rel : ∀ α ∈ A, ∀ β ∈ A, α ≠ β → ∀ a b : ℝ, 0 < a → 0 < b →
      ∀ w ∈ rootSet K, w ≠ a • α - b • β)
    (hdot_le : ∀ α ∈ A, ∀ β ∈ A, α ≠ β → dot α β ≤ 0)
    (hlin : ∀ c : (Fin n → ℝ) → ℝ, ∑ α ∈ A, c α • α = 0 → ∀ α ∈ A, c α = 0)
    {α β : Fin n → ℝ} (hα : α ∈ A) (hβ : β ∈ A) (hαβ : α ≠ β) :
    ∃ m : ℕ, 2 ≤ m ∧ dot α β = -Real.cos (Real.pi / (m : ℝ)) := by
  classical
  by_cases h0 : dot α β = 0
  · exact ⟨2, le_rfl, by simp [h0, Real.cos_pi_div_two]⟩
  · have hneg : dot α β < 0 := lt_of_le_of_ne (hdot_le α hα β hβ hαβ) h0
    have hα1 : normSq α = 1 := rootSet_normSq (hAel α hα)
    have hβ1 : normSq β = 1 := rootSet_normSq (hAel β hβ)
    have hdiff_pos : 0 < 1 - (dot α β) ^ 2 := by
      have hne : β - dot α β • α ≠ 0 := by
        intro hz
        let c : (Fin n → ℝ) → ℝ := fun γ => if γ = β then 1 else if γ = α then -dot α β else 0
        have hsum : ∑ γ ∈ A, c γ • γ = 0 := by
          rw [← Finset.add_sum_erase A _ hβ,
            ← Finset.add_sum_erase (A.erase β) _ (Finset.mem_erase.mpr ⟨hαβ, hα⟩)]
          have hrest : ∑ γ ∈ (A.erase β).erase α, c γ • γ = 0 := by
            refine Finset.sum_eq_zero fun γ hγ => ?_
            have h1 := (Finset.mem_erase.mp hγ).1
            have h2 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hγ)).1
            simp [c, h1, h2]
          rw [hrest, add_zero]
          simp only [c, if_pos rfl, if_neg hαβ, one_smul, neg_smul]
          simpa [sub_eq_add_neg] using hz
        have hcβ := hlin c hsum β hβ
        simp [c] at hcβ
      have hns : 0 < normSq (β - dot α β • α) :=
        lt_of_le_of_ne (normSq_nonneg _) (Ne.symm (mt (normSq_eq_zero_iff _).mp hne))
      rw [normSq_sub, hβ1, dot_smul_right, dot_comm β α, normSq_smul, hα1] at hns
      linarith
    set s := Real.sqrt (1 - (dot α β) ^ 2)
    have hspos : 0 < s := Real.sqrt_pos.mpr hdiff_pos
    have hs2 : s ^ 2 = 1 - (dot α β) ^ 2 := Real.sq_sqrt (le_of_lt hdiff_pos)
    let e1 : Fin n → ℝ := α
    let e2 : Fin n → ℝ := (1 / s) • (β - dot α β • α)
    have he1 : normSq e1 = 1 := hα1
    have he2 : normSq e2 = 1 := by
      simp only [e2, normSq_smul, normSq_sub, hβ1, dot_smul_right, dot_comm β α, normSq_smul, hα1]
      rw [div_pow, one_pow, hs2]
      field_simp [ne_of_gt hdiff_pos]
      ring
    have he12 : dot e1 e2 = 0 := by
      simp only [e1, e2, dot_smul_right, dot_sub_right, dot_smul_right]
      have hαα : dot α α = 1 := hα1
      rw [hαα]; ring
    let vec : ℝ → Fin n → ℝ := fun φ => Real.cos φ • e1 + Real.sin φ • e2
    have hvec_e1 : ∀ φ, dot (vec φ) e1 = Real.cos φ := fun φ => by
      simp only [vec, dot_add_left, dot_smul_left]
      have h1 : dot e1 e1 = 1 := he1
      rw [h1, dot_comm e2 e1, he12]; ring
    have hvec_e2 : ∀ φ, dot (vec φ) e2 = Real.sin φ := fun φ => by
      simp only [vec, dot_add_left, dot_smul_left, he12]
      have h2 : dot e2 e2 = 1 := he2
      rw [h2]; ring
    have hvec_normSq : ∀ φ, normSq (vec φ) = 1 := fun φ => by
      simp only [vec, normSq_add, normSq_smul, he1, he2, dot_smul_left, dot_smul_right, he12]
      have := Real.cos_sq_add_sin_sq φ
      linarith
    have hvec_eq : ∀ u : Fin n → ℝ, u = dot u e1 • e1 + dot u e2 • e2 →
        normSq u = 1 → 0 < dot u e2 → u = vec (Real.arccos (dot u e1)) := by
      intro u hu hu1 hu2pos
      have hsq_sum : (dot u e1) ^ 2 + (dot u e2) ^ 2 = 1 := by
        have hns : normSq (dot u e1 • e1 + dot u e2 • e2) = 1 := by rw [← hu, hu1]
        rw [normSq_add, normSq_smul, normSq_smul, he1, he2, dot_smul_left, dot_smul_right, he12] at hns
        linarith
      have hle1 : -1 ≤ dot u e1 := by nlinarith [sq_nonneg (dot u e2)]
      have hge1 : dot u e1 ≤ 1 := by nlinarith [sq_nonneg (dot u e2)]
      have hcos : Real.cos (Real.arccos (dot u e1)) = dot u e1 := Real.cos_arccos hle1 hge1
      have hsin : Real.sin (Real.arccos (dot u e1)) = dot u e2 := by
        rw [Real.sin_arccos]
        have : 1 - (dot u e1) ^ 2 = (dot u e2) ^ 2 := by linarith
        rw [this, Real.sqrt_sq (le_of_lt hu2pos)]
      simp only [vec, hcos, hsin]
      exact hu
    have hβ_decomp : β = dot β e1 • e1 + dot β e2 • e2 := by
      have h1 : dot β e1 = dot α β := dot_comm β α
      have h2 : dot β e2 = s := by
        simp only [e2, dot_smul_right, dot_sub_right, dot_smul_right]
        have hββ : dot β β = 1 := hβ1
        rw [hββ, dot_comm β α]
        have : 1 - dot α β * dot α β = s ^ 2 := by linarith [hs2]
        rw [this]; field_simp [ne_of_gt hspos]
      rw [h1, h2]
      simp only [e2, e1, smul_smul, mul_one_div_cancel (ne_of_gt hspos), one_smul]
      abel
    have hβ_e2 : 0 < dot β e2 := by
      have : dot β e2 = s := by
        simp only [e2, dot_smul_right, dot_sub_right, dot_smul_right]
        have hββ : dot β β = 1 := hβ1
        rw [hββ, dot_comm β α]
        have : 1 - dot α β * dot α β = s ^ 2 := by linarith [hs2]
        rw [this]; field_simp [ne_of_gt hspos]
      rw [this]; exact hspos
    let Φfin : Finset (Fin n → ℝ) := (rootSet_finite hfin).toFinset
    let Supper : Finset (Fin n → ℝ) :=
      Φfin.filter (fun u => u = dot u e1 • e1 + dot u e2 • e2 ∧ 0 < dot u e2)
    have hβ_Supper : β ∈ Supper :=
      Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr (hAel β hβ), hβ_decomp, hβ_e2⟩
    obtain ⟨u0, hu0_mem, hu0_min⟩ :=
      Finset.exists_min_image Supper (fun u => Real.arccos (dot u e1)) ⟨β, hβ_Supper⟩
    have hu0_root : u0 ∈ rootSet K :=
      (Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp hu0_mem).1
    have hu0_decomp : u0 = dot u0 e1 • e1 + dot u0 e2 • e2 :=
      (Finset.mem_filter.mp hu0_mem).2.1
    have hu0_e2 : 0 < dot u0 e2 := (Finset.mem_filter.mp hu0_mem).2.2
    set θ0 := Real.arccos (dot u0 e1)
    have hu0_vec : u0 = vec θ0 := hvec_eq u0 hu0_decomp (rootSet_normSq hu0_root) hu0_e2
    have hθ0_pos : 0 < θ0 := by
      have hsq : (dot u0 e1) ^ 2 + (dot u0 e2) ^ 2 = 1 := by
        have h1 := hvec_normSq θ0
        rw [← hu0_vec] at h1
        have h2 := normSq_add (dot u0 e1 • e1) (dot u0 e2 • e2)
        rw [← hu0_decomp, h1, normSq_smul, normSq_smul, he1, he2,
          dot_smul_left, dot_smul_right, he12] at h2
        linarith
      have hlt1 : dot u0 e1 < 1 := by nlinarith [sq_pos_of_pos hu0_e2]
      exact Real.arccos_pos.mpr hlt1
    have hθ0_lt_pi : θ0 < Real.pi := by
      have hsq : (dot u0 e1) ^ 2 + (dot u0 e2) ^ 2 = 1 := by
        have h1 := hvec_normSq θ0
        rw [← hu0_vec] at h1
        have h2 := normSq_add (dot u0 e1 • e1) (dot u0 e2 • e2)
        rw [← hu0_decomp, h1, normSq_smul, normSq_smul, he1, he2,
          dot_smul_left, dot_smul_right, he12] at h2
        linarith
      have hgt : -1 < dot u0 e1 := by nlinarith [sq_pos_of_pos hu0_e2]
      exact Real.arccos_lt_pi.mpr hgt
    -- Reflection actions on vec φ
    have hrefl_e1 : ∀ φ, (reflMat e1).mulVec (vec φ) = -vec (-φ) := fun φ => by
      rw [reflMat_mulVec, dot_comm, hvec_e1]
      simp only [vec, Real.cos_neg, Real.sin_neg]
      funext k; simp only [Pi.neg_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hrefl_u0 : ∀ φ, (reflMat u0).mulVec (vec φ) = -vec (2 * θ0 - φ) := fun φ => by
      rw [reflMat_mulVec, hu0_vec]
      have hd : dot (vec θ0) (vec φ) = Real.cos (θ0 - φ) := by
        simp only [vec, dot_add_left, dot_add_right, dot_smul_left, dot_smul_right, he12,
          dot_comm e2 e1]
        have h1 : dot e1 e1 = 1 := he1
        have h2 : dot e2 e2 = 1 := he2
        rw [h1, h2, Real.cos_sub]; ring
      rw [hd]
      simp only [vec]
      funext k
      simp only [Pi.neg_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hcos_id : Real.cos (2 * θ0 - φ) = 2 * Real.cos (θ0 - φ) * Real.cos θ0 - Real.cos φ := by
        have h1 := Real.cos_add θ0 (θ0 - φ)
        have h2 := Real.cos_sub θ0 (θ0 - φ)
        rw [show θ0 + (θ0 - φ) = 2 * θ0 - φ by ring] at h1
        rw [show θ0 - (θ0 - φ) = φ by ring] at h2
        linarith
      have hsin_id : Real.sin (2 * θ0 - φ) = 2 * Real.cos (θ0 - φ) * Real.sin θ0 - Real.sin φ := by
        have h1 := Real.sin_add θ0 (θ0 - φ)
        have h2 := Real.sin_sub θ0 (θ0 - φ)
        rw [show θ0 + (θ0 - φ) = 2 * θ0 - φ by ring] at h1
        rw [show θ0 - (θ0 - φ) = φ by ring] at h2
        linarith
      rw [hcos_id, hsin_id]; ring
    let rot : Matrix.orthogonalGroup (Fin n) ℝ :=
      reflOrth u0 (rootSet_normSq hu0_root) * reflOrth e1 he1
    have hrotK : rot ∈ K := K.mul_mem hu0_root.2 (hAel α hα).2
    have hrot_act : ∀ φ, rot.1.mulVec (vec φ) = vec (φ + 2 * θ0) := fun φ => by
      change (reflMat u0 * reflMat e1).mulVec (vec φ) = _
      rw [← Matrix.mulVec_mulVec, hrefl_e1, Matrix.mulVec_neg, hrefl_u0, neg_neg]
      congr 1; ring
    have hrot_inv_act : ∀ φ, rot⁻¹.1.mulVec (vec φ) = vec (φ - 2 * θ0) := fun φ => by
      have h1 := hrot_act (φ - 2 * θ0)
      rw [sub_add_cancel] at h1
      have h2 := congr_arg (rot⁻¹.1.mulVec) h1
      rw [orth_inv_val, Matrix.mulVec_mulVec, orth_transpose_mul_val, Matrix.one_mulVec] at h2
      exact h2.symm
    have hrot_zpow : ∀ (z : ℤ) (φ : ℝ), (rot ^ z).1.mulVec (vec φ) = vec (φ + 2 * (z : ℝ) * θ0) := by
      intro z
      induction z using Int.induction_on with
      | zero => intro φ; simp
      | succ k ih =>
        intro φ
        rw [_root_.zpow_add, zpow_one]
        change ((rot ^ (k : ℤ)).1 * rot.1).mulVec (vec φ) = _
        rw [← Matrix.mulVec_mulVec, hrot_act, ih]
        congr 1; push_cast; ring
      | pred k ih =>
        intro φ
        rw [_root_.zpow_sub, zpow_one]
        change ((rot ^ (-(k : ℤ))).1 * rot⁻¹.1).mulVec (vec φ) = _
        rw [← Matrix.mulVec_mulVec, hrot_inv_act, ih]
        congr 1; push_cast; ring
    -- All integer multiples k * θ0 lie in rootSet K
    have hmult_mem : ∀ k : ℤ, vec ((k : ℝ) * θ0) ∈ rootSet K := by
      intro k
      rcases Int.even_or_odd k with ⟨q, rfl⟩ | ⟨q, rfl⟩
      · have h0 : vec 0 ∈ rootSet K := by
          have : vec 0 = e1 := by simp [vec]
          rw [this]; exact hAel α hα
        have h := rootSet_mulVec_mem (K.zpow_mem hrotK q) h0
        rw [hrot_zpow] at h
        convert h using 2; push_cast; ring
      · have hu0' : vec θ0 ∈ rootSet K := by rw [← hu0_vec]; exact hu0_root
        have h := rootSet_mulVec_mem (K.zpow_mem hrotK q) hu0'
        rw [hrot_zpow] at h
        convert h using 2; push_cast; ring
    -- Key divisibility lemma: any φ with vec φ ∈ rootSet K is an integer multiple of θ0
    have hdiv_θ0 : ∀ φ : ℝ, vec φ ∈ rootSet K → ∃ k : ℤ, φ = (k : ℝ) * θ0 := by
      intro φ hφ
      let k : ℤ := ⌊φ / θ0⌋
      set δ := φ - (k : ℝ) * θ0
      have hδ0 : 0 ≤ δ := by
        have h1 : (k : ℝ) ≤ φ / θ0 := Int.floor_le (φ / θ0)
        have h2 : (k : ℝ) * θ0 ≤ φ := (le_div_iff₀ hθ0_pos).mp h1
        linarith
      have hδlt : δ < θ0 := by
        have h1 : φ / θ0 < (k : ℝ) + 1 := Int.lt_floor_add_one (φ / θ0)
        have h2 : φ < ((k : ℝ) + 1) * θ0 := (div_lt_iff₀ hθ0_pos).mp h1
        linarith
      by_cases hδeq : δ = 0
      · exact ⟨k, by linarith⟩
      · exfalso
        have hδpos : 0 < δ := lt_of_le_of_ne hδ0 (Ne.symm hδeq)
        have hno_small : ∀ γ : ℝ, 0 < γ → γ < θ0 → vec γ ∉ rootSet K := by
          intro γ hγpos hγlt hγmem
          have hγpi : γ < Real.pi := lt_trans hγlt hθ0_lt_pi
          have hsinpos : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi hγpos hγpi
          have hsup : vec γ ∈ Supper := by
            refine Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr hγmem, ?_, ?_⟩
            · simp only [hvec_e1, hvec_e2]; rfl
            · rwa [hvec_e2]
          have hmin := hu0_min (vec γ) hsup
          rw [hvec_e1, Real.arccos_cos (le_of_lt hγpos) (le_of_lt hγpi)] at hmin
          linarith
        rcases Int.even_or_odd k with ⟨q, hk⟩ | ⟨q, hk⟩
        · have hmem := rootSet_mulVec_mem (K.zpow_mem hrotK (-q)) hφ
          rw [hrot_zpow] at hmem
          have heq : φ + 2 * ((-q : ℤ) : ℝ) * θ0 = δ := by
            simp only [δ, hk]; push_cast; ring
          rw [heq] at hmem
          exact hno_small δ hδpos hδlt hmem
        · have h1 := rootSet_mulVec_mem (K.zpow_mem hrotK (-q)) hφ
          rw [hrot_zpow] at h1
          have h2 := rootSet_neg_mem (rootSet_refl_mem hu0_root h1)
          rw [hrefl_u0, neg_neg] at h2
          have heq : 2 * θ0 - (φ + 2 * ((-q : ℤ) : ℝ) * θ0) = θ0 - δ := by
            simp only [δ, hk]; push_cast; ring
          rw [heq] at h2
          exact hno_small (θ0 - δ) (by linarith) (by linarith) h2
    -- Apply hdiv_θ0 to π (since vec π = -e1 ∈ rootSet K)
    have hpi_vec : vec Real.pi = -e1 := by simp [vec]
    obtain ⟨mZ, hmZ⟩ := hdiv_θ0 Real.pi (by rw [hpi_vec]; exact rootSet_neg_mem (hAel α hα))
    have hm_pos : 0 < mZ := by
      by_contra hle; push_neg at hle
      have : (mZ : ℝ) ≤ 0 := by exact_mod_cast hle
      have : (mZ : ℝ) * θ0 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg this (le_of_lt hθ0_pos)
      linarith [Real.pi_pos]
    let m : ℕ := mZ.toNat
    have hm_eq : Real.pi = (m : ℝ) * θ0 := by
      have : (m : ℤ) = mZ := Int.toNat_of_nonneg (le_of_lt hm_pos)
      rw [← this] at hmZ; exact_mod_cast hmZ
    have hm_ge2 : 2 ≤ m := by
      by_contra hlt
      have hm1 : m = 1 := by
        have hm0 : 0 < m := by omega
        omega
      rw [hm1, Nat.cast_one, one_mul] at hm_eq
      linarith
    -- Apply hdiv_θ0 to ang(β)
    set φβ := Real.arccos (dot β e1)
    have hβ_vec : β = vec φβ := hvec_eq β hβ_decomp hβ1 hβ_e2
    obtain ⟨rZ, hrZ⟩ := hdiv_θ0 φβ (by rw [← hβ_vec]; exact hAel β hβ)
    have hφβ_pos : 0 < φβ := by
      have hlt : dot β e1 < 1 := by rw [dot_comm]; linarith
      exact Real.arccos_pos.mpr hlt
    have hφβ_lt_pi : φβ < Real.pi := by
      have hgt : -1 < dot β e1 := by rw [dot_comm]; nlinarith [hdiff_pos]
      exact Real.arccos_lt_pi.mpr hgt
    have hr_pos : 0 < rZ := by
      by_contra hle; push_neg at hle
      have : (rZ : ℝ) ≤ 0 := by exact_mod_cast hle
      have : (rZ : ℝ) * θ0 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg this (le_of_lt hθ0_pos)
      linarith
    let r : ℕ := rZ.toNat
    have hr_eq : φβ = (r : ℝ) * θ0 := by
      have : (r : ℤ) = rZ := Int.toNat_of_nonneg (le_of_lt hr_pos)
      rw [← this] at hrZ; exact_mod_cast hrZ
    have hr_lt_m : r < m := by
      have : (r : ℝ) * θ0 < (m : ℝ) * θ0 := by linarith
      have : (r : ℝ) < (m : ℝ) := lt_of_mul_lt_mul_right this (le_of_lt hθ0_pos)
      exact_mod_cast this
    have hr_eq_pred : r = m - 1 := by
      by_contra hne
      have hr_le : r ≤ m - 2 := by omega
      have h1 : 0 < ((m - 1 : ℕ) : ℝ) * θ0 := by
        have : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
        exact mul_pos this hθ0_pos
      have h2 : ((m - 1 : ℕ) : ℝ) * θ0 < Real.pi := by
        rw [hm_eq]
        have : ((m - 1 : ℕ) : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : m - 1 < m)
        exact mul_lt_mul_of_pos_right this hθ0_pos
      have h3 : 0 < (((m - 1) - r : ℕ) : ℝ) * θ0 := by
        have : (0 : ℝ) < (((m - 1) - r : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1 - r)
        exact mul_pos this hθ0_pos
      have h4 : (((m - 1) - r : ℕ) : ℝ) * θ0 < Real.pi := by
        rw [hm_eq]
        have : (((m - 1) - r : ℕ) : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : m - 1 - r < m)
        exact mul_lt_mul_of_pos_right this hθ0_pos
      have hsin_r : 0 < Real.sin φβ := Real.sin_pos_of_pos_of_lt_pi hφβ_pos hφβ_lt_pi
      have hsin_m1 : 0 < Real.sin (((m - 1 : ℕ) : ℝ) * θ0) :=
        Real.sin_pos_of_pos_of_lt_pi h1 h2
      have hsin_diff : 0 < Real.sin ((((m - 1) - r : ℕ) : ℝ) * θ0) :=
        Real.sin_pos_of_pos_of_lt_pi h3 h4
      let w := -vec (((m - 1 : ℕ) : ℝ) * θ0)
      have hw_mem : w ∈ rootSet K := by
        apply rootSet_neg_mem
        simpa using hmult_mem ((m - 1 : ℕ) : ℤ)
      have hw_eq : w = (Real.sin ((((m - 1) - r : ℕ) : ℝ) * θ0) / Real.sin φβ) • α -
          (Real.sin (((m - 1 : ℕ) : ℝ) * θ0) / Real.sin φβ) • β := by
        have hangle : (((m - 1) - r : ℕ) : ℝ) * θ0 = ((m - 1 : ℕ) : ℝ) * θ0 - φβ := by
          rw [hr_eq, Nat.cast_sub (by omega : r ≤ m - 1)]; ring
        rw [hangle, Real.sin_sub]
        have hβ' : β = Real.cos φβ • e1 + Real.sin φβ • e2 := hβ_vec
        simp only [w, vec, hβ']
        funext k
        simp only [Pi.neg_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, e1]
        field_simp [ne_of_gt hsin_r]
        ring
      exact hno_rel α hα β hβ hαβ
        (Real.sin ((((m - 1) - r : ℕ) : ℝ) * θ0) / Real.sin φβ)
        (Real.sin (((m - 1 : ℕ) : ℝ) * θ0) / Real.sin φβ)
        (div_pos hsin_diff hsin_r) (div_pos hsin_m1 hsin_r) w hw_mem hw_eq
    refine ⟨m, hm_ge2, ?_⟩
    have hθ0_val : θ0 = Real.pi / (m : ℝ) := by
      have hmne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
      rw [hm_eq]; field_simp [hmne]
    have hφβ_val : φβ = Real.pi - Real.pi / (m : ℝ) := by
      rw [hr_eq, hr_eq_pred, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one, sub_mul, one_mul,
        ← hm_eq, hθ0_val]
    have hcos_eq : dot β e1 = Real.cos φβ := by
      have := hvec_e1 φβ; rwa [← hβ_vec] at this
    rw [dot_comm, hcos_eq, hφβ_val, Real.cos_pi_sub]

def weylSubgroup (A : Finset (Fin n → ℝ))
    (hA1 : ∀ α ∈ A, normSq α = 1) : Subgroup (Matrix.orthogonalGroup (Fin n) ℝ) :=
  Subgroup.closure {g | ∃ α, ∃ hα : α ∈ A, g = reflOrth α (hA1 α hα)}

lemma reflOrth_mem_weylSubgroup {A : Finset (Fin n → ℝ)} (hA1 : ∀ α ∈ A, normSq α = 1)
    {α : Fin n → ℝ} (hα : α ∈ A) :
    reflOrth α (hA1 α hα) ∈ weylSubgroup A hA1 :=
  Subgroup.subset_closure ⟨α, hα, rfl⟩

lemma weylSubgroup_le {K : Subgroup (Matrix.orthogonalGroup (Fin n) ℝ)}
    {A : Finset (Fin n → ℝ)} (hAel : ∀ α ∈ A, α ∈ rootSet K) :
    weylSubgroup A (fun α hα => rootSet_normSq (hAel α hα)) ≤ K := by
  rw [weylSubgroup, Subgroup.closure_le]
  rintro g ⟨α, hα, rfl⟩
  exact (hAel α hα).2

lemma root_in_weylSubgroup_orbit
    {K : Subgroup (Matrix.orthogonalGroup (Fin n) ℝ)}
    (hfin : (K : Set (Matrix.orthogonalGroup (Fin n) ℝ)).Finite)
    {t : Fin n → ℝ} {A : Finset (Fin n → ℝ)}
    (ht' : ∀ u ∈ rootSet K, dot u t ≠ 0)
    (hAel : ∀ α ∈ A, α ∈ rootSet K ∧ 0 < dot α t)
    (hAcone : ∀ u ∈ rootSet K, 0 < dot u t → InCone A u)
    (hlin : ∀ c : (Fin n → ℝ) → ℝ, ∑ α ∈ A, c α • α = 0 → ∀ α ∈ A, c α = 0) :
    ∀ u ∈ rootSet K,
      ∃ w ∈ weylSubgroup A (fun α hα => rootSet_normSq (hAel α hα).1),
      ∃ α ∈ A, u = w.1.mulVec α := by
  classical
  let hA1 : ∀ α ∈ A, normSq α = 1 := fun α hα => rootSet_normSq (hAel α hα).1
  let WA := weylSubgroup A hA1
  have hWAK : WA ≤ K := weylSubgroup_le (fun α hα => (hAel α hα).1)
  let Φfin : Finset (Fin n → ℝ) := (rootSet_finite hfin).toFinset
  intro u hu
  let Orb : Finset (Fin n → ℝ) :=
    Φfin.filter (fun v => 0 < dot v t ∧
      ∃ w ∈ WA, v = w.1.mulVec u ∨ v = w.1.mulVec (-u))
  have hOrb_ne : Orb.Nonempty := by
    rcases lt_or_gt_of_ne (ht' u hu) with hneg | hpos
    · refine ⟨-u, Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr (rootSet_neg_mem hu),
        by rw [dot_neg_left]; linarith, ⟨1, WA.one_mem, Or.inr (by simp)⟩⟩⟩
    · refine ⟨u, Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr hu,
        hpos, ⟨1, WA.one_mem, Or.inl (by simp)⟩⟩⟩
  obtain ⟨v, hv_mem, hv_min⟩ := Finset.exists_min_image Orb (fun v => dot v t) hOrb_ne
  obtain ⟨hvΦ, hv_pos, w0, hw0WA, hv_eq⟩ := Finset.mem_filter.mp hv_mem
  have hv_root : v ∈ rootSet K := (Set.Finite.mem_toFinset _).mp hvΦ
  obtain ⟨c, hc0, hv_sum⟩ := hAcone v hv_root hv_pos
  have hex_α : ∃ α ∈ A, 0 < c α ∧ 0 < dot α v := by
    have hsum1 : ∑ α ∈ A, c α * dot α v = 1 := by
      have h1 : dot (∑ α ∈ A, c α • α) v = 1 := by
        rw [← hv_sum]
        exact rootSet_normSq hv_root
      simpa [dot_sum_left, dot_smul_left] using h1
    by_contra hall
    push_neg at hall
    have hle0 : ∑ α ∈ A, c α * dot α v ≤ 0 := by
      refine Finset.sum_nonpos fun α hα => ?_
      by_cases hc : c α = 0
      · simp [hc]
      · have hcpos : 0 < c α := lt_of_le_of_ne (hc0 α hα) (Ne.symm hc)
        exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hcpos) (hall α hα hcpos)
    linarith
  obtain ⟨α, hα, hcα_pos, hdot_pos⟩ := hex_α
  by_cases hother : ∃ β ∈ A, β ≠ α ∧ 0 < c β
  · exfalso
    obtain ⟨β, hβ, hβα, hcβ_pos⟩ := hother
    let v' := (reflMat α).mulVec v
    have hv'_root : v' ∈ rootSet K := rootSet_refl_mem (hAel α hα).1 hv_root
    have hv'_pos : 0 < dot v' t := by
      rcases lt_or_gt_of_ne (ht' v' hv'_root) with hneg | hpos
      · exfalso
        obtain ⟨d, hd0, hdsum⟩ := hAcone (-v') (rootSet_neg_mem hv'_root) (by rw [dot_neg_left]; linarith)
        let f : (Fin n → ℝ) → ℝ := fun γ =>
          c γ + d γ - (if γ = α then 2 * dot α v else 0)
        have hf_sum : ∑ γ ∈ A, f γ • γ = 0 := by
          have h1 : ∑ γ ∈ A, f γ • γ = v' + (-v') := by
            simp only [f, sub_smul, add_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
            have hite : ∑ γ ∈ A, (if γ = α then 2 * dot α v else 0) • γ = (2 * dot α v) • α := by
              rw [Finset.sum_eq_single α]
              · simp
              · intro γ _ hγα; simp [hγα]
              · intro h; exact absurd hα h
            rw [hite, ← hv_sum, ← hdsum]
            simp only [v', reflMat_mulVec]; abel
          rw [h1, add_neg_cancel]
        have hfβ := hlin f hf_sum β hβ
        simp only [f, if_neg hβα, sub_zero] at hfβ
        linarith [hd0 β hβ]
      · exact hpos
    have hv'_Orb : v' ∈ Orb := by
      refine Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr hv'_root, hv'_pos, ?_⟩
      refine ⟨reflOrth α (hA1 α hα) * w0, WA.mul_mem (reflOrth_mem_weylSubgroup hA1 hα) hw0WA, ?_⟩
      rcases hv_eq with h1 | h1
      · left; change (reflMat α).mulVec v = (reflMat α * w0.1).mulVec u
        rw [← Matrix.mulVec_mulVec, ← h1]
      · right; change (reflMat α).mulVec v = (reflMat α * w0.1).mulVec (-u)
        rw [← Matrix.mulVec_mulVec, ← h1]
    have hlt : dot v' t < dot v t := by
      simp only [v', reflMat_mulVec, dot_sub_left, dot_smul_left]
      have : 0 < 2 * dot α v * dot α t := mul_pos (by linarith) (hAel α hα).2
      linarith
    linarith [hv_min v' hv'_Orb]
  · push_neg at hother
    have hv_eq_α : v = c α • α := by
      rw [hv_sum, Finset.sum_eq_single α]
      · intro β hβ hβα
        have hle : c β ≤ 0 := hother β hβ hβα
        have heq0 : c β = 0 := le_antisymm hle (hc0 β hβ)
        simp [heq0]
      · intro h; exact absurd hα h
    have hcα_eq1 : c α = 1 := by
      have h1 : normSq v = 1 := rootSet_normSq hv_root
      rw [hv_eq_α, normSq_smul, hA1 α hα, mul_one] at h1
      nlinarith
    rw [hcα_eq1, one_smul] at hv_eq_α
    rcases hv_eq with h1 | h1
    · refine ⟨w0⁻¹, WA.inv_mem hw0WA, α, hα, ?_⟩
      rw [← hv_eq_α, h1, orth_inv_val, Matrix.mulVec_mulVec, orth_transpose_mul_val, Matrix.one_mulVec]
    · refine ⟨w0⁻¹ * reflOrth α (hA1 α hα),
        WA.mul_mem (WA.inv_mem hw0WA) (reflOrth_mem_weylSubgroup hA1 hα), α, hα, ?_⟩
      change u = (w0⁻¹.1 * reflMat α).mulVec α
      rw [← Matrix.mulVec_mulVec, reflMat_mulVec]
      have hαα : dot α α = 1 := hA1 α hα
      rw [hαα]
      have hnegα : α - ((2 : ℝ) * 1) • α = -α := by
        funext k; simp only [Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; ring
      rw [hnegα, Matrix.mulVec_neg, ← hv_eq_α, h1, Matrix.mulVec_neg, Matrix.mulVec_neg, neg_neg,
        orth_inv_val, Matrix.mulVec_mulVec, orth_transpose_mul_val, Matrix.one_mulVec]

lemma reflOrth_mem_weylSubgroup_of_root
    {K : Subgroup (Matrix.orthogonalGroup (Fin n) ℝ)}
    (hfin : (K : Set (Matrix.orthogonalGroup (Fin n) ℝ)).Finite)
    {t : Fin n → ℝ} {A : Finset (Fin n → ℝ)}
    (ht' : ∀ u ∈ rootSet K, dot u t ≠ 0)
    (hAel : ∀ α ∈ A, α ∈ rootSet K ∧ 0 < dot α t)
    (hAcone : ∀ u ∈ rootSet K, 0 < dot u t → InCone A u)
    (hlin : ∀ c : (Fin n → ℝ) → ℝ, ∑ α ∈ A, c α • α = 0 → ∀ α ∈ A, c α = 0)
    {u : Fin n → ℝ} (hu : u ∈ rootSet K) :
    reflOrth u (rootSet_normSq hu) ∈ weylSubgroup A (fun α hα => rootSet_normSq (hAel α hα).1) := by
  let hA1 : ∀ α ∈ A, normSq α = 1 := fun α hα => rootSet_normSq (hAel α hα).1
  obtain ⟨w, hwWA, α, hα, hu_eq⟩ := root_in_weylSubgroup_orbit hfin ht' hAel hAcone hlin u hu
  have hconj := reflOrth_conj w (hA1 α hα)
  have hmem : w * reflOrth α (hA1 α hα) * w⁻¹ ∈ weylSubgroup A hA1 :=
    (weylSubgroup A hA1).mul_mem ((weylSubgroup A hA1).mul_mem hwWA (reflOrth_mem_weylSubgroup hA1 hα))
      ((weylSubgroup A hA1).inv_mem hwWA)
  rw [hconj] at hmem
  convert hmem using 1
  apply Subtype.ext
  simp [reflOrth_val, hu_eq]

lemma signedPerms_subset_weylSubgroup
    {K : Subgroup (Matrix.orthogonalGroup (Fin n) ℝ)}
    (hfin : (K : Set (Matrix.orthogonalGroup (Fin n) ℝ)).Finite)
    (hB : signedPerms n ⊆ (K : Set (Matrix.orthogonalGroup (Fin n) ℝ)))
    {t : Fin n → ℝ} {A : Finset (Fin n → ℝ)}
    (ht' : ∀ u ∈ rootSet K, dot u t ≠ 0)
    (hAel : ∀ α ∈ A, α ∈ rootSet K ∧ 0 < dot α t)
    (hAcone : ∀ u ∈ rootSet K, 0 < dot u t → InCone A u)
    (hlin : ∀ c : (Fin n → ℝ) → ℝ, ∑ α ∈ A, c α • α = 0 → ∀ α ∈ A, c α = 0) :
    signedPerms n ⊆ (weylSubgroup A (fun α hα => rootSet_normSq (hAel α hα).1) :
      Set (Matrix.orthogonalGroup (Fin n) ℝ)) := by
  refine signedPerms_subset_of_refls (fun k => ?_) (fun i j hij => ?_)
  · exact reflOrth_mem_weylSubgroup_of_root hfin ht' hAel hAcone hlin
      (ΦB_subset_rootSet hB (Or.inl ⟨k, Or.inl rfl⟩))
  · have hswap_mem : swapUnit i j ∈ rootSet K :=
      ⟨normSq_swapUnit hij, hB (swapMat_mem_signedPerms hij)⟩
    exact reflOrth_mem_weylSubgroup_of_root hfin ht' hAel hAcone hlin hswap_mem

lemma root_dot_mem_subring
    {K : Subgroup (Matrix.orthogonalGroup (Fin n) ℝ)}
    (hfin : (K : Set (Matrix.orthogonalGroup (Fin n) ℝ)).Finite)
    {t : Fin n → ℝ} {A : Finset (Fin n → ℝ)}
    (ht' : ∀ u ∈ rootSet K, dot u t ≠ 0)
    (hAel : ∀ α ∈ A, α ∈ rootSet K ∧ 0 < dot α t)
    (hAcone : ∀ u ∈ rootSet K, 0 < dot u t → InCone A u)
    (hlin : ∀ c : (Fin n → ℝ) → ℝ, ∑ α ∈ A, c α • α = 0 → ∀ α ∈ A, c α = 0)
    (S : Subring ℝ)
    (hS : ∀ α ∈ A, ∀ β ∈ A, 2 * dot α β ∈ S)
    {u v : Fin n → ℝ} (hu : u ∈ rootSet K) (hv : v ∈ rootSet K) :
    2 * dot u v ∈ S := by
  classical
  let hA1 : ∀ α ∈ A, normSq α = 1 := fun α hα => rootSet_normSq (hAel α hα).1
  let WA := weylSubgroup A hA1
  let InLattice : (Fin n → ℝ) → Prop := fun x =>
    ∃ c : (Fin n → ℝ) → ℝ, (∀ α ∈ A, c α ∈ S) ∧ x = ∑ α ∈ A, c α • α
  have hrefl_pres : ∀ α ∈ A, ∀ x, InLattice x → InLattice ((reflMat α).mulVec x) := by
    intro α hα x ⟨c, hcS, hx⟩
    subst hx
    refine ⟨fun γ => c γ - if γ = α then ∑ β ∈ A, c β * (2 * dot α β) else 0, fun γ hγ => ?_, ?_⟩
    · refine S.sub_mem (hcS γ hγ) ?_
      split_ifs
      · exact S.sum_mem fun β hβ => S.mul_mem (hcS β hβ) (hS α hα β hβ)
      · exact S.zero_mem
    · rw [reflMat_mulVec, dot_sum_right]
      simp only [sub_smul, Finset.sum_sub_distrib]
      congr 1
      symm
      rw [Finset.sum_eq_single α]
      · simp only [if_pos rfl]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [dot_smul_right]; ring
      · intro γ _ hγα; simp [hγα]
      · intro h; exact absurd hα h
  have hWA_pres : ∀ w ∈ WA, (∀ x, InLattice x → InLattice (w.1.mulVec x)) ∧
      (∀ x, InLattice x → InLattice (w⁻¹.1.mulVec x)) := by
    intro w hw
    refine Subgroup.closure_induction (p := fun w _ =>
      (∀ x, InLattice x → InLattice (w.1.mulVec x)) ∧
      (∀ x, InLattice x → InLattice (w⁻¹.1.mulVec x))) ?_ ?_ ?_ ?_ hw
    · rintro g ⟨α, hα, rfl⟩
      have hinv : (reflOrth α (hA1 α hα))⁻¹ = reflOrth α (hA1 α hα) := by
        apply Subtype.ext; exact reflMat_transpose α
      rw [hinv]
      exact ⟨hrefl_pres α hα, hrefl_pres α hα⟩
    · exact ⟨fun x hx => by simpa using hx, fun x hx => by simpa using hx⟩
    · intro a b _ _ ha hb
      refine ⟨fun x hx => ?_, fun x hx => ?_⟩
      · change (a.1 * b.1).mulVec x |> InLattice
        rw [← Matrix.mulVec_mulVec]; exact ha.1 _ (hb.1 x hx)
      · rw [_root_.mul_inv_rev]
        change (b⁻¹.1 * a⁻¹.1).mulVec x |> InLattice
        rw [← Matrix.mulVec_mulVec]; exact hb.2 _ (ha.2 x hx)
    · intro a _ ha
      exact ⟨ha.2, by simpa [inv_inv] using ha.1⟩
  have hroot_lat : ∀ x ∈ rootSet K, InLattice x := by
    intro x hx
    obtain ⟨w, hwWA, α, hα, rfl⟩ := root_in_weylSubgroup_orbit hfin ht' hAel hAcone hlin x hx
    refine (hWA_pres w hwWA).1 α ⟨fun γ => if γ = α then 1 else 0, fun γ _ => ?_, ?_⟩
    · dsimp only
      split_ifs
      · exact S.one_mem
      · exact S.zero_mem
    · rw [Finset.sum_eq_single α]
      · simp
      · intro γ _ hγα; simp [hγα]
      · intro h; exact absurd hα h
  obtain ⟨c, hcS, rfl⟩ := hroot_lat u hu
  obtain ⟨d, hdS, rfl⟩ := hroot_lat v hv
  rw [dot_sum_left, Finset.mul_sum]
  refine S.sum_mem fun α hα => ?_
  rw [dot_sum_right, Finset.mul_sum]
  refine S.sum_mem fun β hβ => ?_
  rw [dot_smul_left, dot_smul_right]
  have heq : 2 * (c α * (d β * dot α β)) = c α * d β * (2 * dot α β) := by ring
  rw [heq]
  exact S.mul_mem (S.mul_mem (hcS α hα) (hdS β hβ)) (hS α hα β hβ)

end FiniteRoots

/-! ### Section 4B: Coxeter graph classification and finite subgroup theorem -/

section CoxeterFinite

variable {n : ℕ}

lemma sqrt_two_not_int : ¬ ∃ k : ℤ, (k : ℝ) = Real.sqrt 2 := by
  rintro ⟨k, hk⟩
  have hsqR : ((k : ℝ) ^ 2) = 2 := by rw [hk, Real.sq_sqrt (by norm_num)]
  have hsqZ : k ^ 2 = 2 := by exact_mod_cast hsqR
  have habs : k.natAbs ^ 2 = 2 := by
    have : (k.natAbs : ℤ) ^ 2 = 2 := by simpa [Int.natAbs_sq] using hsqZ
    exact_mod_cast this
  rcases (by omega : k.natAbs = 0 ∨ k.natAbs = 1 ∨ 2 ≤ k.natAbs) with h | h | h
  · simp [h] at habs
  · simp [h] at habs
  · nlinarith

lemma not_sq_eq_five_mul_sq : ∀ b a : ℕ, 0 < b → a ^ 2 ≠ 5 * b ^ 2 := by
  intro b
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro a hb hEq
    have h5a2 : 5 ∣ a ^ 2 := ⟨b ^ 2, hEq⟩
    have h5a : 5 ∣ a := (Nat.prime_five).dvd_of_dvd_pow h5a2
    obtain ⟨a', rfl⟩ := h5a
    have hb2 : b ^ 2 = 5 * a' ^ 2 := by linarith
    have h5b2 : 5 ∣ b ^ 2 := ⟨a' ^ 2, hb2⟩
    have h5b : 5 ∣ b := (Nat.prime_five).dvd_of_dvd_pow h5b2
    obtain ⟨b', rfl⟩ := h5b
    have hb'pos : 0 < b' := by omega
    have hb'lt : b' < 5 * b' := by omega
    have hEq' : a' ^ 2 = 5 * b' ^ 2 := by linarith
    exact ih b' hb'lt a' hb'pos hEq'

lemma sqrt_two_not_in_Zphi :
    ¬ ∃ a b : ℤ, (a : ℝ) + (b : ℝ) * ((1 + Real.sqrt 5) / 2) = Real.sqrt 2 := by
  rintro ⟨a, b, hab⟩
  have h2 : ((2 * a + b : ℤ) : ℝ) + (b : ℝ) * Real.sqrt 5 = 2 * Real.sqrt 2 := by
    push_cast; linarith
  have hsq : (((2 * a + b : ℤ) : ℝ) + (b : ℝ) * Real.sqrt 5) ^ 2 = 8 := by
    rw [h2]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hexp : (((2 * a + b : ℤ) : ℝ) ^ 2 + 5 * (b : ℝ) ^ 2) +
      2 * ((2 * a + b : ℤ) : ℝ) * (b : ℝ) * Real.sqrt 5 = 8 := by
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    nlinarith
  by_cases hb0 : b = 0
  · subst hb0
    have h2a : ((2 * a : ℤ) : ℝ) ^ 2 = 8 := by simpa using hsq
    have ha2' : (2 * a) ^ 2 = 8 := by exact_mod_cast h2a
    have ha2 : a ^ 2 = 2 := by linarith
    have hna : a.natAbs ^ 2 = 2 := by
      have h1 : (a.natAbs : ℤ) ^ 2 = 2 := by simpa [Int.natAbs_sq] using ha2
      exact_mod_cast h1
    rcases (by omega : a.natAbs = 0 ∨ a.natAbs = 1 ∨ 2 ≤ a.natAbs) with h | h | h
    · simp [h] at hna
    · simp [h] at hna
    · nlinarith
  · by_cases hc0 : 2 * a + b = 0
    · rw [hc0] at hexp
      simp only [Int.cast_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add, mul_zero, zero_mul,
        add_zero] at hexp
      have hb2 : 5 * b ^ 2 = 8 := by exact_mod_cast hexp
      have hnb : 5 * b.natAbs ^ 2 = 8 := by
        have h1 : 5 * (b.natAbs : ℤ) ^ 2 = 8 := by simpa [Int.natAbs_sq] using hb2
        exact_mod_cast h1
      rcases (by omega : b.natAbs = 0 ∨ b.natAbs = 1 ∨ 2 ≤ b.natAbs) with h | h | h
      · simp [h] at hnb
      · simp [h] at hnb
      · nlinarith
    · let p : ℤ := 8 - (2 * a + b) ^ 2 - 5 * b ^ 2
      let q : ℤ := 2 * (2 * a + b) * b
      have hqne : q ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hc0) hb0
      have hpqR : (q : ℝ) * Real.sqrt 5 = (p : ℝ) := by
        simp only [p, q]; push_cast at hexp ⊢; linarith
      have hsq5 : (p : ℝ) ^ 2 = 5 * (q : ℝ) ^ 2 := by
        rw [← hpqR, mul_pow, Real.sq_sqrt (by norm_num)]; ring
      have hsq5Z : p ^ 2 = 5 * q ^ 2 := by exact_mod_cast hsq5
      have hsq5N : p.natAbs ^ 2 = 5 * q.natAbs ^ 2 := by
        have h1 : (p.natAbs : ℤ) ^ 2 = 5 * (q.natAbs : ℤ) ^ 2 := by
          simpa [Int.natAbs_sq] using hsq5Z
        exact_mod_cast h1
      exact not_sq_eq_five_mul_sq q.natAbs p.natAbs (Int.natAbs_pos.mpr hqne) hsq5N

def ZPhiSubring : Subring ℝ where
  carrier := {x | ∃ a b : ℤ, x = (a : ℝ) + (b : ℝ) * ((1 + Real.sqrt 5) / 2)}
  zero_mem' := ⟨0, 0, by simp⟩
  one_mem' := ⟨1, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
    refine ⟨a₁ + a₂, b₁ + b₂, ?_⟩
    push_cast; ring
  neg_mem' := by
    rintro _ ⟨a, b, rfl⟩
    refine ⟨-a, -b, ?_⟩
    push_cast; ring
  mul_mem' := by
    rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
    refine ⟨a₁ * a₂ + b₁ * b₂, a₁ * b₂ + b₁ * a₂ + b₁ * b₂, ?_⟩
    have hφ : ((1 + Real.sqrt 5) / 2) ^ 2 = (1 + Real.sqrt 5) / 2 + 1 := by
      have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      nlinarith
    calc ((a₁ : ℝ) + (b₁ : ℝ) * ((1 + Real.sqrt 5) / 2)) *
          ((a₂ : ℝ) + (b₂ : ℝ) * ((1 + Real.sqrt 5) / 2))
        = (a₁ : ℝ) * (a₂ : ℝ) + ((a₁ : ℝ) * (b₂ : ℝ) + (b₁ : ℝ) * (a₂ : ℝ)) * ((1 + Real.sqrt 5) / 2) +
          (b₁ : ℝ) * (b₂ : ℝ) * ((1 + Real.sqrt 5) / 2) ^ 2 := by ring
      _ = ((a₁ * a₂ + b₁ * b₂ : ℤ) : ℝ) +
          ((a₁ * b₂ + b₁ * a₂ + b₁ * b₂ : ℤ) : ℝ) * ((1 + Real.sqrt 5) / 2) := by
          rw [hφ]; push_cast; ring

lemma neg_cos_pi_div_le_of_le {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    -Real.cos (Real.pi / (b : ℝ)) ≤ -Real.cos (Real.pi / (a : ℝ)) := by
  have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hb0 : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have habR : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
  have hdiv : Real.pi / (b : ℝ) ≤ Real.pi / (a : ℝ) :=
    div_le_div_of_nonneg_left (le_of_lt Real.pi_pos) ha0 habR
  have h1 : 0 ≤ Real.pi / (b : ℝ) := div_nonneg (le_of_lt Real.pi_pos) (le_of_lt hb0)
  have h2 : Real.pi / (a : ℝ) ≤ Real.pi := by
    exact div_le_self (le_of_lt Real.pi_pos) (by exact_mod_cast (by omega : 1 ≤ a))
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi h1 h2 hdiv
  linarith

lemma neg_cos_pi_div_inj {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (h : -Real.cos (Real.pi / (a : ℝ)) = -Real.cos (Real.pi / (b : ℝ))) : a = b := by
  have hcos : Real.cos (Real.pi / (a : ℝ)) = Real.cos (Real.pi / (b : ℝ)) := by linarith
  have ha_mem : Real.pi / (a : ℝ) ∈ Set.Icc 0 Real.pi :=
    ⟨div_nonneg (le_of_lt Real.pi_pos) (Nat.cast_nonneg a),
     div_le_self (le_of_lt Real.pi_pos) (by exact_mod_cast (by omega : 1 ≤ a))⟩
  have hb_mem : Real.pi / (b : ℝ) ∈ Set.Icc 0 Real.pi :=
    ⟨div_nonneg (le_of_lt Real.pi_pos) (Nat.cast_nonneg b),
     div_le_self (le_of_lt Real.pi_pos) (by exact_mod_cast (by omega : 1 ≤ b))⟩
  have heq : Real.pi / (a : ℝ) = Real.pi / (b : ℝ) :=
    Real.strictAntiOn_cos.injOn ha_mem hb_mem hcos
  have ha0 : (a : ℝ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
  have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  have hR : (a : ℝ) = (b : ℝ) := by
    have h1 := congr_arg (fun x => x * (a : ℝ) * (b : ℝ)) heq
    field_simp [ha0, hb0] at h1
    exact h1.symm
  exact_mod_cast hR

lemma pos_def_indexed {k : ℕ} (α : Fin n → (Fin n → ℝ))
    (hα1 : ∀ i, normSq (α i) = 1)
    (hdot_le0 : ∀ i j, i ≠ j → dot (α i) (α j) ≤ 0)
    (hlin : ∀ c : Fin n → ℝ, ∑ i : Fin n, c i • α i = 0 → ∀ i, c i = 0)
    (p : Fin k → Fin n) (hp : Function.Injective p)
    (x : Fin k → ℝ) (hx_nn : ∀ r, 0 ≤ x r) (hx_ne : ∃ r, x r ≠ 0)
    (E : Finset (Fin k × Fin k))
    (hE_off : ∀ e ∈ E, e.1 ≠ e.2)
    (w : Fin k × Fin k → ℝ)
    (hw_le : ∀ e ∈ E, dot (α (p e.1)) (α (p e.2)) ≤ -w e) :
    0 < ∑ r : Fin k, (x r) ^ 2 - ∑ e ∈ E, w e * x e.1 * x e.2 := by
  classical
  let v : Fin n → ℝ := ∑ r : Fin k, x r • α (p r)
  have hv_ne : v ≠ 0 := by
    intro hv0
    let c : Fin n → ℝ := fun i => ∑ r : Fin k, if p r = i then x r else 0
    have hc_sum : ∑ i : Fin n, c i • α i = 0 := by
      have heq : ∑ i : Fin n, c i • α i = v := by
        simp only [c, v, Finset.sum_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_eq_single (p r)]
        · simp
        · intro i _ hi; simp [Ne.symm hi]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [heq, hv0]
    obtain ⟨r₀, hr₀⟩ := hx_ne
    have hc0 := hlin c hc_sum (p r₀)
    have hcr : c (p r₀) = x r₀ := by
      simp only [c]
      rw [Finset.sum_eq_single r₀]
      · simp
      · intro r _ hrr₀; rw [if_neg (fun h => hrr₀ (hp h))]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hcr] at hc0
    exact hr₀ hc0
  have hns_pos : 0 < normSq v :=
    lt_of_le_of_ne (normSq_nonneg v) (Ne.symm (mt (normSq_eq_zero_iff v).mp hv_ne))
  have hns_eq : normSq v =
      ∑ r : Fin k, (x r) ^ 2 +
      ∑ e ∈ (Finset.univ : Finset (Fin k × Fin k)).filter (fun e => e.1 ≠ e.2),
        x e.1 * x e.2 * dot (α (p e.1)) (α (p e.2)) := by
    have hns1 : normSq v = ∑ r : Fin k, ∑ s : Fin k, x r * (x s * dot (α (p r)) (α (p s))) := by
      change dot (∑ r : Fin k, x r • α (p r)) (∑ s : Fin k, x s • α (p s)) = _
      rw [dot_sum_left]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [dot_sum_right]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [dot_smul_left, dot_smul_right]
    rw [hns1]
    have hsplit : ∑ r : Fin k, ∑ s : Fin k, x r * (x s * dot (α (p r)) (α (p s))) =
        ∑ e : Fin k × Fin k, x e.1 * x e.2 * dot (α (p e.1)) (α (p e.2)) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
    rw [hsplit]
    have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin k × Fin k))
      (fun e => e.1 = e.2) (fun e => x e.1 * x e.2 * dot (α (p e.1)) (α (p e.2)))).symm
    rw [hpart]
    congr 1
    have hdiag : ∑ e ∈ (Finset.univ : Finset (Fin k × Fin k)).filter (fun e => e.1 = e.2),
        x e.1 * x e.2 * dot (α (p e.1)) (α (p e.2)) =
        ∑ r : Fin k, (x r) ^ 2 := by
      refine Finset.sum_bij (fun e _ => e.1) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro e₁ he₁ e₂ he₂ h1
        have h1' := (Finset.mem_filter.mp he₁).2
        have h2' := (Finset.mem_filter.mp he₂).2
        exact Prod.ext h1 (h1'.symm.trans (h1.trans h2'))
      · intro r _
        exact ⟨(r, r), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
      · intro e he
        have h1' := (Finset.mem_filter.mp he).2
        rw [← h1']
        have hn1 : dot (α (p e.1)) (α (p e.1)) = 1 := hα1 (p e.1)
        rw [hn1]; ring
    exact hdiag
  have hsubE : E ⊆ (Finset.univ : Finset (Fin k × Fin k)).filter (fun e => e.1 ≠ e.2) := by
    intro e he; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hE_off e he⟩
  have hoff_le : ∑ e ∈ (Finset.univ : Finset (Fin k × Fin k)).filter (fun e => e.1 ≠ e.2),
      x e.1 * x e.2 * dot (α (p e.1)) (α (p e.2)) ≤
      ∑ e ∈ E, -(w e * x e.1 * x e.2) := by
    have hsplit_E : ∑ e ∈ (Finset.univ : Finset (Fin k × Fin k)).filter (fun e => e.1 ≠ e.2),
        x e.1 * x e.2 * dot (α (p e.1)) (α (p e.2)) =
        ∑ e ∈ E, x e.1 * x e.2 * dot (α (p e.1)) (α (p e.2)) +
        ∑ e ∈ ((Finset.univ : Finset (Fin k × Fin k)).filter (fun e => e.1 ≠ e.2)) \ E,
          x e.1 * x e.2 * dot (α (p e.1)) (α (p e.2)) :=
      (Finset.sum_sdiff hsubE).symm.trans (add_comm _ _)
    rw [hsplit_E]
    have hrest : ∑ e ∈ ((Finset.univ : Finset (Fin k × Fin k)).filter (fun e => e.1 ≠ e.2)) \ E,
        x e.1 * x e.2 * dot (α (p e.1)) (α (p e.2)) ≤ 0 := by
      refine Finset.sum_nonpos fun e he => ?_
      have hne : e.1 ≠ e.2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).2
      have hne_p : p e.1 ≠ p e.2 := fun h => hne (hp h)
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hx_nn e.1) (hx_nn e.2))
        (hdot_le0 (p e.1) (p e.2) hne_p)
    have hEsum : ∑ e ∈ E, x e.1 * x e.2 * dot (α (p e.1)) (α (p e.2)) ≤
        ∑ e ∈ E, -(w e * x e.1 * x e.2) := by
      refine Finset.sum_le_sum fun e he => ?_
      have h1 := mul_le_mul_of_nonneg_left (hw_le e he) (mul_nonneg (hx_nn e.1) (hx_nn e.2))
      linarith
    linarith
  rw [Finset.sum_neg_distrib] at hoff_le
  linarith

def IsSimplePath (adj : Fin n → Fin n → Prop) {L : ℕ} (p : Fin (L + 1) → Fin n) : Prop :=
  Function.Injective p ∧ ∀ r : Fin L, adj (p r.castSucc) (p r.succ)

lemma exists_walk_of_reflTransGen (adj : Fin n → Fin n → Prop) {u v : Fin n}
    (h : Relation.ReflTransGen adj u v) :
    ∃ (L : ℕ) (p : Fin (L + 1) → Fin n),
      p ⟨0, Nat.succ_pos L⟩ = u ∧ p ⟨L, Nat.lt_succ_self L⟩ = v ∧
      ∀ r : Fin L, adj (p r.castSucc) (p r.succ) := by
  induction h with
  | refl =>
    exact ⟨0, fun _ => u, rfl, rfl, fun r => Fin.elim0 r⟩
  | @tail b c hab hbc ih =>
    obtain ⟨L, p, hp0, hpL, hadj⟩ := ih
    let p' : Fin (L + 2) → Fin n := fun i => if h : i.1 < L + 1 then p ⟨i.1, h⟩ else c
    refine ⟨L + 1, p', ?_, ?_, ?_⟩
    · simp only [p', Nat.succ_pos, dite_true]; exact hp0
    · simp only [p', lt_irrefl, dite_false]
    · intro r
      have hr_lt : r.1 < L + 1 := r.2
      by_cases hr : r.1 < L
      · have h1 : p' r.castSucc = p ⟨r.1, by omega⟩ := by
          simp only [p', Fin.val_castSucc, hr_lt, dite_true]
        have h2 : p' r.succ = p ⟨r.1 + 1, by omega⟩ := by
          simp only [p', Fin.val_succ, show r.1 + 1 < L + 1 by omega, dite_true]
        rw [h1, h2]
        exact hadj ⟨r.1, hr⟩
      · have hrL : r.1 = L := by omega
        have h1 : p' r.castSucc = p ⟨L, Nat.lt_succ_self L⟩ := by
          simp only [p', Fin.val_castSucc, hr_lt, dite_true]
          congr 1; exact Fin.ext hrL
        have h2 : p' r.succ = c := by
          simp only [p', Fin.val_succ, show ¬ (r.1 + 1 < L + 1) by omega, dite_false]
        rw [h1, h2, hpL]
        exact hbc

lemma exists_shortest_path_between_sets (adj : Fin n → Fin n → Prop)
    (hconn : ∀ x y : Fin n, Relation.ReflTransGen adj x y)
    (S T : Set (Fin n)) (hS : S.Nonempty) (hT : T.Nonempty) :
    ∃ (L : ℕ) (p : Fin (L + 1) → Fin n),
      p ⟨0, Nat.succ_pos L⟩ ∈ S ∧ p ⟨L, Nat.lt_succ_self L⟩ ∈ T ∧
      IsSimplePath adj p ∧
      (∀ r : Fin (L + 1), 0 < r.1 → p r ∉ S) ∧
      (∀ r : Fin (L + 1), r.1 < L → p r ∉ T) := by
  classical
  have hex : ∃ L : ℕ, ∃ p : Fin (L + 1) → Fin n,
      p ⟨0, Nat.succ_pos L⟩ ∈ S ∧ p ⟨L, Nat.lt_succ_self L⟩ ∈ T ∧
      ∀ r : Fin L, adj (p r.castSucc) (p r.succ) := by
    obtain ⟨u, hu⟩ := hS
    obtain ⟨v, hv⟩ := hT
    obtain ⟨L, p, hp0, hpL, hadj⟩ := exists_walk_of_reflTransGen adj (hconn u v)
    exact ⟨L, p, by rwa [hp0], by rwa [hpL], hadj⟩
  let L := Nat.find hex
  obtain ⟨p, hp0, hpL, hadj⟩ := Nat.find_spec hex
  have hmin : ∀ L' < L, ¬ ∃ q : Fin (L' + 1) → Fin n,
      q ⟨0, Nat.succ_pos L'⟩ ∈ S ∧ q ⟨L', Nat.lt_succ_self L'⟩ ∈ T ∧
      ∀ r : Fin L', adj (q r.castSucc) (q r.succ) :=
    fun L' hL' => Nat.find_min hex hL'
  have hinj : Function.Injective p := by
    have hcut : ∀ a b : Fin (L + 1), p a = p b → a.1 < b.1 → False := by
      intro a b hab hlt
      have hb_le : b.1 ≤ L := Nat.lt_succ_iff.mp b.2
      let L' := L - (b.1 - a.1)
      have hL'def : L' = L - (b.1 - a.1) := rfl
      have hL'lt : L' < L := by omega
      let q : Fin (L' + 1) → Fin n := fun i =>
        if h : i.1 ≤ a.1 then p ⟨i.1, by omega⟩ else p ⟨i.1 + (b.1 - a.1), by omega⟩
      apply hmin L' hL'lt
      refine ⟨q, ?_, ?_, ?_⟩
      · simp only [q, Nat.zero_le, dite_true]; exact hp0
      · by_cases hL'a : L' ≤ a.1
        · have hbL : b.1 = L := by omega
          have hL'eq : L' = a.1 := by omega
          simp only [q, hL'a, dite_true]
          have hpa : p ⟨L', by omega⟩ = p a := by congr 1; exact Fin.ext hL'eq
          have hpb : p b = p ⟨L, Nat.lt_succ_self L⟩ := by congr 1; exact Fin.ext hbL
          rw [hpa, hab, hpb]; exact hpL
        · simp only [q, hL'a, dite_false]
          have heq : L' + (b.1 - a.1) = L := by omega
          have : p ⟨L' + (b.1 - a.1), by omega⟩ = p ⟨L, Nat.lt_succ_self L⟩ := by
            congr 1; exact Fin.ext heq
          rw [this]; exact hpL
      · intro r
        have hr_lt : r.1 < L' := r.2
        by_cases hr1 : r.1 + 1 ≤ a.1
        · have hr0 : r.1 ≤ a.1 := by omega
          simp only [q, Fin.val_castSucc, Fin.val_succ, hr0, hr1, dite_true]
          exact hadj ⟨r.1, by omega⟩
        · by_cases hr0 : r.1 ≤ a.1
          · have hra : r.1 = a.1 := by omega
            have hb_lt : b.1 < L := by omega
            simp only [q, Fin.val_castSucc, Fin.val_succ, hr0, hr1, dite_true, dite_false]
            have hpa : p ⟨r.1, by omega⟩ = p a := by congr 1; exact Fin.ext hra
            have hpb : p ⟨r.1 + 1 + (b.1 - a.1), by omega⟩ = p ⟨b.1 + 1, by omega⟩ := by
              congr 1; exact Fin.ext (by dsimp; omega)
            rw [hpa, hab, hpb]
            exact hadj ⟨b.1, hb_lt⟩
          · simp only [q, Fin.val_castSucc, Fin.val_succ, hr0, hr1, dite_false]
            have hstep : r.1 + 1 + (b.1 - a.1) = (r.1 + (b.1 - a.1)) + 1 := by omega
            have heq : p ⟨r.1 + 1 + (b.1 - a.1), by omega⟩ =
                p ⟨(r.1 + (b.1 - a.1)) + 1, by omega⟩ := by congr 1; exact Fin.ext hstep
            rw [heq]
            have hrb_lt : r.1 + (b.1 - a.1) < L := by omega
            exact hadj ⟨r.1 + (b.1 - a.1), hrb_lt⟩
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · exact hcut a b hab hlt
    · exact hcut b a hab.symm hlt
  have hnotS : ∀ r : Fin (L + 1), 0 < r.1 → p r ∉ S := by
    intro r hr hprS
    have hr_le : r.1 ≤ L := Nat.lt_succ_iff.mp r.2
    let L' := L - r.1
    have hL'def : L' = L - r.1 := rfl
    have hL'lt : L' < L := by omega
    apply hmin L' hL'lt
    refine ⟨fun i => p ⟨i.1 + r.1, by have := i.2; omega⟩, ?_, ?_, ?_⟩
    · change p ⟨0 + r.1, _⟩ ∈ S
      convert hprS using 2
      exact Fin.ext (Nat.zero_add r.1)
    · change p ⟨L' + r.1, _⟩ ∈ T
      convert hpL using 2
      exact Fin.ext (Nat.sub_add_cancel hr_le)
    · intro i
      have hi_lt : i.1 < L' := i.2
      change adj (p ⟨i.1 + r.1, _⟩) (p ⟨i.1 + 1 + r.1, _⟩)
      have h := hadj ⟨i.1 + r.1, by omega⟩
      have h1 : (⟨i.1 + r.1, by omega⟩ : Fin L).castSucc = (⟨i.1 + r.1, by omega⟩ : Fin (L + 1)) := rfl
      have h2 : (⟨i.1 + r.1, by omega⟩ : Fin L).succ = (⟨i.1 + 1 + r.1, by omega⟩ : Fin (L + 1)) := by
        apply Fin.ext; simp only [Fin.val_succ]; omega
      rw [h1, h2] at h
      exact h
  have hnotT : ∀ r : Fin (L + 1), r.1 < L → p r ∉ T := by
    intro r hr hprT
    apply hmin r.1 hr
    refine ⟨fun i => p ⟨i.1, by have := i.2; omega⟩, hp0, hprT, fun i => hadj ⟨i.1, by have := i.2; omega⟩⟩
  exact ⟨L, p, hp0, hpL, ⟨hinj, hadj⟩, hnotS, hnotT⟩

structure CoxeterGraph (n : ℕ) where
  α : Fin n → (Fin n → ℝ)
  hα1 : ∀ i, normSq (α i) = 1
  hα_dot_le : ∀ i j, i ≠ j → dot (α i) (α j) ≤ 0
  hα_lin : ∀ c : Fin n → ℝ, ∑ i : Fin n, c i • α i = 0 → ∀ i, c i = 0
  m : Fin n → Fin n → ℕ
  hm_ge2 : ∀ i j, i ≠ j → 2 ≤ m i j
  hm_dot : ∀ i j, i ≠ j → dot (α i) (α j) = -Real.cos (Real.pi / (m i j : ℝ))
  hm_symm : ∀ i j, m i j = m j i

def CoxeterGraph.adj (G : CoxeterGraph n) (i j : Fin n) : Prop :=
  i ≠ j ∧ 3 ≤ G.m i j

lemma CoxeterGraph.adj_symm (G : CoxeterGraph n) {i j : Fin n} (h : G.adj i j) : G.adj j i :=
  ⟨Ne.symm h.1, by rw [G.hm_symm]; exact h.2⟩

lemma CoxeterGraph.adj_irrefl (G : CoxeterGraph n) (i : Fin n) : ¬ G.adj i i :=
  fun ⟨hne, _⟩ => hne rfl

lemma CoxeterGraph.dot_le_half (G : CoxeterGraph n) {i j : Fin n} (h : G.adj i j) :
    dot (G.α i) (G.α j) ≤ -(1 / 2) := by
  rw [G.hm_dot i j h.1]
  have h1 := neg_cos_pi_div_le_of_le (a := 3) (b := G.m i j) (by norm_num) h.2
  simpa [Real.cos_pi_div_three] using h1

lemma CoxeterGraph.dot_le_sqrt2 (G : CoxeterGraph n) {i j : Fin n} (hne : i ≠ j)
    (hge : 4 ≤ G.m i j) : dot (G.α i) (G.α j) ≤ -(Real.sqrt 2 / 2) := by
  rw [G.hm_dot i j hne]
  have h1 := neg_cos_pi_div_le_of_le (a := 4) (b := G.m i j) (by norm_num) hge
  simpa [Real.cos_pi_div_four] using h1

lemma CoxeterGraph.dot_le_sqrt3 (G : CoxeterGraph n) {i j : Fin n} (hne : i ≠ j)
    (hge : 6 ≤ G.m i j) : dot (G.α i) (G.α j) ≤ -(Real.sqrt 3 / 2) := by
  rw [G.hm_dot i j hne]
  have h1 := neg_cos_pi_div_le_of_le (a := 6) (b := G.m i j) (by norm_num) hge
  simpa [Real.cos_pi_div_six] using h1

lemma coxeter_no_cycle (G : CoxeterGraph n) {k : ℕ} (hk : 3 ≤ k)
    (p : Fin k → Fin n) (hp : Function.Injective p)
    (hcyc : ∀ r : Fin k, G.adj (p r) (p ⟨(r.1 + 1) % k, Nat.mod_lt _ (by omega)⟩)) : False := by
  classical
  let next : Fin k → Fin k := fun r => ⟨(r.1 + 1) % k, Nat.mod_lt _ (by omega)⟩
  let E1 : Finset (Fin k × Fin k) := Finset.univ.image (fun r : Fin k => (r, next r))
  let E2 : Finset (Fin k × Fin k) := Finset.univ.image (fun r : Fin k => (next r, r))
  have hdisj : Disjoint E1 E2 := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp he1
    obtain ⟨s, _, hs⟩ := Finset.mem_image.mp he2
    have h1 : next s = r := congr_arg Prod.fst hs
    have h2 : s = next r := congr_arg Prod.snd hs
    have hnn : next (next r) = r := by rw [← h2, h1]
    have hval : ((r.1 + 1) % k + 1) % k = r.1 := congr_arg Fin.val hnn
    have hmod_eq : ((r.1 + 1) % k + 1) % k = (r.1 + 2) % k := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show r.1 + 1 + 1 = r.1 + 2 by omega]
    have hmod : (r.1 + 2) % k = r.1 := hmod_eq.symm.trans hval
    by_cases hr : r.1 + 2 < k
    · rw [Nat.mod_eq_of_lt hr] at hmod; omega
    · have : (r.1 + 2) % k = r.1 + 2 - k := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  have hpos := pos_def_indexed G.α G.hα1 G.hα_dot_le G.hα_lin p hp
    (fun _ => 1) (fun _ => zero_le_one) ⟨⟨0, by omega⟩, one_ne_zero⟩
    (E1 ∪ E2)
    (fun e he => by
      rcases Finset.mem_union.mp he with he1 | he2
      · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp he1
        intro h
        dsimp at h
        have h' : G.adj (p r) (p (next r)) := hcyc r
        rw [← h] at h'
        exact G.adj_irrefl (p r) h'
      · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp he2
        intro h
        dsimp at h
        have h' : G.adj (p r) (p (next r)) := hcyc r
        rw [h] at h'
        exact G.adj_irrefl (p r) h')
    (fun _ => 1 / 2)
    (fun e he => by
      rcases Finset.mem_union.mp he with he1 | he2
      · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp he1
        exact G.dot_le_half (hcyc r)
      · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp he2
        exact G.dot_le_half (G.adj_symm (hcyc r)))
  have hcard1 : E1.card = k := by
    rw [Finset.card_image_of_injective _ (fun a b h => congr_arg Prod.fst h)]
    simp
  have hcard2 : E2.card = k := by
    rw [Finset.card_image_of_injective _ (fun a b h => congr_arg Prod.snd h)]
    simp
  have hcardE : (E1 ∪ E2).card = 2 * k := by
    rw [Finset.card_union_of_disjoint hdisj, hcard1, hcard2]; omega
  simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, hcardE] at hpos
  push_cast at hpos
  linarith

lemma coxeter_no_ge6 (G : CoxeterGraph n) (hn : 3 ≤ n)
    (hconn : ∀ i j, Relation.ReflTransGen G.adj i j) (u v : Fin n) (huv : u ≠ v) :
    G.m u v ≤ 5 := by
  classical
  by_contra hgt
  push_neg at hgt
  have hS_ne : ({u, v} : Set (Fin n)).Nonempty := ⟨u, Set.mem_insert u _⟩
  have hT_ne : ({x : Fin n | x ≠ u ∧ x ≠ v} : Set (Fin n)).Nonempty := by
    have hlt : ({u, v} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
      have h1 : ({u, v} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
      have h2 : (Finset.univ : Finset (Fin n)).card = n := by simp
      omega
    obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
    exact ⟨w, hw⟩
  obtain ⟨L, q, hq0, hqL, ⟨hq_inj, hq_adj⟩, hq_notS, hq_notT⟩ :=
    exists_shortest_path_between_sets G.adj hconn {u, v} {x | x ≠ u ∧ x ≠ v} hS_ne hT_ne
  rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hq0
  have hL1 : L = 1 := by
    by_contra hne1
    have hLpos : 0 < L := by
      by_contra h0
      have hL0 : L = 0 := by omega
      subst hL0
      rcases hq0 with h | h
      · exact hqL.1 h
      · exact hqL.2 h
    have h1lt : 1 < L := by omega
    have h1_notS := hq_notS ⟨1, by omega⟩ (by norm_num)
    have h1_notT := hq_notT ⟨1, by omega⟩ h1lt
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h1_notS
    exact h1_notT h1_notS
  subst hL1
  let a := q ⟨0, by omega⟩
  let w := q ⟨1, by omega⟩
  have haw : G.adj a w := by
    have := hq_adj ⟨0, by omega⟩
    simpa [a, w] using this
  have hw_ne : w ≠ u ∧ w ≠ v := hqL
  have h3 : ∃ x y z : Fin n, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ 6 ≤ G.m x y ∧ G.adj y z := by
    rcases hq0 with hau | hav
    · exact ⟨v, u, w, Ne.symm huv, Ne.symm hw_ne.1, Ne.symm hw_ne.2,
        by rw [G.hm_symm]; exact hgt, by rwa [← hau]⟩
    · exact ⟨u, v, w, huv, Ne.symm hw_ne.2, Ne.symm hw_ne.1, hgt, by rwa [← hav]⟩
  obtain ⟨x, y, z, hxy, hyz, hxz, hm6, hadj_yz⟩ := h3
  let v3 : Fin n → ℝ := Real.sqrt 3 • G.α x + (2 : ℝ) • G.α y + (1 : ℝ) • G.α z
  have hv3_ne : v3 ≠ 0 := by
    intro hv0
    let c : Fin n → ℝ := fun i =>
      if i = x then Real.sqrt 3 else if i = y then 2 else if i = z then 1 else 0
    have hc_sum : ∑ i : Fin n, c i • G.α i = 0 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hxy, Finset.mem_univ y⟩),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hyz,
          Finset.mem_erase.mpr ⟨Ne.symm hxz, Finset.mem_univ z⟩⟩)]
      have hrest : ∑ i ∈ ((Finset.univ.erase x).erase y).erase z, c i • G.α i = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hiz := (Finset.mem_erase.mp hi).1
        have hiy := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hi)).1
        have hix := (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi))).1
        simp [c, hix, hiy, hiz]
      rw [hrest, add_zero]
      simp only [c, if_pos rfl, if_neg (Ne.symm hxy), if_neg (Ne.symm hxz), if_neg (Ne.symm hyz)]
      simpa [v3, add_assoc] using hv0
    have hcz := G.hα_lin c hc_sum z
    simp [c, Ne.symm hxz, Ne.symm hyz] at hcz
  have hpos : 0 < normSq v3 :=
    lt_of_le_of_ne (normSq_nonneg v3) (Ne.symm (mt (normSq_eq_zero_iff v3).mp hv3_ne))
  have hcalc : normSq v3 = 3 + 4 + 1 + 4 * Real.sqrt 3 * dot (G.α x) (G.α y) +
      4 * dot (G.α y) (G.α z) + 2 * Real.sqrt 3 * dot (G.α x) (G.α z) := by
    simp only [v3, normSq_add, normSq_smul, G.hα1, dot_add_left, dot_smul_left, dot_smul_right]
    have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hd1 : dot (G.α x) (G.α y) ≤ -(Real.sqrt 3 / 2) := G.dot_le_sqrt3 hxy hm6
  have hd2 : dot (G.α y) (G.α z) ≤ -(1 / 2) := G.dot_le_half hadj_yz
  have hd3 : dot (G.α x) (G.α z) ≤ 0 := G.hα_dot_le x z hxz
  have h3nn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith

lemma coxeter_uniq_heavy (G : CoxeterGraph n)
    (hconn : ∀ i j, Relation.ReflTransGen G.adj i j)
    {u₁ v₁ u₂ v₂ : Fin n} (h1 : u₁ ≠ v₁) (hm1 : 4 ≤ G.m u₁ v₁)
    (h2 : u₂ ≠ v₂) (hm2 : 4 ≤ G.m u₂ v₂) :
    ({u₁, v₁} : Set (Fin n)) = {u₂, v₂} := by
  classical
  by_contra hne_set
  obtain ⟨L, q, hq0, hqL, ⟨hq_inj, hq_adj⟩, hq_notS, hq_notT⟩ :=
    exists_shortest_path_between_sets G.adj hconn {u₁, v₁} {u₂, v₂}
      ⟨u₁, Set.mem_insert _ _⟩ ⟨u₂, Set.mem_insert _ _⟩
  have hq0' : q ⟨0, Nat.succ_pos L⟩ = u₁ ∨ q ⟨0, Nat.succ_pos L⟩ = v₁ := by
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hq0
  have hqL' : q ⟨L, Nat.lt_succ_self L⟩ = u₂ ∨ q ⟨L, Nat.lt_succ_self L⟩ = v₂ := by
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hqL
  have ha1_ex : ∃ a₁ : Fin n, a₁ ∈ ({u₁, v₁} : Set (Fin n)) ∧ a₁ ≠ q ⟨0, Nat.succ_pos L⟩ ∧
      4 ≤ G.m a₁ (q ⟨0, Nat.succ_pos L⟩) := by
    rcases hq0' with h | h
    · exact ⟨v₁, Set.mem_insert_of_mem _ rfl, by rw [h]; exact Ne.symm h1,
        by rw [h, G.hm_symm]; exact hm1⟩
    · exact ⟨u₁, Set.mem_insert _ _, by rw [h]; exact h1, by rw [h]; exact hm1⟩
  have ha2_ex : ∃ a₂ : Fin n, a₂ ∈ ({u₂, v₂} : Set (Fin n)) ∧ a₂ ≠ q ⟨L, Nat.lt_succ_self L⟩ ∧
      4 ≤ G.m (q ⟨L, Nat.lt_succ_self L⟩) a₂ := by
    rcases hqL' with h | h
    · exact ⟨v₂, Set.mem_insert_of_mem _ rfl, by rw [h]; exact Ne.symm h2,
        by rw [h]; exact hm2⟩
    · exact ⟨u₂, Set.mem_insert _ _, by rw [h]; exact h2,
        by rw [h, G.hm_symm]; exact hm2⟩
  obtain ⟨a₁, ha1S, ha1_ne, hm_a1⟩ := ha1_ex
  obtain ⟨a₂, ha2T, ha2_ne, hm_a2⟩ := ha2_ex
  have ha12 : a₁ ≠ a₂ := by
    intro heq
    subst heq
    by_cases hL0 : L = 0
    · subst hL0
      have hpair_eq : ∀ {x y a b : Fin n}, a ∈ ({x, y} : Set (Fin n)) →
          b ∈ ({x, y} : Set (Fin n)) → a ≠ b → ({x, y} : Set (Fin n)) = {a, b} := by
        intro x y a b ha hb hab
        rw [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
        ext z
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact absurd rfl hab
        · tauto
        · tauto
        · exact absurd rfl hab
      have hS_eq := hpair_eq ha1S hq0 ha1_ne
      have hT_eq := hpair_eq ha2T hqL ha2_ne
      exact hne_set (hS_eq.trans hT_eq.symm)
    · let cyc : Fin (L + 2) → Fin n := fun r =>
        if h : r.1 = 0 then a₁ else q ⟨r.1 - 1, by have := r.2; omega⟩
      apply coxeter_no_cycle G (k := L + 2) (by omega) cyc
      · intro x y hxy
        have hx_lt := x.2
        have hy_lt := y.2
        by_cases hx : x.1 = 0 <;> by_cases hy : y.1 = 0
        · exact Fin.ext (hx.trans hy.symm)
        · simp only [cyc, dif_pos hx, dif_neg hy] at hxy
          by_cases hy1 : y.1 = 1
          · exact absurd hxy (by
              have : q ⟨y.1 - 1, by omega⟩ = q ⟨0, Nat.succ_pos L⟩ := by
                congr 1; exact Fin.ext (by dsimp; omega)
              rw [this]; exact ha1_ne)
          · exact absurd (hxy ▸ ha1S) (hq_notS ⟨y.1 - 1, by omega⟩ (by dsimp; omega))
        · simp only [cyc, dif_neg hx, dif_pos hy] at hxy
          by_cases hx1 : x.1 = 1
          · exact absurd hxy.symm (by
              have : q ⟨x.1 - 1, by omega⟩ = q ⟨0, Nat.succ_pos L⟩ := by
                congr 1; exact Fin.ext (by dsimp; omega)
              rw [this]; exact ha1_ne)
          · exact absurd (hxy.symm ▸ ha1S) (hq_notS ⟨x.1 - 1, by omega⟩ (by dsimp; omega))
        · simp only [cyc, dif_neg hx, dif_neg hy] at hxy
          have := congr_arg Fin.val (hq_inj hxy)
          dsimp at this; exact Fin.ext (by omega)
      · intro r
        have hr_lt := r.2
        by_cases hr0 : r.1 = 0
        · simp only [cyc, dif_pos hr0]
          have hmod : (r.1 + 1) % (L + 2) = 1 := by rw [hr0]; exact Nat.mod_eq_of_lt (by omega)
          have hne0 : (r.1 + 1) % (L + 2) ≠ 0 := by omega
          simp only [dif_neg hne0]
          have : q ⟨(r.1 + 1) % (L + 2) - 1, by omega⟩ = q ⟨0, Nat.succ_pos L⟩ := by
            congr 1; exact Fin.ext (by dsimp; omega)
          rw [this]; exact ⟨ha1_ne, by omega⟩
        · by_cases hrL : r.1 = L + 1
          · have hmod : (r.1 + 1) % (L + 2) = 0 := by
              rw [hrL]; exact Nat.mod_self (L + 2)
            simp only [cyc, dif_neg hr0, dif_pos hmod]
            have : q ⟨r.1 - 1, by omega⟩ = q ⟨L, Nat.lt_succ_self L⟩ := by
              congr 1; exact Fin.ext (by dsimp; omega)
            rw [this]; exact ⟨Ne.symm ha2_ne, by omega⟩
          · have hmod : (r.1 + 1) % (L + 2) = r.1 + 1 := Nat.mod_eq_of_lt (by omega)
            have hne0 : (r.1 + 1) % (L + 2) ≠ 0 := by omega
            simp only [cyc, dif_neg hr0, dif_neg hne0]
            have h1' : q ⟨(r.1 + 1) % (L + 2) - 1, by omega⟩ = q ⟨(r.1 - 1) + 1, by omega⟩ := by
              congr 1; exact Fin.ext (by dsimp; omega)
            rw [h1']
            exact hq_adj ⟨r.1 - 1, by omega⟩
  let p : Fin (L + 3) → Fin n := fun r =>
    if h0 : r.1 = 0 then a₁
    else if hL : r.1 = L + 2 then a₂
    else q ⟨r.1 - 1, by have := r.2; omega⟩
  have hp_inj : Function.Injective p := by
    intro x y hxy
    have hx_lt := x.2
    have hy_lt := y.2
    by_cases hx0 : x.1 = 0 <;> by_cases hy0 : y.1 = 0
    · exact Fin.ext (hx0.trans hy0.symm)
    · by_cases hyL : y.1 = L + 2
      · simp only [p, dif_pos hx0, dif_neg hy0, dif_pos hyL] at hxy
        exact absurd hxy ha12
      · simp only [p, dif_pos hx0, dif_neg hy0, dif_neg hyL] at hxy
        by_cases hy1 : y.1 = 1
        · exact absurd hxy (by
            have : q ⟨y.1 - 1, by omega⟩ = q ⟨0, Nat.succ_pos L⟩ := by
              congr 1; exact Fin.ext (by dsimp; omega)
            rw [this]; exact ha1_ne)
        · exact absurd (hxy ▸ ha1S) (hq_notS ⟨y.1 - 1, by omega⟩ (by dsimp; omega))
    · by_cases hxL : x.1 = L + 2
      · simp only [p, dif_neg hx0, dif_pos hy0, dif_pos hxL] at hxy
        exact absurd hxy.symm ha12
      · simp only [p, dif_neg hx0, dif_pos hy0, dif_neg hxL] at hxy
        by_cases hx1 : x.1 = 1
        · exact absurd hxy.symm (by
            have : q ⟨x.1 - 1, by omega⟩ = q ⟨0, Nat.succ_pos L⟩ := by
              congr 1; exact Fin.ext (by dsimp; omega)
            rw [this]; exact ha1_ne)
        · exact absurd (hxy.symm ▸ ha1S) (hq_notS ⟨x.1 - 1, by omega⟩ (by dsimp; omega))
    · by_cases hxL : x.1 = L + 2 <;> by_cases hyL : y.1 = L + 2
      · exact Fin.ext (hxL.trans hyL.symm)
      · simp only [p, dif_neg hx0, dif_neg hy0, dif_pos hxL, dif_neg hyL] at hxy
        by_cases hyL1 : y.1 = L + 1
        · exact absurd hxy (by
            have : q ⟨y.1 - 1, by omega⟩ = q ⟨L, Nat.lt_succ_self L⟩ := by
              congr 1; exact Fin.ext (by dsimp; omega)
            rw [this]; exact ha2_ne)
        · exact absurd (hxy ▸ ha2T) (hq_notT ⟨y.1 - 1, by omega⟩ (by dsimp; omega))
      · simp only [p, dif_neg hx0, dif_neg hy0, dif_neg hxL, dif_pos hyL] at hxy
        by_cases hxL1 : x.1 = L + 1
        · exact absurd hxy.symm (by
            have : q ⟨x.1 - 1, by omega⟩ = q ⟨L, Nat.lt_succ_self L⟩ := by
              congr 1; exact Fin.ext (by dsimp; omega)
            rw [this]; exact ha2_ne)
        · exact absurd (hxy.symm ▸ ha2T) (hq_notT ⟨x.1 - 1, by omega⟩ (by dsimp; omega))
      · simp only [p, dif_neg hx0, dif_neg hy0, dif_neg hxL, dif_neg hyL] at hxy
        have := congr_arg Fin.val (hq_inj hxy)
        dsimp at this; exact Fin.ext (by omega)
  let x : Fin (L + 3) → ℝ := fun r =>
    if r.1 = 0 ∨ r.1 = L + 2 then 1 else Real.sqrt 2
  let E1 : Finset (Fin (L + 3) × Fin (L + 3)) :=
    (Finset.univ : Finset (Fin (L + 2))).image (fun r => (r.castSucc, r.succ))
  let E2 : Finset (Fin (L + 3) × Fin (L + 3)) :=
    (Finset.univ : Finset (Fin (L + 2))).image (fun r => (r.succ, r.castSucc))
  have hdisj : Disjoint E1 E2 := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp he1
    obtain ⟨s, _, hs⟩ := Finset.mem_image.mp he2
    have h1' := congr_arg (fun z : Fin (L + 3) × Fin (L + 3) => z.1.1) hs
    have h2' := congr_arg (fun z : Fin (L + 3) × Fin (L + 3) => z.2.1) hs
    simp only [Fin.val_castSucc, Fin.val_succ] at h1' h2'
    omega
  let w : Fin (L + 3) × Fin (L + 3) → ℝ := fun e =>
    if (e.1.1 = 0 ∧ e.2.1 = 1) ∨ (e.1.1 = 1 ∧ e.2.1 = 0) ∨
       (e.1.1 = L + 1 ∧ e.2.1 = L + 2) ∨ (e.1.1 = L + 2 ∧ e.2.1 = L + 1)
    then Real.sqrt 2 / 2 else 1 / 2
  have hpos := pos_def_indexed G.α G.hα1 G.hα_dot_le G.hα_lin p hp_inj x
    (fun r => by simp only [x]; split_ifs <;> positivity)
    ⟨⟨0, by omega⟩, by simp [x]⟩
    (E1 ∪ E2)
    (fun e he => by
      rcases Finset.mem_union.mp he with he1 | he2
      · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp he1
        intro h; have := congr_arg Fin.val h; simp at this
      · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp he2
        intro h; have := congr_arg Fin.val h; simp at this)
    w
    (fun e he => by
      have hedge : ∀ r : Fin (L + 2),
          dot (G.α (p r.castSucc)) (G.α (p r.succ)) ≤ -w (r.castSucc, r.succ) := by
        intro r
        have hr_lt := r.2
        by_cases hr0 : r.1 = 0
        · have hp0' : p r.castSucc = a₁ := by simp only [p, Fin.val_castSucc, dif_pos hr0]
          have hp1' : p r.succ = q ⟨0, Nat.succ_pos L⟩ := by
            have h1' : r.1 + 1 ≠ 0 := by omega
            have h2' : r.1 + 1 ≠ L + 2 := by omega
            simp only [p, Fin.val_succ, dif_neg h1', dif_neg h2']
            congr 1; exact Fin.ext (by dsimp; omega)
          have hw' : w (r.castSucc, r.succ) = Real.sqrt 2 / 2 := by
            simp only [w, Fin.val_castSucc, Fin.val_succ]
            rw [if_pos (Or.inl ⟨hr0, by omega⟩)]
          rw [hp0', hp1', hw']
          exact G.dot_le_sqrt2 ha1_ne hm_a1
        · by_cases hrL : r.1 = L + 1
          · have hp1' : p r.castSucc = q ⟨L, Nat.lt_succ_self L⟩ := by
              have h1' : r.1 ≠ 0 := hr0
              have h2' : r.1 ≠ L + 2 := by omega
              simp only [p, Fin.val_castSucc, dif_neg h1', dif_neg h2']
              congr 1; exact Fin.ext (by dsimp; omega)
            have hp2' : p r.succ = a₂ := by
              have h1' : r.1 + 1 ≠ 0 := by omega
              have h2' : r.1 + 1 = L + 2 := by omega
              simp only [p, Fin.val_succ, dif_neg h1', dif_pos h2']
            have hw' : w (r.castSucc, r.succ) = Real.sqrt 2 / 2 := by
              simp only [w, Fin.val_castSucc, Fin.val_succ]
              rw [if_pos (by omega)]
            rw [hp1', hp2', hw']
            exact G.dot_le_sqrt2 (Ne.symm ha2_ne) hm_a2
          · have h1' : r.1 ≠ 0 := hr0
            have h2' : r.1 ≠ L + 2 := by omega
            have h3' : r.1 + 1 ≠ 0 := by omega
            have h4' : r.1 + 1 ≠ L + 2 := by omega
            have hp1' : p r.castSucc = q ⟨r.1 - 1, by omega⟩ := by
              simp only [p, Fin.val_castSucc, dif_neg h1', dif_neg h2']
            have hp2' : p r.succ = q ⟨(r.1 - 1) + 1, by omega⟩ := by
              simp only [p, Fin.val_succ, dif_neg h3', dif_neg h4']
              congr 1; exact Fin.ext (by dsimp; omega)
            have hw' : w (r.castSucc, r.succ) = 1 / 2 := by
              simp only [w, Fin.val_castSucc, Fin.val_succ]
              rw [if_neg]; omega
            rw [hp1', hp2', hw']
            exact G.dot_le_half (hq_adj ⟨r.1 - 1, by omega⟩)
      rcases Finset.mem_union.mp he with he1 | he2
      · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp he1
        exact hedge r
      · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp he2
        have hwsym : w (r.succ, r.castSucc) = w (r.castSucc, r.succ) := by
          simp only [w, Fin.val_castSucc, Fin.val_succ]
          by_cases hr0 : r.1 = 0
          · simp [hr0]
          · by_cases hrL : r.1 = L + 1
            · simp [hrL]
            · rw [if_neg (by omega), if_neg (by omega)]
        rw [dot_comm, hwsym]
        exact hedge r)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsum_x : ∑ r : Fin (L + 3), (x r) ^ 2 = 2 * (L : ℝ) + 4 := by
    have h1' : ∀ r : Fin (L + 3), (x r) ^ 2 = 2 - if r.1 = 0 ∨ r.1 = L + 2 then 1 else 0 := by
      intro r; simp only [x]; split_ifs
      · norm_num
      · rw [hsq2]; norm_num
    simp_rw [h1', Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hcnt : ∑ r : Fin (L + 3), (if r.1 = 0 ∨ r.1 = L + 2 then (1 : ℝ) else 0) = 2 := by
      have hpair : (Finset.univ.filter fun r : Fin (L + 3) => r.1 = 0 ∨ r.1 = L + 2) =
          {⟨0, by omega⟩, ⟨L + 2, by omega⟩} := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff]
      rw [← Finset.sum_filter, hpair, Finset.sum_pair (by intro h; have := congr_arg Fin.val h; simp at this)]
      norm_num
    rw [hcnt]; push_cast; ring
  have hsum_E : ∑ e ∈ E1 ∪ E2, w e * x e.1 * x e.2 = 2 * (L : ℝ) + 4 := by
    rw [Finset.sum_union hdisj]
    have heval1 : ∀ r : Fin (L + 2), w (r.castSucc, r.succ) * x r.castSucc * x r.succ = 1 := by
      intro r
      have hr_lt := r.2
      by_cases hr0 : r.1 = 0
      · simp only [w, x, Fin.val_castSucc, Fin.val_succ]
        rw [if_pos (by omega), if_pos (by omega), if_neg (by omega)]; nlinarith
      · by_cases hrL : r.1 = L + 1
        · simp only [w, x, Fin.val_castSucc, Fin.val_succ]
          rw [if_pos (by omega), if_neg (by omega), if_pos (by omega)]; nlinarith
        · simp only [w, x, Fin.val_castSucc, Fin.val_succ]
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          nlinarith
    have hE1 : ∑ e ∈ E1, w e * x e.1 * x e.2 = (L : ℝ) + 2 := by
      rw [Finset.sum_image (fun a _ b _ h => Fin.ext (by have := congr_arg (fun z => z.1.1) h; simpa using this))]
      simp_rw [heval1]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      push_cast; ring
    have hE2 : ∑ e ∈ E2, w e * x e.1 * x e.2 = (L : ℝ) + 2 := by
      rw [Finset.sum_image (fun a _ b _ h => Fin.ext (by have := congr_arg (fun z => z.2.1) h; simpa using this))]
      have heval2 : ∀ r : Fin (L + 2), w (r.succ, r.castSucc) * x r.succ * x r.castSucc = 1 := by
        intro r
        have hwsym : w (r.succ, r.castSucc) = w (r.castSucc, r.succ) := by
          simp only [w, Fin.val_castSucc, Fin.val_succ]
          by_cases hr0 : r.1 = 0
          · simp [hr0]
          · by_cases hrL : r.1 = L + 1
            · simp [hrL]
            · rw [if_neg (by omega), if_neg (by omega)]
        rw [hwsym]; linarith [heval1 r]
      simp_rw [heval2]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      push_cast; ring
    rw [hE1, hE2]; ring
  linarith

lemma coxeter_no_deg3 (G : CoxeterGraph n)
    (hconn : ∀ i j, Relation.ReflTransGen G.adj i j)
    (hex_heavy : ∃ u v : Fin n, u ≠ v ∧ 4 ≤ G.m u v)
    (w a b c : Fin n) (hwa : G.adj w a) (hwb : G.adj w b) (hwc : G.adj w c)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) : False := by
  classical
  obtain ⟨u0, v0, huv0, hm0⟩ := hex_heavy
  obtain ⟨L, q, hq0, hqL, ⟨hq_inj, hq_adj⟩, hq_notS, _⟩ :=
    exists_shortest_path_between_sets G.adj hconn {u0, v0} {w}
      ⟨u0, Set.mem_insert _ _⟩ ⟨w, rfl⟩
  have hq0' : q ⟨0, Nat.succ_pos L⟩ = u0 ∨ q ⟨0, Nat.succ_pos L⟩ = v0 := by
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hq0
  have hqL_eq : q ⟨L, Nat.lt_succ_self L⟩ = w := Set.mem_singleton_iff.mp hqL
  have ha1_ex : ∃ a₁ : Fin n, a₁ ∈ ({u0, v0} : Set (Fin n)) ∧ a₁ ≠ q ⟨0, Nat.succ_pos L⟩ ∧
      4 ≤ G.m a₁ (q ⟨0, Nat.succ_pos L⟩) := by
    rcases hq0' with h | h
    · exact ⟨v0, Set.mem_insert_of_mem _ rfl, by rw [h]; exact Ne.symm huv0,
        by rw [h, G.hm_symm]; exact hm0⟩
    · exact ⟨u0, Set.mem_insert _ _, by rw [h]; exact huv0, by rw [h]; exact hm0⟩
  obtain ⟨a₁, ha1S, ha1_ne, hm_a1⟩ := ha1_ex
  let p : Fin (L + 2) → Fin n := fun r =>
    if h0 : r.1 = 0 then a₁ else q ⟨r.1 - 1, by have := r.2; omega⟩
  have hp_inj : Function.Injective p := by
    intro x y hxy
    have hx_lt := x.2
    have hy_lt := y.2
    by_cases hx : x.1 = 0 <;> by_cases hy : y.1 = 0
    · exact Fin.ext (hx.trans hy.symm)
    · simp only [p, dif_pos hx, dif_neg hy] at hxy
      by_cases hy1 : y.1 = 1
      · exact absurd hxy (by
          have : q ⟨y.1 - 1, by omega⟩ = q ⟨0, Nat.succ_pos L⟩ := by
            congr 1; exact Fin.ext (by dsimp; omega)
          rw [this]; exact ha1_ne)
      · exact absurd (hxy ▸ ha1S) (hq_notS ⟨y.1 - 1, by omega⟩ (by dsimp; omega))
    · simp only [p, dif_neg hx, dif_pos hy] at hxy
      by_cases hx1 : x.1 = 1
      · exact absurd hxy.symm (by
          have : q ⟨x.1 - 1, by omega⟩ = q ⟨0, Nat.succ_pos L⟩ := by
            congr 1; exact Fin.ext (by dsimp; omega)
          rw [this]; exact ha1_ne)
      · exact absurd (hxy.symm ▸ ha1S) (hq_notS ⟨x.1 - 1, by omega⟩ (by dsimp; omega))
    · simp only [p, dif_neg hx, dif_neg hy] at hxy
      have := congr_arg Fin.val (hq_inj hxy)
      dsimp at this; exact Fin.ext (by omega)
  have hp_adj : ∀ r : Fin (L + 1), G.adj (p r.castSucc) (p r.succ) := by
    intro r
    have hr_lt := r.2
    by_cases hr0 : r.1 = 0
    · have h1 : p r.castSucc = a₁ := by simp only [p, Fin.val_castSucc, dif_pos hr0]
      have h2 : p r.succ = q ⟨0, Nat.succ_pos L⟩ := by
        have hne : r.1 + 1 ≠ 0 := by omega
        simp only [p, Fin.val_succ, dif_neg hne]
        congr 1; exact Fin.ext (by dsimp; omega)
      rw [h1, h2]; exact ⟨ha1_ne, by omega⟩
    · have h1 : p r.castSucc = q ⟨r.1 - 1, by omega⟩ := by
        simp only [p, Fin.val_castSucc, dif_neg hr0]
      have h2 : p r.succ = q ⟨(r.1 - 1) + 1, by omega⟩ := by
        have hne : r.1 + 1 ≠ 0 := by omega
        simp only [p, Fin.val_succ, dif_neg hne]
        congr 1; exact Fin.ext (by dsimp; omega)
      rw [h1, h2]; exact hq_adj ⟨r.1 - 1, by omega⟩
  have hp_last : p ⟨L + 1, by omega⟩ = w := by
    simp only [p, show L + 1 ≠ 0 by omega, dite_false]
    simpa using hqL_eq
  let prev := p ⟨L, by omega⟩
  have hex_two : ∃ z₁ z₂ : Fin n, z₁ ≠ z₂ ∧ G.adj w z₁ ∧ G.adj w z₂ ∧ z₁ ≠ prev ∧ z₂ ≠ prev := by
    by_cases hap : a = prev
    · exact ⟨b, c, hbc, hwb, hwc, by rw [← hap]; exact Ne.symm hab, by rw [← hap]; exact Ne.symm hac⟩
    · by_cases hbp : b = prev
      · exact ⟨a, c, hac, hwa, hwc, hap, by rw [← hbp]; exact Ne.symm hbc⟩
      · exact ⟨a, b, hab, hwa, hwb, hap, hbp⟩
  obtain ⟨z₁, z₂, hz12, hwz1, hwz2, hz1p, hz2p⟩ := hex_two
  have hz_notin : ∀ z : Fin n, G.adj w z → z ≠ prev → ∀ r : Fin (L + 2), p r ≠ z := by
    intro z hwz hzp r hpr
    have hr_lt := r.2
    by_cases hrL1 : r.1 = L + 1
    · have : p r = w := by rw [← hp_last]; congr 1; exact Fin.ext hrL1
      rw [this] at hpr; exact G.adj_irrefl w (hpr ▸ hwz)
    · by_cases hrL : r.1 = L
      · have : p r = prev := by congr 1; exact Fin.ext hrL
        rw [this] at hpr; exact hzp hpr.symm
      · let len := L + 2 - r.1
        have hlen : len = L + 2 - r.1 := rfl
        apply coxeter_no_cycle G (k := len) (by omega) (fun s => p ⟨r.1 + s.1, by have := s.2; omega⟩)
        · intro x y hxy
          have := congr_arg Fin.val (hp_inj hxy)
          dsimp at this; exact Fin.ext (by omega)
        · intro s
          have hs_lt := s.2
          by_cases hs : s.1 + 1 < len
          · have hmod : (s.1 + 1) % len = s.1 + 1 := Nat.mod_eq_of_lt hs
            have heq : p ⟨r.1 + (s.1 + 1) % len, by omega⟩ = p ⟨(r.1 + s.1) + 1, by omega⟩ := by
              congr 1; exact Fin.ext (by dsimp; omega)
            rw [heq]; exact hp_adj ⟨r.1 + s.1, by omega⟩
          · have hs_end : s.1 + 1 = len := by omega
            have hmod : (s.1 + 1) % len = 0 := by rw [hs_end]; exact Nat.mod_self len
            have h1 : p ⟨r.1 + s.1, by omega⟩ = w := by
              rw [← hp_last]; congr 1; exact Fin.ext (by dsimp; omega)
            have h2 : p ⟨r.1 + (s.1 + 1) % len, by omega⟩ = z := by
              rw [← hpr]; congr 1; exact Fin.ext (by dsimp; omega)
            rw [h1, h2]; exact hwz
  let q2 : Fin (L + 4) → Fin n := fun r =>
    if h1 : r.1 < L + 2 then p ⟨r.1, h1⟩
    else if r.1 = L + 2 then z₁ else z₂
  have hq2_inj : Function.Injective q2 := by
    intro x y hxy
    have hx_lt := x.2
    have hy_lt := y.2
    by_cases hx : x.1 < L + 2 <;> by_cases hy : y.1 < L + 2
    · simp only [q2, dif_pos hx, dif_pos hy] at hxy
      have hv : (⟨x.1, hx⟩ : Fin (L + 2)).1 = (⟨y.1, hy⟩ : Fin (L + 2)).1 :=
        congr_arg Fin.val (hp_inj hxy)
      exact Fin.ext hv
    · simp only [q2, dif_pos hx, dif_neg hy] at hxy
      split_ifs at hxy
      · exact absurd hxy (hz_notin z₁ hwz1 hz1p ⟨x.1, hx⟩)
      · exact absurd hxy (hz_notin z₂ hwz2 hz2p ⟨x.1, hx⟩)
    · simp only [q2, dif_neg hx, dif_pos hy] at hxy
      split_ifs at hxy
      · exact absurd hxy.symm (hz_notin z₁ hwz1 hz1p ⟨y.1, hy⟩)
      · exact absurd hxy.symm (hz_notin z₂ hwz2 hz2p ⟨y.1, hy⟩)
    · simp only [q2, dif_neg hx, dif_neg hy] at hxy
      by_cases hx2 : x.1 = L + 2 <;> by_cases hy2 : y.1 = L + 2
      · exact Fin.ext (hx2.trans hy2.symm)
      · simp only [hx2, hy2, if_true, if_false] at hxy; exact absurd hxy hz12
      · simp only [hx2, hy2, if_true, if_false] at hxy; exact absurd hxy.symm hz12
      · exact Fin.ext (by omega)
  let x : Fin (L + 4) → ℝ := fun r =>
    if r.1 = 0 then Real.sqrt 2 else if r.1 < L + 2 then 2 else 1
  let P1 : Finset (Fin (L + 4) × Fin (L + 4)) :=
    (Finset.univ : Finset (Fin (L + 1))).image
      (fun r => (⟨r.1, by have := r.2; omega⟩, ⟨r.1 + 1, by have := r.2; omega⟩))
  let P2 : Finset (Fin (L + 4) × Fin (L + 4)) :=
    (Finset.univ : Finset (Fin (L + 1))).image
      (fun r => (⟨r.1 + 1, by have := r.2; omega⟩, ⟨r.1, by have := r.2; omega⟩))
  let fL1 : Fin (L + 4) := ⟨L + 1, by omega⟩
  let fL2 : Fin (L + 4) := ⟨L + 2, by omega⟩
  let fL3 : Fin (L + 4) := ⟨L + 3, by omega⟩
  let B_edges : Finset (Fin (L + 4) × Fin (L + 4)) :=
    {(fL1, fL2), (fL2, fL1), (fL1, fL3), (fL3, fL1)}
  let E := (P1 ∪ P2) ∪ B_edges
  let we : Fin (L + 4) × Fin (L + 4) → ℝ := fun e =>
    if (e.1.1 = 0 ∧ e.2.1 = 1) ∨ (e.1.1 = 1 ∧ e.2.1 = 0) then Real.sqrt 2 / 2 else 1 / 2
  have hdisj_P : Disjoint P1 P2 := by
    rw [Finset.disjoint_left]; intro e he1 he2
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp he1
    obtain ⟨s, _, hs⟩ := Finset.mem_image.mp he2
    have h1' := congr_arg (fun z : Fin (L + 4) × Fin (L + 4) => z.1.1) hs
    have h2' := congr_arg (fun z : Fin (L + 4) × Fin (L + 4) => z.2.1) hs
    dsimp at h1' h2'; omega
  have hdisj_PB : Disjoint (P1 ∪ P2) B_edges := by
    rw [Finset.disjoint_right]; intro e heB heP
    have hlt : e.1.1 < L + 2 ∧ e.2.1 < L + 2 := by
      rcases Finset.mem_union.mp heP with h1 | h2
      · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp h1; have := r.2; dsimp; exact ⟨by omega, by omega⟩
      · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp h2; have := r.2; dsimp; exact ⟨by omega, by omega⟩
    simp only [B_edges, Finset.mem_insert, Finset.mem_singleton] at heB
    rcases heB with rfl | rfl | rfl | rfl <;> dsimp [fL1, fL2, fL3] at hlt <;> omega
  have hpos := pos_def_indexed G.α G.hα1 G.hα_dot_le G.hα_lin q2 hq2_inj x
    (fun r => by simp only [x]; split_ifs <;> positivity)
    ⟨⟨0, by omega⟩, by simp only [x, if_pos rfl]; exact ne_of_gt (Real.sqrt_pos.mpr (by norm_num))⟩
    E
    (fun e he => by
      rcases Finset.mem_union.mp he with heP | heB
      · rcases Finset.mem_union.mp heP with h1 | h2
        · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp h1; intro h; have := congr_arg Fin.val h; dsimp at this; omega
        · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp h2; intro h; have := congr_arg Fin.val h; dsimp at this; omega
      · simp only [B_edges, Finset.mem_insert, Finset.mem_singleton] at heB
        rcases heB with rfl | rfl | rfl | rfl <;> intro h <;> have := congr_arg Fin.val h <;>
          dsimp [fL1, fL2, fL3] at this <;> omega)
    we
    (fun e he => by
      have hp_bound : ∀ r : Fin (L + 1),
          dot (G.α (q2 ⟨r.1, by have := r.2; omega⟩)) (G.α (q2 ⟨r.1 + 1, by have := r.2; omega⟩)) ≤
            -we (⟨r.1, by have := r.2; omega⟩, ⟨r.1 + 1, by have := r.2; omega⟩) := by
        intro r
        have hr_lt := r.2
        have h1 : q2 ⟨r.1, by omega⟩ = p r.castSucc := by
          simp only [q2, show r.1 < L + 2 by omega, dite_true]; rfl
        have h2 : q2 ⟨r.1 + 1, by omega⟩ = p r.succ := by
          simp only [q2, show r.1 + 1 < L + 2 by omega, dite_true]; rfl
        rw [h1, h2]
        by_cases hr0 : r.1 = 0
        · have hp0' : p r.castSucc = a₁ := by simp only [p, Fin.val_castSucc, dif_pos hr0]
          have hp1' : p r.succ = q ⟨0, Nat.succ_pos L⟩ := by
            have hne : r.1 + 1 ≠ 0 := by omega
            simp only [p, Fin.val_succ, dif_neg hne]; congr 1; exact Fin.ext (by dsimp; omega)
          have hw' : we (⟨r.1, by omega⟩, ⟨r.1 + 1, by omega⟩) = Real.sqrt 2 / 2 := by
            simp [we, hr0]
          rw [hp0', hp1', hw']; exact G.dot_le_sqrt2 ha1_ne hm_a1
        · have hw' : we (⟨r.1, by omega⟩, ⟨r.1 + 1, by omega⟩) = 1 / 2 := by
            simp only [we]; rw [if_neg]; omega
          rw [hw']; exact G.dot_le_half (hp_adj r)
      rcases Finset.mem_union.mp he with heP | heB
      · rcases Finset.mem_union.mp heP with h1 | h2
        · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp h1; exact hp_bound r
        · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp h2
          have hr_lt := r.2
          have hwsym : we (⟨r.1 + 1, by omega⟩, ⟨r.1, by omega⟩) =
              we (⟨r.1, by omega⟩, ⟨r.1 + 1, by omega⟩) := by
            simp only [we]; by_cases hr0 : r.1 = 0 <;> simp [hr0]
          rw [dot_comm, hwsym]; exact hp_bound r
      · simp only [B_edges, Finset.mem_insert, Finset.mem_singleton] at heB
        have hq_L1 : q2 fL1 = w := by
          dsimp [q2, fL1]; rw [dif_pos (by omega)]; exact hp_last
        have hq_L2 : q2 fL2 = z₁ := by
          dsimp [q2, fL2]; rw [dif_neg (by omega), if_pos rfl]
        have hq_L3 : q2 fL3 = z₂ := by
          dsimp [q2, fL3]; rw [dif_neg (by omega), if_neg (by omega)]
        rcases heB with rfl | rfl | rfl | rfl
        · rw [hq_L1, hq_L2]; simp only [we, fL1, fL2]; rw [if_neg (by omega)]; exact G.dot_le_half hwz1
        · rw [hq_L2, hq_L1, dot_comm]; simp only [we, fL1, fL2]; rw [if_neg (by omega)]; exact G.dot_le_half hwz1
        · rw [hq_L1, hq_L3]; simp only [we, fL1, fL3]; rw [if_neg (by omega)]; exact G.dot_le_half hwz2
        · rw [hq_L3, hq_L1, dot_comm]; simp only [we, fL1, fL3]; rw [if_neg (by omega)]; exact G.dot_le_half hwz2)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsum_x : ∑ r : Fin (L + 4), (x r) ^ 2 = 4 * (L : ℝ) + 8 := by
    have h1 : ∀ r : Fin (L + 4), (x r) ^ 2 =
        4 - (if r.1 = 0 then 2 else 0) - (if r.1 = L + 2 ∨ r.1 = L + 3 then 3 else 0) := by
      intro r
      have hr_lt := r.2
      by_cases h0 : r.1 = 0
      · have hne : ¬ (r.1 = L + 2 ∨ r.1 = L + 3) := by omega
        simp only [x, h0, if_true, if_neg hne]; rw [hsq2]; norm_num
      · by_cases hlt : r.1 < L + 2
        · have hne : ¬ (r.1 = L + 2 ∨ r.1 = L + 3) := by omega
          simp only [x, h0, hlt, if_true, if_false, if_neg hne]; norm_num
        · have hor : r.1 = L + 2 ∨ r.1 = L + 3 := by omega
          simp only [x, h0, hlt, hor, if_true, if_false]; norm_num
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hc0 : ∑ r : Fin (L + 4), (if r.1 = 0 then (2 : ℝ) else 0) = 2 := by
      rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (L + 4))]
      · simp
      · intro r _ hr; simp [show r.1 ≠ 0 from fun h => hr (Fin.ext h)]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hc23 : ∑ r : Fin (L + 4), (if r.1 = L + 2 ∨ r.1 = L + 3 then (3 : ℝ) else 0) = 6 := by
      have hpair : (Finset.univ.filter fun r : Fin (L + 4) => r.1 = L + 2 ∨ r.1 = L + 3) =
          {fL2, fL3} := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff, fL2, fL3]
      rw [← Finset.sum_filter, hpair, Finset.sum_pair (by intro h; have := congr_arg Fin.val h; dsimp [fL2, fL3] at this; omega)]
      norm_num
    rw [hc0, hc23]; push_cast; ring
  have hsum_E : ∑ e ∈ E, we e * x e.1 * x e.2 = 4 * (L : ℝ) + 8 := by
    simp only [E]
    rw [Finset.sum_union hdisj_PB, Finset.sum_union hdisj_P]
    have hP_eval : ∀ r : Fin (L + 1),
        we (⟨r.1, by have := r.2; omega⟩, ⟨r.1 + 1, by have := r.2; omega⟩) *
          x ⟨r.1, by have := r.2; omega⟩ * x ⟨r.1 + 1, by have := r.2; omega⟩ = 2 := by
      intro r
      have hr_lt := r.2
      by_cases hr0 : r.1 = 0
      · simp only [we, x, hr0, true_and, true_or, if_true]
        rw [if_neg (by omega), if_pos (by omega)]
        nlinarith [hsq2]
      · simp only [we, x]
        rw [if_neg (by omega), if_neg hr0, if_pos (by omega), if_neg (by omega), if_pos (by omega)]
        norm_num
    have hP1 : ∑ e ∈ P1, we e * x e.1 * x e.2 = 2 * ((L : ℝ) + 1) := by
      rw [Finset.sum_image (fun a _ b _ h => Fin.ext (by have := congr_arg (fun z => z.1.1) h; simpa using this))]
      simp_rw [hP_eval]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    have hP2 : ∑ e ∈ P2, we e * x e.1 * x e.2 = 2 * ((L : ℝ) + 1) := by
      rw [Finset.sum_image (fun a _ b _ h => Fin.ext (by have := congr_arg (fun z => z.2.1) h; simpa using this))]
      have hP_eval2 : ∀ r : Fin (L + 1),
          we (⟨r.1 + 1, by have := r.2; omega⟩, ⟨r.1, by have := r.2; omega⟩) *
            x ⟨r.1 + 1, by have := r.2; omega⟩ * x ⟨r.1, by have := r.2; omega⟩ = 2 := by
        intro r
        have hr_lt := r.2
        have hwsym : we (⟨r.1 + 1, by omega⟩, ⟨r.1, by omega⟩) =
            we (⟨r.1, by omega⟩, ⟨r.1 + 1, by omega⟩) := by
          simp only [we]; by_cases hr0 : r.1 = 0 <;> simp [hr0]
        rw [hwsym]; linarith [hP_eval r]
      simp_rw [hP_eval2]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    have hB_sum : ∑ e ∈ B_edges, we e * x e.1 * x e.2 = 4 := by
      have hne1 : (fL1, fL2) ≠ (fL2, fL1) := by intro h; have := congr_arg (fun z => z.1.1) h; dsimp [fL1, fL2] at this; omega
      have hne2 : (fL1, fL2) ≠ (fL1, fL3) := by intro h; have := congr_arg (fun z => z.2.1) h; dsimp [fL2, fL3] at this; omega
      have hne3 : (fL1, fL2) ≠ (fL3, fL1) := by intro h; have := congr_arg (fun z => z.1.1) h; dsimp [fL1, fL3] at this; omega
      have hne4 : (fL2, fL1) ≠ (fL1, fL3) := by intro h; have := congr_arg (fun z => z.1.1) h; dsimp [fL1, fL2] at this; omega
      have hne5 : (fL2, fL1) ≠ (fL3, fL1) := by intro h; have := congr_arg (fun z => z.1.1) h; dsimp [fL2, fL3] at this; omega
      have hne6 : (fL1, fL3) ≠ (fL3, fL1) := by intro h; have := congr_arg (fun z => z.1.1) h; dsimp [fL1, fL3] at this; omega
      simp only [B_edges]
      rw [Finset.sum_insert (by simp [hne1, hne2, hne3]),
        Finset.sum_insert (by simp [hne4, hne5]),
        Finset.sum_insert (by simp [hne6]), Finset.sum_singleton]
      have hx1 : x fL1 = 2 := by simp [x, fL1]
      have hx2 : x fL2 = 1 := by simp [x, fL2]
      have hx3 : x fL3 = 1 := by simp [x, fL3]
      have hw12 : we (fL1, fL2) = 1 / 2 := by simp only [we, fL1, fL2]; rw [if_neg (by omega)]
      have hw21 : we (fL2, fL1) = 1 / 2 := by simp only [we, fL1, fL2]; rw [if_neg (by omega)]
      have hw13 : we (fL1, fL3) = 1 / 2 := by simp only [we, fL1, fL3]; rw [if_neg (by omega)]
      have hw31 : we (fL3, fL1) = 1 / 2 := by simp only [we, fL1, fL3]; rw [if_neg (by omega)]
      rw [hx1, hx2, hx3, hw12, hw21, hw13, hw31]; norm_num
    rw [hP1, hP2, hB_sum]; ring
  linarith

lemma coxeter_exists_path (G : CoxeterGraph n) (hn0 : 0 < n)
    (hconn : ∀ i j, Relation.ReflTransGen G.adj i j)
    (hex_heavy : ∃ u v : Fin n, u ≠ v ∧ 4 ≤ G.m u v) :
    ∃ p : Equiv.Perm (Fin n),
      ∀ i j : Fin n, G.adj (p i) (p j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 := by
  classical
  let Slen : Finset ℕ := (Finset.range n).filter (fun L => ∃ p : Fin (L + 1) → Fin n, IsSimplePath G.adj p)
  have h0_mem : 0 ∈ Slen := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn0,
      ⟨fun _ => ⟨0, hn0⟩, fun a b _ => Fin.ext (by have := a.2; have := b.2; omega), fun r => Fin.elim0 r⟩⟩
  obtain ⟨L, hLmem, hLmax⟩ := Finset.exists_max_image Slen id ⟨0, h0_mem⟩
  obtain ⟨p, hp_inj, hp_adj⟩ := (Finset.mem_filter.mp hLmem).2
  have hL_lt : L < n := Finset.mem_range.mp (Finset.mem_filter.mp hLmem).1
  have hclosed : ∀ x ∈ Set.range p, ∀ z : Fin n, G.adj x z → z ∈ Set.range p := by
    rintro _ ⟨r, rfl⟩ z hadj_rz
    by_contra hz
    have hnot_max : L + 1 < n := by
      have hcard_img : (Finset.univ.image p).card = L + 1 := by
        rw [Finset.card_image_of_injective _ hp_inj]; simp
      have hne_univ : Finset.univ.image p ≠ Finset.univ := by
        intro h; apply hz
        have : z ∈ Finset.univ.image p := by rw [h]; exact Finset.mem_univ z
        obtain ⟨s, _, hs⟩ := Finset.mem_image.mp this
        exact ⟨s, hs⟩
      have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hne_univ⟩)
      rw [hcard_img, Finset.card_univ, Fintype.card_fin] at hlt
      exact hlt
    have hr_lt := r.2
    by_cases hr0 : r.1 = 0
    · let p' : Fin (L + 2) → Fin n := fun s =>
        if h : s.1 = 0 then z else p ⟨s.1 - 1, by have := s.2; omega⟩
      have hp'_S : L + 1 ∈ Slen := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hnot_max, ⟨p', ?_, ?_⟩⟩
        · intro a b hab
          have ha_lt := a.2
          have hb_lt := b.2
          by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0
          · exact Fin.ext (ha.trans hb.symm)
          · simp only [p', dif_pos ha, dif_neg hb] at hab; exact absurd ⟨_, hab.symm⟩ hz
          · simp only [p', dif_neg ha, dif_pos hb] at hab; exact absurd ⟨_, hab⟩ hz
          · simp only [p', dif_neg ha, dif_neg hb] at hab
            exact Fin.ext (by have := congr_arg Fin.val (hp_inj hab); dsimp at this; omega)
        · intro s
          have hs_lt := s.2
          by_cases hs0 : s.1 = 0
          · simp only [p', Fin.val_castSucc, Fin.val_succ, dif_pos hs0,
              dif_neg (show s.1 + 1 ≠ 0 by omega)]
            have : p ⟨s.1 + 1 - 1, by omega⟩ = p r := by congr 1; exact Fin.ext (by dsimp; omega)
            rw [this]; exact G.adj_symm hadj_rz
          · simp only [p', Fin.val_castSucc, Fin.val_succ, dif_neg hs0,
              dif_neg (show s.1 + 1 ≠ 0 by omega)]
            have : p ⟨s.1 + 1 - 1, by omega⟩ = p ⟨(s.1 - 1) + 1, by omega⟩ := by
              congr 1; exact Fin.ext (by dsimp; omega)
            rw [this]; exact hp_adj ⟨s.1 - 1, by omega⟩
      have := hLmax (L + 1) hp'_S; dsimp at this; omega
    · by_cases hrL : r.1 = L
      · let p' : Fin (L + 2) → Fin n := fun s =>
          if h : s.1 < L + 1 then p ⟨s.1, h⟩ else z
        have hp'_S : L + 1 ∈ Slen := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hnot_max, ⟨p', ?_, ?_⟩⟩
          · intro a b hab
            have ha_lt := a.2
            have hb_lt := b.2
            by_cases ha : a.1 < L + 1 <;> by_cases hb : b.1 < L + 1
            · simp only [p', dif_pos ha, dif_pos hb] at hab
              have hv : (⟨a.1, ha⟩ : Fin (L + 1)).1 = (⟨b.1, hb⟩ : Fin (L + 1)).1 :=
                congr_arg Fin.val (hp_inj hab)
              exact Fin.ext hv
            · simp only [p', dif_pos ha, dif_neg hb] at hab; exact absurd ⟨_, hab⟩ hz
            · simp only [p', dif_neg ha, dif_pos hb] at hab; exact absurd ⟨_, hab.symm⟩ hz
            · exact Fin.ext (by omega)
          · intro s
            have hs_lt := s.2
            by_cases hs : s.1 < L
            · simp only [p', Fin.val_castSucc, Fin.val_succ,
                dif_pos (show s.1 < L + 1 by omega), dif_pos (show s.1 + 1 < L + 1 by omega)]
              exact hp_adj ⟨s.1, hs⟩
            · have hsL : s.1 = L := by omega
              simp only [p', Fin.val_castSucc, Fin.val_succ,
                dif_pos (show s.1 < L + 1 by omega), dif_neg (show ¬ (s.1 + 1 < L + 1) by omega)]
              have : p ⟨s.1, by omega⟩ = p r := by congr 1; exact Fin.ext (by dsimp; omega)
              rw [this]; exact hadj_rz
        have := hLmax (L + 1) hp'_S; dsimp at this; omega
      · let rprev : Fin (L + 1) := ⟨r.1 - 1, by omega⟩
        let rnext : Fin (L + 1) := ⟨r.1 + 1, by omega⟩
        have h1 : G.adj (p r) (p rprev) := by
          have := G.adj_symm (hp_adj ⟨r.1 - 1, by omega⟩)
          have heq : p ⟨(r.1 - 1) + 1, by omega⟩ = p r := by congr 1; exact Fin.ext (by dsimp; omega)
          simpa [rprev, heq] using this
        have h2 : G.adj (p r) (p rnext) := by
          have := hp_adj ⟨r.1, by omega⟩
          simpa [rnext] using this
        have hne12 : p rprev ≠ p rnext := fun h => by
          have := congr_arg Fin.val (hp_inj h); dsimp [rprev, rnext] at this; omega
        have hne1z : p rprev ≠ z := fun h => hz ⟨rprev, h⟩
        have hne2z : p rnext ≠ z := fun h => hz ⟨rnext, h⟩
        exact coxeter_no_deg3 G hconn hex_heavy (p r) (p rprev) (p rnext) z h1 h2 hadj_rz hne12 hne2z hne1z
  have hsurj : Function.Surjective p := by
    intro x
    have hr0 : p ⟨0, Nat.succ_pos L⟩ ∈ Set.range p := ⟨_, rfl⟩
    have hreach : Relation.ReflTransGen G.adj (p ⟨0, Nat.succ_pos L⟩) x := hconn _ _
    have hxmem : x ∈ Set.range p := by
      induction hreach with
      | refl => exact hr0
      | tail _ hbc ih => exact hclosed _ ih _ hbc
    exact hxmem
  have hL_eq : L + 1 = n := by
    have hbij : Function.Bijective p := ⟨hp_inj, hsurj⟩
    have hc := Fintype.card_of_bijective hbij
    simpa using hc
  let castF : Fin n ≃ Fin (L + 1) := finCongr hL_eq.symm
  let pe : Equiv.Perm (Fin n) := Equiv.ofBijective (p ∘ castF)
    (⟨hp_inj.comp castF.injective, hsurj.comp castF.surjective⟩)
  refine ⟨pe, fun i j => ?_⟩
  constructor
  · intro hadj_ij
    by_contra hnot
    push_neg at hnot
    have hij : i ≠ j := fun h => G.adj_irrefl (pe i) (h ▸ hadj_ij)
    have hcut : ∀ a b : Fin n, G.adj (pe a) (pe b) → a.1 + 1 < b.1 → False := by
      intro a b hab hgap
      have ha_lt := a.2
      have hb_lt := b.2
      let len := b.1 - a.1 + 1
      have hlen : len = b.1 - a.1 + 1 := rfl
      apply coxeter_no_cycle G (k := len) (by omega) (fun s => pe ⟨a.1 + s.1, by have := s.2; omega⟩)
      · intro x y hxy
        have := congr_arg Fin.val (pe.injective hxy)
        dsimp at this; exact Fin.ext (by omega)
      · intro s
        have hs_lt := s.2
        by_cases hs : s.1 + 1 < len
        · have hmod : (s.1 + 1) % len = s.1 + 1 := Nat.mod_eq_of_lt hs
          have h1 : pe ⟨a.1 + s.1, by omega⟩ = p ⟨a.1 + s.1, by omega⟩ := rfl
          have h2 : pe ⟨a.1 + (s.1 + 1) % len, by omega⟩ = p ⟨(a.1 + s.1) + 1, by omega⟩ := by
            change p ⟨a.1 + (s.1 + 1) % len, by omega⟩ = _
            congr 1; exact Fin.ext (by dsimp; omega)
          rw [h1, h2]; exact hp_adj ⟨a.1 + s.1, by omega⟩
        · have hsend : s.1 + 1 = len := by omega
          have hmod : (s.1 + 1) % len = 0 := by rw [hsend]; exact Nat.mod_self len
          have h1 : pe ⟨a.1 + s.1, by omega⟩ = pe b := by congr 1; exact Fin.ext (by dsimp; omega)
          have h2 : pe ⟨a.1 + (s.1 + 1) % len, by omega⟩ = pe a := by
            congr 1; exact Fin.ext (by dsimp; omega)
          rw [h1, h2]; exact G.adj_symm hab
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
    · exact hcut i j hadj_ij (by omega)
    · exact hcut j i (G.adj_symm hadj_ij) (by omega)
  · have hi_lt := i.2
    have hj_lt := j.2
    rintro (h | h)
    · have h1 : pe i = p ⟨i.1, by omega⟩ := rfl
      have h2 : pe j = p ⟨i.1 + 1, by omega⟩ := by
        change p ⟨j.1, by omega⟩ = _; congr 1; exact Fin.ext h.symm
      rw [h1, h2]; exact hp_adj ⟨i.1, by omega⟩
    · have h1 : pe j = p ⟨j.1, by omega⟩ := rfl
      have h2 : pe i = p ⟨j.1 + 1, by omega⟩ := by
        change p ⟨i.1, by omega⟩ = _; congr 1; exact Fin.ext h.symm
      rw [h1, h2]; exact G.adj_symm (hp_adj ⟨j.1, by omega⟩)

lemma coxeter_no_interior_four (G : CoxeterGraph n) (hn : 3 ≤ n) (hn4 : n ≠ 4)
    (pe : Equiv.Perm (Fin n))
    (hpe_adj : ∀ i j : Fin n, G.adj (pe i) (pe j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)
    {k0 : ℕ} (hk0 : k0 + 1 < n)
    (hmk0 : 4 ≤ G.m (pe ⟨k0, by omega⟩) (pe ⟨k0 + 1, hk0⟩))
    (hk0_ne0 : k0 ≠ 0) (hk0_neend : k0 + 2 ≠ n) : False := by
  have hn5 : 5 ≤ n := by omega
  have hpe_ne : ∀ a b : Fin n, a.1 ≠ b.1 → pe a ≠ pe b :=
    fun a b hab h => hab (congr_arg Fin.val (pe.injective h))
  have hex5 : ∃ v1 v2 v3 v4 v5 : Fin n,
      v1 ≠ v2 ∧ v1 ≠ v3 ∧ v1 ≠ v4 ∧ v1 ≠ v5 ∧
      v2 ≠ v3 ∧ v2 ≠ v4 ∧ v2 ≠ v5 ∧
      v3 ≠ v4 ∧ v3 ≠ v5 ∧ v4 ≠ v5 ∧
      dot (G.α v1) (G.α v2) ≤ -(1 / 2) ∧
      dot (G.α v2) (G.α v3) ≤ -(Real.sqrt 2 / 2) ∧
      dot (G.α v3) (G.α v4) ≤ -(1 / 2) ∧
      dot (G.α v4) (G.α v5) ≤ -(1 / 2) := by
    by_cases hright : k0 + 3 < n
    · let i1 : Fin n := ⟨k0 - 1, by omega⟩
      let i2 : Fin n := ⟨k0, by omega⟩
      let i3 : Fin n := ⟨k0 + 1, hk0⟩
      let i4 : Fin n := ⟨k0 + 2, by omega⟩
      let i5 : Fin n := ⟨k0 + 3, hright⟩
      refine ⟨pe i1, pe i2, pe i3, pe i4, pe i5,
        hpe_ne i1 i2 (by dsimp [i1, i2]; omega),
        hpe_ne i1 i3 (by dsimp [i1, i3]; omega),
        hpe_ne i1 i4 (by dsimp [i1, i4]; omega),
        hpe_ne i1 i5 (by dsimp [i1, i5]; omega),
        hpe_ne i2 i3 (by dsimp [i2, i3]; omega),
        hpe_ne i2 i4 (by dsimp [i2, i4]; omega),
        hpe_ne i2 i5 (by dsimp [i2, i5]; omega),
        hpe_ne i3 i4 (by dsimp [i3, i4]; omega),
        hpe_ne i3 i5 (by dsimp [i3, i5]; omega),
        hpe_ne i4 i5 (by dsimp [i4, i5]; omega),
        G.dot_le_half ((hpe_adj i1 i2).mpr (Or.inl (by dsimp [i1, i2]; omega))),
        G.dot_le_sqrt2 (hpe_ne i2 i3 (by dsimp [i2, i3]; omega)) hmk0,
        G.dot_le_half ((hpe_adj i3 i4).mpr (Or.inl rfl)),
        G.dot_le_half ((hpe_adj i4 i5).mpr (Or.inl rfl))⟩
    · have hk2 : 2 ≤ k0 := by omega
      let i1 : Fin n := ⟨k0 + 2, by omega⟩
      let i2 : Fin n := ⟨k0 + 1, hk0⟩
      let i3 : Fin n := ⟨k0, by omega⟩
      let i4 : Fin n := ⟨k0 - 1, by omega⟩
      let i5 : Fin n := ⟨k0 - 2, by omega⟩
      refine ⟨pe i1, pe i2, pe i3, pe i4, pe i5,
        hpe_ne i1 i2 (by dsimp [i1, i2]; omega),
        hpe_ne i1 i3 (by dsimp [i1, i3]; omega),
        hpe_ne i1 i4 (by dsimp [i1, i4]; omega),
        hpe_ne i1 i5 (by dsimp [i1, i5]; omega),
        hpe_ne i2 i3 (by dsimp [i2, i3]; omega),
        hpe_ne i2 i4 (by dsimp [i2, i4]; omega),
        hpe_ne i2 i5 (by dsimp [i2, i5]; omega),
        hpe_ne i3 i4 (by dsimp [i3, i4]; omega),
        hpe_ne i3 i5 (by dsimp [i3, i5]; omega),
        hpe_ne i4 i5 (by dsimp [i4, i5]; omega),
        G.dot_le_half ((hpe_adj i1 i2).mpr (Or.inr rfl)),
        G.dot_le_sqrt2 (hpe_ne i2 i3 (by dsimp [i2, i3]; omega)) (by rw [G.hm_symm]; exact hmk0),
        G.dot_le_half ((hpe_adj i3 i4).mpr (Or.inr (by dsimp [i3, i4]; omega))),
        G.dot_le_half ((hpe_adj i4 i5).mpr (Or.inr (by dsimp [i4, i5]; omega)))⟩
  obtain ⟨v1, v2, v3, v4, v5, h12, h13, h14, h15, h23, h24, h25, h34, h35, h45,
    hd12, hd23, hd34, hd45⟩ := hex5
  let p5 : Fin 5 → Fin n := ![v1, v2, v3, v4, v5]
  have hp5_inj : Function.Injective p5 := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [p5] at hab ⊢
    all_goals first | exact absurd hab h12 | exact absurd hab h13 | exact absurd hab h14 |
      exact absurd hab h15 | exact absurd hab h23 | exact absurd hab h24 |
      exact absurd hab h25 | exact absurd hab h34 | exact absurd hab h35 |
      exact absurd hab h45 | exact absurd hab.symm h12 | exact absurd hab.symm h13 |
      exact absurd hab.symm h14 | exact absurd hab.symm h15 | exact absurd hab.symm h23 |
      exact absurd hab.symm h24 | exact absurd hab.symm h25 | exact absurd hab.symm h34 |
      exact absurd hab.symm h35 | exact absurd hab.symm h45
  let x5 : Fin 5 → ℝ := ![Real.sqrt 2, 2 * Real.sqrt 2, 3, 2, 1]
  let E5 : Finset (Fin 5 × Fin 5) :=
    {(0, 1), (1, 0), (1, 2), (2, 1), (2, 3), (3, 2), (3, 4), (4, 3)}
  let w5 : Fin 5 × Fin 5 → ℝ := fun e =>
    if e = (1, 2) ∨ e = (2, 1) then Real.sqrt 2 / 2 else 1 / 2
  have hpos := pos_def_indexed G.α G.hα1 G.hα_dot_le G.hα_lin p5 hp5_inj x5
    (fun r => by fin_cases r <;> simp [x5] <;> positivity)
    ⟨4, by simp [x5]⟩
    E5
    (fun e he => by
      simp only [E5, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    w5
    (fun e he => by
      simp only [E5, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simpa [p5, w5] using hd12
      · rw [dot_comm]; simpa [p5, w5] using hd12
      · simpa [p5, w5] using hd23
      · rw [dot_comm]; simpa [p5, w5] using hd23
      · simpa [p5, w5] using hd34
      · rw [dot_comm]; simpa [p5, w5] using hd34
      · simpa [p5, w5] using hd45
      · rw [dot_comm]; simpa [p5, w5] using hd45)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hx0 : x5 0 = Real.sqrt 2 := rfl
  have hx1 : x5 1 = 2 * Real.sqrt 2 := rfl
  have hx2 : x5 2 = 3 := rfl
  have hx3 : x5 3 = 2 := rfl
  have hx4 : x5 4 = 1 := rfl
  have hw01 : w5 (0, 1) = 1 / 2 := by simp [w5]
  have hw10 : w5 (1, 0) = 1 / 2 := by simp [w5]
  have hw12 : w5 (1, 2) = Real.sqrt 2 / 2 := by simp [w5]
  have hw21 : w5 (2, 1) = Real.sqrt 2 / 2 := by simp [w5]
  have hw23 : w5 (2, 3) = 1 / 2 := by simp [w5]
  have hw32 : w5 (3, 2) = 1 / 2 := by simp [w5]
  have hw34 : w5 (3, 4) = 1 / 2 := by simp [w5]
  have hw43 : w5 (4, 3) = 1 / 2 := by simp [w5]
  rw [Fin.sum_univ_five] at hpos
  simp only [E5] at hpos
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton] at hpos
  rw [hx0, hx1, hx2, hx3, hx4, hw01, hw10, hw12, hw21, hw23, hw32, hw34, hw43] at hpos
  nlinarith [hsq2]

lemma coxeter_connected (G : CoxeterGraph n)
    {A : Finset (Fin n → ℝ)} (hA1 : ∀ v ∈ A, normSq v = 1)
    (eA : Fin n ≃ A) (hα_eq : ∀ i, G.α i = (eA i).1)
    (hB_WA : signedPerms n ⊆ (weylSubgroup A hA1 : Set (Matrix.orthogonalGroup (Fin n) ℝ))) :
    ∀ i j : Fin n, Relation.ReflTransGen G.adj i j := by
  classical
  let WA := weylSubgroup A hA1
  intro i₀ j₀
  let C : Set (Fin n) := {i | Relation.ReflTransGen G.adj i₀ i}
  by_contra hj0
  let V : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ (G.α '' C)
  have hdot0_cross : ∀ i ∈ C, ∀ j ∉ C, dot (G.α i) (G.α j) = 0 := by
    intro i hi j hj
    have hij : i ≠ j := fun h => hj (h ▸ hi)
    have hm2 : G.m i j = 2 := by
      have hge := G.hm_ge2 i j hij
      by_contra hne2
      have had : G.adj i j := ⟨hij, by omega⟩
      exact hj (Relation.ReflTransGen.tail hi had)
    rw [G.hm_dot i j hij, hm2, Nat.cast_ofNat, Real.cos_pi_div_two, neg_zero]
  have hrefl_pres_V : ∀ k : Fin n, ∀ v ∈ V, (reflMat (G.α k)).mulVec v ∈ V := by
    intro k v hv
    rw [reflMat_mulVec]
    by_cases hk : k ∈ C
    · exact V.sub_mem hv (V.smul_mem _ (Submodule.subset_span ⟨k, hk, rfl⟩))
    · have hdot0 : dot (G.α k) v = 0 := by
        refine Submodule.span_induction (p := fun w _ => dot (G.α k) w = 0) ?_ ?_ ?_ ?_ hv
        · rintro _ ⟨i, hi, rfl⟩
          rw [dot_comm]; exact hdot0_cross i hi k hk
        · exact dot_zero_right _
        · intro x y _ _ hx hy; rw [dot_add_right, hx, hy, add_zero]
        · intro c x _ hx; rw [dot_smul_right, hx, mul_zero]
      rw [hdot0, mul_zero, zero_smul, sub_zero]
      exact hv
  have hWA_pres_V : ∀ w ∈ WA, (∀ v ∈ V, w.1.mulVec v ∈ V) ∧ (∀ v ∈ V, w⁻¹.1.mulVec v ∈ V) := by
    intro w hw
    refine Subgroup.closure_induction (p := fun w _ =>
      (∀ v ∈ V, w.1.mulVec v ∈ V) ∧ (∀ v ∈ V, w⁻¹.1.mulVec v ∈ V)) ?_ ?_ ?_ ?_ hw
    · rintro g ⟨v, hvA, rfl⟩
      let k := eA.symm ⟨v, hvA⟩
      have hαk : G.α k = v := by rw [hα_eq]; simp [k]
      have hinv : (reflOrth v (hA1 v hvA))⁻¹ = reflOrth v (hA1 v hvA) := by
        apply Subtype.ext; exact reflMat_transpose v
      rw [hinv]
      refine ⟨fun x hx => ?_, fun x hx => ?_⟩ <;>
        · change (reflMat v).mulVec x ∈ V; rw [← hαk]; exact hrefl_pres_V k x hx
    · exact ⟨fun x hx => by simpa using hx, fun x hx => by simpa using hx⟩
    · intro a b _ _ ha hb
      refine ⟨fun x hx => ?_, fun x hx => ?_⟩
      · change (a.1 * b.1).mulVec x ∈ V; rw [← Matrix.mulVec_mulVec]; exact ha.1 _ (hb.1 x hx)
      · rw [_root_.mul_inv_rev]; change (b⁻¹.1 * a⁻¹.1).mulVec x ∈ V
        rw [← Matrix.mulVec_mulVec]; exact hb.2 _ (ha.2 x hx)
    · intro a _ ha; exact ⟨ha.2, by simpa [inv_inv] using ha.1⟩
  have hαi0_V : G.α i₀ ∈ V := Submodule.subset_span ⟨i₀, Relation.ReflTransGen.refl, rfl⟩
  have hαi0_ne : G.α i₀ ≠ 0 := by
    intro h; have := G.hα1 i₀; rw [h, normSq, dot_zero_left] at this; norm_num at this
  have hex_coord : ∃ r : Fin n, G.α i₀ r ≠ 0 := by
    by_contra h; push_neg at h; exact hαi0_ne (funext h)
  obtain ⟨r₀, hr₀⟩ := hex_coord
  have he_r0_V : stdBasis r₀ ∈ V := by
    have hflip : (signDiag r₀).1.mulVec (G.α i₀) ∈ V :=
      (hWA_pres_V (signDiag r₀) (hB_WA (signDiag_mem_signedPerms r₀))).1 (G.α i₀) hαi0_V
    have hsub : G.α i₀ - (signDiag r₀).1.mulVec (G.α i₀) = (2 * G.α i₀ r₀) • stdBasis r₀ := by
      funext a
      rw [Pi.sub_apply, signDiag_mulVec, Pi.smul_apply, smul_eq_mul, stdBasis]
      by_cases ha : a = r₀
      · subst ha; simp; ring
      · simp [ha]
    have hsmul_V : (2 * G.α i₀ r₀) • stdBasis r₀ ∈ V := by
      rw [← hsub]; exact V.sub_mem hαi0_V hflip
    have h2ne : (2 * G.α i₀ r₀) ≠ 0 := mul_ne_zero (by norm_num) hr₀
    have := V.smul_mem (2 * G.α i₀ r₀)⁻¹ hsmul_V
    rwa [smul_smul, inv_mul_cancel₀ h2ne, one_smul] at this
  have hall_e_V : ∀ r : Fin n, stdBasis r ∈ V := by
    intro r
    have hpm := (hWA_pres_V (permMat (Equiv.swap r₀ r))
      (hB_WA (permMat_mem_signedPerms (Equiv.swap r₀ r)))).1 (stdBasis r₀) he_r0_V
    have heq : (permMat (Equiv.swap r₀ r)).1.mulVec (stdBasis r₀) = stdBasis r := by
      funext a
      rw [permMat, signedPermMat_mulVec]
      simp only [ite_true, one_mul, stdBasis]
      have hiff : (Equiv.swap r₀ r)⁻¹ a = r₀ ↔ a = r := by
        constructor
        · intro h
          have := congr_arg (Equiv.swap r₀ r) h
          rw [perm_apply_inv, Equiv.swap_apply_left] at this; exact this
        · intro h; rw [h]
          have : (Equiv.swap r₀ r)⁻¹ (Equiv.swap r₀ r r₀) = r₀ := perm_inv_apply _ _
          simpa [Equiv.swap_apply_left] using this
      by_cases ha : a = r
      · rw [if_pos (hiff.mpr ha), if_pos ha]
      · rw [if_neg (mt hiff.mp ha), if_neg ha]
    rwa [heq] at hpm
  have hαj0_V : G.α j₀ ∈ V := by
    have hdecomp : G.α j₀ = ∑ r : Fin n, G.α j₀ r • stdBasis r := by
      funext a; simp [stdBasis, Finset.sum_apply]
    rw [hdecomp]
    exact Submodule.sum_mem _ fun r _ => V.smul_mem _ (hall_e_V r)
  have hdot_j0 : dot (G.α j₀) (G.α j₀) = 0 := by
    refine Submodule.span_induction (p := fun w _ => dot (G.α j₀) w = 0) ?_ ?_ ?_ ?_ hαj0_V
    · rintro _ ⟨i, hi, rfl⟩
      rw [dot_comm]; exact hdot0_cross i hi j₀ hj0
    · exact dot_zero_right _
    · intro x y _ _ hx hy; rw [dot_add_right, hx, hy, add_zero]
    · intro c x _ hx; rw [dot_smul_right, hx, mul_zero]
  have h1 : dot (G.α j₀) (G.α j₀) = 1 := G.hα1 j₀
  linarith

lemma coxeter_exists_heavy (G : CoxeterGraph n) (hn : 3 ≤ n)
    {K : Subgroup (Matrix.orthogonalGroup (Fin n) ℝ)}
    (hfin : (K : Set (Matrix.orthogonalGroup (Fin n) ℝ)).Finite)
    (hB : signedPerms n ⊆ (K : Set (Matrix.orthogonalGroup (Fin n) ℝ)))
    {t : Fin n → ℝ} {A : Finset (Fin n → ℝ)}
    (ht' : ∀ u ∈ rootSet K, dot u t ≠ 0)
    (hAel : ∀ α ∈ A, α ∈ rootSet K ∧ 0 < dot α t)
    (hAcone : ∀ u ∈ rootSet K, 0 < dot u t → InCone A u)
    (hlin_A : ∀ c : (Fin n → ℝ) → ℝ, ∑ α ∈ A, c α • α = 0 → ∀ α ∈ A, c α = 0)
    (eA : Fin n ≃ A) (hα_eq : ∀ i, G.α i = (eA i).1) :
    ∃ u v : Fin n, u ≠ v ∧ 4 ≤ G.m u v := by
  by_contra hno
  push_neg at hno
  let SZ : Subring ℝ := (Int.castRingHom ℝ).range
  have hSZ : ∀ v₁ ∈ A, ∀ v₂ ∈ A, 2 * dot v₁ v₂ ∈ SZ := by
    intro v₁ hv₁ v₂ hv₂
    let i := eA.symm ⟨v₁, hv₁⟩
    let j := eA.symm ⟨v₂, hv₂⟩
    have hv1 : G.α i = v₁ := by rw [hα_eq]; simp [i]
    have hv2 : G.α j = v₂ := by rw [hα_eq]; simp [j]
    rw [← hv1, ← hv2]
    by_cases hij : i = j
    · rw [hij]
      have : dot (G.α j) (G.α j) = 1 := G.hα1 j
      rw [this]; exact ⟨2, by norm_num⟩
    · have hge2 := G.hm_ge2 i j hij
      have hle3 := hno i j hij
      rw [G.hm_dot i j hij]
      have hcases : G.m i j = 2 ∨ G.m i j = 3 := by omega
      rcases hcases with hm2 | hm3
      · rw [hm2, Nat.cast_ofNat, Real.cos_pi_div_two]; exact ⟨0, by norm_num⟩
      · rw [hm3, Nat.cast_ofNat, Real.cos_pi_div_three]; exact ⟨-1, by norm_num⟩
  let f0 : Fin n := ⟨0, by omega⟩
  let f1 : Fin n := ⟨1, by omega⟩
  have hf01 : f0 ≠ f1 := by intro h; have := congr_arg Fin.val h; dsimp [f0, f1] at this; omega
  have hdot_in := root_dot_mem_subring hfin ht' hAel hAcone hlin_A SZ hSZ
    (ΦB_subset_rootSet hB (Or.inl ⟨f0, Or.inl rfl⟩))
    (ΦB_subset_rootSet hB (Or.inr ⟨f0, f1, hf01, true, true, rfl⟩))
  obtain ⟨k, hk⟩ := hdot_in
  have hval : 2 * dot (stdBasis f0) (twoRoot f0 f1 true true) = Real.sqrt 2 := by
    simp only [twoRoot, dot_smul_right, dot_add_right, ite_true, one_smul,
      dot_stdBasis_stdBasis, if_neg hf01, add_zero]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    field_simp [hne]; linarith
  rw [hval] at hk
  exact sqrt_two_not_int ⟨k, hk⟩

lemma coxeter_no_five (G : CoxeterGraph n) (hn : 3 ≤ n)
    {K : Subgroup (Matrix.orthogonalGroup (Fin n) ℝ)}
    (hfin : (K : Set (Matrix.orthogonalGroup (Fin n) ℝ)).Finite)
    (hB : signedPerms n ⊆ (K : Set (Matrix.orthogonalGroup (Fin n) ℝ)))
    {t : Fin n → ℝ} {A : Finset (Fin n → ℝ)}
    (ht' : ∀ u ∈ rootSet K, dot u t ≠ 0)
    (hAel : ∀ α ∈ A, α ∈ rootSet K ∧ 0 < dot α t)
    (hAcone : ∀ u ∈ rootSet K, 0 < dot u t → InCone A u)
    (hlin_A : ∀ c : (Fin n → ℝ) → ℝ, ∑ α ∈ A, c α • α = 0 → ∀ α ∈ A, c α = 0)
    (eA : Fin n ≃ A) (hα_eq : ∀ i, G.α i = (eA i).1)
    (pe : Equiv.Perm (Fin n)) {k0 : ℕ} (hk0 : k0 + 1 < n)
    (hm5 : G.m (pe ⟨k0, by omega⟩) (pe ⟨k0 + 1, hk0⟩) = 5)
    (hm_other : ∀ i j : Fin n, i ≠ j →
      ({pe i, pe j} : Set (Fin n)) ≠ {pe ⟨k0, by omega⟩, pe ⟨k0 + 1, hk0⟩} →
      G.m (pe i) (pe j) = if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then 3 else 2) : False := by
  have hZphi : ∀ v₁ ∈ A, ∀ v₂ ∈ A, 2 * dot v₁ v₂ ∈ ZPhiSubring := by
    intro v₁ hv₁ v₂ hv₂
    let i := pe.symm (eA.symm ⟨v₁, hv₁⟩)
    let j := pe.symm (eA.symm ⟨v₂, hv₂⟩)
    have hv1 : G.α (pe i) = v₁ := by rw [hα_eq]; simp [i]
    have hv2 : G.α (pe j) = v₂ := by rw [hα_eq]; simp [j]
    rw [← hv1, ← hv2]
    by_cases hij : i = j
    · rw [hij]
      have : dot (G.α (pe j)) (G.α (pe j)) = 1 := G.hα1 (pe j)
      rw [this]; exact ⟨2, 0, by norm_num⟩
    · have hpe_ne : pe i ≠ pe j := fun h => hij (pe.injective h)
      rw [G.hm_dot (pe i) (pe j) hpe_ne]
      by_cases hpair : ({pe i, pe j} : Set (Fin n)) = {pe ⟨k0, by omega⟩, pe ⟨k0 + 1, hk0⟩}
      · have hm_val : G.m (pe i) (pe j) = 5 := by
          have hi_mem : pe i ∈ ({pe ⟨k0, by omega⟩, pe ⟨k0 + 1, hk0⟩} : Set (Fin n)) :=
            hpair ▸ Set.mem_insert _ _
          have hj_mem : pe j ∈ ({pe ⟨k0, by omega⟩, pe ⟨k0 + 1, hk0⟩} : Set (Fin n)) :=
            hpair ▸ Set.mem_insert_of_mem _ rfl
          rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hi_mem hj_mem
          rcases hi_mem with hi' | hi' <;> rcases hj_mem with hj' | hj'
          · exact absurd (hi'.trans hj'.symm) hpe_ne
          · rw [hi', hj']; exact hm5
          · rw [hi', hj', G.hm_symm]; exact hm5
          · exact absurd (hi'.trans hj'.symm) hpe_ne
        rw [hm_val, Nat.cast_ofNat, Real.cos_pi_div_five]
        exact ⟨0, -1, by push_cast; ring⟩
      · rw [hm_other i j hij hpair]
        split_ifs
        · rw [Nat.cast_ofNat, Real.cos_pi_div_three]; exact ⟨-1, 0, by norm_num⟩
        · rw [Nat.cast_ofNat, Real.cos_pi_div_two]; exact ⟨0, 0, by norm_num⟩
  let f0 : Fin n := ⟨0, by omega⟩
  let f1 : Fin n := ⟨1, by omega⟩
  have hf01 : f0 ≠ f1 := by intro h; have := congr_arg Fin.val h; dsimp [f0, f1] at this; omega
  have hdot_in := root_dot_mem_subring hfin ht' hAel hAcone hlin_A ZPhiSubring hZphi
    (ΦB_subset_rootSet hB (Or.inl ⟨f0, Or.inl rfl⟩))
    (ΦB_subset_rootSet hB (Or.inr ⟨f0, f1, hf01, true, true, rfl⟩))
  obtain ⟨a, b, hab⟩ := hdot_in
  have hval : 2 * dot (stdBasis f0) (twoRoot f0 f1 true true) = Real.sqrt 2 := by
    simp only [twoRoot, dot_smul_right, dot_add_right, ite_true, one_smul,
      dot_stdBasis_stdBasis, if_neg hf01, add_zero]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    field_simp [hne]; linarith
  rw [hval] at hab
  exact sqrt_two_not_in_Zphi ⟨a, b, hab.symm⟩

lemma coxeter_type_Bn_eq_ΦB (G : CoxeterGraph n) (hn : 3 ≤ n)
    {K : Subgroup (Matrix.orthogonalGroup (Fin n) ℝ)}
    (hfin : (K : Set (Matrix.orthogonalGroup (Fin n) ℝ)).Finite)
    (hB : signedPerms n ⊆ (K : Set (Matrix.orthogonalGroup (Fin n) ℝ)))
    {t : Fin n → ℝ} {A : Finset (Fin n → ℝ)}
    (ht' : ∀ u ∈ rootSet K, dot u t ≠ 0)
    (hAel : ∀ α ∈ A, α ∈ rootSet K ∧ 0 < dot α t)
    (hAcone : ∀ u ∈ rootSet K, 0 < dot u t → InCone A u)
    (hlin_A : ∀ c : (Fin n → ℝ) → ℝ, ∑ α ∈ A, c α • α = 0 → ∀ α ∈ A, c α = 0)
    (eA : Fin n ≃ A) (hα_eq : ∀ i, G.α i = (eA i).1)
    (pe : Equiv.Perm (Fin n)) {k0 : ℕ} (hk0 : k0 + 1 < n)
    (hm4 : G.m (pe ⟨k0, by omega⟩) (pe ⟨k0 + 1, hk0⟩) = 4)
    (hm_other : ∀ i j : Fin n, i ≠ j →
      ({pe i, pe j} : Set (Fin n)) ≠ {pe ⟨k0, by omega⟩, pe ⟨k0 + 1, hk0⟩} →
      G.m (pe i) (pe j) = if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then 3 else 2)
    (hend : k0 = 0 ∨ k0 + 2 = n) :
    rootSet K = ΦB n := by
  classical
  have hn0 : 0 < n := by omega
  let hA1 : ∀ v ∈ A, normSq v = 1 := fun v hv => rootSet_normSq (hAel v hv).1
  let WA := weylSubgroup A hA1
  have hB_WA : signedPerms n ⊆ (WA : Set (Matrix.orthogonalGroup (Fin n) ℝ)) :=
    signedPerms_subset_weylSubgroup hfin hB ht' hAel hAcone hlin_A
  have hex_orient : ∃ q : Equiv.Perm (Fin n),
      (∀ i j : Fin n, i ≠ j →
        dot (G.α (q i)) (G.α (q j)) =
          if (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 0) then -(Real.sqrt 2 / 2)
          else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -(1 / 2)
          else 0) := by
    let rev : Equiv.Perm (Fin n) := ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
    let q : Equiv.Perm (Fin n) := if k0 = 0 then pe else pe * rev
    refine ⟨q, fun i j hij => ?_⟩
    have hi_lt := i.2
    have hj_lt := j.2
    have hq_ne : q i ≠ q j := fun h => hij (q.injective h)
    rw [G.hm_dot (q i) (q j) hq_ne]
    rcases hend with hk0_0 | hk0_end
    · have hqeq : q = pe := if_pos hk0_0
      rw [hqeq]
      by_cases h01 : (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 0)
      · rw [if_pos h01]
        have hm_val : G.m (pe i) (pe j) = 4 := by
          rcases h01 with ⟨hi0, hj1⟩ | ⟨hi1, hj0⟩
          · have h1 : i = ⟨k0, by omega⟩ := Fin.ext (by dsimp; omega)
            have h2 : j = ⟨k0 + 1, hk0⟩ := Fin.ext (by dsimp; omega)
            rw [h1, h2]; exact hm4
          · have h1 : i = ⟨k0 + 1, hk0⟩ := Fin.ext (by dsimp; omega)
            have h2 : j = ⟨k0, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [h1, h2, G.hm_symm]; exact hm4
        rw [hm_val, Nat.cast_ofNat, Real.cos_pi_div_four]
      · rw [if_neg h01]
        have hne_pair : ({pe i, pe j} : Set (Fin n)) ≠ {pe ⟨k0, by omega⟩, pe ⟨k0 + 1, hk0⟩} := by
          intro hpair
          have hi_mem : pe i ∈ ({pe ⟨k0, by omega⟩, pe ⟨k0 + 1, hk0⟩} : Set (Fin n)) :=
            hpair ▸ Set.mem_insert _ _
          have hj_mem : pe j ∈ ({pe ⟨k0, by omega⟩, pe ⟨k0 + 1, hk0⟩} : Set (Fin n)) :=
            hpair ▸ Set.mem_insert_of_mem _ rfl
          rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hi_mem hj_mem
          rcases hi_mem with hi' | hi' <;> rcases hj_mem with hj' | hj'
          · exact hij (pe.injective (hi'.trans hj'.symm))
          · have hi1 : i.1 = k0 := congr_arg Fin.val (pe.injective hi')
            have hj1 : j.1 = k0 + 1 := congr_arg Fin.val (pe.injective hj')
            exact h01 (Or.inl ⟨by omega, by omega⟩)
          · have hi1 : i.1 = k0 + 1 := congr_arg Fin.val (pe.injective hi')
            have hj1 : j.1 = k0 := congr_arg Fin.val (pe.injective hj')
            exact h01 (Or.inr ⟨by omega, by omega⟩)
          · exact hij (pe.injective (hi'.trans hj'.symm))
        rw [hm_other i j hij hne_pair]
        split_ifs <;> simp [Real.cos_pi_div_three, Real.cos_pi_div_two]
    · have hk0_ne0 : k0 ≠ 0 := by omega
      have hqeq : q = pe * rev := if_neg hk0_ne0
      rw [hqeq]
      simp only [Equiv.Perm.coe_mul, Function.comp_apply]
      have hrev_val : ∀ r : Fin n, (rev r).1 = n - 1 - r.1 := fun r => by
        change r.rev.1 = _; rw [Fin.val_rev]; omega
      have hri_ne : rev i ≠ rev j := fun h => hij (rev.injective h)
      by_cases h01 : (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 0)
      · rw [if_pos h01]
        have hm_val : G.m (pe (rev i)) (pe (rev j)) = 4 := by
          rcases h01 with ⟨hi0, hj1⟩ | ⟨hi1, hj0⟩
          · have h1 : rev i = ⟨k0 + 1, hk0⟩ := Fin.ext (by dsimp; rw [hrev_val]; omega)
            have h2 : rev j = ⟨k0, by omega⟩ := Fin.ext (by dsimp; rw [hrev_val]; omega)
            rw [h1, h2, G.hm_symm]; exact hm4
          · have h1 : rev i = ⟨k0, by omega⟩ := Fin.ext (by dsimp; rw [hrev_val]; omega)
            have h2 : rev j = ⟨k0 + 1, hk0⟩ := Fin.ext (by dsimp; rw [hrev_val]; omega)
            rw [h1, h2]; exact hm4
        rw [hm_val, Nat.cast_ofNat, Real.cos_pi_div_four]
      · rw [if_neg h01]
        have hne_pair : ({pe (rev i), pe (rev j)} : Set (Fin n)) ≠
            {pe ⟨k0, by omega⟩, pe ⟨k0 + 1, hk0⟩} := by
          intro hpair
          have hi_mem : pe (rev i) ∈ ({pe ⟨k0, by omega⟩, pe ⟨k0 + 1, hk0⟩} : Set (Fin n)) :=
            hpair ▸ Set.mem_insert _ _
          have hj_mem : pe (rev j) ∈ ({pe ⟨k0, by omega⟩, pe ⟨k0 + 1, hk0⟩} : Set (Fin n)) :=
            hpair ▸ Set.mem_insert_of_mem _ rfl
          rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hi_mem hj_mem
          rcases hi_mem with hi' | hi' <;> rcases hj_mem with hj' | hj'
          · exact hri_ne (pe.injective (hi'.trans hj'.symm))
          · have hi1 : (rev i).1 = k0 := congr_arg Fin.val (pe.injective hi')
            have hj1 : (rev j).1 = k0 + 1 := congr_arg Fin.val (pe.injective hj')
            rw [hrev_val] at hi1 hj1
            exact h01 (Or.inr ⟨by omega, by omega⟩)
          · have hi1 : (rev i).1 = k0 + 1 := congr_arg Fin.val (pe.injective hi')
            have hj1 : (rev j).1 = k0 := congr_arg Fin.val (pe.injective hj')
            rw [hrev_val] at hi1 hj1
            exact h01 (Or.inl ⟨by omega, by omega⟩)
          · exact hri_ne (pe.injective (hi'.trans hj'.symm))
        rw [hm_other (rev i) (rev j) hri_ne hne_pair]
        have hadj_rev : ((rev i).1 + 1 = (rev j).1 ∨ (rev j).1 + 1 = (rev i).1) ↔
            (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) := by
          rw [hrev_val, hrev_val]; omega
        rw [if_congr hadj_rev rfl rfl]
        split_ifs <;> simp [Real.cos_pi_div_three, Real.cos_pi_div_two]
  obtain ⟨q, hq_dot⟩ := hex_orient
  let β : Fin n → (Fin n → ℝ) := fun r => G.α (q r)
  have hβ1 : ∀ r, normSq (β r) = 1 := fun r => G.hα1 (q r)
  let f : ℕ → (Fin n → ℝ) := Nat.rec
    (β ⟨0, hn0⟩)
    (fun r prev => if h : r + 1 < n then Real.sqrt 2 • β ⟨r + 1, h⟩ + prev else 0)
  have hf_dot_β : ∀ r : ℕ, r < n → ∀ s : Fin n, r < s.1 →
      dot (f r) (β s) = if s.1 = r + 1 then -(Real.sqrt 2 / 2) else 0 := by
    intro r
    induction r with
    | zero =>
      intro _ s hs
      have hne : (⟨0, hn0⟩ : Fin n) ≠ s := fun h => by
        have := congr_arg Fin.val h; dsimp at this; omega
      change dot (G.α (q ⟨0, hn0⟩)) (G.α (q s)) = _
      rw [hq_dot ⟨0, hn0⟩ s hne]
      by_cases hs1 : s.1 = 1
      · simp [hs1]
      · simp [hs1, Ne.symm hs1]
    | succ r ih =>
      intro hr1 s hs
      have hf_eq : f (r + 1) = Real.sqrt 2 • β ⟨r + 1, hr1⟩ + f r := by
        change (if h : r + 1 < n then Real.sqrt 2 • β ⟨r + 1, h⟩ + f r else 0) = _
        rw [dif_pos hr1]
      rw [hf_eq, dot_add_left, dot_smul_left]
      have hfr : dot (f r) (β s) = 0 := by
        rw [ih (by omega) s (by omega), if_neg (by omega)]
      have hne : (⟨r + 1, hr1⟩ : Fin n) ≠ s := fun h => by
        have := congr_arg Fin.val h; dsimp at this; omega
      have hβs : dot (β ⟨r + 1, hr1⟩) (β s) =
          if s.1 = r + 2 then -(1 / 2) else 0 := by
        change dot (G.α (q ⟨r + 1, hr1⟩)) (G.α (q s)) = _
        rw [hq_dot ⟨r + 1, hr1⟩ s hne]
        dsimp only
        have hnot01 : ¬ (((r + 1 = 0 ∧ s.1 = 1) ∨ (r + 1 = 1 ∧ s.1 = 0))) := by omega
        rw [if_neg hnot01]
        by_cases hs2 : s.1 = r + 2
        · rw [if_pos (by omega), if_pos hs2]
        · rw [if_neg (by omega), if_neg hs2]
      rw [hfr, add_zero, hβs]
      by_cases hs2 : s.1 = r + 2
      · simp [hs2]; ring
      · simp [hs2]
  have hf_onb : ∀ r : ℕ, r < n →
      normSq (f r) = 1 ∧ ∀ i : ℕ, i < r → dot (f i) (f r) = 0 := by
    intro r
    induction r with
    | zero =>
      intro _
      exact ⟨hβ1 ⟨0, hn0⟩, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ r ih =>
      intro hr1
      obtain ⟨hr_n, hr_o⟩ := ih (by omega)
      have hf_eq : f (r + 1) = Real.sqrt 2 • β ⟨r + 1, hr1⟩ + f r := by
        change (if h : r + 1 < n then Real.sqrt 2 • β ⟨r + 1, h⟩ + f r else 0) = _
        rw [dif_pos hr1]
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hns : normSq (f (r + 1)) = 1 := by
        rw [hf_eq, normSq_add, normSq_smul, hβ1, hr_n, dot_smul_left, dot_comm,
          hf_dot_β r (by omega) ⟨r + 1, hr1⟩ (by dsimp; omega), if_pos rfl]
        nlinarith
      refine ⟨hns, fun i hi => ?_⟩
      rw [hf_eq, dot_add_right, dot_smul_right]
      by_cases hir : i = r
      · subst hir
        have h1 : dot (f i) (f i) = 1 := hr_n
        rw [h1, hf_dot_β i (by omega) ⟨i + 1, hr1⟩ (by dsimp; omega), if_pos rfl]
        nlinarith
      · have hilt : i < r := by omega
        rw [hr_o i hilt, add_zero, hf_dot_β i (by omega) ⟨r + 1, hr1⟩ (by dsimp; omega),
          if_neg (by dsimp; omega), mul_zero]
  let Umat : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => f j.1 i
  have hU_orth : Umat ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
    rw [mem_orth_iff']
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Umat, Matrix.of_apply, Matrix.one_apply]
    change dot (f i.1) (f j.1) = if i = j then 1 else 0
    rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
    · rw [if_neg (fun h => by subst h; exact Nat.lt_irrefl _ hlt)]
      exact (hf_onb j.1 j.2).2 i.1 hlt
    · have hij : i = j := Fin.ext heq
      subst hij
      rw [if_pos rfl]
      exact (hf_onb i.1 i.2).1
    · rw [if_neg (fun h => by subst h; exact Nat.lt_irrefl _ hgt), dot_comm]
      exact (hf_onb i.1 i.2).2 j.1 hgt
  let U : Matrix.orthogonalGroup (Fin n) ℝ := ⟨Umat, hU_orth⟩
  have hU_mulVec : ∀ r : Fin n, U.1.mulVec (stdBasis r) = f r.1 := fun r => by
    funext i; rw [mulVec_stdBasis]; rfl
  have hUinv_mulVec : ∀ r : Fin n, U⁻¹.1.mulVec (f r.1) = stdBasis r := fun r => by
    rw [← hU_mulVec r, orth_inv_val, Matrix.mulVec_mulVec, orth_transpose_mul_val,
      Matrix.one_mulVec]
  have hWA_conj_B : ∀ w ∈ WA, U⁻¹ * w * U ∈ signedPerms n := by
    intro w hw
    refine Subgroup.closure_induction (p := fun w _ => U⁻¹ * w * U ∈ signedPerms n)
      ?_ ?_ ?_ ?_ hw
    · rintro g ⟨v, hvA, rfl⟩
      let r := q.symm (eA.symm ⟨v, hvA⟩)
      have hr_lt := r.2
      have hβr : β r = v := by change G.α (q r) = v; rw [hα_eq]; simp [r]
      have hconj := reflOrth_conj U⁻¹ (hA1 v hvA)
      rw [inv_inv] at hconj
      rw [hconj]
      by_cases hr0 : r.1 = 0
      · have hv_f0 : v = f 0 := by
          rw [← hβr]; congr 1; exact Fin.ext hr0
        have hu_eq : U⁻¹.1.mulVec v = stdBasis ⟨0, hn0⟩ := by
          rw [hv_f0]; exact hUinv_mulVec ⟨0, hn0⟩
        have heq_orth : reflOrth (U⁻¹.1.mulVec v) (by rw [normSq_mulVec_orth]; exact hA1 v hvA) =
            signDiag ⟨0, hn0⟩ := by
          apply Subtype.ext
          change reflMat (U⁻¹.1.mulVec v) = reflMat (stdBasis ⟨0, hn0⟩)
          rw [hu_eq]
        rw [heq_orth]
        exact signDiag_mem_signedPerms ⟨0, hn0⟩
      · let rp : Fin n := ⟨r.1 - 1, by omega⟩
        have hrrp : r ≠ rp := by
          intro h; have := congr_arg Fin.val h; dsimp [rp] at this; omega
        have hv_diff : v = (1 / Real.sqrt 2) • (f r.1 - f rp.1) := by
          have hf_step : f r.1 = Real.sqrt 2 • β r + f rp.1 := by
            have hr_eq : r.1 = rp.1 + 1 := by dsimp [rp]; omega
            have hlt : rp.1 + 1 < n := by omega
            have h1 : f (rp.1 + 1) = Real.sqrt 2 • β ⟨rp.1 + 1, hlt⟩ + f rp.1 := by
              change (if h : rp.1 + 1 < n then Real.sqrt 2 • β ⟨rp.1 + 1, h⟩ + f rp.1 else 0) = _
              rw [dif_pos hlt]
            have hr_fin : (⟨rp.1 + 1, hlt⟩ : Fin n) = r := Fin.ext hr_eq.symm
            rw [hr_eq, h1, hr_fin]
          have h2ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
          rw [hf_step, add_sub_cancel_right, smul_smul, one_div_mul_cancel h2ne, one_smul, hβr]
        have hu_eq : U⁻¹.1.mulVec v = swapUnit r rp := by
          rw [hv_diff, Matrix.mulVec_smul, Matrix.mulVec_sub, hUinv_mulVec r, hUinv_mulVec rp]
          rfl
        have heq_orth : reflOrth (U⁻¹.1.mulVec v) (by rw [normSq_mulVec_orth]; exact hA1 v hvA) =
            swapMat r rp hrrp := by
          apply Subtype.ext
          change reflMat (U⁻¹.1.mulVec v) = reflMat (swapUnit r rp)
          rw [hu_eq]
        rw [heq_orth]
        exact swapMat_mem_signedPerms hrrp
    · simpa using signedPerms_one_mem
    · intro a b _ _ ha hb
      have hmul : U⁻¹ * (a * b) * U = (U⁻¹ * a * U) * (U⁻¹ * b * U) := by group
      rw [hmul]; exact signedPerms_mul_mem ha hb
    · intro a _ ha
      have hinv : U⁻¹ * a⁻¹ * U = (U⁻¹ * a * U)⁻¹ := by group
      rw [hinv]; exact signedPerms_inv_mem ha
  have hWA_fin : (WA : Set (Matrix.orthogonalGroup (Fin n) ℝ)).Finite :=
    hfin.subset (weylSubgroup_le (fun v hv => (hAel v hv).1))
  have hB_fin : (signedPerms n).Finite := signedPerms_finite
  have hWA_eq_B : (WA : Set (Matrix.orthogonalGroup (Fin n) ℝ)) = signedPerms n := by
    have hcard_le : hWA_fin.toFinset.card ≤ hB_fin.toFinset.card := by
      refine Finset.card_le_card_of_injOn (fun w => U⁻¹ * w * U) ?_ ?_
      · intro w hw
        exact hB_fin.mem_toFinset.mpr (hWA_conj_B w (hWA_fin.mem_toFinset.mp hw))
      · intro x _ y _ hxy
        have := congr_arg (fun g => U * g * U⁻¹) hxy
        simpa [mul_assoc] using this
    have hsub_fin : hB_fin.toFinset ⊆ hWA_fin.toFinset := fun g hg =>
      hWA_fin.mem_toFinset.mpr (hB_WA (hB_fin.mem_toFinset.mp hg))
    have hfin_eq := Finset.eq_of_subset_of_card_le hsub_fin hcard_le
    ext g
    rw [← hWA_fin.mem_toFinset, ← hB_fin.mem_toFinset, hfin_eq]
  apply Set.Subset.antisymm _ (ΦB_subset_rootSet hB)
  intro u hu
  have hmem_WA := reflOrth_mem_weylSubgroup_of_root hfin ht' hAel hAcone hlin_A hu
  have hmem_B : reflOrth u (rootSet_normSq hu) ∈ signedPerms n := by
    rw [← hWA_eq_B]; exact hmem_WA
  exact reflOrth_mem_signedPerms_imp_mem_ΦB (rootSet_normSq hu) hmem_B

lemma finite_eq_signedPerms (hn : 3 ≤ n) (hn4 : n ≠ 4)
    {K : Subgroup (Matrix.orthogonalGroup (Fin n) ℝ)}
    (hfin : (K : Set (Matrix.orthogonalGroup (Fin n) ℝ)).Finite)
    (hB : signedPerms n ⊆ (K : Set (Matrix.orthogonalGroup (Fin n) ℝ))) :
    (K : Set (Matrix.orthogonalGroup (Fin n) ℝ)) = signedPerms n := by
  classical
  by_cases hΦeq : rootSet K = ΦB n
  · exact eq_signedPerms_of_rootSet_eq_ΦB hn hfin hB hΦeq
  · exfalso
    have hn0 : 0 < n := by omega
    obtain ⟨t, A, ht', hAel, hAcone, _, hno_rel, hdot_le, hlin_A, hAcard⟩ :=
      exists_simple_system hfin hB
    let hA1 : ∀ v ∈ A, normSq v = 1 := fun v hv => rootSet_normSq (hAel v hv).1
    have hB_WA : signedPerms n ⊆ (weylSubgroup A hA1 : Set (Matrix.orthogonalGroup (Fin n) ℝ)) :=
      signedPerms_subset_weylSubgroup hfin hB ht' hAel hAcone hlin_A
    have hcard_coe : Fintype.card A = n := by simpa [Fintype.card_coe] using hAcard
    let eA : Fin n ≃ A := (Fintype.equivFinOfCardEq hcard_coe).symm
    let α : Fin n → (Fin n → ℝ) := fun i => (eA i).1
    have hα_mem : ∀ i : Fin n, α i ∈ A := fun i => (eA i).2
    have hα_inj : Function.Injective α := fun i j h => eA.injective (Subtype.ext h)
    have hα1 : ∀ i : Fin n, normSq (α i) = 1 := fun i => hA1 (α i) (hα_mem i)
    have hα_dot_le : ∀ i j : Fin n, i ≠ j → dot (α i) (α j) ≤ 0 := fun i j hij =>
      hdot_le (α i) (hα_mem i) (α j) (hα_mem j) (fun h => hij (hα_inj h))
    have hα_lin : ∀ c : Fin n → ℝ, ∑ i : Fin n, c i • α i = 0 → ∀ i : Fin n, c i = 0 := by
      intro c hc i
      let c' : (Fin n → ℝ) → ℝ := fun v => if hv : v ∈ A then c (eA.symm ⟨v, hv⟩) else 0
      have hsum' : ∑ v ∈ A, c' v • v = 0 := by
        rw [← Finset.sum_coe_sort A (fun v => c' v • v)]
        rw [← Equiv.sum_comp eA]
        convert hc using 1
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [c', α, (eA j).2]
      have h0 := hlin_A c' hsum' (α i) (hα_mem i)
      simpa [c', hα_mem i, α] using h0
    have hm_ex : ∀ i j : Fin n, i ≠ j → ∃ m : ℕ, 2 ≤ m ∧ dot (α i) (α j) = -Real.cos (Real.pi / (m : ℝ)) :=
      fun i j hij => dot_simple_eq_neg_cos_pi_div hfin (fun v hv => (hAel v hv).1)
        hno_rel hdot_le hlin_A (hα_mem i) (hα_mem j) (fun h => hij (hα_inj h))
    let m : Fin n → Fin n → ℕ := fun i j => if h : i ≠ j then Classical.choose (hm_ex i j h) else 1
    have hm_ge2 : ∀ i j : Fin n, i ≠ j → 2 ≤ m i j := fun i j hij => by
      simp only [m, dif_pos hij]; exact (Classical.choose_spec (hm_ex i j hij)).1
    have hm_dot : ∀ i j : Fin n, i ≠ j → dot (α i) (α j) = -Real.cos (Real.pi / (m i j : ℝ)) :=
      fun i j hij => by simp only [m, dif_pos hij]; exact (Classical.choose_spec (hm_ex i j hij)).2
    have hm_symm : ∀ i j : Fin n, m i j = m j i := by
      intro i j
      by_cases hij : i = j
      · subst hij; rfl
      · have h1 := hm_dot i j hij
        have h2 := hm_dot j i (Ne.symm hij)
        rw [dot_comm] at h1
        exact neg_cos_pi_div_inj (hm_ge2 i j hij) (hm_ge2 j i (Ne.symm hij)) (h1.symm.trans h2)
    let G : CoxeterGraph n := ⟨α, hα1, hα_dot_le, hα_lin, m, hm_ge2, hm_dot, hm_symm⟩
    have hα_eq : ∀ i, G.α i = (eA i).1 := fun _ => rfl
    have hconn := coxeter_connected G hA1 eA hα_eq hB_WA
    have hex_heavy := coxeter_exists_heavy G hn hfin hB ht' hAel hAcone hlin_A eA hα_eq
    obtain ⟨pe, hpe_adj⟩ := coxeter_exists_path G hn0 hconn hex_heavy
    obtain ⟨u0, v0, huv0, hm0⟩ := hex_heavy
    let iu := pe.symm u0
    let iv := pe.symm v0
    have hiu_lt := iu.2
    have hiv_lt := iv.2
    have hadj_uv : G.adj (pe iu) (pe iv) := by
      simp only [iu, iv, Equiv.apply_symm_apply]; exact ⟨huv0, by omega⟩
    have hadj_idx : iu.1 + 1 = iv.1 ∨ iv.1 + 1 = iu.1 := (hpe_adj iu iv).mp hadj_uv
    have hex_k : ∃ k : ℕ, ∃ hk : k + 1 < n, 4 ≤ G.m (pe ⟨k, by omega⟩) (pe ⟨k + 1, hk⟩) := by
      rcases hadj_idx with h | h
      · refine ⟨iu.1, by omega, ?_⟩
        have h1 : pe ⟨iu.1, by omega⟩ = u0 := by simp [iu]
        have h2 : pe ⟨iu.1 + 1, by omega⟩ = v0 := by
          have : (⟨iu.1 + 1, by omega⟩ : Fin n) = iv := Fin.ext h
          rw [this]; simp [iv]
        rw [h1, h2]; exact hm0
      · refine ⟨iv.1, by omega, ?_⟩
        have h1 : pe ⟨iv.1, by omega⟩ = v0 := by simp [iv]
        have h2 : pe ⟨iv.1 + 1, by omega⟩ = u0 := by
          have : (⟨iv.1 + 1, by omega⟩ : Fin n) = iu := Fin.ext h
          rw [this]; simp [iu]
        rw [h1, h2, G.hm_symm]; exact hm0
    obtain ⟨k0, hk0, hmk0⟩ := hex_k
    have hmk0_le5 : G.m (pe ⟨k0, by omega⟩) (pe ⟨k0 + 1, hk0⟩) ≤ 5 :=
      coxeter_no_ge6 G hn hconn _ _ (fun h => by have := congr_arg Fin.val (pe.injective h); simp at this)
    have hm_other : ∀ i j : Fin n, i ≠ j →
        ({pe i, pe j} : Set (Fin n)) ≠ {pe ⟨k0, by omega⟩, pe ⟨k0 + 1, hk0⟩} →
        G.m (pe i) (pe j) = if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then 3 else 2 := by
      intro i j hij hne_pair
      have hpe_ne : pe i ≠ pe j := fun h => hij (pe.injective h)
      have hle3 : G.m (pe i) (pe j) ≤ 3 := by
        by_contra hgt; push_neg at hgt
        exact hne_pair (coxeter_uniq_heavy G hconn hpe_ne hgt
          (fun h => by have := congr_arg Fin.val (pe.injective h); simp at this) hmk0)
      by_cases had : i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
      · rw [if_pos had]
        have hge3 : 3 ≤ G.m (pe i) (pe j) := ((hpe_adj i j).mpr had).2
        omega
      · rw [if_neg had]
        have hlt3 : ¬ 3 ≤ G.m (pe i) (pe j) := fun hge3 => had ((hpe_adj i j).mp ⟨hpe_ne, hge3⟩)
        have hge2 := G.hm_ge2 (pe i) (pe j) hpe_ne
        omega
    have h45 : G.m (pe ⟨k0, by omega⟩) (pe ⟨k0 + 1, hk0⟩) = 5 ∨
        G.m (pe ⟨k0, by omega⟩) (pe ⟨k0 + 1, hk0⟩) = 4 := by omega
    rcases h45 with hm5 | hm4
    · exact coxeter_no_five G hn hfin hB ht' hAel hAcone hlin_A eA hα_eq pe hk0 hm5 hm_other
    · by_cases hend : k0 = 0 ∨ k0 + 2 = n
      · exact hΦeq (coxeter_type_Bn_eq_ΦB G hn hfin hB ht' hAel hAcone hlin_A eA hα_eq pe hk0 hm4 hm_other hend)
      · push_neg at hend
        exact coxeter_no_interior_four G hn hn4 pe hpe_adj hk0 hmk0 hend.1 hend.2

end CoxeterFinite

end

end OMA.P_mo_485273

theorem OMA.solution : type_of% @OMA.S_mo_485273.main := by
  intro n hn
  constructor
  · intro hmax hn4
    subst hn4
    exact OMA.P_mo_485273.not_maximal_four hmax
  · intro hn4 K hKclosed hB
    rcases (K : Set (Matrix.orthogonalGroup (Fin n) ℝ)).finite_or_infinite with hfin | hinf
    · left
      exact OMA.P_mo_485273.finite_eq_signedPerms hn hn4 hfin hB
    · right
      exact OMA.P_mo_485273.infinite_eq_top hn hKclosed hB hinf
