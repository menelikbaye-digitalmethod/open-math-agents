import OMAStatements.S_mo_251576

/-!
# Proof of mo-251576: Fixed-size sums of independent uniform permutation matrices

We prove all four parts of `OMA.S_mo_251576.main`:
1. The explicit `(d+1) × d` Helmert frame `frame d` has zero column sums and satisfies
   `(frame d).transpose * frame d = 1`.
2. Completing `frame d` with the constant unit column `(√(d+1))⁻¹` yields an orthogonal
   matrix `orthoMat d` that simultaneously block-diagonalizes every `permMat π` and
   `meanMat d`, giving the characteristic polynomial factorizations and constant row sums.
3. By permutation transitivity on singletons and distinct ordered pairs, the compressed
   entries have mean `0` and covariance `δ_{a,a'} δ_{b,b'} / d`. Applying the 1D
   characteristic-function CLT (`tendsto_charFun_inv_sqrt_mul_pow`) along every direction
   `t : E d` and Lévy's continuity theorem gives weak convergence to `stdGaussian (E d)`.
4. Each characteristic polynomial coefficient is a polynomial in the matrix entries, hence
   continuous on `E d`; `ProbabilityMeasure.continuous_map` gives joint weak convergence.
-/

namespace OMA.Mo251576

open Finset Matrix MeasureTheory ProbabilityTheory Filter Polynomial OMA.S_mo_251576
open scoped BigOperators Topology RealInnerProductSpace

noncomputable section

lemma frame_col_sum {d : ℕ} (hd : 0 < d) (a : Fin d) : ∑ i : I d, frame d i a = 0 := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [Fintype.sum_option]
  simp only [frame, sum_sub_distrib, sum_ite_eq', mem_univ, ↓reduceIte, sum_const, card_fin,
    nsmul_eq_mul]
  field_simp; ring

lemma frame_ortho {d : ℕ} (hd : 0 < d) : (frame d).transpose * frame d = 1 := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  set s : ℝ := (√((d : ℝ) + 1))⁻¹
  have hs2 : ((d : ℝ) + 1) * s ^ 2 = 1 := by
    simp only [s, inv_pow, Real.sq_sqrt hd1.le]; exact mul_inv_cancel₀ hd1.ne'
  ext a b
  rw [mul_apply, Fintype.sum_option, one_apply]
  simp only [transpose_apply, frame]
  have h1 : ∀ j : Fin d, ((if j = a then (1 : ℝ) else 0) - (1 - s) / d) *
      ((if j = b then (1 : ℝ) else 0) - (1 - s) / d) =
      (if j = a then if j = b then (1 : ℝ) else 0 else 0) -
        (if j = a then (1 : ℝ) else 0) * ((1 - s) / d) -
        ((1 - s) / d) * (if j = b then (1 : ℝ) else 0) + ((1 - s) / d) ^ 2 := by
    intro j; split_ifs <;> ring
  change (-s) * (-s) + ∑ j : Fin d, ((if j = a then (1 : ℝ) else 0) - (1 - s) / d) *
      ((if j = b then (1 : ℝ) else 0) - (1 - s) / d) = _
  simp_rw [h1]
  simp only [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_ite_eq', mem_univ,
    ↓reduceIte, sum_const, card_fin, nsmul_eq_mul]
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have h2 : (d : ℝ) * ((-s) * (-s) - 2 * ((1 - s) / d) + (d : ℝ) * ((1 - s) / d) ^ 2) =
      ((d : ℝ) + 1) * s ^ 2 - 1 := by field_simp; ring
  nlinarith

def optEquiv (d : ℕ) : I d ≃ Unit ⊕ Fin d where
  toFun | none => Sum.inl () | some j => Sum.inr j
  invFun | Sum.inl _ => none | Sum.inr j => some j
  left_inv | none => rfl | some _ => rfl
  right_inv | Sum.inl () => rfl | Sum.inr _ => rfl

def orthoMat (d : ℕ) : Matrix (I d) (Unit ⊕ Fin d) ℝ :=
  fun i x => match x with | Sum.inl _ => (√((d : ℝ) + 1))⁻¹ | Sum.inr a => frame d i a

lemma orthoMat_t_mul {d : ℕ} (hd : 0 < d) : (orthoMat d).transpose * orthoMat d = 1 := by
  have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  ext x y
  rw [mul_apply, one_apply]
  cases x with
  | inl u =>
    cases y with
    | inl v =>
      cases u; cases v
      simp only [transpose_apply, orthoMat, ↓reduceIte, sum_const, card_univ,
        Fintype.card_option, Fintype.card_fin, nsmul_eq_mul]
      rw [← sq, inv_pow, Real.sq_sqrt hd1.le]; push_cast; exact mul_inv_cancel₀ hd1.ne'
    | inr b =>
      simp only [transpose_apply, orthoMat, reduceCtorEq, ↓reduceIte, ← mul_sum,
        frame_col_sum hd b, mul_zero]
  | inr a =>
    cases y with
    | inl v =>
      simp only [transpose_apply, orthoMat, reduceCtorEq, ↓reduceIte, ← sum_mul,
        frame_col_sum hd a, zero_mul]
    | inr b =>
      simpa [mul_apply, transpose_apply, orthoMat, one_apply] using
        congrFun (congrFun (frame_ortho hd) a) b

lemma charpoly_ortho_conj {d : ℕ} (hd : 0 < d) (M : Matrix (I d) (I d) ℝ) :
    M.charpoly = ((orthoMat d).transpose * M * orthoMat d).charpoly := by
  let P : Matrix (I d) (I d) ℝ := (orthoMat d).submatrix id (optEquiv d)
  have hPtP : P.transpose * P = 1 := by
    ext i j
    simpa [P, mul_apply, transpose_apply, one_apply, (optEquiv d).injective.eq_iff] using
      congrFun (congrFun (orthoMat_t_mul hd) (optEquiv d i)) (optEquiv d j)
  have h1 : M.charpoly = (P.transpose * M * P).charpoly := by
    conv_lhs => rw [← Matrix.mul_one M, ← mul_eq_one_comm.mp hPtP, ← Matrix.mul_assoc]
    rw [charpoly_mul_comm, Matrix.mul_assoc]
  have h2 : P.transpose * M * P =
      ((orthoMat d).transpose * M * orthoMat d).submatrix (optEquiv d) (optEquiv d) := by
    ext i j; simp [P, mul_apply, transpose_apply]
  rw [h1, h2, charpoly, charpoly]
  have hcm : (((orthoMat d).transpose * M * orthoMat d).submatrix (optEquiv d) (optEquiv d)).charmatrix =
      ((orthoMat d).transpose * M * orthoMat d).charmatrix.submatrix (optEquiv d) (optEquiv d) := by
    ext i j; simp [charmatrix_apply, diagonal_apply, (optEquiv d).injective.eq_iff]
  rw [hcm]
  exact det_submatrix_equiv_self (optEquiv d) _

lemma ortho_conj_permMat {d : ℕ} (hd : 0 < d) (π : Perm d) :
    (orthoMat d).transpose * permMat π * orthoMat d =
      fromBlocks (of fun _ _ : Unit => (1 : ℝ)) 0 0 (of (entry π)) := by
  have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hmul : ∀ x y, ((orthoMat d).transpose * permMat π * orthoMat d) x y =
      ∑ i : I d, orthoMat d i x * orthoMat d (π i) y := by
    intro x y
    simp only [mul_apply, transpose_apply, permMat, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => by simp
  ext x y
  rw [hmul]
  cases x with
  | inl u =>
    cases y with
    | inl v =>
      cases u; cases v
      simp only [orthoMat, fromBlocks_apply₁₁, of_apply, sum_const, card_univ,
        Fintype.card_option, Fintype.card_fin, nsmul_eq_mul]
      rw [← sq, inv_pow, Real.sq_sqrt hd1.le]; push_cast; exact mul_inv_cancel₀ hd1.ne'
    | inr b =>
      simp only [orthoMat, fromBlocks_apply₁₂, Matrix.zero_apply, ← mul_sum]
      rw [Equiv.sum_comp π (fun i => frame d i b), frame_col_sum hd b, mul_zero]
  | inr a =>
    cases y with
    | inl v => simp only [orthoMat, fromBlocks_apply₂₁, Matrix.zero_apply, ← sum_mul, frame_col_sum hd a, zero_mul]
    | inr b => simp only [orthoMat, fromBlocks_apply₂₂, of_apply, entry]

lemma ortho_conj_meanMat {d : ℕ} (hd : 0 < d) :
    (orthoMat d).transpose * meanMat d * orthoMat d =
      fromBlocks (of fun _ _ : Unit => (1 : ℝ)) 0 0 0 := by
  have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hmul : ∀ x y, ((orthoMat d).transpose * meanMat d * orthoMat d) x y =
      ((d : ℝ) + 1)⁻¹ * (∑ i : I d, orthoMat d i x) * (∑ j : I d, orthoMat d j y) := by
    intro x y
    simp only [mul_apply, transpose_apply, meanMat, sum_mul, mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  ext x y
  rw [hmul]
  cases x with
  | inl u =>
    cases y with
    | inl v =>
      cases u; cases v
      simp only [orthoMat, fromBlocks_apply₁₁, of_apply, sum_const, card_univ,
        Fintype.card_option, Fintype.card_fin, nsmul_eq_mul]
      have hsq : (√((d : ℝ) + 1))⁻¹ ^ 2 = ((d : ℝ) + 1)⁻¹ := by rw [inv_pow, Real.sq_sqrt hd1.le]
      push_cast
      have : ((d : ℝ) + 1)⁻¹ * (((d : ℝ) + 1) * (√((d : ℝ) + 1))⁻¹) *
          (((d : ℝ) + 1) * (√((d : ℝ) + 1))⁻¹) = ((d : ℝ) + 1) * (√((d : ℝ) + 1))⁻¹ ^ 2 := by
        field_simp
      rw [this, hsq, mul_inv_cancel₀ hd1.ne']
    | inr b => simp only [orthoMat, fromBlocks_apply₁₂, Matrix.zero_apply, frame_col_sum hd b, mul_zero]
  | inr a =>
    cases y with
    | inl v => simp only [orthoMat, fromBlocks_apply₂₁, Matrix.zero_apply, frame_col_sum hd a, mul_zero, zero_mul]
    | inr b => simp only [orthoMat, fromBlocks_apply₂₂, Matrix.zero_apply, frame_col_sum hd a, mul_zero, zero_mul]

lemma charpoly_sub_mean {d m : ℕ} (hd : 0 < d) (p : Fin m → Perm d) (c : ℝ) :
    ((∑ j, permMat (p j)) - c • meanMat d).charpoly =
      (X - C ((m : ℝ) - c)) * (compressed p).charpoly := by
  rw [charpoly_ortho_conj hd]
  have hblock :
      (orthoMat d).transpose * ((∑ j, permMat (p j)) - c • meanMat d) * orthoMat d =
        fromBlocks (of fun _ _ : Unit => (m : ℝ) - c) 0 0 (compressed p) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
      Matrix.smul_mul]
    simp_rw [ortho_conj_permMat hd, ortho_conj_meanMat hd]
    ext x y
    cases x with
    | inl u => cases y with
      | inl v => cases u; cases v; simp [Matrix.sum_apply]
      | inr b => simp [Matrix.sum_apply]
    | inr a => cases y with
      | inl v => simp [Matrix.sum_apply]
      | inr b => simp [Matrix.sum_apply, compressed]
  rw [hblock, charpoly_fromBlocks_zero₁₂]
  congr 1; rw [charpoly, det_unique]; simp [charmatrix_apply_eq]

lemma part2 {d : ℕ} (hd : 0 < d) (m : ℕ) (p : Fin m → Perm d) :
    ((∑ j, permMat (p j)) - (m : ℝ) • meanMat d).charpoly = X * (compressed p).charpoly ∧
    ((∑ j, permMat (p j)) - meanMat d).charpoly = (X - C ((m : ℝ) - 1)) * (compressed p).charpoly ∧
    (∀ i, ∑ j, ((∑ t, permMat (p t)) - meanMat d) i j = (m : ℝ) - 1) := by
  refine ⟨by simpa using charpoly_sub_mean hd p m, by simpa using charpoly_sub_mean hd p 1, fun i => ?_⟩
  have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
  simp only [Matrix.sub_apply, Matrix.sum_apply, sum_sub_distrib, meanMat]
  rw [sum_comm]
  have h1 : ∀ t : Fin m, ∑ j : I d, permMat (p t) i j = 1 := fun t => by simp [permMat]
  simp_rw [h1]
  simp only [sum_const, card_univ, Fintype.card_fin, Fintype.card_option, nsmul_eq_mul, mul_one]
  push_cast; rw [mul_inv_cancel₀ hd1]

lemma avg_perm_single {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] (f : α → ℝ) (i : α) :
    (Fintype.card (Equiv.Perm α) : ℝ)⁻¹ * ∑ π : Equiv.Perm α, f (π i) =
      (Fintype.card α : ℝ)⁻¹ * ∑ k : α, f k := by
  have hN : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hP : (Fintype.card (Equiv.Perm α) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have heq : ∀ j : α, ∑ π : Equiv.Perm α, f (π i) = ∑ π : Equiv.Perm α, f (π j) := fun j =>
    Fintype.sum_equiv (Equiv.mulRight (Equiv.swap i j)) _ _ fun π => by simp
  have hsum : (Fintype.card α : ℝ) * ∑ π : Equiv.Perm α, f (π i) =
      (Fintype.card (Equiv.Perm α) : ℝ) * ∑ k : α, f k := by
    calc (Fintype.card α : ℝ) * ∑ π : Equiv.Perm α, f (π i)
        = ∑ _j : α, ∑ π : Equiv.Perm α, f (π i) := by simp [nsmul_eq_mul]
      _ = ∑ j : α, ∑ π : Equiv.Perm α, f (π j) := sum_congr rfl fun j _ => heq j
      _ = ∑ π : Equiv.Perm α, ∑ j : α, f (π j) := sum_comm
      _ = ∑ _π : Equiv.Perm α, ∑ k : α, f k := sum_congr rfl fun π _ => Equiv.sum_comp π f
      _ = (Fintype.card (Equiv.Perm α) : ℝ) * ∑ k : α, f k := by simp [nsmul_eq_mul]
  field_simp; linarith

lemma avg_perm_pair {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : 2 ≤ Fintype.card α) (g : α → α → ℝ) {i i' : α} (hii' : i ≠ i') :
    (Fintype.card (Equiv.Perm α) : ℝ)⁻¹ * ∑ π : Equiv.Perm α, g (π i) (π i') =
      ((Fintype.card α : ℝ) * ((Fintype.card α : ℝ) - 1))⁻¹ *
        ∑ k : α, ∑ k' ∈ univ.erase k, g k k' := by
  have hN : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1 : (Fintype.card α : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ Fintype.card α := by exact_mod_cast hcard
    linarith
  have hP : (Fintype.card (Equiv.Perm α) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have heq : ∀ j j' : α, j ≠ j' →
      ∑ π : Equiv.Perm α, g (π i) (π i') = ∑ π : Equiv.Perm α, g (π j) (π j') := by
    intro j j' hjj'
    let σ₁ := Equiv.swap j i
    have hne : σ₁ j' ≠ i := fun h => hjj' (σ₁.injective (by simpa [σ₁] using h)).symm
    let σ := Equiv.swap (σ₁ j') i' * σ₁
    have hσ1 : σ j = i := by
      simpa [σ, σ₁] using Equiv.swap_apply_of_ne_of_ne hne.symm hii'
    have hσ2 : σ j' = i' := by simp [σ]
    exact Fintype.sum_equiv (Equiv.mulRight σ) _ _ fun π => by simp [hσ1, hσ2]
  have hce : ∀ j : α, ((univ.erase j).card : ℝ) = (Fintype.card α : ℝ) - 1 := fun j => by
    rw [card_erase_of_mem (mem_univ j), card_univ, Nat.cast_sub (by omega)]; simp
  have hsum : (Fintype.card α : ℝ) * ((Fintype.card α : ℝ) - 1) *
      ∑ π : Equiv.Perm α, g (π i) (π i') =
      (Fintype.card (Equiv.Perm α) : ℝ) * ∑ k : α, ∑ k' ∈ univ.erase k, g k k' := by
    calc (Fintype.card α : ℝ) * ((Fintype.card α : ℝ) - 1) * ∑ π : Equiv.Perm α, g (π i) (π i')
        = ∑ j : α, ∑ _j' ∈ univ.erase j, ∑ π : Equiv.Perm α, g (π i) (π i') := by
          simp only [sum_const, nsmul_eq_mul, hce, card_univ, mul_assoc]
      _ = ∑ j : α, ∑ j' ∈ univ.erase j, ∑ π : Equiv.Perm α, g (π j) (π j') :=
          sum_congr rfl fun j _ => sum_congr rfl fun j' hj' => heq j j' (ne_of_mem_erase hj').symm
      _ = ∑ j : α, ∑ π : Equiv.Perm α, ∑ j' ∈ univ.erase j, g (π j) (π j') :=
          sum_congr rfl fun _ _ => sum_comm
      _ = ∑ π : Equiv.Perm α, ∑ j : α, ∑ j' ∈ univ.erase j, g (π j) (π j') := sum_comm
      _ = ∑ _π : Equiv.Perm α, ∑ k : α, ∑ k' ∈ univ.erase k, g k k' := by
          refine sum_congr rfl fun π _ => ?_
          have hinner : ∀ j : α, ∑ j' ∈ univ.erase j, g (π j) (π j') =
              ∑ k' ∈ univ.erase (π j), g (π j) k' := fun j =>
            sum_bij (fun j' _ => π j')
              (fun _ hj' => mem_erase.mpr ⟨π.injective.ne (ne_of_mem_erase hj'), mem_univ _⟩)
              (fun _ _ _ _ h => π.injective h)
              (fun k' hk' => ⟨π.symm k', mem_erase.mpr
                ⟨fun h => (ne_of_mem_erase hk') (by rw [← h, Equiv.apply_symm_apply]), mem_univ _⟩,
                by simp⟩)
              (fun _ _ => rfl)
          simp_rw [hinner]
          exact Equiv.sum_comp π (fun k => ∑ k' ∈ univ.erase k, g k k')
      _ = (Fintype.card (Equiv.Perm α) : ℝ) * ∑ k : α, ∑ k' ∈ univ.erase k, g k k' := by
          simp only [sum_const, card_univ, nsmul_eq_mul]
  field_simp; linarith

lemma avg_entry {d : ℕ} (hd : 0 < d) (a b : Fin d) :
    (Fintype.card (Perm d) : ℝ)⁻¹ * ∑ π : Perm d, entry π a b = 0 := by
  simp only [entry]
  rw [sum_comm, mul_sum]
  refine sum_eq_zero fun i _ => ?_
  rw [← mul_sum, mul_left_comm, avg_perm_single (fun k => frame d k b) i, frame_col_sum hd b,
    mul_zero, mul_zero]

lemma frame_inner {d : ℕ} (hd : 0 < d) (a b : Fin d) :
    ∑ i : I d, frame d i a * frame d i b = if a = b then 1 else 0 := by
  simpa [mul_apply, transpose_apply, one_apply] using congrFun (congrFun (frame_ortho hd) a) b

lemma frame_off {d : ℕ} (hd : 0 < d) (a a' : Fin d) :
    ∑ i : I d, ∑ i' ∈ univ.erase i, frame d i a * frame d i' a' =
      -(if a = a' then (1 : ℝ) else 0) := by
  have h1 : ∀ i : I d, ∑ i' ∈ univ.erase i, frame d i a * frame d i' a' =
      -(frame d i a * frame d i a') := fun i => by
    have h0 : ∑ i' : I d, frame d i a * frame d i' a' = 0 := by
      rw [← mul_sum, frame_col_sum hd a', mul_zero]
    linarith [add_sum_erase univ (fun i' => frame d i a * frame d i' a') (mem_univ i)]
  simp_rw [h1, sum_neg_distrib, frame_inner hd a a']

lemma avg_entry_mul {d : ℕ} (hd : 0 < d) (a b a' b' : Fin d) :
    (Fintype.card (Perm d) : ℝ)⁻¹ * ∑ π : Perm d, entry π a b * entry π a' b' =
      if a = a' ∧ b = b' then (d : ℝ)⁻¹ else 0 := by
  have hcard2 : 2 ≤ Fintype.card (I d) := by rw [Fintype.card_option, Fintype.card_fin]; omega
  have hcardI : (Fintype.card (I d) : ℝ) = (d : ℝ) + 1 := by
    rw [Fintype.card_option, Fintype.card_fin]; push_cast; ring
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
  have hexpand : ∀ π : Perm d, entry π a b * entry π a' b' =
      ∑ i : I d, ∑ i' : I d, (frame d i a * frame d i' a') * (frame d (π i) b * frame d (π i') b') := by
    intro π
    simp only [entry, sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun i' _ => by ring
  simp_rw [hexpand]
  rw [sum_comm]
  simp_rw [sum_comm (s := (univ : Finset (Perm d)))]
  rw [mul_sum]
  have hterm : ∀ i : I d,
      (Fintype.card (Perm d) : ℝ)⁻¹ * ∑ i' : I d, ∑ π : Perm d,
          (frame d i a * frame d i' a') * (frame d (π i) b * frame d (π i') b') =
      (frame d i a * frame d i a') * (((d : ℝ) + 1)⁻¹ * (if b = b' then 1 else 0)) +
      (∑ i' ∈ univ.erase i, frame d i a * frame d i' a') *
        (-(((d : ℝ) + 1) * (d : ℝ))⁻¹ * (if b = b' then 1 else 0)) := by
    intro i
    rw [← add_sum_erase _ _ (mem_univ i), mul_add, sum_mul]
    congr 1
    · rw [← mul_sum, mul_left_comm, avg_perm_single (fun k => frame d k b * frame d k b') i,
        hcardI, frame_inner hd b b']
    · rw [mul_sum]
      refine sum_congr rfl fun i' hi' => ?_
      rw [← mul_sum, mul_left_comm,
        avg_perm_pair hcard2 (fun k k' => frame d k b * frame d k' b') (ne_of_mem_erase hi').symm,
        hcardI]
      have hsub : ((d : ℝ) + 1) - 1 = (d : ℝ) := by ring
      rw [hsub, frame_off hd b b']; ring
  simp_rw [hterm, sum_add_distrib, ← sum_mul]
  rw [frame_inner hd a a', frame_off hd a a']
  by_cases ha : a = a' <;> by_cases hb : b = b' <;> simp [ha, hb]
  field_simp

def scaledEntry {d : ℕ} (π : Perm d) : E d :=
  WithLp.toLp 2 fun ab => √d * entry π ab.1 ab.2

lemma charFun_law_eq {d m : ℕ} (t : E d) :
    charFun (law d m : Measure (E d)) t =
      ((Fintype.card (Perm d) : ℝ)⁻¹ •
        ∑ π : Perm d, Complex.exp (((√m)⁻¹ * ⟪scaledEntry π, t⟫ : ℝ) * Complex.I)) ^ m := by
  let _ : MeasurableSpace (Fin m → Perm d) := ⊤
  have _ : MeasurableSingletonClass (Fin m → Perm d) := ⟨fun _ => trivial⟩
  have hmeas : Measurable (observed (d := d) (m := m)) := fun _ _ => trivial
  have hmap : (law d m : Measure (E d)) =
      (PMF.uniformOfFintype (Fin m → Perm d)).toMeasure.map observed :=
    (PMF.toMeasure_map observed (PMF.uniformOfFintype (Fin m → Perm d)) hmeas).symm
  have hobs : ∀ p : Fin m → Perm d, observed p = (√m)⁻¹ • ∑ j : Fin m, scaledEntry (p j) := by
    intro p; ext ab
    simp only [observed, scaledEntry, compressed, WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply,
      Finset.sum_apply, smul_eq_mul, mul_sum]
  rw [charFun_apply, hmap,
    integral_map hmeas.aemeasurable
      (by fun_prop : Continuous (fun x : E d => Complex.exp ((⟪x, t⟫ : ℂ) * Complex.I))).aestronglyMeasurable,
    PMF.integral_eq_sum]
  simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, ENNReal.toReal_pow, ← smul_sum]
  have hexp : ∀ p : Fin m → Perm d,
      Complex.exp ((⟪observed p, t⟫ : ℂ) * Complex.I) =
        ∏ j : Fin m, Complex.exp (((√m)⁻¹ * ⟪scaledEntry (p j), t⟫ : ℝ) * Complex.I) := by
    intro p
    rw [hobs, inner_smul_left, RCLike.conj_to_real, sum_inner, ← Complex.exp_sum]
    congr 1; push_cast; rw [mul_sum, sum_mul]
  simp_rw [hexp]
  rw [← Fintype.prod_sum (fun (_ : Fin m) (π : Perm d) =>
    Complex.exp (((√m)⁻¹ * ⟪scaledEntry π, t⟫ : ℝ) * Complex.I)), prod_const, card_fin]
  simp only [Complex.real_smul, Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_natCast,
    inv_pow, mul_pow]

lemma inner_scaled_eq {d : ℕ} (t : E d) (π : Perm d) :
    ⟪scaledEntry π, t⟫ = ∑ ab : Fin d × Fin d, √d * entry π ab.1 ab.2 * t ab := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, scaledEntry, mul_comm]

lemma avg_inner_sq {d : ℕ} (hd : 0 < d) (t : E d) :
    (Fintype.card (Perm d) : ℝ)⁻¹ * ∑ π : Perm d, ⟪scaledEntry π, t⟫ ^ 2 = ‖t‖ ^ 2 := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hsq : ∀ π : Perm d, ⟪scaledEntry π, t⟫ ^ 2 =
      ∑ ab : Fin d × Fin d, ∑ ab' : Fin d × Fin d,
        ((d : ℝ) * t ab * t ab') * (entry π ab.1 ab.2 * entry π ab'.1 ab'.2) := by
    intro π
    rw [inner_scaled_eq, sq, sum_mul]
    refine sum_congr rfl fun ab _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun ab' _ => ?_
    have hsd : √d * √d = (d : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg d)
    calc √d * entry π ab.1 ab.2 * t ab * (√d * entry π ab'.1 ab'.2 * t ab')
        = (√d * √d) * t ab * t ab' * (entry π ab.1 ab.2 * entry π ab'.1 ab'.2) := by ring
      _ = (d : ℝ) * t ab * t ab' * (entry π ab.1 ab.2 * entry π ab'.1 ab'.2) := by rw [hsd]
  simp_rw [hsq]
  rw [sum_comm]
  simp_rw [sum_comm (s := (univ : Finset (Perm d)))]
  rw [mul_sum]
  have hinner2 : ∀ ab : Fin d × Fin d,
      (Fintype.card (Perm d) : ℝ)⁻¹ * ∑ ab' : Fin d × Fin d, ∑ π : Perm d,
          ((d : ℝ) * t ab * t ab') * (entry π ab.1 ab.2 * entry π ab'.1 ab'.2) = (t ab) ^ 2 := by
    intro ab
    rw [mul_sum]
    have hterm2 : ∀ ab' : Fin d × Fin d,
        (Fintype.card (Perm d) : ℝ)⁻¹ * ∑ π : Perm d,
          ((d : ℝ) * t ab * t ab') * (entry π ab.1 ab.2 * entry π ab'.1 ab'.2) =
        if ab = ab' then (t ab) ^ 2 else 0 := by
      intro ab'
      rw [← mul_sum, mul_left_comm, avg_entry_mul hd ab.1 ab.2 ab'.1 ab'.2]
      by_cases hab : ab = ab'
      · subst hab; simp only [and_self, ↓reduceIte]; field_simp
      · have hne : ¬ (ab.1 = ab'.1 ∧ ab.2 = ab'.2) := fun ⟨h1, h2⟩ => hab (Prod.ext h1 h2)
        simp [hab, hne]
    simp only [hterm2, sum_ite_eq, mem_univ, ↓reduceIte]
  simp_rw [hinner2]
  rw [EuclideanSpace.norm_sq_eq]
  exact sum_congr rfl fun ab _ => by simp [Real.norm_eq_abs, sq_abs]

lemma tendsto_law {d : ℕ} (hd : 0 < d) :
    Tendsto (law d) atTop (𝓝 (⟨stdGaussian (E d), inferInstance⟩ : ProbabilityMeasure (E d))) := by
  refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr fun t => ?_
  rw [ProbabilityMeasure.coe_mk, charFun_stdGaussian]
  simp_rw [charFun_law_eq]
  by_cases ht : t = 0
  · subst ht
    simp only [inner_zero_right, mul_zero, Complex.ofReal_zero, Complex.exp_zero, sum_const,
      card_univ, nsmul_eq_mul, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      neg_zero, zero_div]
    simp [Complex.real_smul]
  · have htnorm : ‖t‖ ≠ 0 := norm_ne_zero_iff.mpr ht
    let _ : MeasurableSpace (Perm d) := ⊤
    have _ : MeasurableSingletonClass (Perm d) := ⟨fun _ => trivial⟩
    let P₀ : Measure (Perm d) := (PMF.uniformOfFintype (Perm d)).toMeasure
    have _ : IsProbabilityMeasure P₀ := PMF.toMeasure.isProbabilityMeasure _
    let rv : Perm d → ℝ := fun π => ⟪scaledEntry π, t⟫ / ‖t‖
    have hXmeas : AEMeasurable rv P₀ := (show Measurable rv from fun _ _ => trivial).aemeasurable
    have h0 : ∫ π, rv π ∂P₀ = 0 := by
      rw [PMF.integral_eq_sum]
      simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        smul_eq_mul, ← mul_sum, rv, div_eq_mul_inv, ← sum_mul]
      have havg0 : (Fintype.card (Perm d) : ℝ)⁻¹ * ∑ π : Perm d, ⟪scaledEntry π, t⟫ = 0 := by
        simp_rw [inner_scaled_eq]; rw [sum_comm, mul_sum]
        refine sum_eq_zero fun ab _ => ?_
        have : (Fintype.card (Perm d) : ℝ)⁻¹ * ∑ π : Perm d, √d * entry π ab.1 ab.2 * t ab =
            √d * t ab * ((Fintype.card (Perm d) : ℝ)⁻¹ * ∑ π : Perm d, entry π ab.1 ab.2) := by
          rw [← sum_mul, ← mul_sum]; ring
        rw [this, avg_entry hd ab.1 ab.2, mul_zero]
      rw [← mul_assoc, havg0, zero_mul]
    have h1 : ∫ π, (rv ^ 2) π ∂P₀ = 1 := by
      change ∫ π, (rv π) ^ 2 ∂P₀ = 1
      rw [PMF.integral_eq_sum]
      simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        smul_eq_mul, ← mul_sum, rv, div_pow, ← sum_div]
      rw [← mul_div_assoc, avg_inner_sq hd t, div_self (pow_ne_zero 2 htnorm)]
    have hcf : ∀ m : ℕ,
        ((Fintype.card (Perm d) : ℝ)⁻¹ •
          ∑ π : Perm d, Complex.exp (((√m)⁻¹ * ⟪scaledEntry π, t⟫ : ℝ) * Complex.I)) =
        charFun (P₀.map rv) ((√m)⁻¹ * ‖t‖) := by
      intro m
      rw [charFun_apply_real,
        integral_map hXmeas
          (by fun_prop : Continuous (fun x : ℝ =>
            Complex.exp (((√m)⁻¹ * ‖t‖ : ℝ) * (x : ℂ) * Complex.I))).aestronglyMeasurable,
        PMF.integral_eq_sum]
      simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, ← smul_sum]
      congr 1
      refine sum_congr rfl fun π _ => ?_
      congr 2; rw [← Complex.ofReal_mul]; congr 1; simp only [rv]; field_simp
    simp_rw [hcf]
    simpa [neg_div] using tendsto_charFun_inv_sqrt_mul_pow hXmeas h0 h1 ‖t‖

lemma cont_prod_coeff {α X : Type*} [TopologicalSpace X] (s : Finset α)
    (f : α → X → ℝ[X]) (hf : ∀ a ∈ s, ∀ k, Continuous (fun x => (f a x).coeff k)) :
    ∀ k, Continuous (fun x => (∏ a ∈ s, f a x).coeff k) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro k; simp only [prod_empty]; exact continuous_const
  | @insert a s ha ih =>
    intro k
    have hmul : (fun x => (∏ b ∈ insert a s, f b x).coeff k) =
        fun x => ∑ p ∈ antidiagonal k, (f a x).coeff p.1 * (∏ b ∈ s, f b x).coeff p.2 := by
      ext x; rw [prod_insert ha, coeff_mul]
    rw [hmul]
    exact continuous_finsetSum _ fun p _ =>
      (hf a (mem_insert_self a s) p.1).mul (ih (fun b hb => hf b (mem_insert_of_mem hb)) p.2)

lemma cont_coefficients (d : ℕ) : Continuous (coefficients d) := by
  refine continuous_pi fun k => ?_
  have hdet : ∀ x : E d, coefficients d x k =
      ∑ σ : Equiv.Perm (Fin d), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        (∏ i : Fin d, (charmatrix (of fun i j : Fin d => x (i, j))) (σ i) i).coeff (d - k.val) := by
    intro x
    rw [coefficients, charpoly, det_apply, finsetSum_coeff]
    refine sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul, ← C_eq_intCast, coeff_C_mul]
  simp_rw [hdet]
  refine continuous_finsetSum _ fun σ _ => continuous_const.mul ?_
  refine cont_prod_coeff (X := E d) (univ : Finset (Fin d))
    (fun i x => (charmatrix (of fun i j : Fin d => x (i, j))) (σ i) i) (fun i _ m => ?_) _
  by_cases hsi : σ i = i
  · simp only [charmatrix_apply, hsi, diagonal_apply_eq, of_apply, coeff_sub, coeff_X, coeff_C]
    refine continuous_const.sub ?_
    by_cases hm : m = 0
    · subst hm; simp only [↓reduceIte]; exact (EuclideanSpace.proj (i, i)).continuous
    · simp only [hm, ↓reduceIte]; exact continuous_const
  · simp only [charmatrix_apply, diagonal_apply_ne _ hsi, zero_sub, of_apply, coeff_neg, coeff_C]
    refine Continuous.neg ?_
    by_cases hm : m = 0
    · subst hm; simp only [↓reduceIte]; exact (EuclideanSpace.proj (σ i, i)).continuous
    · simp only [hm, ↓reduceIte]; exact continuous_const

end
end OMA.Mo251576

theorem OMA.solution : type_of% @OMA.S_mo_251576.main := fun d hd =>
  ⟨OMA.Mo251576.frame_ortho hd, OMA.Mo251576.part2 hd, OMA.Mo251576.tendsto_law hd,
    OMA.Mo251576.cont_coefficients d,
    ((MeasureTheory.ProbabilityMeasure.continuous_map
      (OMA.Mo251576.cont_coefficients d)).continuousAt.tendsto).comp
      (OMA.Mo251576.tendsto_law hd)⟩
