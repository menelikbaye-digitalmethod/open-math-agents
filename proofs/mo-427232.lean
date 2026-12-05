import OMAStatements.S_mo_427232

/-!
The permanent-to-determinant reduction follows She, Sun and Xia, Theorem 1.3
(https://arxiv.org/abs/2208.12167). The proof uses the three-entry rational
identity to telescope over the possible insertions into a permutation.
-/

namespace Proof_S_mo_427232

open Equiv Finset Matrix
open scoped BigOperators

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

private def permutationWeight (s : Bool) (σ : Perm α) : ℂ :=
  if s then ((σ.sign : ℤ) : ℂ) else 1

private def permutationSum (s : Bool) (A : Matrix α α ℂ) : ℂ :=
  ∑ σ : Perm α, permutationWeight s σ * ∏ i, A (σ i) i

private theorem permutationSum_false (A : Matrix α α ℂ) : permutationSum false A = A.permanent := by
  simp [permutationSum, permutationWeight, Matrix.permanent]

private theorem permutationSum_true (A : Matrix α α ℂ) : permutationSum true A = A.det := by
  simp [permutationSum, permutationWeight, Matrix.det_apply']

private theorem permutationSum_reindex (s : Bool) (e : α ≃ β) (A : Matrix β β ℂ) :
    permutationSum s (A.submatrix e e) = permutationSum s A := by
  unfold permutationSum
  apply Fintype.sum_equiv (e.permCongr)
  intro σ
  rw [show permutationWeight s (e.permCongr σ) = permutationWeight s σ by
    simp [permutationWeight, Perm.sign_permCongr]]
  congr 1
  apply Fintype.prod_equiv e
  intro i
  simp [Equiv.permCongr_apply]

private def minor (A : Matrix α α ℂ) (i : α) :
    Matrix {j // j ≠ i} {j // j ≠ i} ℂ :=
  A.submatrix Subtype.val Subtype.val

private def insertPermEquiv : (Option α × Perm α) ≃ Perm (Option α) :=
  (Equiv.prodCongrLeft fun τ : Perm α => τ.optionCongr).trans Perm.decomposeOption.symm

omit [Fintype α] in
private theorem insertPermEquiv_apply (o : Option α) (τ : Perm α) :
    insertPermEquiv (o, τ) = τ.optionCongr * swap none o := by
  change swap none (τ.optionCongr o) * τ.optionCongr = τ.optionCongr * swap none o
  cases o with
  | none => simp [← Perm.one_def]
  | some i =>
    ext (j | j)
    · simp [Perm.mul_apply]
    · by_cases h : j = i
      · subst j
        simp [Perm.mul_apply]
      · have h' : τ j ≠ τ i := τ.injective.ne h
        simp [Perm.mul_apply, swap_apply_of_ne_of_ne, h, h']

/-- Split the permutation sum according to whether the extra index is fixed or
inserted between an index and its image. -/
private theorem expand (s : Bool) (A : Matrix (Option α) (Option α) ℂ) :
    permutationSum s A =
      ∑ τ : Perm α, permutationWeight s τ *
        (A none none * (∏ j, A (some (τ j)) (some j)) +
          (if s then -1 else 1) *
            ∑ i : α, A (some (τ i)) none * A none (some i) *
              ∏ j : {j // j ≠ i}, A (some (τ j)) (some j)) := by
  unfold permutationSum
  rw [← insertPermEquiv.sum_comp, ← (Equiv.prodComm (Perm α) (Option α)).sum_comp,
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro τ _
  rw [Fintype.sum_option, mul_add, Finset.mul_sum, Finset.mul_sum]
  simp only [Equiv.prodComm_apply, Prod.swap]
  congr 1
  · rw [insertPermEquiv_apply, Fintype.prod_option]
    simp [permutationWeight, Perm.mul_apply]
  · apply Finset.sum_congr rfl
    intro i _
    rw [insertPermEquiv_apply, Fintype.prod_option]
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ i]
    have hp (j : {j // j ≠ i}) :
        (τ.optionCongr * swap none (some i)) (some (j : α)) = some (τ j) := by
      simp [Perm.mul_apply, swap_apply_of_ne_of_ne, j.property]
    simp only [hp, Perm.mul_apply, swap_apply_left, swap_apply_right, optionCongr_apply,
      Option.map_some, Option.map_none]
    have hw : permutationWeight s (τ.optionCongr * swap none (some i)) =
        permutationWeight s τ * (if s then -1 else 1) := by
      cases s <;> simp [permutationWeight, show (none : Option α) ≠ some i by simp]
    rw [hw]
    ring

private theorem sum_fixed (s : Bool) (A : Matrix α α ℂ) (i : α) :
    (∑ τ : Perm α, permutationWeight s τ *
      (if τ i = i then ∏ j : {j // j ≠ i}, A (τ j) j else 0)) =
      permutationSum s (minor A i) := by
  let e := Equiv.optionSubtypeNe i
  rw [← e.permCongr.sum_comp, ← insertPermEquiv.sum_comp, Fintype.sum_prod_type,
    Fintype.sum_option, permutationSum]
  have ha (o : Option {j // j ≠ i}) (τ : Perm {j // j ≠ i}) :
      e.permCongr (insertPermEquiv (o, τ)) i = e (τ.optionCongr o) := by
    rw [insertPermEquiv_apply, Equiv.permCongr_apply]
    simp [e, Perm.mul_apply]
  simp only [ha]
  have hn (j : {j // j ≠ i}) (τ : Perm {j // j ≠ i}) :
      e (τ.optionCongr (some j)) ≠ i := (τ j).property
  simp only [hn, if_false, mul_zero, Finset.sum_const_zero, add_zero]
  apply Finset.sum_congr rfl
  intro τ _
  have he (j : {j // j ≠ i}) : e.symm (j : α) = some j :=
    e.symm_apply_apply (some j)
  simp only [insertPermEquiv_apply, swap_self, ← Perm.one_def, mul_one, permutationWeight, Perm.sign_permCongr,
    optionCongr_sign, Equiv.permCongr_apply, he, optionCongr_apply, Option.map_some, minor,
    Matrix.submatrix_apply, Option.map_none, show e none = i from rfl, if_true,
    show ∀ j : {j // j ≠ i}, e (some j) = j from fun _ => rfl]

omit [DecidableEq α] in
private theorem telescope (τ : Perm α) (v : α → ℂ) :
    ∑ i, (v (τ i) - v i) = 0 := by
  rw [Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr (Equiv.sum_comp τ v)

/-- Diagonal entries equal one, off-diagonal entries are skew, and the
off-diagonal entries satisfy the cotangent addition identity. -/
private def HasCotangentIdentity (A : Matrix α α ℂ) : Prop :=
  (∀ i, A i i = 1) ∧
  (∀ i j, i ≠ j → A i j = -A j i) ∧
  (∀ i j k, i ≠ j → i ≠ k → j ≠ k →
    A i k * A k j + 1 = A i j * (A i k - A j k))

private def shift (A : Matrix α α ℂ) : Matrix α α ℂ :=
  fun i j => A i j - 1

omit [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] in
private theorem cotangentIdentity_submatrix {A : Matrix α α ℂ} (h : HasCotangentIdentity A) {f : β → α}
    (hf : Function.Injective f) : HasCotangentIdentity (A.submatrix f f) :=
  ⟨fun i => h.1 (f i), fun i j hij => h.2.1 (f i) (f j) (hf.ne hij),
    fun i j k hij hik hjk => h.2.2 (f i) (f j) (f k) (hf.ne hij) (hf.ne hik) (hf.ne hjk)⟩

/-- When a single row and column vary, the terms from insertion along nonfixed
edges cancel by telescoping. A fixed point instead produces a two-cycle. -/
private theorem permanent_diff (A C : Matrix (Option α) (Option α) ℂ)
    (ha : HasCotangentIdentity A) (hc : HasCotangentIdentity C)
    (h : ∀ i j, A (some i) (some j) = C (some i) (some j)) :
    permutationSum false A - permutationSum false C =
      ∑ i : α, (A (some i) none * A none (some i) -
        C (some i) none * C none (some i)) * permutationSum false (minor (A.submatrix some some) i) := by
  rw [expand, expand, ← Finset.sum_sub_distrib]
  simp only [permutationWeight, Bool.false_eq_true, if_false, one_mul, ha.1, hc.1, ← h,
    add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, ← sub_mul]
  let B : Matrix α α ℂ := A.submatrix some some
  let v : α → ℂ := fun i => A (some i) none - C (some i) none
  let d : α → ℂ := fun i => A (some i) none * A none (some i) - C (some i) none * C none (some i)
  change (∑ τ : Perm α, ∑ i : α, _ ) = ∑ i, d i * permutationSum false (minor B i)
  calc
    _ = ∑ τ : Perm α, ∑ i : α,
        ((v (τ i) - v i) * (∏ j, B (τ j) j) +
          d i * (if τ i = i then ∏ j : {j // j ≠ i}, B (τ j) j else 0)) := by
      apply Finset.sum_congr rfl
      intro τ _
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : τ i = i
      · simp [hi, v, d, B]
      · rw [if_neg hi, mul_zero, add_zero, Fintype.prod_eq_mul_prod_subtype_ne _ i]
        have a := ha.2.2 (some (τ i)) (some i) none (Option.some_injective α |>.ne hi)
          (by simp) (by simp)
        have c := hc.2.2 (some (τ i)) (some i) none (Option.some_injective α |>.ne hi)
          (by simp) (by simp)
        rw [← h] at c
        change _ = _ * (A (some (τ i)) (some i) * _)
        rw [← mul_assoc]
        congr 1
        dsimp [v]
        linear_combination a - c
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.sum_mul, telescope, zero_mul, zero_add]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.mul_sum, ← sum_fixed false]
      simp [permutationWeight]

/-- The diagonal of the shifted matrix is zero. Inserting the extra index
reverses the sign, and only the two-cycle terms survive the sum. -/
private theorem det_expand (A : Matrix (Option α) (Option α) ℂ) (ha : HasCotangentIdentity A) :
    permutationSum true (shift A) =
      - ∑ i : α, (A (some i) none * A none (some i) + 1) *
        permutationSum true (shift (minor (A.submatrix some some) i)) := by
  rw [expand]
  simp only [shift, ha.1, sub_self, zero_mul, zero_add, if_true, neg_one_mul]
  let B : Matrix α α ℂ := shift (A.submatrix some some)
  let v : α → ℂ := fun i => A (some i) none
  let d : α → ℂ := fun i => A (some i) none * A none (some i) + 1
  change (∑ τ : Perm α, permutationWeight true τ * -(∑ i : α, _)) =
    -∑ i : α, d i * permutationSum true (minor B i)
  calc
    _ = ∑ τ : Perm α, permutationWeight true τ * -(∑ i : α,
        ((v (τ i) - v i) * (∏ j, B (τ j) j) +
          d i * (if τ i = i then ∏ j : {j // j ≠ i}, B (τ j) j else 0))) := by
      apply Finset.sum_congr rfl
      intro τ _
      congr 2
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : τ i = i
      · simp only [hi, sub_self, zero_mul, zero_add, if_true]
        congr 1
        have a := ha.2.1 (some i) none (by simp)
        dsimp [d]
        linear_combination -a
      · rw [if_neg hi, mul_zero, add_zero, Fintype.prod_eq_mul_prod_subtype_ne _ i]
        rw [← mul_assoc]
        congr 1
        have a := ha.2.2 (some (τ i)) (some i) none (Option.some_injective α |>.ne hi)
          (by simp) (by simp)
        rw [ha.2.1 none (some i) (by simp)] at a ⊢
        dsimp [v, B, shift]
        linear_combination a
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.sum_mul, telescope, zero_mul, zero_add,
        mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [← sum_fixed true]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro τ _
      ring

private def signMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => if i < j then -1 else 1

private theorem signMatrix_permanent (k : ℕ) (hk : Odd k) :
    (signMatrix (k + 1)).permanent = 0 := by
  let A := signMatrix (k + 1)
  let d : Fin (k + 1) → ℂ := fun i => if i = Fin.last k then 1 else -1
  have hmat : A.transpose.submatrix (finRotate (k + 1)) id =
      Matrix.diagonal d * A := by
    ext i j
    rw [Matrix.diagonal_mul]
    change A j (finRotate (k + 1) i) = d i * A i j
    by_cases h : i = Fin.last k
    · subst i
      simp [A, d, signMatrix, Fin.le_last]
    · have hv := coe_finRotate_of_ne_last h
      have hh : j < finRotate (k + 1) i ↔ ¬ i < j := by
        simp only [Fin.lt_def, hv]
        omega
      change (if j < finRotate (k + 1) i then -1 else (1 : ℂ)) = d i * A i j
      rw [if_congr hh rfl rfl]
      by_cases hij : i < j <;> simp [A, d, signMatrix, h, hij]
  have hper : (Matrix.diagonal d * A).permanent = (∏ i, d i) * A.permanent := by
    rw [Matrix.permanent, Matrix.permanent, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    simp only [Matrix.diagonal_mul, Finset.prod_mul_distrib]
    rw [show (∏ x, d (σ x)) = ∏ x, d x from Equiv.prod_comp σ d]
  have hd : (∏ i, d i) = -1 := by
    rw [Fin.prod_univ_castSucc]
    simp [d, Fin.castSucc_ne_last, hk.neg_one_pow]
  have he : A.permanent = -A.permanent := by
    simpa [Matrix.permanent_permute_cols, hd] using congrArg Matrix.permanent hmat |>.trans hper
  change A.permanent = 0
  linear_combination he / 2

/-- Replace the interactions of the first indices in rank order by entries
of the triangular sign matrix. -/
private def freeze (A : Matrix α α ℂ) (r : α → ℕ) (t : ℕ) : Matrix α α ℂ :=
  fun i j => if r i < t ∨ r j < t then if r i < r j then -1 else 1 else A i j

omit [Fintype α] [DecidableEq α] in
private theorem freeze_skew {A : Matrix α α ℂ} (ha : HasCotangentIdentity A) {r : α → ℕ}
    (hr : Function.Injective r) (t : ℕ) :
    ∀ i j, i ≠ j → freeze A r t i j = -freeze A r t j i := by
  intro i j hij
  have hn := hr.ne hij
  by_cases h : r i < t ∨ r j < t
  · have h' := Or.symm h
    rcases lt_or_gt_of_ne hn with hlt | hlt
    · simp [freeze, h, h', hlt, not_lt_of_gt hlt]
    · simp [freeze, h, h', hlt, not_lt_of_gt hlt]
  · rw [freeze, if_neg h, freeze, if_neg (fun hn' => h hn'.symm)]
    exact ha.2.1 i j hij

omit [Fintype α] [DecidableEq α] in
private theorem freeze_good {A : Matrix α α ℂ} (ha : HasCotangentIdentity A) {r : α → ℕ}
    (hr : Function.Injective r) (t : ℕ) : HasCotangentIdentity (freeze A r t) := by
  refine ⟨fun i => by simp [freeze, ha.1], freeze_skew ha hr t, ?_⟩
  · intro i j k hij hik hjk
    by_cases hi : t ≤ r i <;> by_cases hj : t ≤ r j <;> by_cases hk : t ≤ r k
    · simpa [freeze, not_lt_of_ge, hi, hj, hk] using ha.2.2 i j k hij hik hjk
    all_goals
      have h₁ := hr.ne hij
      have h₂ := hr.ne hik
      have h₃ := hr.ne hjk
      have hf (a b : α) (ha' : r a < t) (hab : r a < r b) :
          freeze A r t a b = -1 ∧ freeze A r t b a = 1 := by
        simp [freeze, ha', hab, not_lt_of_gt hab]
      rcases (show (r i < r j ∧ r i < r k) ∨ (r j < r i ∧ r j < r k) ∨
        (r k < r i ∧ r k < r j) by omega) with ⟨hij', hik'⟩ | ⟨hji', hjk'⟩ | ⟨hki', hkj'⟩
      · rw [(hf i j (by omega) hij').1, (hf i k (by omega) hik').1,
          (freeze_skew ha hr t k j hjk.symm)]
        ring
      · rw [(hf j i (by omega) hji').2, (hf j k (by omega) hjk').1, (hf j k (by omega) hjk').2]
        ring
      · rw [(hf k i (by omega) hki').2, (hf k j (by omega) hkj').1, (hf k j (by omega) hkj').2]
        ring


private def discrepancy (m : ℕ) (A : Matrix α α ℂ) : ℂ :=
  permutationSum false A - (-1) ^ m * permutationSum true (shift A)

private theorem discrepancy_reindex (m : ℕ) (e : α ≃ β) (A : Matrix β β ℂ) :
    discrepancy m (A.submatrix e e) = discrepancy m A := by
  unfold discrepancy
  rw [permutationSum_reindex, show shift (A.submatrix e e) = (shift A).submatrix e e from rfl,
    permutationSum_reindex]

private theorem discrepancy_option (m : ℕ) (A C : Matrix (Option α) (Option α) ℂ)
    (ha : HasCotangentIdentity A) (hc : HasCotangentIdentity C)
    (he : ∀ i j, A (some i) (some j) = C (some i) (some j))
    (hm : ∀ i : α, discrepancy m (minor (A.submatrix some some) i) = 0) :
    discrepancy (m + 1) A = discrepancy (m + 1) C := by
  let B := A.submatrix some some
  let d (A : Matrix (Option α) (Option α) ℂ) (i : α) := A (some i) none * A none (some i)
  have hB : C.submatrix some some = B := by ext i j; exact (he i j).symm
  have hD (i : α) : permutationSum false (minor B i) = (-1)^m * permutationSum true (shift (minor B i)) :=
    sub_eq_zero.mp (hm i)
  let S := ∑ i, (d A i - d C i) * permutationSum true (shift (minor B i))
  have hp : permutationSum false A - permutationSum false C = (-1)^m * S := by
    rw [permanent_diff A C ha hc he]
    simp only [S, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change (d A i - d C i) * permutationSum false (minor B i) = _
    rw [hD]
    ring
  have hd : permutationSum true (shift A) - permutationSum true (shift C) = -S := by
    rw [det_expand A ha, det_expand C hc, hB, neg_sub_neg, ← Finset.sum_sub_distrib,
      ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change (d C i + 1) * _ - (d A i + 1) * _ = -((d A i - d C i) * _)
    ring
  unfold discrepancy
  rw [pow_succ]
  linear_combination hp + (-1 : ℂ)^m * hd

private theorem card_minor (a : α) : Fintype.card {i // i ≠ a} + 1 = Fintype.card α := by
  rw [← Fintype.card_option]
  exact Fintype.card_congr (Equiv.optionSubtypeNe a)

/-- The difference between the two expressions is invariant at each rank
replacement by induction on the two-index minors. The terminal sign matrix
has vanishing permanent and shifted determinant. -/
private theorem permanent_shift_det (m : ℕ) :
    ∀ {γ : Type} [Fintype γ] [DecidableEq γ] (A : Matrix γ γ ℂ),
      Fintype.card γ = 2 * m → HasCotangentIdentity A → discrepancy m A = 0 := by
  induction m with
  | zero =>
    intro γ _ _ A hc _
    have : IsEmpty γ := Fintype.card_eq_zero_iff.mp (by simpa using hc)
    simp [discrepancy, permutationSum_true, permutationSum_false, Matrix.permanent_isEmpty]
  | succ m ih =>
    intro γ _ _ A hcard ha
    let e : γ ≃ Fin (2 * (m + 1)) := Fintype.equivFinOfCardEq hcard
    let r : γ → ℕ := fun i => (e i).val
    have hr : Function.Injective r := fun _ _ h => e.injective (Fin.ext h)
    have step (t : ℕ) (ht : t < 2 * (m + 1)) :
        discrepancy (m + 1) (freeze A r t) = discrepancy (m + 1) (freeze A r (t + 1)) := by
      let a := e.symm ⟨t, ht⟩
      have hta : r a = t := by simp [a, r]
      let f := Equiv.optionSubtypeNe a
      let B := (freeze A r t).submatrix f f
      let C := (freeze A r (t + 1)).submatrix f f
      rw [← discrepancy_reindex (m + 1) f (freeze A r t),
        ← discrepancy_reindex (m + 1) f (freeze A r (t + 1))]
      have hb : HasCotangentIdentity B := cotangentIdentity_submatrix (freeze_good ha hr t) f.injective
      apply discrepancy_option m B C hb (cotangentIdentity_submatrix (freeze_good ha hr _) f.injective)
      · intro i j
        have hi : r (f (some i)) ≠ t := fun h => i.property (hr (h.trans hta.symm))
        have hj : r (f (some j)) ≠ t := fun h => j.property (hr (h.trans hta.symm))
        have h (x : ℕ) (hx : x ≠ t) : x < t ↔ x < t + 1 := by omega
        change freeze A r t _ _ = freeze A r (t + 1) _ _
        simp only [freeze, ← h _ hi, ← h _ hj]
      · intro i
        apply ih
        · have h₁ := card_minor a
          have h₂ := card_minor i
          omega
        · exact cotangentIdentity_submatrix
            (cotangentIdentity_submatrix hb (Option.some_injective _)) Subtype.val_injective
    have hpath (t : ℕ) (ht : t ≤ 2 * (m + 1)) :
        discrepancy (m + 1) A = discrepancy (m + 1) (freeze A r t) := by
      induction t with
      | zero =>
        have hzero : freeze A r 0 = A := by ext i j; simp [freeze]
        rw [hzero]
      | succ t ih' => exact (ih' (by omega)).trans (step t (by omega))
    rw [hpath _ le_rfl]
    have hfinish : freeze A r (2 * (m + 1)) = (signMatrix _).submatrix e e := by
      ext i j
      have hi : r i < 2 * (m + 1) := (e i).isLt
      simp only [freeze, hi, true_or, if_true, Matrix.submatrix_apply, signMatrix]
      rfl
    rw [hfinish, discrepancy_reindex, discrepancy, permutationSum_false, permutationSum_true]
    generalize hk : 2 * (m + 1) = n
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hodd : Odd k := ⟨m, by omega⟩
    have hz : (shift (signMatrix (k + 1))).det = 0 := by
      apply Matrix.det_eq_zero_of_row_eq_zero (Fin.last k)
      intro j
      simp [shift, signMatrix, not_lt_of_ge (Fin.le_last j)]
    rw [signMatrix_permanent k hodd, hz, mul_zero, sub_zero]


private noncomputable def rootMatrix {n : ℕ} (x : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => if i = j then 1 else (x j + x i) / (x j - x i)

private theorem rootMatrix_good {n : ℕ} (x : Fin n → ℂ) (hx : Function.Injective x) :
    HasCotangentIdentity (rootMatrix x) := by
  refine ⟨fun i => by simp [rootMatrix], ?_, ?_⟩
  · intro i j h
    simp only [rootMatrix, if_neg h, if_neg h.symm]
    field_simp [sub_ne_zero.mpr (hx.ne h), sub_ne_zero.mpr (hx.ne h.symm)]
    ring
  · intro i j k hij hik hjk
    simp only [rootMatrix, if_neg hij, if_neg hik, if_neg hjk, if_neg hjk.symm]
    field_simp [sub_ne_zero.mpr (hx.ne hij.symm), sub_ne_zero.mpr (hx.ne hik.symm),
      sub_ne_zero.mpr (hx.ne hjk), sub_ne_zero.mpr (hx.ne hjk.symm)]
    ring

private def rootPow {n : ℕ} (z : ℂ) (j : Fin n) : ℂ := z ^ (j : ℕ)

private theorem rootPow_injective {n : ℕ} {z : ℂ} (hz : IsPrimitiveRoot z n) :
    Function.Injective (rootPow (n := n) z) :=
  fun i j h => Fin.ext (hz.pow_inj i.isLt j.isLt h)

private theorem rootPow_add {n : ℕ} {z : ℂ} (hz : IsPrimitiveRoot z n) (i j : Fin n) :
    rootPow z (i + j) = rootPow z i * rootPow z j := by
  simp only [rootPow, Fin.val_add, ← pow_add, hz.eq_orderOf, pow_mod_orderOf]

private theorem rootPow_zero {n : ℕ} [NeZero n] (z : ℂ) :
    rootPow z (0 : Fin n) = 1 := by simp [rootPow]

private theorem rootPow_neg {n : ℕ} [NeZero n] {z : ℂ} (hz : IsPrimitiveRoot z n) (j : Fin n) :
    rootPow z (-j) = (rootPow z j)⁻¹ := by
  have h := rootPow_add hz j (-j)
  rw [add_neg_cancel, rootPow_zero] at h
  exact inv_eq_of_mul_eq_one_right h.symm |>.symm

private noncomputable def rootCoeff {n : ℕ} [NeZero n] (z : ℂ) (j : Fin n) : ℂ :=
  if j = 0 then 0 else 2 / (rootPow z j - 1)

private noncomputable def rootEigen {n : ℕ} [NeZero n] (z : ℂ) (k : ℕ) : ℂ :=
  ∑ j : Fin n, rootCoeff z j * rootPow z j ^ k

private theorem rootPow_sub_one {n : ℕ} [NeZero n] {z : ℂ}
    (hz : IsPrimitiveRoot z n) {j : Fin n} (hj : j ≠ 0) : rootPow z j - 1 ≠ 0 := by
  apply sub_ne_zero.mpr
  simpa only [rootPow_zero] using (rootPow_injective hz).ne hj

private theorem rootEigen_zero {n : ℕ} [NeZero n] {z : ℂ} (hz : IsPrimitiveRoot z n) :
    rootEigen (n := n) z 0 = 1 - (n : ℂ) := by
  have hsum : (∑ j : Fin n, (rootCoeff z (-j) + rootCoeff z j)) =
      rootEigen (n := n) z 0 + rootEigen (n := n) z 0 := by
    simp only [rootEigen, pow_zero, mul_one, Finset.sum_add_distrib]
    rw [show (∑ j : Fin n, rootCoeff z (-j)) = ∑ j : Fin n, rootCoeff z j from
      Equiv.sum_comp (Equiv.neg (Fin n)) (rootCoeff z)]
  have hentry (j : Fin n) : rootCoeff z (-j) + rootCoeff z j =
      -2 + (if j = 0 then 2 else 0) := by
    by_cases hj : j = 0
    · simp [hj, rootCoeff]
    · have hnj : -j ≠ 0 := by simpa using hj
      have hn := rootPow_sub_one hz hnj
      have hp := rootPow_sub_one hz hj
      have hnz : rootPow z j ≠ 0 := pow_ne_zero _ (hz.ne_zero (NeZero.ne n))
      rw [rootPow_neg hz] at hn
      simp only [rootCoeff, if_neg hj, if_neg hnj, rootPow_neg hz, add_zero]
      have hp' : 1 - rootPow z j ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp hp).symm
      field_simp [hn, hp, hnz, hp']
      ring
  simp_rw [hentry] at hsum
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at hsum
  linear_combination -hsum / 2

private theorem rootEigen_step {n : ℕ} [NeZero n] {z : ℂ}
    (hz : IsPrimitiveRoot z n) (k : ℕ) :
    rootEigen (n := n) z (k + 1) - rootEigen (n := n) z k =
      2 * ((∑ j : Fin n, rootPow z j ^ k) - 1) := by
  have he (j : Fin n) :
      rootCoeff z j * rootPow z j ^ (k + 1) - rootCoeff z j * rootPow z j ^ k =
        2 * (rootPow z j ^ k - if j = 0 then 1 else 0) := by
    by_cases hj : j = 0
    · simp [hj, rootCoeff, rootPow_zero]
    · simp only [rootCoeff, if_neg hj, sub_zero, pow_succ]
      field_simp [rootPow_sub_one hz hj]
  simp only [rootEigen, ← Finset.sum_sub_distrib]
  simp_rw [he, ← Finset.mul_sum, Finset.sum_sub_distrib]
  simp

private theorem rootPow_sum {n k : ℕ} {z : ℂ} (hz : IsPrimitiveRoot z n)
    (hk : 0 < k) (hkn : k < n) : ∑ j : Fin n, rootPow z j ^ k = 0 := by
  change (∑ j : Fin n, (z ^ (j : ℕ)) ^ k) = 0
  simp_rw [← pow_mul, Nat.mul_comm _ k, pow_mul]
  rw [Fin.sum_univ_eq_sum_range]
  have h := geom_sum_mul (z ^ k) n
  rw [← pow_mul, Nat.mul_comm k n, pow_mul, hz.pow_eq_one, one_pow, sub_self] at h
  refine (mul_eq_zero.mp h).resolve_right ?_
  exact sub_ne_zero.mpr (fun he => (not_lt_of_ge (Nat.le_of_dvd hk (hz.dvd_of_pow_eq_one k he))) hkn)

private theorem rootEigen_pos {n : ℕ} [NeZero n] {z : ℂ}
    (hz : IsPrimitiveRoot z n) (k : ℕ) (hk : k < n) :
    rootEigen (n := n) z (k + 1) = (n : ℂ) - 1 - 2 * (k : ℂ) := by
  induction k with
  | zero =>
    have h := rootEigen_step hz 0
    rw [rootEigen_zero hz] at h
    simp at h ⊢
    linear_combination h
  | succ k ih =>
    have h := rootEigen_step hz (k + 1)
    rw [rootPow_sum hz (Nat.succ_pos _) hk, ih (by omega)] at h
    push_cast
    linear_combination h

/-- Columns of the Vandermonde matrix are eigenvectors of the shifted matrix. -/
private theorem rootMatrix_eigen {n : ℕ} [NeZero n] {z : ℂ} (hz : IsPrimitiveRoot z n) :
    shift (rootMatrix (rootPow (n := n) z)) * Matrix.vandermonde (rootPow z) =
      Matrix.vandermonde (rootPow z) * Matrix.diagonal (fun k : Fin n => rootEigen (n := n) z k.val) := by
  ext i k
  rw [Matrix.mul_diagonal, Matrix.mul_apply, Matrix.vandermonde_apply]
  let f : Fin n → ℂ := fun j =>
    shift (rootMatrix (rootPow z)) i j * rootPow z j ^ k.val
  change (∑ j : Fin n, f j) = rootPow z i ^ k.val * rootEigen (n := n) z k.val
  refine (Equiv.sum_comp (Equiv.addLeft i) f).symm.trans ?_
  rw [rootEigen, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change shift (rootMatrix (rootPow (n := n) z)) i (i + j) * rootPow z (i + j) ^ k.val =
    rootPow z i ^ k.val * (rootCoeff z j * rootPow z j ^ k.val)
  have hentry : shift (rootMatrix (rootPow (n := n) z)) i (i + j) = rootCoeff z j := by
    by_cases hj : j = 0
    · simp [hj, shift, rootMatrix, rootCoeff]
    · have hij : i ≠ i + j := by
        intro h
        exact hj (add_left_cancel (by simpa using h.symm : i + j = i + 0))
      simp only [shift, rootMatrix, if_neg hij, rootCoeff, if_neg hj, rootPow_add hz]
      have hi : rootPow z i ≠ 0 := pow_ne_zero _ (hz.ne_zero (NeZero.ne n))
      have hj' := rootPow_sub_one hz hj
      have hd : rootPow z i * rootPow z j - rootPow z i ≠ 0 := by
        rw [← mul_sub_one]
        exact mul_ne_zero hi hj'
      field_simp [hi, hj', hd]
      ring
  rw [hentry, rootPow_add hz, mul_pow]
  ring

private theorem rootMatrix_det {n : ℕ} [NeZero n] {z : ℂ} (hz : IsPrimitiveRoot z n) :
    (shift (rootMatrix (rootPow (n := n) z))).det = ∏ k : Fin n, rootEigen (n := n) z k.val := by
  have h := congrArg Matrix.det (rootMatrix_eigen hz)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal] at h
  exact mul_right_cancel₀ (Matrix.det_vandermonde_ne_zero_iff.mpr (rootPow_injective hz))
    (h.trans (mul_comm _ _))

private theorem rootEigen_prod {n : ℕ} [NeZero n] {z : ℂ} (hz : IsPrimitiveRoot z n) :
    (∏ k : Fin n, rootEigen (n := n) z k.val) = ∏ k : Fin n, ((n : ℂ) - 1 - 2 * (k.val : ℂ)) := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  refine (Equiv.prod_comp (finRotate (l + 1)) (fun k => rootEigen (n := l + 1) z k.val)).symm.trans ?_
  apply Finset.prod_congr rfl
  intro k _
  rw [coe_finRotate]
  by_cases hk : k = Fin.last l
  · rw [if_pos hk, rootEigen_zero hz, hk, Fin.val_last]
    push_cast
    ring
  · rw [if_neg hk, rootEigen_pos hz _ k.isLt]

private theorem odd_prod (m : ℕ) :
    (∏ k : Fin m, (2 * (k.val : ℂ) + 1)) = ((2 * m - 1).doubleFactorial : ℂ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih]
    rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, Nat.doubleFactorial_add_one, Nat.cast_mul,
      Nat.cast_add, Nat.cast_mul]
    push_cast
    ring

private theorem linear_prod (m : ℕ) :
    (∏ k : Fin (m + m), (((m + m : ℕ) : ℂ) - 1 - 2 * (k.val : ℂ))) =
      (-1 : ℂ)^m * ((2 * m - 1).doubleFactorial : ℂ)^2 := by
  rw [Fin.prod_univ_add]
  have h₁ : (∏ i : Fin m, (((m + m : ℕ) : ℂ) - 1 - 2 * ((Fin.castAdd m i).val : ℂ))) =
      ∏ i : Fin m, (2 * (i.val : ℂ) + 1) := by
    rw [← Equiv.prod_comp Fin.revPerm (fun i : Fin m => (2 : ℂ) * (i.val : ℂ) + 1)]
    apply Finset.prod_congr rfl
    intro i _
    have hi : i.val + 1 ≤ m := i.isLt
    change _ = 2 * (i.rev.val : ℂ) + 1
    simp only [Fin.val_castAdd, Fin.val_rev, Nat.cast_add,
      Nat.cast_sub hi, Nat.cast_one]
    ring
  have h₂ : (∏ i : Fin m, (((m + m : ℕ) : ℂ) - 1 - 2 * ((Fin.natAdd m i).val : ℂ))) =
      (-1 : ℂ)^m * ∏ i : Fin m, (2 * (i.val : ℂ) + 1) := by
    have hc : (∏ _i : Fin m, (-1 : ℂ)) = (-1 : ℂ)^m := by simp
    rw [← hc, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    simp only [Fin.val_natAdd, Nat.cast_add]
    ring
  rw [h₁, h₂, odd_prod]
  ring

private theorem root_permanent_identity (n : ℕ) (z : ℂ) (hn : 0 < n) (he : Even n)
    (hz : IsPrimitiveRoot z n) :
    Matrix.permanent (Matrix.of fun j k : Fin n =>
      if j = k then (1 : ℂ)
      else (1 + z ^ (j : ℕ) / z ^ (k : ℕ)) / (1 - z ^ (j : ℕ) / z ^ (k : ℕ))) =
      ((n - 1).doubleFactorial : ℂ) ^ 2 := by
  rcases he with ⟨m, rfl⟩
  let : NeZero (m + m) := ⟨by omega⟩
  have h : discrepancy m (rootMatrix (rootPow (n := m + m) z)) = 0 :=
    permanent_shift_det m _ (by simp; omega) (rootMatrix_good _ (rootPow_injective hz))
  have hdet := rootMatrix_det hz
  have hprod := (rootEigen_prod hz).trans (linear_prod m)
  have hmat : (Matrix.of fun j k : Fin (m + m) =>
      if j = k then (1 : ℂ)
      else (1 + z ^ (j : ℕ) / z ^ (k : ℕ)) / (1 - z ^ (j : ℕ) / z ^ (k : ℕ))) =
      rootMatrix (rootPow z) := by
    ext i j
    by_cases hij : i = j
    · simp [hij, rootMatrix]
    · simp only [Matrix.of_apply, rootMatrix, if_neg hij, rootPow]
      have hj : z ^ (j : ℕ) ≠ 0 := pow_ne_zero _ (hz.ne_zero (by omega))
      rw [one_add_div hj, one_sub_div hj]
      exact div_div_div_cancel_right₀ hj _ _
  rw [discrepancy, permutationSum_false, permutationSum_true, sub_eq_zero] at h
  rw [hmat, h, hdet, hprod, ← mul_assoc, ← mul_pow]
  norm_num
  rw [two_mul]

end Proof_S_mo_427232

theorem OMA.solution : type_of% @OMA.S_mo_427232.main := by
  exact Proof_S_mo_427232.root_permanent_identity
