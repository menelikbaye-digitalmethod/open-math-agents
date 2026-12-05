import OMAStatements.S_mo_384166

namespace ZetaInverse

open Matrix Finset OMA.S_mo_384166

variable {n : ℕ} (A : Square (n + 1)) (b : Fin (n + 1) → ℝ)

lemma leading : A.charpoly.coeff (n + 1) = 1 := by
  have h := (Matrix.charpoly_monic A).coeff_natDegree
  simpa using h

lemma tail_last : tail A n = 1 := by
  simp [tail, leading]

lemma tail_zero : A * tail A 0 = -(A.charpoly.coeff 0 • (1 : Square (n + 1))) := by
  have h := Matrix.aeval_self_charpoly A
  rw [Polynomial.aeval_eq_sum_range, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin,
    Finset.sum_range_succ'] at h
  apply eq_neg_of_add_eq_zero_left
  simpa [tail, Finset.mul_sum, Matrix.mul_smul, pow_succ', Nat.add_comm] using h

lemma tail_succ (j : ℕ) (hj : j < n) :
    A * tail A (j + 1) = tail A j - A.charpoly.coeff (j + 1) • 1 := by
  have h : n + 1 - j = (n + 1 - (j + 1)) + 1 := by omega
  unfold tail
  rw [h, Finset.sum_range_succ', Finset.mul_sum]
  simp only [Nat.add_zero, pow_zero, add_sub_cancel_right]
  apply Finset.sum_congr rfl
  intro i _
  simp [Matrix.mul_smul, pow_succ', Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

noncomputable def observe (i : ℕ) : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ :=
  (LinearMap.proj (Fin.last n)).comp (mulVecLin ((krylov A b)⁻¹ * A ^ i))

lemma observe_succ (i : ℕ) (x : Fin (n + 1) → ℝ) :
    observe A b (i + 1) x = observe A b i (A *ᵥ x) := by
  simp [observe, pow_succ, mulVec_mulVec]

lemma observe_moment (h : IsUnit (krylov A b).det) (u : Fin (n + 1)) :
    observe A b 0 (A ^ u.val *ᵥ b) = if u.val = n then 1 else 0 := by
  have e := congrArg (fun M : Square (n + 1) => M (Fin.last n) u) (nonsing_inv_mul (krylov A b) h)
  simpa [observe, krylov, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.one_apply,
    Fin.ext_iff, eq_comm] using e

lemma observe_tail (h : IsUnit (krylov A b).det) (i j : ℕ)
    (hi : i ≤ n) (hj : j ≤ n) :
    observe A b i (tail A j *ᵥ b) = if i = j then 1 else 0 := by
  induction i generalizing j with
  | zero =>
    rw [tail, sum_mulVec, map_sum]
    by_cases hj0 : j = 0
    · subst j
      simp only [Nat.sub_zero, Nat.zero_add]
      rw [Finset.sum_range_succ]
      have hz : (∑ u ∈ range n,
          observe A b 0 ((A.charpoly.coeff (1 + u) • A ^ u) *ᵥ b)) = 0 := by
        apply Finset.sum_eq_zero
        intro u hu
        have hu' := Finset.mem_range.mp hu
        rw [smul_mulVec, map_smul, observe_moment A b h ⟨u, by omega⟩]
        simp [show u ≠ n by omega]
      have hLast : observe A b 0 (A ^ n *ᵥ b) = 1 := by
        simpa using observe_moment A b h (Fin.last n)
      rw [hz, zero_add, smul_mulVec, map_smul, hLast]
      simp [leading, Nat.add_comm]
    · rw [if_neg (Ne.symm hj0)]
      apply Finset.sum_eq_zero
      intro u hu
      have hu' := Finset.mem_range.mp hu
      rw [smul_mulVec, map_smul, observe_moment A b h ⟨u, by omega⟩]
      simp [show u ≠ n by omega]
  | succ i ih =>
    have hb : observe A b i b = 0 := by
      simpa [tail_last, show i ≠ n by omega] using ih n (by omega) le_rfl
    rw [observe_succ, mulVec_mulVec]
    cases j with
    | zero =>
      simp [tail_zero, neg_mulVec, smul_mulVec, hb]
    | succ j =>
      rw [tail_succ A j (by omega), sub_mulVec, smul_mulVec, one_mulVec, map_sub, map_smul,
        hb, smul_zero, sub_zero, ih j (by omega) (by omega)]
      simp

end ZetaInverse

open Matrix ZetaInverse OMA.S_mo_384166

theorem OMA.solution : type_of% @OMA.S_mo_384166.main := by
  intro n A b h
  have hr : LinearMap.range (krylov A b).mulVecLin = ⊤ := by
    rw [Matrix.range_mulVecLin]
    exact h
  have hu : IsUnit (krylov A b) :=
    Matrix.mulVec_surjective_iff_isUnit.mp (LinearMap.range_eq_top.mp hr)
  have hf : inverseFormula A b =
      Matrix.of (fun i j => ((krylov A b)⁻¹ * A ^ i.val) (Fin.last n) j) := by
    simp only [inverseFormula, Matrix.inv_def, Ring.inverse_eq_inv]
  rw [hf]
  apply Matrix.inv_eq_left_inv
  ext i j
  change observe A b i.val (tail A j.val *ᵥ b) = (1 : Square (n + 1)) i j
  rw [observe_tail A b ((krylov A b).isUnit_iff_isUnit_det.mp hu) i.val j.val
    (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt), Matrix.one_apply]
  simp [Fin.ext_iff]
