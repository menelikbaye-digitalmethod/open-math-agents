import OMAStatements.S_mo_235947

open Matrix Finset Equiv Polynomial OMA.S_mo_235947

private theorem reverse_coeff {D : Type*} [Fintype D] [DecidableEq D]
    (T : Matrix D D ℤ) (k : ℕ) (hk : k ≤ Fintype.card D) :
    T.charpolyRev.coeff k = T.charpoly.coeff (Fintype.card D - k) := by
  simp [← Matrix.reverse_charpoly, Polynomial.coeff_reverse, T.charpoly_natDegree_eq_dim, hk]

private theorem cycle_det (n : ℕ) [NeZero n] :
    (edgeMatrix (id : ZMod n → ZMod n) (fun t => t + 1)).det = 1 := by
  classical
  let t := Equiv.addRight (1 : ZMod n)
  let P := t.permMatrix ℤ
  have he : edgeMatrix (id : ZMod n → ZMod n) (fun t => t + 1) =
      Matrix.fromBlocks P 0 0 P.transpose := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j => simp [P, t, edgeMatrix, follows, reverseArc, PEquiv.toMatrix_apply, eq_comm]
      | inr j => simp [edgeMatrix, follows, reverseArc, eq_comm]
    | inr i =>
      cases j with
      | inl j => simp [edgeMatrix, follows, reverseArc, eq_comm]
      | inr j =>
        simp [P, t, edgeMatrix, follows, reverseArc, PEquiv.toMatrix_apply, eq_comm]
        have h : i = j + 1 ↔ j = i + -1 := by constructor <;> intro he <;> linear_combination -he
        simp only [h]
  rw [he, Matrix.det_fromBlocks_zero₂₁, Matrix.det_transpose, show P.det = (Perm.sign t : ℤ) from Matrix.det_permutation t]
  exact congrArg (fun u : ℤˣ => (u : ℤ)) (Int.units_mul_self (Perm.sign t))

theorem OMA.solution : type_of% @OMA.S_mo_235947.main := by
  classical
  constructor
  · intro E V _ _ u v k _ hk
    have hcard : Fintype.card (E ⊕ E) = 2 * Fintype.card E := by simp [two_mul]
    rw [reverse_coeff _ _ (hcard ▸ hk), Matrix.charpoly_coeff_eq_sum_minors _ _ (hcard ▸ hk)]
    unfold coverSum
    congr 1
    apply Finset.sum_congr rfl
    intro S hS
    rw [Matrix.det_apply']
    apply Finset.sum_congr rfl
    intro σ _
    by_cases h : ∀ a : S, follows u v (σ a).val a.val
    · simp [Matrix.submatrix_apply, edgeMatrix, h]
    · obtain ⟨a, ha⟩ := not_forall.mp h
      have hz : (∏ x : S, edgeMatrix u v (σ x).val x.val) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ a) (by simp [edgeMatrix, ha])
      simp only [Matrix.submatrix_apply, hz, mul_zero, if_neg h]
  · intro n _ _
    let T := edgeMatrix (id : ZMod n → ZMod n) (fun t => t + 1)
    have hc : Fintype.card (ZMod n ⊕ ZMod n) = 2*n := by simp [two_mul]
    change T.charpolyRev.coeff (2*n) = 1
    rw [reverse_coeff _ _ hc.ge, hc, Nat.sub_self]
    have h := Matrix.det_eq_sign_charpoly_coeff T
    rw [hc, pow_mul] at h
    have hdet : T.det = 1 := cycle_det n
    simpa [hdet] using h.symm
