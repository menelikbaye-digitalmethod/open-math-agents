import OMAStatements.S_mo_119765

open OMA.S_mo_119765

theorem OMA.solution : type_of% @OMA.S_mo_119765.main := by
  classical
  intro n A B
  have top (v) (r j : N n) :
      (stacked A B).mulVec v (.inl (r,j)) = A.mulVec (fun p => v (p,j)) r := by
    simp [stacked, Matrix.mulVec, dotProduct, Matrix.kronecker_apply,
      Fintype.sum_prod_type, Matrix.one_apply, mul_ite, ite_mul]
  have bot (v) (i r : N n) :
      (stacked A B).mulVec v (.inr (i,r)) = B.mulVec (fun p => v ((i,p.1),p.2)) r := by
    simp [stacked, Matrix.mulVec, dotProduct, Matrix.kronecker_apply,
      Fintype.sum_prod_type, Matrix.one_apply, ite_mul, Finset.sum_ite_irrel]
  have slices (v) : (stacked A B).mulVec v = 0 ↔
      (∀ j, A.mulVec (fun p => v (p,j)) = 0) ∧
      (∀ i, B.mulVec (fun p => v ((i,p.1),p.2)) = 0) := by
    constructor
    · intro h
      exact ⟨fun j => funext fun r => (top v r j).symm.trans (congrFun h _),
        fun i => funext fun r => (bot v i r).symm.trans (congrFun h _)⟩
    · rintro ⟨hA, hB⟩
      funext row
      rcases row with ⟨r,j⟩ | ⟨i,r⟩
      · exact (top v r j).trans (congrFun (hA j) r)
      · exact (bot v i r).trans (congrFun (hB i) r)
  refine ⟨slices, ?_⟩
  intro b _
  have leftEval (a c : N n → ℂ) (j r : N n) :
      A.mulVec (fun p => pureVec a b c (p,j)) r = (leftPencil A b).mulVec a r * c j := by
    simp only [Matrix.mulVec, dotProduct, leftPencil, Matrix.of_apply, pureVec,
      Fintype.sum_prod_type, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro t _
    ring
  have rightEval (a c : N n → ℂ) (i r : N n) :
      B.mulVec (fun p => pureVec a b c ((i,p.1),p.2)) r = a i * (rightPencil B b).mulVec c r := by
    simp only [Matrix.mulVec, dotProduct, rightPencil, Matrix.of_apply, pureVec,
      Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro t _
    ring
  rw [← Matrix.exists_mulVec_eq_zero_iff, ← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨a,c,ha,hc,h⟩
    obtain ⟨hA,hB⟩ := (slices _).1 h
    obtain ⟨i,hi⟩ : ∃ i, a i ≠ 0 := by simpa [funext_iff] using ha
    obtain ⟨j,hj⟩ : ∃ j, c j ≠ 0 := by simpa [funext_iff] using hc
    exact ⟨⟨a,ha,funext fun r => (mul_eq_zero.mp ((leftEval a c j r).symm.trans
      (congrFun (hA j) r))).resolve_right hj⟩,
      ⟨c,hc,funext fun r => (mul_eq_zero.mp ((rightEval a c i r).symm.trans
      (congrFun (hB i) r))).resolve_left hi⟩⟩
  · rintro ⟨⟨a,ha,hA⟩,⟨c,hc,hB⟩⟩
    refine ⟨a,c,ha,hc,(slices _).2 ⟨fun j => funext fun r => ?_,fun i => funext fun r => ?_⟩⟩
    · simp [leftEval, hA]
    · simp [rightEval, hB]
