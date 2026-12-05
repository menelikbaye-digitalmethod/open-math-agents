import OMAStatements.S_oeis_a214808

open OMA.S_oeis_a214808

-- Any coordinatewise integer lower bound can be absorbed into a change of variables.
private def translateFromLowerBound {E : Type*} (b : E → ℤ) (P : (E → ℤ) → Prop) :
    {m : E → ℕ // P fun e => (m e : ℤ) + b e} ≃
    {z : E → ℤ // (∀ e, b e ≤ z e) ∧ P z} where
  toFun m := ⟨fun e => (m.1 e : ℤ) + b e, fun e => le_add_of_nonneg_left (by positivity), m.2⟩
  invFun z := ⟨fun e => (z.1 e - b e).toNat, by
    simpa only [Int.toNat_of_nonneg (sub_nonneg.mpr (z.2.1 _)), sub_add_cancel] using z.2.2⟩
  left_inv m := Subtype.ext (funext fun e => by simp)
  right_inv z := Subtype.ext (funext fun e => by
    dsimp
    have := z.2.1 e
    omega)

theorem OMA.solution : type_of% @OMA.S_oeis_a214808.main := by
  intro n
  -- Subtracting one on each arc removes the incidence vector of the all-ones flow.
  refine Cardinal.mk_congr ((Equiv.subtypeEquivRight ?_).trans
    (translateFromLowerBound (fun _ : Arc n => -1) _))
  intro m
  refine forall_congr' fun i => ?_
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  simp only [← sub_one_mul]
  simp [positiveRoot, mul_sub, mul_ite, Finset.sum_sub_distrib, sub_eq_zero, ← sub_eq_add_neg]
