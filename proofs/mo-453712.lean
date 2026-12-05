import OMAStatements.S_mo_453712

/-!
Answer to MathOverflow 453712: no (as David E Speyer points out in a comment). Take the cone with rays
`(1, 1, -1)`, `(1, -1, 1)`, `(-1, 1, 1)`. For any two of them, `ρ + σ = 2u` with `u ∈ ℤ³` (a standard
basis vector). If `Bρ = e₁` and `Bσ = e₂` then `2 · Bu = e₁ + e₂`, whose first coordinate is odd.
-/

namespace OMA.P453712

open OMA.S_mo_453712

def v : Fin 3 → Fin 3 → ℤ := ![![1, 1, -1], ![1, -1, 1], ![-1, 1, 1]]

theorem key (B : Matrix (Fin 3) (Fin 3) ℤ) (a b u : Fin 3 → ℤ) (h : a + b = (2 : ℤ) • u)
    (ha : Matrix.mulVec B a = Pi.single 0 1) (hb : Matrix.mulVec B b = Pi.single 1 1) : False := by
  have e : Matrix.mulVec B (a + b) = (2 : ℤ) • (Matrix.mulVec B u) := by rw [h, Matrix.mulVec_smul]
  rw [Matrix.mulVec_add, ha, hb] at e
  have e0 := congrFun e 0
  simp at e0
  omega

theorem prim (w : Fin 3 → ℤ) (hw : w 0 = 1 ∨ w 0 = -1) : Primitive w := by
  intro k u h
  have h0 := congrFun h 0
  simp only [Pi.smul_apply, smul_eq_mul] at h0
  rcases hw with hw | hw
  · exact Int.eq_one_or_neg_one_of_mul_eq_one (v := u 0) (by rw [← h0, hw])
  · exact Int.eq_one_or_neg_one_of_mul_eq_one (v := -u 0) (by rw [mul_neg, ← h0, hw]; rfl)

end OMA.P453712

open OMA.P453712 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_453712.main) := by
  intro h
  obtain ⟨B, -, i, j, hij, hi, hj⟩ := h v (by decide) (by
    intro i
    fin_cases i <;> exact prim _ (by decide))
  fin_cases i <;> fin_cases j
  all_goals first
    | exact absurd rfl hij
    | (refine key B _ _ ![1, 0, 0] ?_ hi hj; decide)
    | (refine key B _ _ ![0, 1, 0] ?_ hi hj; decide)
    | (refine key B _ _ ![0, 0, 1] ?_ hi hj; decide)
