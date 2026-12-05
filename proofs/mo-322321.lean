import OMAStatements.S_mo_322321
import Mathlib

namespace OMA.P_mo_322321

/-- The constraint functions: the first constraint is linear, the second uses square roots. -/
noncomputable def F : Fin 2 → Fin 3 → ℝ → ℝ := fun i _ t => if i = 0 then t else Real.sqrt t

/-- Right-hand sides: `x 0 + x 1 + x 2 = 1` and `√(x 0) + √(x 1) + √(x 2) = 5/3`. -/
noncomputable def B : Fin 2 → ℝ := ![1, 5 / 3]

/-- Objective: maximize `x 2`. -/
noncomputable def C : Fin 3 → ℝ := ![0, 0, 1]

/-- The optimal point `(16/81, 16/81, 49/81)`. -/
noncomputable def X : Fin 3 → ℝ := ![16 / 81, 16 / 81, 49 / 81]

lemma concave_F (i : Fin 2) (j : Fin 3) : ConcaveOn ℝ (Set.Ici 0) (F i j) := by
  fin_cases i
  · have e : F 0 j = id := by
      funext t
      simp [F]
    show ConcaveOn ℝ (Set.Ici 0) (F 0 j)
    rw [e]
    exact concaveOn_id (convex_Ici 0)
  · have e : F 1 j = fun t => Real.sqrt t := by
      funext t
      simp [F]
    show ConcaveOn ℝ (Set.Ici 0) (F 1 j)
    rw [e]
    exact Real.strictConcaveOn_sqrt.concaveOn

lemma feas_iff (x : Fin 3 → ℝ) :
    OMA.S_mo_322321.Feasible F B x ↔ (∀ j, 0 ≤ x j) ∧ x 0 + x 1 + x 2 = 1 ∧
      Real.sqrt (x 0) + Real.sqrt (x 1) + Real.sqrt (x 2) = 5 / 3 := by
  unfold OMA.S_mo_322321.Feasible
  constructor
  · rintro ⟨h0, h⟩
    refine ⟨h0, ?_, ?_⟩
    · have := h 0
      simpa [F, B, Fin.sum_univ_three] using this
    · have := h 1
      simpa [F, B, Fin.sum_univ_three] using this
  · rintro ⟨h0, h1, h2⟩
    refine ⟨h0, ?_⟩
    intro i
    fin_cases i
    · simpa [F, B, Fin.sum_univ_three] using h1
    · simpa [F, B, Fin.sum_univ_three] using h2

/-- The key estimates in terms of the square roots `s j = √(x j)`. -/
lemma key (s0 s1 s2 : ℝ) (h0 : 0 ≤ s0) (h1 : 0 ≤ s1) (h2 : 0 ≤ s2)
    (hq : s0 ^ 2 + s1 ^ 2 + s2 ^ 2 = 1) (hl : s0 + s1 + s2 = 5 / 3) :
    s2 ≤ 7 / 9 ∧ 0 < s0 ∧ 0 < s1 ∧ 0 < s2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith [sq_nonneg (s0 - s1)]
  · by_contra hn
    have : s0 = 0 := by linarith
    subst this
    nlinarith [sq_nonneg (s1 - s2)]
  · by_contra hn
    have : s1 = 0 := by linarith
    subst this
    nlinarith [sq_nonneg (s0 - s2)]
  · by_contra hn
    have : s2 = 0 := by linarith
    subst this
    nlinarith [sq_nonneg (s0 - s1)]

lemma feas_props (x : Fin 3 → ℝ) (hx : OMA.S_mo_322321.Feasible F B x) :
    x 2 ≤ 49 / 81 ∧ ∀ j, x j ≠ 0 := by
  rw [feas_iff] at hx
  obtain ⟨hnn, hs, hr⟩ := hx
  have e0 := Real.sq_sqrt (hnn 0)
  have e1 := Real.sq_sqrt (hnn 1)
  have e2 := Real.sq_sqrt (hnn 2)
  obtain ⟨k2, p0, p1, p2⟩ := key (Real.sqrt (x 0)) (Real.sqrt (x 1)) (Real.sqrt (x 2))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (by linarith) hr
  refine ⟨?_, ?_⟩
  · nlinarith [Real.sqrt_nonneg (x 2)]
  · have q0 := (Real.sqrt_pos.mp p0).ne'
    have q1 := (Real.sqrt_pos.mp p1).ne'
    have q2 := (Real.sqrt_pos.mp p2).ne'
    intro j
    fin_cases j
    · exact q0
    · exact q1
    · exact q2

lemma X_feas : OMA.S_mo_322321.Feasible F B X := by
  rw [feas_iff]
  have a : Real.sqrt (16 / 81 : ℝ) = 4 / 9 := by
    rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
  have b : Real.sqrt (49 / 81 : ℝ) = 7 / 9 := by
    rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
  refine ⟨?_, ?_, ?_⟩
  · intro j
    fin_cases j <;> norm_num [X]
  · show (16 / 81 : ℝ) + 16 / 81 + 49 / 81 = 1
    norm_num
  · simp only [X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    rw [a, b]
    norm_num

lemma X_opt : OMA.S_mo_322321.Optimal F B C X := by
  refine ⟨X_feas, ?_⟩
  intro y hy
  have := (feas_props y hy).1
  simp [C, X, Fin.sum_univ_three]
  linarith

end OMA.P_mo_322321

open OMA.P_mo_322321 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_322321.main) := by
  intro h
  obtain ⟨x, hx, hcard⟩ := h 2 3 F B C concave_F ⟨X, X_opt⟩
  have hnz := (feas_props x hx.1).2
  have : (Finset.univ.filter fun j : Fin 3 => x j ≠ 0) = Finset.univ := by
    ext j
    simp [hnz j]
  rw [this] at hcard
  simp at hcard
