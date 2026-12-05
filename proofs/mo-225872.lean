import OMAStatements.S_mo_225872

namespace PolygonDistances

open OMA.S_mo_225872

noncomputable def point (x y : ℝ) : Point := WithLp.toLp 2 ![x, y, 0]

noncomputable def P : Fin 4 → Point :=
  ![point 0 0, point 0 1, point 1 4, point 5 0]

noncomputable def Q : Fin 4 → Point :=
  ![point 0 0, point 0 1, point 1 5, point 4 4]

lemma P_injective : Function.Injective P := by
  intro i j h
  have hx := congrArg (fun p : Point => p 0) h
  have hy := congrArg (fun p : Point => p 1) h
  fin_cases i <;> fin_cases j <;> first
  | rfl
  | norm_num [P, point, PiLp.toLp_apply, Matrix.cons_val_two, Matrix.cons_val_three] at hx <;> norm_num [P, point, PiLp.toLp_apply, Matrix.cons_val_two, Matrix.cons_val_three] at hy

lemma Q_injective : Function.Injective Q := by
  intro i j h
  have hx := congrArg (fun p : Point => p 0) h
  have hy := congrArg (fun p : Point => p 1) h
  fin_cases i <;> fin_cases j <;> first
  | rfl
  | norm_num [Q, point, PiLp.toLp_apply, Matrix.cons_val_two, Matrix.cons_val_three] at hx <;> norm_num [Q, point, PiLp.toLp_apply, Matrix.cons_val_two, Matrix.cons_val_three] at hy

lemma pair_data : distanceData P = distanceData Q := by
  have hr : edgeIndices 4 = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] := by decide
  have hp : distanceData P = ([1, 17, 25, 10, 26, 32] : List ℝ) := by
    rw [distanceData, hr]
    norm_num [squaredDistance, Fin.sum_univ_three, P, point, PiLp.toLp_apply, Matrix.cons_val_two, Matrix.cons_val_three]
  have hq : distanceData Q = ([1, 26, 32, 17, 25, 10] : List ℝ) := by
    rw [distanceData, hr]
    norm_num [squaredDistance, Fin.sum_univ_three, Q, point, PiLp.toLp_apply, Matrix.cons_val_two, Matrix.cons_val_three]
  rw [hp, hq]
  apply Quot.sound
  change List.Perm _ _
  have hperm : ([1, 17, 25, 10, 26, 32] : List ℕ).Perm [1, 26, 32, 17, 25, 10] := by decide
  simpa only [List.map_cons, List.map_nil, Nat.cast_ofNat, Nat.cast_one] using
    hperm.map (fun n : ℕ => (n : ℝ))

lemma squaredDistance_eq (x y : Point) : squaredDistance x y = ‖x - y‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  rfl

lemma refute : ¬ (type_of% @OMA.S_mo_225872.main) := by
  intro h
  obtain ⟨σ, R, t, _, hrt⟩ := h 4 (by decide) P Q P_injective Q_injective pair_data
  have hd (i j : Fin 4) : squaredDistance (Q (σ i)) (Q (σ j)) =
      squaredDistance (P i) (P j) := by
    rw [squaredDistance_eq, squaredDistance_eq, hrt i, hrt j, add_sub_add_right_eq_sub,
      ← map_sub, R.norm_map]
  have hp01 : squaredDistance (P 0) (P 1) = 1 := by
    norm_num [squaredDistance, Fin.sum_univ_three, P, point, PiLp.toLp_apply, Matrix.cons_val_two, Matrix.cons_val_three]
  have hp12 : squaredDistance (P 1) (P 2) = 10 := by
    norm_num [squaredDistance, Fin.sum_univ_three, P, point, PiLp.toLp_apply, Matrix.cons_val_two, Matrix.cons_val_three]
  have h01 := (hd 0 1).trans hp01
  have h12 := (hd 1 2).trans hp12
  generalize σ 0 = i at h01
  generalize σ 1 = j at h01 h12
  generalize σ 2 = k at h12
  fin_cases j <;> fin_cases i <;>
    norm_num [squaredDistance, Fin.sum_univ_three, Q, point, PiLp.toLp_apply, Matrix.cons_val_two, Matrix.cons_val_three] at h01
  all_goals
    fin_cases k <;> norm_num [squaredDistance, Fin.sum_univ_three, Q, point, PiLp.toLp_apply, Matrix.cons_val_two, Matrix.cons_val_three] at h12

end PolygonDistances

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_225872.main) :=
  PolygonDistances.refute
