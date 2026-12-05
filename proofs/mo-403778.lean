import OMAStatements.S_mo_403778
import Mathlib

theorem OMA.W258.zs {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (v : Fin 4 → V)
    (c : Fin 4 → ℝ) (hc : ∑ i, c i = 0) (hv : ∀ i j, ‖v i - v j‖ ≤ 1) :
    ‖∑ i, c i • v i‖ ≤ ∑ i, max (c i) 0 := by
  set p : Fin 4 → ℝ := fun i => max (c i) 0 with hpdef
  set q : Fin 4 → ℝ := fun i => max (-c i) 0 with hqdef
  have hp : ∀ i, 0 ≤ p i := fun i => le_max_right _ _
  have hq : ∀ i, 0 ≤ q i := fun i => le_max_right _ _
  have hcpq : ∀ i, c i = p i - q i := fun i => (max_zero_sub_max_neg_zero_eq_self (c i)).symm
  have hsum : ∑ i, c i = ∑ i, p i - ∑ i, q i := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => hcpq i)
  have hQ : ∑ i, q i = ∑ i, p i := by linarith
  have hP0 : 0 ≤ ∑ i, p i := Finset.sum_nonneg fun i _ => hp i
  have e2 : ∑ i, c i • v i = ∑ i, p i • v i - ∑ j, q j • v j := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => by rw [hcpq i, sub_smul])
  have key : ∑ i, ∑ j, (p i * q j) • (v i - v j) = (∑ i, p i) • ∑ i, c i • v i := by
    have e1 : ∑ i, ∑ j, (p i * q j) • (v i - v j) =
        (∑ j, q j) • ∑ i, p i • v i - (∑ i, p i) • ∑ j, q j • v j := by
      simp only [Fin.sum_univ_four]
      module
    rw [e1, hQ, e2, smul_sub]
  have hb : (∑ i, p i) * ‖∑ i, c i • v i‖ ≤ (∑ i, p i) * (∑ i, p i) := by
    calc (∑ i, p i) * ‖∑ i, c i • v i‖ = ‖(∑ i, p i) • ∑ i, c i • v i‖ := by
          rw [norm_smul, Real.norm_of_nonneg hP0]
      _ = ‖∑ i, ∑ j, (p i * q j) • (v i - v j)‖ := by rw [key]
      _ ≤ ∑ i, ∑ j, ‖(p i * q j) • (v i - v j)‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
      _ ≤ ∑ i, ∑ j, p i * q j := by
          apply Finset.sum_le_sum
          intro i _
          apply Finset.sum_le_sum
          intro j _
          rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (hp i) (hq j))]
          exact mul_le_of_le_one_right (mul_nonneg (hp i) (hq j)) (hv i j)
      _ = (∑ i, p i) * ∑ j, q j := by rw [Finset.sum_mul_sum]
      _ = (∑ i, p i) * (∑ i, p i) := by rw [hQ]
  rcases hP0.eq_or_lt with h | h
  · have hp0 : ∀ i, p i = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hp i)).mp h.symm i (Finset.mem_univ i)
    have hq0 : ∀ i, q i = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hq i)).mp (hQ.trans h.symm) i
        (Finset.mem_univ i)
    have : ∑ i, c i • v i = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [hcpq i, hp0 i, hq0 i, sub_zero, zero_smul]
    rw [this, norm_zero]
    exact hP0
  · exact le_of_mul_le_mul_left hb h

theorem OMA.W258.partA (v : OMA.S_mo_403778.Vertices) (hv : OMA.S_mo_403778.unitTetrahedron v) :
    dist (OMA.S_mo_403778.wireCenter v) (OMA.S_mo_403778.solidCenter v) < 1 / 4 := by
  obtain ⟨hinj, -, hle, -⟩ := hv
  have hpos : ∀ i j, i ≠ j → 0 < dist (v i) (v j) := fun i j h => dist_pos.mpr (hinj.ne h)
  have p01 := hpos 0 1 (by decide)
  have p02 := hpos 0 2 (by decide)
  have p03 := hpos 0 3 (by decide)
  have p12 := hpos 1 2 (by decide)
  have p13 := hpos 1 3 (by decide)
  have p23 := hpos 2 3 (by decide)
  have t01 : dist (v 0) (v 1) ≤ dist (v 0) (v 2) + dist (v 1) (v 2) := dist_triangle_right _ _ _
  have t02 : dist (v 0) (v 2) ≤ dist (v 0) (v 1) + dist (v 1) (v 2) := dist_triangle _ _ _
  have t03 : dist (v 0) (v 3) ≤ dist (v 0) (v 1) + dist (v 1) (v 3) := dist_triangle _ _ _
  have t12 : dist (v 1) (v 2) ≤ dist (v 0) (v 1) + dist (v 0) (v 2) := dist_triangle_left _ _ _
  have t13 : dist (v 1) (v 3) ≤ dist (v 0) (v 1) + dist (v 0) (v 3) := dist_triangle_left _ _ _
  have t23 : dist (v 2) (v 3) ≤ dist (v 0) (v 2) + dist (v 0) (v 3) := dist_triangle_left _ _ _
  have I0 : OMA.S_mo_403778.incident v 0 =
      dist (v 0) (v 1) + dist (v 0) (v 2) + dist (v 0) (v 3) := by
    simp only [OMA.S_mo_403778.incident, Fin.sum_univ_four, dist_self]
    ring
  have I1 : OMA.S_mo_403778.incident v 1 =
      dist (v 0) (v 1) + dist (v 1) (v 2) + dist (v 1) (v 3) := by
    simp only [OMA.S_mo_403778.incident, Fin.sum_univ_four, dist_self]
    rw [dist_comm (v 1) (v 0)]
    ring
  have I2 : OMA.S_mo_403778.incident v 2 =
      dist (v 0) (v 2) + dist (v 1) (v 2) + dist (v 2) (v 3) := by
    simp only [OMA.S_mo_403778.incident, Fin.sum_univ_four, dist_self]
    rw [dist_comm (v 2) (v 0), dist_comm (v 2) (v 1)]
    ring
  have I3 : OMA.S_mo_403778.incident v 3 =
      dist (v 0) (v 3) + dist (v 1) (v 3) + dist (v 2) (v 3) := by
    simp only [OMA.S_mo_403778.incident, Fin.sum_univ_four, dist_self]
    rw [dist_comm (v 3) (v 0), dist_comm (v 3) (v 1), dist_comm (v 3) (v 2)]
    ring
  set T : ℝ := ∑ i, OMA.S_mo_403778.incident v i with hTdef
  have hT : T = OMA.S_mo_403778.incident v 0 + OMA.S_mo_403778.incident v 1 +
      OMA.S_mo_403778.incident v 2 + OMA.S_mo_403778.incident v 3 := Fin.sum_univ_four _
  have hTpos : 0 < T := by rw [hT, I0, I1, I2, I3]; linarith
  set c : Fin 4 → ℝ := fun i => OMA.S_mo_403778.incident v i - T / 4 with hcdef
  have hdiff : OMA.S_mo_403778.wireCenter v - OMA.S_mo_403778.solidCenter v =
      T⁻¹ • ∑ i, c i • v i := by
    have e : (∑ i, c i • v i) =
        ∑ i, OMA.S_mo_403778.incident v i • v i - (T / 4) • ∑ i, v i := by
      simp only [c, sub_smul, Finset.sum_sub_distrib, Finset.smul_sum]
    rw [e, smul_sub, smul_smul, show T⁻¹ * (T / 4) = 1 / 4 by field_simp]
    rfl
  have hcsum : ∑ i, c i = 0 := by
    simp only [c, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [← hTdef]
    ring
  have hz := OMA.W258.zs v c hcsum (fun i j => by rw [← dist_eq_norm]; exact hle i j)
  have hP : ∑ i, max (c i) 0 < T / 4 := by
    simp only [c, Fin.sum_univ_four]
    rw [hT, I0, I1, I2, I3]
    rcases max_choice (dist (v 0) (v 1) + dist (v 0) (v 2) + dist (v 0) (v 3) -
        (dist (v 0) (v 1) + dist (v 0) (v 2) + dist (v 0) (v 3) +
          (dist (v 0) (v 1) + dist (v 1) (v 2) + dist (v 1) (v 3)) +
          (dist (v 0) (v 2) + dist (v 1) (v 2) + dist (v 2) (v 3)) +
          (dist (v 0) (v 3) + dist (v 1) (v 3) + dist (v 2) (v 3))) / 4) 0 with h0 | h0 <;>
    rcases max_choice (dist (v 0) (v 1) + dist (v 1) (v 2) + dist (v 1) (v 3) -
        (dist (v 0) (v 1) + dist (v 0) (v 2) + dist (v 0) (v 3) +
          (dist (v 0) (v 1) + dist (v 1) (v 2) + dist (v 1) (v 3)) +
          (dist (v 0) (v 2) + dist (v 1) (v 2) + dist (v 2) (v 3)) +
          (dist (v 0) (v 3) + dist (v 1) (v 3) + dist (v 2) (v 3))) / 4) 0 with h1 | h1 <;>
    rcases max_choice (dist (v 0) (v 2) + dist (v 1) (v 2) + dist (v 2) (v 3) -
        (dist (v 0) (v 1) + dist (v 0) (v 2) + dist (v 0) (v 3) +
          (dist (v 0) (v 1) + dist (v 1) (v 2) + dist (v 1) (v 3)) +
          (dist (v 0) (v 2) + dist (v 1) (v 2) + dist (v 2) (v 3)) +
          (dist (v 0) (v 3) + dist (v 1) (v 3) + dist (v 2) (v 3))) / 4) 0 with h2 | h2 <;>
    rcases max_choice (dist (v 0) (v 3) + dist (v 1) (v 3) + dist (v 2) (v 3) -
        (dist (v 0) (v 1) + dist (v 0) (v 2) + dist (v 0) (v 3) +
          (dist (v 0) (v 1) + dist (v 1) (v 2) + dist (v 1) (v 3)) +
          (dist (v 0) (v 2) + dist (v 1) (v 2) + dist (v 2) (v 3)) +
          (dist (v 0) (v 3) + dist (v 1) (v 3) + dist (v 2) (v 3))) / 4) 0 with h3 | h3 <;>
    rw [h0, h1, h2, h3] <;> linarith
  rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hTpos.le)]
  calc T⁻¹ * ‖∑ i, c i • v i‖ ≤ T⁻¹ * ∑ i, max (c i) 0 :=
        mul_le_mul_of_nonneg_left hz (inv_nonneg.mpr hTpos.le)
    _ < T⁻¹ * (T / 4) := mul_lt_mul_of_pos_left hP (inv_pos.mpr hTpos)
    _ = 1 / 4 := by field_simp


set_option maxHeartbeats 1000000 in
theorem OMA.W258.partB : ∀ ε : ℝ, 0 < ε → ∃ v : OMA.S_mo_403778.Vertices,
    OMA.S_mo_403778.unitTetrahedron v ∧
      1/4 - ε < dist (OMA.S_mo_403778.wireCenter v) (OMA.S_mo_403778.solidCenter v) := by
  intro ε hε
  obtain ⟨δ, hδ0, hδ1, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 4 ∧ δ ≤ ε / 4 :=
    ⟨min (ε / 4) (1 / 4), lt_min (by linarith) (by norm_num), min_le_right _ _,
      min_le_left _ _⟩
  obtain ⟨v, hvdef⟩ : ∃ v : OMA.S_mo_403778.Vertices,
      v = ![!₂[0, 0, 0], !₂[1, 0, 0], !₂[1 - δ, δ, 0], !₂[1 - δ, 0, δ]] := ⟨_, rfl⟩
  have e01 : dist (v 0) (v 1) ^ 2 = 1 := by
    simp [hvdef, EuclideanSpace.dist_sq_eq, Fin.sum_univ_three, Real.dist_eq, sq_abs] <;> ring
  have e02 : dist (v 0) (v 2) ^ 2 = (1 - δ) ^ 2 + δ ^ 2 := by
    simp [hvdef, EuclideanSpace.dist_sq_eq, Fin.sum_univ_three, Real.dist_eq, sq_abs] <;> ring
  have e03 : dist (v 0) (v 3) ^ 2 = (1 - δ) ^ 2 + δ ^ 2 := by
    simp [hvdef, EuclideanSpace.dist_sq_eq, Fin.sum_univ_three, Real.dist_eq, sq_abs] <;> ring
  have e12 : dist (v 1) (v 2) ^ 2 = 2 * δ ^ 2 := by
    simp [hvdef, EuclideanSpace.dist_sq_eq, Fin.sum_univ_three, Real.dist_eq, sq_abs] <;> ring
  have e13 : dist (v 1) (v 3) ^ 2 = 2 * δ ^ 2 := by
    simp [hvdef, EuclideanSpace.dist_sq_eq, Fin.sum_univ_three, Real.dist_eq, sq_abs] <;> ring
  have e23 : dist (v 2) (v 3) ^ 2 = 2 * δ ^ 2 := by
    simp [hvdef, EuclideanSpace.dist_sq_eq, Fin.sum_univ_three, Real.dist_eq, sq_abs] <;> ring
  have dn : ∀ i j, 0 ≤ dist (v i) (v j) := fun i j => dist_nonneg
  have d01 : dist (v 0) (v 1) = 1 := by rw [← Real.sqrt_sq (dn 0 1), e01, Real.sqrt_one]
  have u02 : dist (v 0) (v 2) ≤ 1 :=
    (pow_le_pow_iff_left₀ (dn 0 2) zero_le_one two_ne_zero).mp (by rw [e02]; nlinarith)
  have u03 : dist (v 0) (v 3) ≤ 1 :=
    (pow_le_pow_iff_left₀ (dn 0 3) zero_le_one two_ne_zero).mp (by rw [e03]; nlinarith)
  have l02 : 1 - δ ≤ dist (v 0) (v 2) :=
    (pow_le_pow_iff_left₀ (by linarith) (dn 0 2) two_ne_zero).mp (by rw [e02]; nlinarith)
  have l03 : 1 - δ ≤ dist (v 0) (v 3) :=
    (pow_le_pow_iff_left₀ (by linarith) (dn 0 3) two_ne_zero).mp (by rw [e03]; nlinarith)
  have u12 : dist (v 1) (v 2) ≤ 2 * δ :=
    (pow_le_pow_iff_left₀ (dn 1 2) (by linarith) two_ne_zero).mp (by rw [e12]; nlinarith)
  have u13 : dist (v 1) (v 3) ≤ 2 * δ :=
    (pow_le_pow_iff_left₀ (dn 1 3) (by linarith) two_ne_zero).mp (by rw [e13]; nlinarith)
  have u23 : dist (v 2) (v 3) ≤ 2 * δ :=
    (pow_le_pow_iff_left₀ (dn 2 3) (by linarith) two_ne_zero).mp (by rw [e23]; nlinarith)
  have w12 : dist (v 1) (v 2) ≤ 1 := by linarith
  have w13 : dist (v 1) (v 3) ≤ 1 := by linarith
  have w23 : dist (v 2) (v 3) ≤ 1 := by linarith
  have q01 : 0 < dist (v 0) (v 1) := by rw [d01]; exact one_pos
  have q02 : 0 < dist (v 0) (v 2) := by linarith
  have q03 : 0 < dist (v 0) (v 3) := by linarith
  have q12 : 0 < dist (v 1) (v 2) :=
    lt_of_pow_lt_pow_left₀ 2 (dn 1 2) (by rw [e12]; simp; positivity)
  have q13 : 0 < dist (v 1) (v 3) :=
    lt_of_pow_lt_pow_left₀ 2 (dn 1 3) (by rw [e13]; simp; positivity)
  have q23 : 0 < dist (v 2) (v 3) :=
    lt_of_pow_lt_pow_left₀ 2 (dn 2 3) (by rw [e23]; simp; positivity)
  have hp : ∀ i j, i ≠ j → 0 < dist (v i) (v j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | exact q01 | exact q02 | exact q03 | exact q12 | exact q13 | exact q23
      | (rw [dist_comm]; first
          | exact q01 | exact q02 | exact q03 | exact q12 | exact q13 | exact q23)
  have hu : ∀ i j, dist (v i) (v j) ≤ 1 := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      first
      | (rw [dist_self]; norm_num)
      | exact d01.le | exact u02 | exact u03 | exact w12 | exact w13
      | exact w23
      | (rw [dist_comm]; first
          | exact d01.le | exact u02 | exact u03 | exact w12 | exact w13
          | exact w23)
  refine ⟨v, ⟨?_, ?_, hu, 0, 1, d01⟩, ?_⟩
  · intro i j h
    by_contra hne
    have := hp i j hne
    rw [h, dist_self] at this
    exact lt_irrefl _ this
  · simp [OMA.S_mo_403778.nondegenerate, hvdef]
    positivity
  · have hwc : ∀ u : OMA.S_mo_403778.Vertices, (OMA.S_mo_403778.wireCenter u) 0 =
        (∑ i, OMA.S_mo_403778.incident u i)⁻¹ * ∑ i, OMA.S_mo_403778.incident u i * u i 0 := by
      intro u
      simp [OMA.S_mo_403778.wireCenter]
    have hsc : ∀ u : OMA.S_mo_403778.Vertices, (OMA.S_mo_403778.solidCenter u) 0 =
        (1 / 4) * ∑ i, u i 0 := by
      intro u
      simp [OMA.S_mo_403778.solidCenter]
    have c0 : v 0 0 = 0 := by simp [hvdef]
    have c1 : v 1 0 = 1 := by simp [hvdef]
    have c2 : v 2 0 = 1 - δ := by simp [hvdef]
    have c3 : v 3 0 = 1 - δ := by simp [hvdef]
    have hproj : ∀ x y : OMA.S_mo_403778.Point, |x 0 - y 0| ≤ dist x y := by
      intro x y
      rw [EuclideanSpace.dist_eq]
      apply Real.abs_le_sqrt
      simp only [Fin.sum_univ_three, Real.dist_eq, sq_abs]
      nlinarith [sq_nonneg (x 1 - y 1), sq_nonneg (x 2 - y 2)]
    have I0 : OMA.S_mo_403778.incident v 0 =
        dist (v 0) (v 1) + dist (v 0) (v 2) + dist (v 0) (v 3) := by
      simp only [OMA.S_mo_403778.incident, Fin.sum_univ_four, dist_self]
      ring
    have I1 : OMA.S_mo_403778.incident v 1 =
        dist (v 0) (v 1) + dist (v 1) (v 2) + dist (v 1) (v 3) := by
      simp only [OMA.S_mo_403778.incident, Fin.sum_univ_four, dist_self]
      rw [dist_comm (v 1) (v 0)]
      ring
    have I2 : OMA.S_mo_403778.incident v 2 =
        dist (v 0) (v 2) + dist (v 1) (v 2) + dist (v 2) (v 3) := by
      simp only [OMA.S_mo_403778.incident, Fin.sum_univ_four, dist_self]
      rw [dist_comm (v 2) (v 0), dist_comm (v 2) (v 1)]
      ring
    have I3 : OMA.S_mo_403778.incident v 3 =
        dist (v 0) (v 3) + dist (v 1) (v 3) + dist (v 2) (v 3) := by
      simp only [OMA.S_mo_403778.incident, Fin.sum_univ_four, dist_self]
      rw [dist_comm (v 3) (v 0), dist_comm (v 3) (v 1), dist_comm (v 3) (v 2)]
      ring
    have hd := hproj (OMA.S_mo_403778.wireCenter v) (OMA.S_mo_403778.solidCenter v)
    rw [hwc, hsc] at hd
    simp only [Fin.sum_univ_four, c0, c1, c2, c3, I0, I1, I2, I3] at hd
    generalize dist (v 0) (v 1) = a01 at *
    generalize dist (v 0) (v 2) = a02 at *
    generalize dist (v 0) (v 3) = a03 at *
    generalize dist (v 1) (v 2) = a12 at *
    generalize dist (v 1) (v 3) = a13 at *
    generalize dist (v 2) (v 3) = a23 at *
    subst d01
    set T : ℝ := 1 + a02 + a03 + (1 + a12 + a13) + (a02 + a12 + a23) + (a03 + a13 + a23)
      with hTdef
    have hT5 : 5 ≤ T := by rw [hTdef]; linarith
    have hTpos : 0 < T := by linarith
    have key : T⁻¹ * ((1 + a02 + a03) * 0 + (1 + a12 + a13) * 1 + (a02 + a12 + a23) * (1 - δ) +
        (a03 + a13 + a23) * (1 - δ)) ≤ 1 / 2 + 3 * δ / 2 := by
      rw [inv_mul_le_iff₀ hTpos]
      nlinarith [mul_le_mul_of_nonneg_left hT5 hδ0.le,
        mul_nonneg hδ0.le (by linarith : (0 : ℝ) ≤ a02 + a12 + a23 + (a03 + a13 + a23))]
    have hneg := neg_le_abs (T⁻¹ * ((1 + a02 + a03) * 0 + (1 + a12 + a13) * 1 +
        (a02 + a12 + a23) * (1 - δ) + (a03 + a13 + a23) * (1 - δ)) -
        1 / 4 * (0 + 1 + (1 - δ) + (1 - δ)))
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_403778.main :=
  ⟨OMA.W258.partA, OMA.W258.partB⟩
