import OMAStatements.S_mo_370111
import Mathlib

open OMA.S_mo_370111

theorem OMA.side_ivt (X Y O₁ O₂ p q : EuclideanSpace ℝ (Fin 2)) (T : ℝ)
    (hp : p ∈ segment ℝ X Y) (hq : q ∈ segment ℝ X Y)
    (hlo : perim X O₁ p + perim p O₂ Y ≤ T) (hhi : T ≤ perim X O₁ q + perim q O₂ Y) :
    ∃ r ∈ segment ℝ X Y, perim X O₁ r + perim r O₂ Y = T := by
  let f : ℝ → ℝ := fun t => perim X O₁ ((1 - t) • p + t • q) + perim ((1 - t) • p + t • q) O₂ Y
  have hf : ContinuousOn f (Set.Icc 0 1) := by
    apply Continuous.continuousOn
    simp only [f, perim]
    fun_prop
  have h0 : f 0 = perim X O₁ p + perim p O₂ Y := by simp [f]
  have h1 : f 1 = perim X O₁ q + perim q O₂ Y := by simp [f]
  have hT : T ∈ Set.Icc (f 0) (f 1) := ⟨by rw [h0]; exact hlo, by rw [h1]; exact hhi⟩
  obtain ⟨t, ht, hft⟩ := (intermediate_value_Icc (zero_le_one) hf) hT
  refine ⟨(1 - t) • p + t • q, ?_, hft⟩
  have hsub : segment ℝ p q ⊆ segment ℝ X Y := (convex_segment X Y).segment_subset hp hq
  apply hsub
  rw [segment_eq_image]
  exact ⟨t, ht, rfl⟩

theorem OMA.interior_of_pos (A B C : EuclideanSpace ℝ (Fin 2)) (h : AffineIndependent ℝ ![A, B, C])
    (u v w : ℝ) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (hs : u + v + w = 1) :
    u • A + v • B + w • C ∈ interior (convexHull ℝ {A, B, C}) := by
  have htot : affineSpan ℝ (Set.range ![A, B, C]) = ⊤ := by
    rw [h.affineSpan_eq_top_iff_card_eq_finrank_add_one]
    simp
  let b : AffineBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 2)) := ⟨![A, B, C], h, htot⟩
  have hb : (b : Fin 3 → EuclideanSpace ℝ (Fin 2)) = ![A, B, C] := rfl
  have hrange : ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))) = Set.range b := by
    rw [hb]
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_succ]
    simp
    tauto
  rw [hrange, b.interior_convexHull]
  have hw' : ∑ i, ![u, v, w] i = 1 := by simp [Fin.sum_univ_three, hs]
  have key : u • A + v • B + w • C = Finset.univ.affineCombination ℝ b ![u, v, w] := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw', hb]
    simp [Fin.sum_univ_three]
  show ∀ i, 0 < b.coord i (u • A + v • B + w • C)
  intro i
  rw [key, b.coord_apply_combination_of_mem (Finset.mem_univ i) hw']
  fin_cases i <;> simp [hu, hv, hw]

theorem OMA.tri_strict (A B C : EuclideanSpace ℝ (Fin 2)) (h : AffineIndependent ℝ ![A, B, C]) :
    dist A B < dist A C + dist C B := by
  rcases (dist_triangle A C B).lt_or_eq with hlt | heq
  · exact hlt
  · exfalso
    have hw : Wbtw ℝ A C B := dist_add_dist_eq_iff.mp heq.symm
    have hcol : Collinear ℝ ({A, C, B} : Set (EuclideanSpace ℝ (Fin 2))) := hw.collinear
    rw [affineIndependent_iff_not_collinear_set] at h
    apply h
    have : ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))) = {A, C, B} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [this]; exact hcol

theorem OMA.rot (A B C : EuclideanSpace ℝ (Fin 2)) (h : AffineIndependent ℝ ![A, B, C]) :
    AffineIndependent ℝ ![B, C, A] := by
  rw [affineIndependent_iff_not_collinear_set] at h ⊢
  have : ({B, C, A} : Set (EuclideanSpace ℝ (Fin 2))) = {A, B, C} := by
    ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  rw [this]; exact h

def OMA.SideOK (X Y Z P : EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∃ p ∈ segment ℝ X Y, ∃ q ∈ segment ℝ X Y,
    perim X P p + perim p P Y < perim Z X Y ∧ perim Z X Y < perim X P q + perim q P Y

theorem OMA.reduce (A B C P : EuclideanSpace ℝ (Fin 2))
    (hP : P ∈ interior (convexHull ℝ {A, B, C}))
    (h1 : OMA.SideOK B C A P) (h2 : OMA.SideOK C A B P) (h3 : OMA.SideOK A B C P) :
    ∃ O₁ O₂ : EuclideanSpace ℝ (Fin 2),
        O₁ ∈ interior (convexHull ℝ {A, B, C}) ∧ O₂ ∈ interior (convexHull ℝ {A, B, C}) ∧
        O₁ ≠ O₂ ∧
        ∃ a ∈ segment ℝ B C, ∃ b ∈ segment ℝ A C, ∃ c ∈ segment ℝ A B,
          perim B O₁ a + perim a O₂ C = perim A B C ∧
          perim C O₁ b + perim b O₂ A = perim A B C ∧
          perim A O₁ c + perim c O₂ B = perim A B C := by
  obtain ⟨p1, hp1, q1, hq1, l1, u1⟩ := h1
  obtain ⟨p2, hp2, q2, hq2, l2, u2⟩ := h2
  obtain ⟨p3, hp3, q3, hq3, l3, u3⟩ := h3
  have ev : ∀ᶠ O in nhds P, O ∈ interior (convexHull ℝ {A, B, C}) ∧
      (perim B P p1 + perim p1 O C < perim A B C ∧ perim A B C < perim B P q1 + perim q1 O C) ∧
      (perim C P p2 + perim p2 O A < perim B C A ∧ perim B C A < perim C P q2 + perim q2 O A) ∧
      (perim A P p3 + perim p3 O B < perim C A B ∧ perim C A B < perim A P q3 + perim q3 O B) := by
    refine Filter.Eventually.and (isOpen_interior.mem_nhds hP) (Filter.Eventually.and ?_ (Filter.Eventually.and ?_ ?_))
    · exact (ContinuousAt.eventually_lt (x₀ := P) (f := fun O => perim B P p1 + perim p1 O C)
        (g := fun _ => perim A B C) (by unfold perim; fun_prop) continuousAt_const l1).and
        (ContinuousAt.eventually_lt (x₀ := P) (f := fun _ => perim A B C)
        (g := fun O => perim B P q1 + perim q1 O C) continuousAt_const (by unfold perim; fun_prop) u1)
    · exact (ContinuousAt.eventually_lt (x₀ := P) (f := fun O => perim C P p2 + perim p2 O A)
        (g := fun _ => perim B C A) (by unfold perim; fun_prop) continuousAt_const l2).and
        (ContinuousAt.eventually_lt (x₀ := P) (f := fun _ => perim B C A)
        (g := fun O => perim C P q2 + perim q2 O A) continuousAt_const (by unfold perim; fun_prop) u2)
    · exact (ContinuousAt.eventually_lt (x₀ := P) (f := fun O => perim A P p3 + perim p3 O B)
        (g := fun _ => perim C A B) (by unfold perim; fun_prop) continuousAt_const l3).and
        (ContinuousAt.eventually_lt (x₀ := P) (f := fun _ => perim C A B)
        (g := fun O => perim A P q3 + perim q3 O B) continuousAt_const (by unfold perim; fun_prop) u3)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp ev
  set e : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1 with he
  have hne : ‖e‖ = 1 := by simp [he]
  set O := P + (ε / 2) • e with hO
  have hdist : dist O P < ε := by
    rw [hO, dist_eq_norm, add_sub_cancel_left, norm_smul, hne, Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith
  obtain ⟨hOint, ⟨l1', u1'⟩, ⟨l2', u2'⟩, ⟨l3', u3'⟩⟩ := hball hdist
  have hPO : P ≠ O := by
    intro hc
    have : (ε / 2) • e = 0 := by
      have := congrArg (fun z => z - P) hc
      simp only [hO, sub_self, add_sub_cancel_left] at this
      exact this.symm
    have h2 : ‖(ε / 2) • e‖ = ε / 2 := by
      rw [norm_smul, hne, Real.norm_eq_abs, abs_of_pos (by linarith)]; ring
    rw [this, norm_zero] at h2
    linarith
  have hp2' : p2 ∈ segment ℝ C A := hp2
  have e2 : perim B C A = perim A B C := by unfold perim; ring
  have e3 : perim C A B = perim A B C := by unfold perim; ring
  obtain ⟨a, ha, ha'⟩ := OMA.side_ivt B C P O p1 q1 (perim A B C) hp1 hq1 l1'.le u1'.le
  obtain ⟨b, hb, hb'⟩ := OMA.side_ivt C A P O p2 q2 (perim B C A) hp2 hq2 l2'.le u2'.le
  obtain ⟨c, hc, hc'⟩ := OMA.side_ivt A B P O p3 q3 (perim C A B) hp3 hq3 l3'.le u3'.le
  refine ⟨P, O, hP, hOint, hPO, a, ha, b, ?_, c, hc, ha', ?_, ?_⟩
  · rw [segment_symm]; exact hb
  · rw [hb', e2]
  · rw [hc', e3]

theorem OMA.polyF (x y z : ℝ) (hy : 0 ≤ y) (hyz : y < z) (hzx : z < x) (h2 : 2 * z < x + y)
    (h3 : x * y < z ^ 2) : z * (x - y) ^ 2 < 4 * x * (x - z) * (z - y) := by
  nlinarith [mul_pos (sub_pos.2 hyz) (sub_pos.2 hzx), mul_pos (sub_pos.2 h3) (sub_pos.2 h2),
    mul_pos (sub_pos.2 h3) (sub_pos.2 hzx), mul_pos (sub_pos.2 h2) (sub_pos.2 hzx),
    mul_nonneg hy (sub_pos.2 hzx).le, mul_pos (sub_pos.2 hyz) (sub_pos.2 h2),
    mul_pos (mul_pos (sub_pos.2 hyz) (sub_pos.2 hzx)) (sub_pos.2 h2)]

theorem OMA.key (a b c R m : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hR : 0 < R) (hm : 0 ≤ m)
    (hA : a ^ 2 < b ^ 2 + c ^ 2) (hB : b ^ 2 < c ^ 2 + a ^ 2) (hC : c ^ 2 < a ^ 2 + b ^ 2)
    (hRel : R ^ 2 * (2*a^2*b^2 + 2*b^2*c^2 + 2*c^2*a^2 - a^4 - b^4 - c^4) = a^2*b^2*c^2)
    (hmR : m ^ 2 = R ^ 2 - a ^ 2 / 4) : 2 * R + 2 * m < b + c := by
  have hKdef : 2*a^2*b^2 + 2*b^2*c^2 + 2*c^2*a^2 - a^4 - b^4 - c^4
      = ((b + c) ^ 2 - a ^ 2) * (a ^ 2 - (b - c) ^ 2) := by ring
  have hyz : (b - c) ^ 2 < a ^ 2 := by nlinarith
  have hzx : a ^ 2 < (b + c) ^ 2 := by nlinarith
  have h2 : 2 * a ^ 2 < (b + c) ^ 2 + (b - c) ^ 2 := by nlinarith
  have h3 : (b + c) ^ 2 * (b - c) ^ 2 < (a ^ 2) ^ 2 := by
    have e : (b + c) ^ 2 * (b - c) ^ 2 = (b ^ 2 - c ^ 2) ^ 2 := by ring
    rw [e]
    have h4 : |b ^ 2 - c ^ 2| < a ^ 2 := abs_lt.2 ⟨by linarith, by linarith⟩
    have h5 : (b ^ 2 - c ^ 2) ^ 2 = |b ^ 2 - c ^ 2| ^ 2 := (sq_abs _).symm
    rw [h5]
    exact pow_lt_pow_left₀ h4 (abs_nonneg _) (by norm_num)
  have hF := OMA.polyF ((b + c) ^ 2) ((b - c) ^ 2) (a ^ 2) (sq_nonneg _) hyz hzx h2 h3
  have hK : 0 < ((b + c) ^ 2 - a ^ 2) * (a ^ 2 - (b - c) ^ 2) := mul_pos (by linarith) (by linarith)
  rw [hKdef] at hRel
  set K := ((b + c) ^ 2 - a ^ 2) * (a ^ 2 - (b - c) ^ 2) with hKK
  have e16 : ((b + c) ^ 2 - (b - c) ^ 2) ^ 2 = 16 * (b ^ 2 * c ^ 2) := by ring
  have hF' : a ^ 2 * (16 * (b ^ 2 * c ^ 2)) < 4 * (b + c) ^ 2 * K := by
    have : 4 * (b + c) ^ 2 * ((b + c) ^ 2 - a ^ 2) * (a ^ 2 - (b - c) ^ 2) = 4 * (b + c) ^ 2 * K := by
      rw [hKK]; ring
    rw [← this, ← e16]; exact hF
  have hstep1 : R ^ 2 < (b + c) ^ 2 / 4 := by
    by_contra hcon
    push_neg at hcon
    have := mul_le_mul_of_nonneg_right hcon hK.le
    nlinarith
  have hRt : R < (b + c) / 2 := by
    have h0 : 0 < (b + c) / 2 := by positivity
    nlinarith
  have hG : (b + c) ^ 2 * a ^ 2 * (16 * (b ^ 2 * c ^ 2)) < ((b + c) ^ 2 + a ^ 2) ^ 2 * K := by
    have hid : ((b + c) ^ 2 + a ^ 2) ^ 2 * K - (b + c) ^ 2 * a ^ 2 * (16 * (b ^ 2 * c ^ 2))
        = ((a ^ 2) ^ 2 - (b + c) ^ 2 * (b - c) ^ 2) *
          (((b + c) ^ 2) ^ 2 - (b + c) ^ 2 * a ^ 2 - (a ^ 2) ^ 2 + (b - c) ^ 2 * a ^ 2) := by
      rw [hKK]; ring
    have hpos1 : 0 < (a ^ 2) ^ 2 - (b + c) ^ 2 * (b - c) ^ 2 := by linarith
    have hpos2 : 0 < ((b + c) ^ 2) ^ 2 - (b + c) ^ 2 * a ^ 2 - (a ^ 2) ^ 2 + (b - c) ^ 2 * a ^ 2 := by
      nlinarith [mul_pos (sub_pos.2 hzx) (sub_pos.2 hzx), mul_pos (sub_pos.2 hyz) ha]
    nlinarith [mul_pos hpos1 hpos2]
  have hstep2 : 4 * ((b + c) / 2) ^ 2 * R ^ 2 < (((b + c) / 2) ^ 2 + a ^ 2 / 4) ^ 2 := by
    by_contra hcon
    push_neg at hcon
    have hh := mul_le_mul_of_nonneg_right hcon hK.le
    have e1 : 4 * ((b + c) / 2) ^ 2 * R ^ 2 * K = (b + c) ^ 2 * (R ^ 2 * K) := by ring
    have e2 : (((b + c) / 2) ^ 2 + a ^ 2 / 4) ^ 2 * K = ((b + c) ^ 2 + a ^ 2) ^ 2 * K / 16 := by ring
    rw [e1, e2, hRel] at hh
    have e3 : (b + c) ^ 2 * (a ^ 2 * b ^ 2 * c ^ 2)
        = (b + c) ^ 2 * a ^ 2 * (16 * (b ^ 2 * c ^ 2)) / 16 := by ring
    rw [e3] at hh
    linarith
  have htR : 2 * ((b + c) / 2) * R < ((b + c) / 2) ^ 2 + a ^ 2 / 4 := by
    have h1 : 0 < ((b + c) / 2) ^ 2 + a ^ 2 / 4 := by positivity
    have hsq : (2 * ((b + c) / 2) * R) ^ 2 < (((b + c) / 2) ^ 2 + a ^ 2 / 4) ^ 2 := by
      have : (2 * ((b + c) / 2) * R) ^ 2 = 4 * ((b + c) / 2) ^ 2 * R ^ 2 := by ring
      rw [this]; exact hstep2
    exact lt_of_le_of_lt (le_abs_self _) (abs_lt_of_sq_lt_sq hsq h1.le)
  have hm2 : m ^ 2 < ((b + c) / 2 - R) ^ 2 := by
    have : ((b + c) / 2 - R) ^ 2 = ((b + c) / 2) ^ 2 - 2 * ((b + c) / 2) * R + R ^ 2 := by ring
    rw [this, hmR]; linarith
  have : m < (b + c) / 2 - R :=
    lt_of_le_of_lt (le_abs_self _) (abs_lt_of_sq_lt_sq hm2 (by linarith))
  linarith

theorem OMA.ubound (a b c R : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hR : 0 < R)
    (hB : b ^ 2 < c ^ 2 + a ^ 2)
    (hK : 0 < 2*a^2*b^2 + 2*b^2*c^2 + 2*c^2*a^2 - a^4 - b^4 - c^4)
    (hRel : R ^ 2 * (2*a^2*b^2 + 2*b^2*c^2 + 2*c^2*a^2 - a^4 - b^4 - c^4) = a^2*b^2*c^2) :
    b < 2 * R := by
  set K := 2*a^2*b^2 + 2*b^2*c^2 + 2*c^2*a^2 - a^4 - b^4 - c^4 with hKK
  have h1 : K < 4 * a ^ 2 * c ^ 2 := by
    have : 4 * a ^ 2 * c ^ 2 - K = (a ^ 2 + c ^ 2 - b ^ 2) ^ 2 := by rw [hKK]; ring
    have : 0 < (a ^ 2 + c ^ 2 - b ^ 2) ^ 2 := by
      have : 0 < a ^ 2 + c ^ 2 - b ^ 2 := by linarith
      positivity
    linarith
  have h2 : b ^ 2 * K < 4 * R ^ 2 * K := by
    have : b ^ 2 * K < b ^ 2 * (4 * a ^ 2 * c ^ 2) := mul_lt_mul_of_pos_left h1 (by positivity)
    nlinarith
  have h3 : b ^ 2 < (2 * R) ^ 2 := by
    have := lt_of_mul_lt_mul_right h2 hK.le
    nlinarith
  nlinarith

theorem OMA.tri_facts (A B C : EuclideanSpace ℝ (Fin 2)) (h : AffineIndependent ℝ ![A, B, C]) :
    0 < dist B C ∧ 0 < dist C A ∧ 0 < dist A B ∧
    0 < 2*(dist B C)^2*(dist C A)^2 + 2*(dist C A)^2*(dist A B)^2 + 2*(dist A B)^2*(dist B C)^2
      - (dist B C)^4 - (dist C A)^4 - (dist A B)^4 := by
  have t1 := OMA.tri_strict A B C h
  have t2 := OMA.tri_strict B C A (OMA.rot A B C h)
  have t3 := OMA.tri_strict C A B (OMA.rot B C A (OMA.rot A B C h))
  rw [dist_comm A C, dist_comm C B] at t1
  rw [dist_comm B A, dist_comm A C] at t2
  rw [dist_comm C B, dist_comm B A] at t3
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  have e : 2*(dist B C)^2*(dist C A)^2 + 2*(dist C A)^2*(dist A B)^2 + 2*(dist A B)^2*(dist B C)^2
      - (dist B C)^4 - (dist C A)^4 - (dist A B)^4
      = (dist B C + dist C A + dist A B) * (-dist B C + dist C A + dist A B) *
        (dist B C - dist C A + dist A B) * (dist B C + dist C A - dist A B) := by ring
  rw [e]
  apply mul_pos; apply mul_pos; apply mul_pos
  all_goals linarith

theorem OMA.acute_side (A B C P : EuclideanSpace ℝ (Fin 2)) (a b c R : ℝ)
    (ha : dist B C = a) (hb : dist C A = b) (hc : dist A B = c)
    (ha0 : 0 < a) (hb0 : 0 < b) (hc0 : 0 < c) (hR : 0 < R)
    (hPA : dist P A = R) (hPB : dist P B = R) (hPC : dist P C = R)
    (hA : a ^ 2 < b ^ 2 + c ^ 2) (hB : b ^ 2 < c ^ 2 + a ^ 2) (hC : c ^ 2 < a ^ 2 + b ^ 2)
    (hK : 0 < 2*a^2*b^2 + 2*b^2*c^2 + 2*c^2*a^2 - a^4 - b^4 - c^4)
    (hRel : R ^ 2 * (2*a^2*b^2 + 2*b^2*c^2 + 2*c^2*a^2 - a^4 - b^4 - c^4) = a^2*b^2*c^2) :
    OMA.SideOK B C A P := by
  refine ⟨midpoint ℝ B C, midpoint_mem_segment B C, B, left_mem_segment ℝ B C, ?_, ?_⟩
  · have hap := EuclideanGeometry.dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq P B C
    have h1 : dist (midpoint ℝ B C) B = a / 2 := by rw [dist_midpoint_left, ha]; norm_num; ring
    have h2 : dist C (midpoint ℝ B C) = a / 2 := by rw [dist_right_midpoint, ha]; norm_num; ring
    unfold perim
    rw [dist_comm B P, hPB, h1, dist_comm (midpoint ℝ B C) P, hPC, h2, hc, ha, hb]
    have hm0 : 0 ≤ dist P (midpoint ℝ B C) := dist_nonneg
    have hmR : dist P (midpoint ℝ B C) ^ 2 = R ^ 2 - a ^ 2 / 4 := by
      rw [hPB, hPC, ha] at hap; linarith
    have hk := OMA.key a b c R _ ha0 hb0 hc0 hR hm0 hA hB hC hRel hmR
    linarith
  · have hb2 := OMA.ubound a b c R ha0 hb0 hc0 hR hB hK hRel
    have hc2 : c < 2 * R := OMA.ubound a c b R ha0 hc0 hb0 hR (by linarith)
      (by have := hK; ring_nf at this ⊢; linarith) (by have := hRel; ring_nf at this ⊢; linarith)
    unfold perim
    rw [dist_comm B P, hPB, dist_self, hPC, dist_comm C B, ha, hc, hb]
    linarith

theorem OMA.acute_case (A B C : EuclideanSpace ℝ (Fin 2)) (h : AffineIndependent ℝ ![A, B, C])
    (hA : dist B C ^ 2 < dist C A ^ 2 + dist A B ^ 2) (hB : dist C A ^ 2 < dist A B ^ 2 + dist B C ^ 2)
    (hC : dist A B ^ 2 < dist B C ^ 2 + dist C A ^ 2) :
    ∃ P ∈ interior (convexHull ℝ {A, B, C}),
      OMA.SideOK B C A P ∧ OMA.SideOK C A B P ∧ OMA.SideOK A B C P := by
  obtain ⟨ha0, hb0, hc0, hK⟩ := OMA.tri_facts A B C h
  have hX : ‖B - A‖ ^ 2 = dist A B ^ 2 := by rw [dist_comm, dist_eq_norm]
  have hY : ‖C - A‖ ^ 2 = dist C A ^ 2 := by rw [dist_eq_norm]
  have hXY : ‖(B - A) - (C - A)‖ ^ 2 = dist B C ^ 2 := by
    rw [dist_eq_norm, sub_sub_sub_cancel_right]
  have hZ : inner ℝ (B - A) (C - A) = (dist A B ^ 2 + dist C A ^ 2 - dist B C ^ 2) / 2 := by
    have := norm_sub_sq_real (B - A) (C - A)
    rw [hX, hY, hXY] at this; linarith
  set a := dist B C with ha
  set b := dist C A with hb
  set c := dist A B with hc
  set Z := (c ^ 2 + b ^ 2 - a ^ 2) / 2 with hZdef
  set D := c ^ 2 * b ^ 2 - Z ^ 2 with hDdef
  have hD4 : 4 * D = 2*a^2*b^2 + 2*b^2*c^2 + 2*c^2*a^2 - a^4 - b^4 - c^4 := by
    rw [hDdef, hZdef]; ring
  have hDpos : 0 < D := by linarith
  have hZpos : 0 < Z := by rw [hZdef]; linarith
  have hcZ : 0 < c ^ 2 - Z := by rw [hZdef]; linarith
  have hbZ : 0 < b ^ 2 - Z := by rw [hZdef]; linarith
  set α := b ^ 2 * (c ^ 2 - Z) / (2 * D) with hα
  set β := c ^ 2 * (b ^ 2 - Z) / (2 * D) with hβ
  have hαpos : 0 < α := by positivity
  have hβpos : 0 < β := by positivity
  have hγ : 1 - α - β = Z * a ^ 2 / (2 * D) := by
    rw [hα, hβ]; field_simp; rw [hDdef, hZdef]; ring
  have hγpos : 0 < 1 - α - β := by rw [hγ]; positivity
  have hint := OMA.interior_of_pos A B C h (1 - α - β) α β hγpos hαpos hβpos (by ring)
  set P := (1 - α - β) • A + α • B + β • C with hP
  have nf : ∀ r s : ℝ, ‖r • (B - A) + s • (C - A)‖ ^ 2 = r ^ 2 * c ^ 2 + 2 * r * s * Z + s ^ 2 * b ^ 2 := by
    intro r s
    rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right, hZ]
    rw [mul_pow, mul_pow, hX, hY, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    ring
  have hPA : P - A = α • (B - A) + β • (C - A) := by
    rw [hP]; simp only [smul_sub, sub_smul, one_smul]; abel
  have hPB : P - B = (α - 1) • (B - A) + β • (C - A) := by
    rw [hP]; simp only [smul_sub, sub_smul, one_smul]; abel
  have hPC : P - C = α • (B - A) + (β - 1) • (C - A) := by
    rw [hP]; simp only [smul_sub, sub_smul, one_smul]; abel
  have hDne : D ≠ 0 := hDpos.ne'
  have dA : dist P A ^ 2 = c ^ 2 * b ^ 2 * a ^ 2 / (4 * D) := by
    rw [dist_eq_norm, hPA, nf, hα, hβ]; field_simp; rw [hDdef, hZdef]; ring
  have dB : dist P B ^ 2 = c ^ 2 * b ^ 2 * a ^ 2 / (4 * D) := by
    rw [dist_eq_norm, hPB, nf, hα, hβ]; field_simp; rw [hDdef, hZdef]; ring
  have dC : dist P C ^ 2 = c ^ 2 * b ^ 2 * a ^ 2 / (4 * D) := by
    rw [dist_eq_norm, hPC, nf, hα, hβ]; field_simp; rw [hDdef, hZdef]; ring
  have hR2 : 0 < dist P A ^ 2 := by rw [dA]; positivity
  have hRpos : 0 < dist P A := by
    rcases (dist_nonneg (x := P) (y := A)).lt_or_eq with h0 | h0
    · exact h0
    · rw [← h0] at hR2; norm_num at hR2
  have hPB' : dist P B = dist P A :=
    (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 (by rw [dB, dA])
  have hPC' : dist P C = dist P A :=
    (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 (by rw [dC, dA])
  have hRel : dist P A ^ 2 * (2*a^2*b^2 + 2*b^2*c^2 + 2*c^2*a^2 - a^4 - b^4 - c^4) = a^2*b^2*c^2 := by
    rw [dA, ← hD4]; field_simp
  refine ⟨P, hint, ?_, ?_, ?_⟩
  · exact OMA.acute_side A B C P a b c (dist P A) rfl rfl rfl ha0 hb0 hc0 hRpos rfl hPB' hPC'
      hA hB hC hK hRel
  · exact OMA.acute_side B C A P b c a (dist P A) rfl rfl rfl hb0 hc0 ha0 hRpos hPB' hPC' rfl
      hB hC hA (by have := hK; ring_nf at this ⊢; linarith) (by have := hRel; ring_nf at this ⊢; linarith)
  · exact OMA.acute_side C A B P c a b (dist P A) rfl rfl rfl hc0 ha0 hb0 hRpos hPC' rfl hPB'
      hC hA hB (by have := hK; ring_nf at this ⊢; linarith) (by have := hRel; ring_nf at this ⊢; linarith)

set_option maxHeartbeats 4000000 in
theorem OMA.obtuse_case (A B C : EuclideanSpace ℝ (Fin 2)) (h : AffineIndependent ℝ ![A, B, C])
    (hA : dist C A ^ 2 + dist A B ^ 2 ≤ dist B C ^ 2) :
    ∃ P ∈ interior (convexHull ℝ {A, B, C}),
      OMA.SideOK B C A P ∧ OMA.SideOK C A B P ∧ OMA.SideOK A B C P := by
  obtain ⟨ha0, hb0, hc0, hK⟩ := OMA.tri_facts A B C h
  have tri1 := OMA.tri_strict B C A (OMA.rot A B C h)
  rw [dist_comm B A, dist_comm A C] at tri1
  have hap := EuclideanGeometry.dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq A B C
  rw [dist_comm A C] at hap
  have hMdef : midpoint ℝ B C = (1/2 : ℝ) • B + (1/2 : ℝ) • C := by
    rw [midpoint_eq_smul_add]; ext i; simp <;> ring
  obtain ⟨M, hM⟩ : ∃ M : EuclideanSpace ℝ (Fin 2), M = midpoint ℝ B C := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = dist B C := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = dist C A := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = dist A B := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = dist A M := ⟨_, rfl⟩
  rw [← hM, ← hm, ← ha, ← hb, ← hc] at hap
  rw [← ha, ← hb, ← hc] at hA hK tri1
  rw [← ha] at ha0
  rw [← hb] at hb0
  rw [← hc] at hc0
  have hm2 : m ^ 2 = (2 * b ^ 2 + 2 * c ^ 2 - a ^ 2) / 4 := by linarith
  have hm0 : 0 ≤ m := by rw [hm]; exact dist_nonneg
  have hma : m ≤ a / 2 := by nlinarith
  have hab : b < a := by nlinarith
  have hac : c < a := by nlinarith
  have d1 : 0 < b + c - a := by linarith
  have d2 : 0 < 2 * a - b - c := by linarith
  have hKe : 2*a^2*b^2 + 2*b^2*c^2 + 2*c^2*a^2 - a^4 - b^4 - c^4
      = a ^ 2 * (4 * m ^ 2) - (b ^ 2 - c ^ 2) ^ 2 := by rw [hm2]; ring
  have d3 : 0 < a / 2 + m - c := by
    by_contra hcon
    push_neg at hcon
    have h1 : (a / 2 + m) ^ 2 ≤ c ^ 2 := by nlinarith
    have h2 : 2 * a * m ≤ c ^ 2 - b ^ 2 := by nlinarith
    have h3 : (2 * a * m) ^ 2 ≤ (c ^ 2 - b ^ 2) ^ 2 := by
      have : 0 ≤ 2 * a * m := by positivity
      nlinarith
    have e : (2 * a * m) ^ 2 = a ^ 2 * (4 * m ^ 2) := by ring
    rw [hKe] at hK
    linarith
  have d4 : 0 < a / 2 + m - b := by
    by_contra hcon
    push_neg at hcon
    have h1 : (a / 2 + m) ^ 2 ≤ b ^ 2 := by nlinarith
    have h2 : 2 * a * m ≤ b ^ 2 - c ^ 2 := by nlinarith
    have h3 : (2 * a * m) ^ 2 ≤ (b ^ 2 - c ^ 2) ^ 2 := by
      have : 0 ≤ 2 * a * m := by positivity
      nlinarith
    have e : (2 * a * m) ^ 2 = a ^ 2 * (4 * m ^ 2) := by ring
    rw [hKe] at hK
    linarith
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = min (min (b + c - a) (2 * a - b - c)) (min (a / 2 + m - c) (a / 2 + m - b)) :=
    ⟨_, rfl⟩
  have hδpos : 0 < δ := by rw [hδ]; exact lt_min (lt_min d1 d2) (lt_min d3 d4)
  have hδ1 : δ ≤ b + c - a := by rw [hδ]; exact le_trans (min_le_left _ _) (min_le_left _ _)
  have hδ2 : δ ≤ 2 * a - b - c := by rw [hδ]; exact le_trans (min_le_left _ _) (min_le_right _ _)
  have hδ3 : δ ≤ a / 2 + m - c := by rw [hδ]; exact le_trans (min_le_right _ _) (min_le_left _ _)
  have hδ4 : δ ≤ a / 2 + m - b := by rw [hδ]; exact le_trans (min_le_right _ _) (min_le_right _ _)
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = min (1 / 2 : ℝ) (δ / (8 * (m + 1))) := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht]; exact lt_min (by norm_num) (by positivity)
  have ht1 : t ≤ 1 / 2 := by rw [ht]; exact min_le_left _ _
  have htm : 4 * (t * m) < δ := by
    have h1 : t ≤ δ / (8 * (m + 1)) := by rw [ht]; exact min_le_right _ _
    have h2 : t * (8 * (m + 1)) ≤ δ := by rwa [le_div_iff₀ (by positivity)] at h1
    have e : t * (8 * (m + 1)) = 8 * (t * m) + 8 * t := by ring
    have : 0 ≤ t * m := mul_nonneg ht0.le hm0
    linarith
  have htc : 0 < t * c := mul_pos ht0 hc0
  have htb : 0 < t * b := mul_pos ht0 hb0
  have hint := OMA.interior_of_pos A B C h t ((1 - t) / 2) ((1 - t) / 2) ht0 (by linarith)
    (by linarith) (by ring)
  obtain ⟨P, hP⟩ : ∃ P : EuclideanSpace ℝ (Fin 2), P = t • A + ((1 - t) / 2) • B + ((1 - t) / 2) • C :=
    ⟨_, rfl⟩
  rw [← hP] at hint
  obtain ⟨bs, hbs⟩ : ∃ bs : EuclideanSpace ℝ (Fin 2), bs = ((1 + t) / 2) • A + ((1 - t) / 2) • C :=
    ⟨_, rfl⟩
  obtain ⟨cs, hcs⟩ : ∃ cs : EuclideanSpace ℝ (Fin 2), cs = ((1 + t) / 2) • A + ((1 - t) / 2) • B :=
    ⟨_, rfl⟩
  have hbseg : bs ∈ segment ℝ C A :=
    ⟨(1 - t) / 2, (1 + t) / 2, by linarith, by linarith, by ring, by rw [hbs, add_comm]⟩
  have hcseg : cs ∈ segment ℝ A B :=
    ⟨(1 + t) / 2, (1 - t) / 2, by linarith, by linarith, by ring, by rw [hcs]⟩
  have nrm : ∀ (r : ℝ) (X Y : EuclideanSpace ℝ (Fin 2)), 0 ≤ r → ‖r • (X - Y)‖ = r * dist X Y := by
    intro r X Y hr
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, dist_eq_norm]
  have dPM : dist P M = t * m := by
    have : P - M = t • (A - M) := by rw [hP, hM, hMdef]; ext i; simp <;> ring
    rw [dist_eq_norm, this, nrm _ _ _ ht0.le, ← hm]
  have dPA : dist P A = m - t * m := by
    have : P - A = (1 - t) • (M - A) := by rw [hP, hM, hMdef]; ext i; simp <;> ring
    rw [dist_eq_norm, this, nrm _ _ _ (by linarith), dist_comm, ← hm]; ring
  have dPb : dist P bs = c / 2 - t * c / 2 := by
    have : P - bs = ((1 - t) / 2) • (B - A) := by rw [hP, hbs]; ext i; simp <;> ring
    rw [dist_eq_norm, this, nrm _ _ _ (by linarith), dist_comm, ← hc]; ring
  have dbC : dist bs C = b / 2 + t * b / 2 := by
    have : bs - C = ((1 + t) / 2) • (A - C) := by rw [hbs]; ext i; simp <;> ring
    rw [dist_eq_norm, this, nrm _ _ _ (by linarith), dist_comm, ← hb]; ring
  have dAb : dist A bs = b / 2 - t * b / 2 := by
    have : A - bs = ((1 - t) / 2) • (A - C) := by rw [hbs]; ext i; simp <;> ring
    rw [dist_eq_norm, this, nrm _ _ _ (by linarith), dist_comm, ← hb]; ring
  have dPc : dist P cs = b / 2 - t * b / 2 := by
    have : P - cs = ((1 - t) / 2) • (C - A) := by rw [hP, hcs]; ext i; simp <;> ring
    rw [dist_eq_norm, this, nrm _ _ _ (by linarith), ← hb]; ring
  have dcA : dist cs A = c / 2 - t * c / 2 := by
    have : cs - A = ((1 - t) / 2) • (B - A) := by rw [hcs]; ext i; simp <;> ring
    rw [dist_eq_norm, this, nrm _ _ _ (by linarith), dist_comm, ← hc]; ring
  have dBc : dist B cs = c / 2 + t * c / 2 := by
    have : B - cs = ((1 + t) / 2) • (B - A) := by rw [hcs]; ext i; simp <;> ring
    rw [dist_eq_norm, this, nrm _ _ _ (by linarith), dist_comm, ← hc]; ring
  have dMB : dist M B = a / 2 := by rw [hM, dist_midpoint_left, ← ha]; norm_num <;> ring
  have dBM : dist B M = a / 2 := by rw [dist_comm, dMB]
  have dCM : dist C M = a / 2 := by rw [hM, dist_right_midpoint, ← ha]; norm_num <;> ring
  have dMC : dist M C = a / 2 := by rw [dist_comm, dCM]
  have bBP1 : dist B P ≤ a / 2 + t * m := by
    have := dist_triangle B M P; rw [dBM, dist_comm M P, dPM] at this; linarith
  have bBP2 : a / 2 - t * m ≤ dist B P := by
    have := dist_triangle B P M; rw [dBM, dPM] at this; linarith
  have bCP1 : dist C P ≤ a / 2 + t * m := by
    have := dist_triangle C M P; rw [dCM, dist_comm M P, dPM] at this; linarith
  have bCP2 : a / 2 - t * m ≤ dist C P := by
    have := dist_triangle C P M; rw [dCM, dPM] at this; linarith
  refine ⟨P, hint, ?_, ?_, ?_⟩
  · refine ⟨M, by rw [hM]; exact midpoint_mem_segment B C, B, left_mem_segment ℝ B C, ?_, ?_⟩
    · unfold perim
      rw [dPM, dMB, dist_comm M P, dPM, dist_comm P C, dCM]
      linarith
    · unfold perim
      rw [dist_comm P B, dist_self, dist_comm P C, dist_comm C B]
      linarith
  · refine ⟨bs, hbseg, C, left_mem_segment ℝ C A, ?_, ?_⟩
    · unfold perim
      rw [dPb, dbC, dist_comm bs P, dPb, dPA, dAb]
      linarith
    · unfold perim
      rw [dist_comm P C, dist_self, dPA, dist_comm A C]
      linarith
  · refine ⟨cs, hcseg, B, right_mem_segment ℝ A B, ?_, ?_⟩
    · unfold perim
      rw [dist_comm A P, dPA, dPc, dcA, dist_comm cs P, dPc, dist_comm P B, dBc]
      linarith
    · unfold perim
      rw [dist_comm A P, dPA, dist_comm P B, dist_comm B A, dist_self]
      linarith

theorem OMA.solution : type_of% @OMA.S_mo_370111.main := by
  intro A B C h
  have key : ∃ P ∈ interior (convexHull ℝ {A, B, C}),
      OMA.SideOK B C A P ∧ OMA.SideOK C A B P ∧ OMA.SideOK A B C P := by
    by_cases hacute : dist B C ^ 2 < dist C A ^ 2 + dist A B ^ 2 ∧
        dist C A ^ 2 < dist A B ^ 2 + dist B C ^ 2 ∧ dist A B ^ 2 < dist B C ^ 2 + dist C A ^ 2
    · exact OMA.acute_case A B C h hacute.1 hacute.2.1 hacute.2.2
    · rcases le_or_gt (dist C A ^ 2 + dist A B ^ 2) (dist B C ^ 2) with hA | hA
      · exact OMA.obtuse_case A B C h hA
      · rcases le_or_gt (dist A B ^ 2 + dist B C ^ 2) (dist C A ^ 2) with hB | hB
        · obtain ⟨P, hP, h1, h2, h3⟩ := OMA.obtuse_case B C A (OMA.rot A B C h) hB
          have hs : ({B, C, A} : Set (EuclideanSpace ℝ (Fin 2))) = {A, B, C} := by
            ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
          rw [hs] at hP
          exact ⟨P, hP, h3, h1, h2⟩
        · have hC : dist B C ^ 2 + dist C A ^ 2 ≤ dist A B ^ 2 := by
            by_contra hc
            push_neg at hc
            exact hacute ⟨hA, hB, hc⟩
          obtain ⟨P, hP, h1, h2, h3⟩ := OMA.obtuse_case C A B (OMA.rot B C A (OMA.rot A B C h)) hC
          have hs : ({C, A, B} : Set (EuclideanSpace ℝ (Fin 2))) = {A, B, C} := by
            ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
          rw [hs] at hP
          exact ⟨P, hP, h2, h3, h1⟩
  obtain ⟨P, hP, h1, h2, h3⟩ := key
  exact OMA.reduce A B C P hP h1 h2 h3
