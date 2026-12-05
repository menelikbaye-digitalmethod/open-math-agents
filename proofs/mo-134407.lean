import OMAStatements.S_mo_134407

namespace OMA.P_mo_134407

open Set Metric MeasureTheory OMA.S_mo_134407

/-! ### Section 1: Elementary planar coordinates, determinant, volume, and convex geometry -/

private lemma mkPlane_zero (x y : ℝ) : (mkPlane x y).ofLp 0 = x := rfl
private lemma mkPlane_one (x y : ℝ) : (mkPlane x y).ofLp 1 = y := rfl

private lemma plane_inner_eq (x y : Plane) :
    inner ℝ x y = x.ofLp 0 * y.ofLp 0 + x.ofLp 1 * y.ofLp 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two, mul_comm]

private lemma plane_norm_sq (x : Plane) :
    ‖x‖ ^ 2 = (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp [Fin.sum_univ_two]

private lemma plane_ext {x y : Plane} (h0 : x.ofLp 0 = y.ofLp 0) (h1 : x.ofLp 1 = y.ofLp 1) :
    x = y := by
  apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
  ext i
  fin_cases i
  · exact h0
  · exact h1

private noncomputable def planeDet (u v : Plane) : ℝ :=
  u.ofLp 0 * v.ofLp 1 - u.ofLp 1 * v.ofLp 0

private lemma planeDet_abs_le (u v : Plane) :
    |planeDet u v| ≤ ‖u‖ * ‖v‖ := by
  have hsq : (planeDet u v) ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := by
    rw [mul_pow, plane_norm_sq u, plane_norm_sq v]
    unfold planeDet
    nlinarith [sq_nonneg (u.ofLp 0 * v.ofLp 0 + u.ofLp 1 * v.ofLp 1)]
  exact abs_le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg u) (norm_nonneg v))

private lemma closedBall_subset_triangle {A B C : Plane}
    (hD : 0 < planeDet (B - A) (C - A)) :
    let a := ‖B - C‖
    let b := ‖C - A‖
    let c := ‖A - B‖
    let I := (a / (a + b + c)) • A + (b / (a + b + c)) • B + (c / (a + b + c)) • C
    Metric.closedBall I (planeDet (B - A) (C - A) / (a + b + c)) ⊆
      convexHull ℝ ({A, B, C} : Set Plane) := by
  intro a b c I
  have ha_pos : 0 < a := by
    dsimp only [a]
    rw [norm_pos_iff, sub_ne_zero]
    intro hBC; subst hBC
    have : planeDet (B - A) (B - A) = 0 := by unfold planeDet; ring
    linarith
  have hb_pos : 0 < b := by
    dsimp only [b]
    rw [norm_pos_iff, sub_ne_zero]
    intro hCA; subst hCA
    have : planeDet (B - C) (C - C) = 0 := by unfold planeDet; simp
    linarith
  have hc_pos : 0 < c := by
    dsimp only [c]
    rw [norm_pos_iff, sub_ne_zero]
    intro hAB; subst hAB
    have : planeDet (A - A) (C - A) = 0 := by unfold planeDet; simp
    linarith
  set P : ℝ := a + b + c
  have hP_pos : 0 < P := by positivity
  set D : ℝ := planeDet (B - A) (C - A)
  set r : ℝ := D / P
  intro x hx
  rw [Metric.mem_closedBall, dist_eq_norm] at hx
  -- Signed areas of sub-triangles (x, B, C), (x, C, A), (x, A, B)
  have hdet_I_AB : planeDet (B - A) (I - A) = c * r := by
    have hIA : I - A = (b / P) • (B - A) + (c / P) • (C - A) := by
      dsimp only [I]
      apply plane_ext <;> simp [P] <;> field_simp [hP_pos.ne'] <;> ring
    rw [hIA]
    unfold planeDet
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hcalc : (B - A).ofLp 0 * (b / P * (B - A).ofLp 1 + c / P * (C - A).ofLp 1) -
        (B - A).ofLp 1 * (b / P * (B - A).ofLp 0 + c / P * (C - A).ofLp 0) =
        c * (planeDet (B - A) (C - A) / P) := by
      unfold planeDet; field_simp [hP_pos.ne']; ring
    exact hcalc
  have hdet_I_BC : planeDet (C - B) (I - B) = a * r := by
    have hIB : I - B = (a / P) • (A - B) + (c / P) • (C - B) := by
      dsimp only [I]
      apply plane_ext <;> simp [P] <;> field_simp [hP_pos.ne'] <;> ring
    rw [hIB]
    unfold planeDet
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hcalc : (C - B).ofLp 0 * (a / P * (A - B).ofLp 1 + c / P * (C - B).ofLp 1) -
        (C - B).ofLp 1 * (a / P * (A - B).ofLp 0 + c / P * (C - B).ofLp 0) =
        a * (planeDet (B - A) (C - A) / P) := by
      unfold planeDet; simp; field_simp [hP_pos.ne']; ring
    exact hcalc
  have hdet_I_CA : planeDet (A - C) (I - C) = b * r := by
    have hIC : I - C = (a / P) • (A - C) + (b / P) • (B - C) := by
      dsimp only [I]
      apply plane_ext <;> simp [P] <;> field_simp [hP_pos.ne'] <;> ring
    rw [hIC]
    unfold planeDet
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hcalc : (A - C).ofLp 0 * (a / P * (A - C).ofLp 1 + b / P * (B - C).ofLp 1) -
        (A - C).ofLp 1 * (a / P * (A - C).ofLp 0 + b / P * (B - C).ofLp 0) =
        b * (planeDet (B - A) (C - A) / P) := by
      unfold planeDet; simp; field_simp [hP_pos.ne']; ring
    exact hcalc
  have h1 : 0 ≤ planeDet (B - A) (x - A) := by
    have hsplit : planeDet (B - A) (x - A) = planeDet (B - A) (I - A) + planeDet (B - A) (x - I) := by
      unfold planeDet; simp; ring
    have hbd := planeDet_abs_le (B - A) (x - I)
    have hnorm : ‖B - A‖ = c := by dsimp only [c]; rw [norm_sub_rev]
    rw [hnorm] at hbd
    have hle : |planeDet (B - A) (x - I)| ≤ c * r :=
      le_trans hbd (mul_le_mul_of_nonneg_left hx hc_pos.le)
    linarith [(abs_le.mp hle).1]
  have h2 : 0 ≤ planeDet (C - B) (x - B) := by
    have hsplit : planeDet (C - B) (x - B) = planeDet (C - B) (I - B) + planeDet (C - B) (x - I) := by
      unfold planeDet; simp; ring
    have hbd := planeDet_abs_le (C - B) (x - I)
    have hnorm : ‖C - B‖ = a := by dsimp only [a]; rw [norm_sub_rev]
    rw [hnorm] at hbd
    have hle : |planeDet (C - B) (x - I)| ≤ a * r :=
      le_trans hbd (mul_le_mul_of_nonneg_left hx ha_pos.le)
    linarith [(abs_le.mp hle).1]
  have h3 : 0 ≤ planeDet (A - C) (x - C) := by
    have hsplit : planeDet (A - C) (x - C) = planeDet (A - C) (I - C) + planeDet (A - C) (x - I) := by
      unfold planeDet; simp; ring
    have hbd := planeDet_abs_le (A - C) (x - I)
    have hnorm : ‖A - C‖ = b := by dsimp only [b]; rw [norm_sub_rev]
    rw [hnorm] at hbd
    have hle : |planeDet (A - C) (x - I)| ≤ b * r :=
      le_trans hbd (mul_le_mul_of_nonneg_left hx hb_pos.le)
    linarith [(abs_le.mp hle).1]
  -- Barycentric coordinates of x in triangle ABC
  set α : ℝ := planeDet (C - B) (x - B) / D
  set β : ℝ := planeDet (A - C) (x - C) / D
  set γ : ℝ := planeDet (B - A) (x - A) / D
  have hα : 0 ≤ α := div_nonneg h2 hD.le
  have hβ : 0 ≤ β := div_nonneg h3 hD.le
  have hγ : 0 ≤ γ := div_nonneg h1 hD.le
  have hsum : α + β + γ = 1 := by
    dsimp only [α, β, γ]
    field_simp [hD.ne']
    dsimp only [D]; unfold planeDet; simp; ring
  have hcomb : α • A + β • B + γ • C = x := by
    apply plane_ext <;>
    · dsimp only [α, β, γ]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hD.ne']
      dsimp only [D]; unfold planeDet; simp; ring
  rw [mem_convexHull_iff_exists_fintype]
  refine ⟨Fin 3, inferInstance, ![α, β, γ], ![A, B, C], ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simpa using ‹_›
  · simp [Fin.sum_univ_three, hsum]
  · intro i; fin_cases i <;> simp
  · simp [Fin.sum_univ_three, hcomb]

private lemma volume_closedBall_plane (x : Plane) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.closedBall x r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
  rw [EuclideanSpace.volume_closedBall]
  simp only [Fintype.card_fin, Nat.cast_ofNat]
  have hgam : Real.Gamma ((2 : ℝ) / 2 + 1) = 1 := by
    have : (2 : ℝ) / 2 + 1 = 2 := by norm_num
    rw [this, Real.Gamma_two]
  rw [hgam, div_one, Real.sq_sqrt Real.pi_pos.le]
  rw [← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (sq_nonneg r), mul_comm]

private lemma volume_ball_plane (x : Plane) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball x r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
  rw [EuclideanSpace.volume_ball]
  simp only [Fintype.card_fin, Nat.cast_ofNat]
  have hgam : Real.Gamma ((2 : ℝ) / 2 + 1) = 1 := by
    have : (2 : ℝ) / 2 + 1 = 2 := by norm_num
    rw [this, Real.Gamma_two]
  rw [hgam, div_one, Real.sq_sqrt Real.pi_pos.le]
  rw [← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (sq_nonneg r), mul_comm]

private lemma isCompact_convexHull_plane {S : Set Plane} (hS : IsCompact S) :
    IsCompact (convexHull ℝ S) := by
  by_cases hne : S.Nonempty
  · obtain ⟨s0, hs0⟩ := hne
    let Δ : Set (Fin 3 → ℝ) := {w | (∀ i, 0 ≤ w i) ∧ ∑ i : Fin 3, w i = 1}
    have hΔ_compact : IsCompact Δ := by
      have hclosed : IsClosed Δ := by
        have h1 : IsClosed {w : Fin 3 → ℝ | ∀ i, 0 ≤ w i} := by
          rw [Set.ofPred_forall]
          exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
        have h2 : IsClosed {w : Fin 3 → ℝ | ∑ i : Fin 3, w i = 1} :=
          isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
        exact h1.inter h2
      have hsub : Δ ⊆ Metric.closedBall (0 : Fin 3 → ℝ) 1 := by
        intro w hw
        rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
        intro i
        rw [Real.norm_eq_abs, abs_of_nonneg (hw.1 i)]
        calc
          w i ≤ ∑ j : Fin 3, w j :=
            Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
          _ = 1 := hw.2
      exact (isCompact_closedBall (0 : Fin 3 → ℝ) 1).of_isClosed_subset hclosed hsub
    let P : Set ((Fin 3 → ℝ) × (Fin 3 → Plane)) :=
      Δ ×ˢ Set.pi Set.univ (fun _ : Fin 3 => S)
    have hP_compact : IsCompact P := hΔ_compact.prod (isCompact_univ_pi fun _ => hS)
    let φ : (Fin 3 → ℝ) × (Fin 3 → Plane) → Plane := fun p => ∑ i : Fin 3, p.1 i • p.2 i
    have hφ_cont : Continuous φ :=
      continuous_finsetSum _ fun i _ =>
        ((continuous_apply i).comp continuous_fst).smul ((continuous_apply i).comp continuous_snd)
    have himg : φ '' P = convexHull ℝ S := by
      ext x
      constructor
      · rintro ⟨⟨w, z⟩, ⟨hw, hz⟩, rfl⟩
        rw [mem_convexHull_iff_exists_fintype]
        exact ⟨Fin 3, inferInstance, w, z, hw.1, hw.2, fun i => hz i (Set.mem_univ i), rfl⟩
      · intro hx
        rw [convexHull_eq_union] at hx
        simp only [Set.mem_iUnion] at hx
        rcases hx with ⟨t, htS, hind, hxt⟩
        have hcard : t.card ≤ 3 := by
          have h1 := hind.card_le_finrank_succ
          have h2 : Module.finrank ℝ (vectorSpan ℝ (Set.range (Subtype.val : t → Plane))) ≤
              Module.finrank ℝ Plane := Submodule.finrank_le _
          have h3 : Module.finrank ℝ Plane = 2 := by
            simp [Plane]
          rw [Fintype.card_coe] at h1
          omega
        rw [mem_convexHull_iff_exists_fintype] at hxt
        rcases hxt with ⟨ι, hfin, w, z, hw_nn, hw_sum, hz_t, hcomb⟩
        let e : Fin t.card ≃ t := (Fintype.equivFinOfCardEq (Fintype.card_coe t)).symm
        let w' : Fin 3 → ℝ := fun i =>
          if h : i.val < t.card then
            ∑ j : ι with z j = (e ⟨i.val, h⟩).1, w j
          else 0
        let z' : Fin 3 → Plane := fun i =>
          if h : i.val < t.card then (e ⟨i.val, h⟩).1 else s0
        refine ⟨(w', z'), ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
        · intro i; dsimp only [w']; split_ifs
          · exact Finset.sum_nonneg fun j _ => hw_nn j
          · exact le_rfl
        · have hsum1 : ∑ i : Fin 3, w' i = ∑ k : Fin t.card, ∑ j : ι with z j = (e k).1, w j := by
            have hfilt : ∑ i : Fin 3, w' i =
                ∑ i ∈ Finset.univ.filter (fun i : Fin 3 => i.val < t.card), w' i := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun i _ => by dsimp only [w']; split_ifs <;> rfl
            rw [hfilt]
            refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun i₁ _ i₂ _ h => Fin.ext (congrArg (Fin.val : Fin t.card → ℕ) h))
              (fun k _ => ⟨⟨k.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, rfl⟩)
              (fun i hi => by dsimp only [w']; rw [dif_pos (Finset.mem_filter.mp hi).2])
          rw [hsum1]
          have hsum2 : (∑ k : Fin t.card, ∑ j : ι with z j = (e k).1, w j) = ∑ j : ι, w j := by
            rw [Fintype.sum_equiv e (fun k => ∑ j : ι with z j = (e k).1, w j)
              (fun u : t => ∑ j : ι with z j = u.1, w j) (fun _ => rfl)]
            have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := (Finset.univ : Finset t))
              (g := fun j : ι => (⟨z j, hz_t j⟩ : t)) (fun _ _ => Finset.mem_univ _) w
            rw [← hfib]
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr ?_ (fun _ _ => rfl)
            ext j; simp [Subtype.ext_iff]
          rw [hsum2, hw_sum]
        · intro i _; dsimp only [z']; split_ifs with h
          · exact htS (e ⟨i.val, h⟩).2
          · exact hs0
        · dsimp only [φ]
          have hsum1 : (∑ i : Fin 3, w' i • z' i) =
              ∑ k : Fin t.card, (∑ j : ι with z j = (e k).1, w j) • (e k).1 := by
            have hfilt : (∑ i : Fin 3, w' i • z' i) =
                ∑ i ∈ Finset.univ.filter (fun i : Fin 3 => i.val < t.card), w' i • z' i := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun i _ => by dsimp only [w', z']; split_ifs <;> simp
            rw [hfilt]
            refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun i₁ _ i₂ _ h => Fin.ext (congrArg (Fin.val : Fin t.card → ℕ) h))
              (fun k _ => ⟨⟨k.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, rfl⟩)
              (fun i hi => by
                have hlt := (Finset.mem_filter.mp hi).2
                dsimp only [w', z']; rw [dif_pos hlt, dif_pos hlt])
          rw [hsum1]
          have hsum2 : (∑ k : Fin t.card, (∑ j : ι with z j = (e k).1, w j) • (e k).1) =
              ∑ j : ι, w j • z j := by
            rw [Fintype.sum_equiv e
              (fun k => (∑ j : ι with z j = (e k).1, w j) • (e k).1)
              (fun u : t => (∑ j : ι with z j = u.1, w j) • u.1) (fun _ => rfl)]
            have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := (Finset.univ : Finset t))
              (g := fun j : ι => (⟨z j, hz_t j⟩ : t)) (fun _ _ => Finset.mem_univ _)
              (fun j => w j • z j)
            rw [← hfib]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.sum_smul]
            refine Finset.sum_congr ?_ (fun j hj => by
              have hzj : z j = u.1 := congrArg Subtype.val (Finset.mem_filter.mp hj).2
              rw [hzj])
            ext j; simp [Subtype.ext_iff]
          rw [hsum2, hcomb]
    rw [← himg]
    exact hP_compact.image hφ_cont
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, convexHull_empty]
    exact isCompact_empty

private lemma mem_interior_segment_of_mem_interior {K : Set Plane} (hconv : Convex ℝ K)
    {p q : Plane} (hp : p ∈ interior K) (hq : q ∈ K) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (1 - t) • p + t • q ∈ interior K := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hp ⊢
  rcases hp with ⟨r, hr, hball⟩
  refine ⟨(1 - t) * r, mul_pos (by linarith) hr, fun y hy => ?_⟩
  have h1mt : 0 < 1 - t := by linarith
  let z : Plane := p + (1 - t)⁻¹ • (y - ((1 - t) • p + t • q))
  have hz_ball : z ∈ Metric.ball p r := by
    rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
    have hdiff : z - p = (1 - t)⁻¹ • (y - ((1 - t) • p + t • q)) := by simp [z]
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h1mt)]
    calc
      (1 - t)⁻¹ * ‖y - ((1 - t) • p + t • q)‖
          < (1 - t)⁻¹ * ((1 - t) * r) := mul_lt_mul_of_pos_left hy (inv_pos.mpr h1mt)
      _ = r := by field_simp [h1mt.ne']
  have hy_eq : y = (1 - t) • z + t • q := by
    dsimp only [z]
    rw [smul_add, smul_smul, mul_inv_cancel₀ h1mt.ne', one_smul]
    abel
  rw [hy_eq]
  exact hconv (hball hz_ball) hq h1mt.le ht0 (by ring)

private lemma closure_interior_eq_of_convex_closed {K : Set Plane}
    (hclosed : IsClosed K) (hconv : Convex ℝ K) (hint : (interior K).Nonempty) :
    closure (interior K) = K := by
  refine Subset.antisymm (closure_minimal interior_subset hclosed) fun q hq => ?_
  obtain ⟨p, hp⟩ := hint
  rw [Metric.mem_closure_iff]
  intro ε hε
  by_cases hpq : p = q
  · subst hpq; exact ⟨p, hp, by simpa using hε⟩
  · have hpos : 0 < ‖p - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hpq)
    set s : ℝ := min (1 / 2) (ε / (2 * ‖p - q‖))
    have hs_pos : 0 < s := lt_min (by norm_num) (by positivity)
    have hs_lt1 : s < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    let x : Plane := s • p + (1 - s) • q
    have hx_int : x ∈ interior K := by
      have h1 : (1 - (1 - s)) • p + (1 - s) • q = x := by dsimp only [x]; congr 1; ring
      rw [← h1]
      exact mem_interior_segment_of_mem_interior hconv hp hq (by linarith) (by linarith)
    refine ⟨x, hx_int, ?_⟩
    rw [dist_eq_norm]
    have hdiff : q - x = s • (q - p) := by
      dsimp only [x]; module
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos, norm_sub_rev]
    have hs_le : s ≤ ε / (2 * ‖p - q‖) := min_le_right _ _
    calc
      s * ‖p - q‖ ≤ (ε / (2 * ‖p - q‖)) * ‖p - q‖ := mul_le_mul_of_nonneg_right hs_le hpos.le
      _ = ε / 2 := by field_simp [hpos.ne']
      _ < ε := by linarith

private lemma supportFn_attained {S : Set Plane} (hcomp : IsCompact S) (hne : S.Nonempty) (u : Plane) :
    ∃ x ∈ S, inner ℝ x u = supportFn S u ∧ ∀ y ∈ S, inner ℝ y u ≤ inner ℝ x u := by
  have hcont : Continuous (fun x : Plane => inner ℝ x u) := continuous_id.inner continuous_const
  obtain ⟨x, hxS, hmax⟩ := hcomp.exists_isMaxOn hne hcont.continuousOn
  refine ⟨x, hxS, ?_, fun y hy => hmax hy⟩
  unfold supportFn
  refine le_antisymm ?_ ?_
  · exact le_csSup ⟨inner ℝ x u, by rintro _ ⟨y, hy, rfl⟩; exact hmax hy⟩ ⟨x, hxS, rfl⟩
  · exact csSup_le (hne.image _) (by rintro _ ⟨y, hy, rfl⟩; exact hmax hy)

private lemma inner_le_supportFn {S : Set Plane} (hcomp : IsCompact S) (u : Plane) {x : Plane}
    (hx : x ∈ S) : inner ℝ x u ≤ supportFn S u := by
  obtain ⟨m, _, hm_eq, hm_max⟩ := supportFn_attained hcomp ⟨x, hx⟩ u
  rw [← hm_eq]
  exact hm_max x hx

private lemma supportFn_convexHull {S : Set Plane} (hcomp : IsCompact S) (hne : S.Nonempty) (u : Plane) :
    supportFn (convexHull ℝ S) u = supportFn S u := by
  have hK_comp : IsCompact (convexHull ℝ S) := isCompact_convexHull_plane hcomp
  obtain ⟨xS, hxS, hS_eq, hS_max⟩ := supportFn_attained hcomp hne u
  obtain ⟨xK, hxK, hK_eq, _⟩ := supportFn_attained hK_comp (hne.mono (subset_convexHull ℝ S)) u
  refine le_antisymm ?_ ?_
  · rw [← hK_eq, ← hS_eq]
    rw [mem_convexHull_iff_exists_fintype] at hxK
    rcases hxK with ⟨ι, _, w, z, hw_nn, hw_sum, hzS, rfl⟩
    rw [sum_inner]
    calc
      ∑ i : ι, inner ℝ (w i • z i) u
          = ∑ i : ι, w i * inner ℝ (z i) u := by simp [real_inner_smul_left]
      _ ≤ ∑ i : ι, w i * inner ℝ xS u :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hS_max (z i) (hzS i)) (hw_nn i)
      _ = (∑ i : ι, w i) * inner ℝ xS u := (Finset.sum_mul _ _ _).symm
      _ = inner ℝ xS u := by rw [hw_sum, one_mul]
  · rw [← hS_eq]
    exact inner_le_supportFn hK_comp u (subset_convexHull ℝ S hxS)

private lemma widthIn_convexHull {S : Set Plane} (hcomp : IsCompact S) (hne : S.Nonempty) (u : Plane) :
    widthIn (convexHull ℝ S) u = widthIn S u := by
  unfold widthIn
  rw [supportFn_convexHull hcomp hne u, supportFn_convexHull hcomp hne (-u)]

private lemma widthIn_nonneg {S : Set Plane} (hcomp : IsCompact S) (hne : S.Nonempty) (u : Plane) :
    0 ≤ widthIn S u := by
  obtain ⟨x, hx⟩ := hne
  have h1 := inner_le_supportFn hcomp u hx
  have h2 := inner_le_supportFn hcomp (-u) hx
  rw [inner_neg_right] at h2
  unfold widthIn
  linarith

private lemma supportFn_continuous {S : Set Plane} (hcomp : IsCompact S) (hne : S.Nonempty) :
    Continuous (supportFn S) := by
  obtain ⟨R, hR⟩ := hcomp.isBounded.subset_closedBall (0 : Plane)
  have hR_nn : 0 ≤ max R 0 := le_max_right R 0
  refine Metric.continuous_iff.mpr fun u ε hε => ?_
  refine ⟨ε / (max R 0 + 1), by positivity, fun v huv => ?_⟩
  rw [Real.dist_eq, abs_lt]
  have hle : ∀ u₁ u₂ : Plane, supportFn S u₁ - supportFn S u₂ ≤ max R 0 * ‖u₁ - u₂‖ := by
    intro u₁ u₂
    obtain ⟨x, hxS, hx_eq, _⟩ := supportFn_attained hcomp hne u₁
    have h2 := inner_le_supportFn hcomp u₂ hxS
    have hx_norm : ‖x‖ ≤ max R 0 := by
      have := hR hxS
      rw [Metric.mem_closedBall, dist_zero_right] at this
      exact le_trans this (le_max_left R 0)
    have hdiff : inner ℝ x u₁ - inner ℝ x u₂ = inner ℝ x (u₁ - u₂) := (inner_sub_right _ _ _).symm
    have hcs : inner ℝ x (u₁ - u₂) ≤ ‖x‖ * ‖u₁ - u₂‖ := real_inner_le_norm _ _
    have hmul : ‖x‖ * ‖u₁ - u₂‖ ≤ max R 0 * ‖u₁ - u₂‖ :=
      mul_le_mul_of_nonneg_right hx_norm (norm_nonneg _)
    linarith
  rw [dist_eq_norm] at huv
  have h1 := hle v u
  have h2 := hle u v
  rw [norm_sub_rev] at h2
  have hlt : max R 0 * ‖v - u‖ < ε := by
    have h1' : max R 0 * ‖v - u‖ ≤ max R 0 * (ε / (max R 0 + 1)) :=
      mul_le_mul_of_nonneg_left huv.le hR_nn
    have h2' : max R 0 * (ε / (max R 0 + 1)) < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
      nlinarith
    linarith
  constructor <;> linarith

private lemma widthIn_continuous {S : Set Plane} (hcomp : IsCompact S) (hne : S.Nonempty) :
    Continuous (widthIn S) :=
  (supportFn_continuous hcomp hne).add ((supportFn_continuous hcomp hne).comp continuous_neg)

private lemma sphere_nonempty_plane : (Metric.sphere (0 : Plane) 1).Nonempty := by
  refine ⟨mkPlane 1 0, ?_⟩
  rw [Metric.mem_sphere, dist_zero_right]
  have hsq : ‖mkPlane 1 0‖ ^ 2 = 1 := by rw [plane_norm_sq]; simp [mkPlane_zero, mkPlane_one]
  nlinarith [norm_nonneg (mkPlane 1 0)]

private lemma minWidth_attained {S : Set Plane} (hcomp : IsCompact S) (hne : S.Nonempty) :
    ∃ u : Plane, ‖u‖ = 1 ∧ widthIn S u = minWidth S ∧ ∀ v : Plane, ‖v‖ = 1 → minWidth S ≤ widthIn S v := by
  have hsph : IsCompact (Metric.sphere (0 : Plane) 1) := isCompact_sphere 0 1
  obtain ⟨u, hu, hmin⟩ := hsph.exists_isMinOn sphere_nonempty_plane (widthIn_continuous hcomp hne).continuousOn
  have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu
  have heq : widthIn S u = minWidth S := by
    unfold minWidth
    refine le_antisymm ?_ ?_
    · exact le_csInf (sphere_nonempty_plane.image _) (by rintro _ ⟨v, hv, rfl⟩; exact hmin hv)
    · exact csInf_le ⟨widthIn S u, by rintro _ ⟨v, hv, rfl⟩; exact hmin hv⟩ ⟨u, hu, rfl⟩
  refine ⟨u, hu_norm, heq, fun v hv => ?_⟩
  rw [← heq]
  exact hmin (by simpa [Metric.mem_sphere, dist_zero_right] using hv)

private lemma maxWidth_attained {S : Set Plane} (hcomp : IsCompact S) (hne : S.Nonempty) :
    ∃ u : Plane, ‖u‖ = 1 ∧ widthIn S u = maxWidth S ∧ ∀ v : Plane, ‖v‖ = 1 → widthIn S v ≤ maxWidth S := by
  have hsph : IsCompact (Metric.sphere (0 : Plane) 1) := isCompact_sphere 0 1
  obtain ⟨u, hu, hmax⟩ := hsph.exists_isMaxOn sphere_nonempty_plane (widthIn_continuous hcomp hne).continuousOn
  have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu
  have heq : widthIn S u = maxWidth S := by
    unfold maxWidth
    refine le_antisymm ?_ ?_
    · exact le_csSup ⟨widthIn S u, by rintro _ ⟨v, hv, rfl⟩; exact hmax hv⟩ ⟨u, hu, rfl⟩
    · exact csSup_le (sphere_nonempty_plane.image _) (by rintro _ ⟨v, hv, rfl⟩; exact hmax hv)
  refine ⟨u, hu_norm, heq, fun v hv => ?_⟩
  rw [← heq]
  exact hmax (by simpa [Metric.mem_sphere, dist_zero_right] using hv)

private lemma dist_le_maxWidth {S : Set Plane} (hcomp : IsCompact S) (hne : S.Nonempty)
    {x y : Plane} (hx : x ∈ S) (hy : y ∈ S) :
    dist x y ≤ maxWidth S := by
  obtain ⟨u0, hu0, _, hmax_le⟩ := maxWidth_attained hcomp hne
  rw [dist_eq_norm]
  by_cases hxy : x = y
  · subst hxy; rw [sub_self, norm_zero]
    exact le_trans (widthIn_nonneg hcomp hne u0) (hmax_le u0 hu0)
  · have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    let u : Plane := ‖x - y‖⁻¹ • (x - y)
    have hu : ‖u‖ = 1 := by
      dsimp only [u]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
        inv_mul_cancel₀ hpos.ne']
    have hnorm_eq : ‖x - y‖ = inner ℝ x u + inner ℝ y (-u) := by
      rw [inner_neg_right, ← sub_eq_add_neg, ← inner_sub_left]
      dsimp only [u]
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hpos.ne']
    rw [hnorm_eq]
    calc
      inner ℝ x u + inner ℝ y (-u)
          ≤ supportFn S u + supportFn S (-u) :=
            add_le_add (inner_le_supportFn hcomp u hx) (inner_le_supportFn hcomp (-u) hy)
      _ = widthIn S u := rfl
      _ ≤ maxWidth S := hmax_le u hu

private lemma diam_eq_maxWidth {S : Set Plane} (hcomp : IsCompact S) (hne : S.Nonempty) :
    Metric.diam S = maxWidth S := by
  obtain ⟨u, hu, hu_eq, _⟩ := maxWidth_attained hcomp hne
  have hmax_nn : 0 ≤ maxWidth S := by rw [← hu_eq]; exact widthIn_nonneg hcomp hne u
  refine le_antisymm ?_ ?_
  · exact Metric.diam_le_of_forall_dist_le hmax_nn fun x hx y hy => dist_le_maxWidth hcomp hne hx hy
  · obtain ⟨x, hxS, hx_eq, _⟩ := supportFn_attained hcomp hne u
    obtain ⟨y, hyS, hy_eq, _⟩ := supportFn_attained hcomp hne (-u)
    have hdist : maxWidth S ≤ dist x y := by
      rw [← hu_eq, widthIn, ← hx_eq, ← hy_eq, inner_neg_right, ← sub_eq_add_neg,
        ← inner_sub_left, dist_eq_norm]
      calc
        inner ℝ (x - y) u ≤ ‖x - y‖ * ‖u‖ := real_inner_le_norm _ _
        _ = ‖x - y‖ := by rw [hu, mul_one]
    exact le_trans hdist (Metric.dist_le_diam_of_mem hcomp.isBounded hxS hyS)

private lemma exists_inscribed_ball_of_widths {K : Set Plane}
    (hcomp : IsCompact K) (hconv : Convex ℝ K) (hne : K.Nonempty) (hmin : 0 < minWidth K) :
    ∃ c : Plane, Metric.closedBall c ((minWidth K) ^ 2 / (6 * maxWidth K)) ⊆ K := by
  obtain ⟨_, _, _, hmin_le⟩ := minWidth_attained hcomp hne
  obtain ⟨u0, hu0, _, hmax_le⟩ := maxWidth_attained hcomp hne
  have hmax_pos : 0 < maxWidth K := lt_of_lt_of_le hmin (le_trans (hmin_le u0 hu0) (hmax_le u0 hu0))
  -- Step 1: extreme points A, B along e0 = (1, 0)
  let e0 : Plane := mkPlane 1 0
  have he0 : ‖e0‖ = 1 := by
    have hsq : ‖e0‖ ^ 2 = 1 := by rw [plane_norm_sq]; simp [e0, mkPlane_zero, mkPlane_one]
    nlinarith [norm_nonneg e0]
  obtain ⟨B, hBK, hB_eq, _⟩ := supportFn_attained hcomp hne e0
  obtain ⟨A, hAK, hA_eq, _⟩ := supportFn_attained hcomp hne (-e0)
  have hAB_ge : minWidth K ≤ ‖B - A‖ := by
    have hw : minWidth K ≤ widthIn K e0 := hmin_le e0 he0
    have hinner : inner ℝ (B - A) e0 = widthIn K e0 := by
      rw [inner_sub_left, hB_eq, widthIn]
      have : -inner ℝ A e0 = supportFn K (-e0) := by rw [← hA_eq, inner_neg_right]
      linarith
    have hcs : inner ℝ (B - A) e0 ≤ ‖B - A‖ * ‖e0‖ := real_inner_le_norm _ _
    rw [he0, mul_one, hinner] at hcs
    linarith
  have hAB_pos : 0 < ‖B - A‖ := lt_of_lt_of_le hmin hAB_ge
  -- Step 2: unit vector vperp orthogonal to B - A with det(B - A, vperp) = ‖B - A‖
  let v : Plane := ‖B - A‖⁻¹ • (B - A)
  let vperp : Plane := mkPlane (-(v.ofLp 1)) (v.ofLp 0)
  have hv_norm : ‖v‖ = 1 := by
    dsimp only [v]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hAB_pos),
      inv_mul_cancel₀ hAB_pos.ne']
  have hvperp_norm : ‖vperp‖ = 1 := by
    have hsq : ‖vperp‖ ^ 2 = 1 := by
      rw [plane_norm_sq]; simp only [vperp, mkPlane_zero, mkPlane_one, neg_sq]
      have hvsq : ‖v‖ ^ 2 = 1 := by rw [hv_norm]; norm_num
      rw [plane_norm_sq] at hvsq; linarith
    nlinarith [norm_nonneg vperp]
  have hdet_eq : ∀ q : Plane, planeDet (B - A) (q - A) = ‖B - A‖ * inner ℝ (q - A) vperp := by
    intro q
    rw [plane_inner_eq]
    unfold planeDet
    simp only [vperp, mkPlane_zero, mkPlane_one, v, PiLp.smul_apply, smul_eq_mul]
    field_simp [hAB_pos.ne']; ring
  obtain ⟨q2, hq2K, hq2_eq, _⟩ := supportFn_attained hcomp hne vperp
  obtain ⟨q1, hq1K, hq1_eq, _⟩ := supportFn_attained hcomp hne (-vperp)
  have hq_span : minWidth K ≤ inner ℝ (q2 - A) vperp + inner ℝ (A - q1) vperp := by
    have hw : minWidth K ≤ widthIn K vperp := hmin_le vperp hvperp_norm
    have h1 : inner ℝ (q2 - A) vperp + inner ℝ (A - q1) vperp = widthIn K vperp := by
      rw [inner_sub_left, inner_sub_left, hq2_eq, widthIn]
      have : -inner ℝ q1 vperp = supportFn K (-vperp) := by rw [← hq1_eq, inner_neg_right]
      linarith
    linarith
  -- Step 3: pick triangle P1, P2, P3 ∈ K with det(P2 - P1, P3 - P1) ≥ (minWidth K)^2 / 2
  have htri : ∃ P1 P2 P3 : Plane, P1 ∈ K ∧ P2 ∈ K ∧ P3 ∈ K ∧
      (minWidth K) ^ 2 / 2 ≤ planeDet (P2 - P1) (P3 - P1) := by
    by_cases hhalf : minWidth K / 2 ≤ inner ℝ (q2 - A) vperp
    · refine ⟨A, B, q2, hAK, hBK, hq2K, ?_⟩
      rw [hdet_eq q2]
      nlinarith
    · push Not at hhalf
      have hhalf2 : minWidth K / 2 ≤ inner ℝ (A - q1) vperp := by linarith
      refine ⟨B, A, q1, hBK, hAK, hq1K, ?_⟩
      have hdet_swap : planeDet (A - B) (q1 - B) = ‖B - A‖ * inner ℝ (A - q1) vperp := by
        have hperp : inner ℝ (B - A) vperp = 0 := by
          rw [plane_inner_eq]; simp only [vperp, mkPlane_zero, mkPlane_one, v, PiLp.smul_apply, smul_eq_mul]
          ring
        have h1 : planeDet (A - B) (q1 - B) = planeDet (B - A) (A - q1) := by
          unfold planeDet; simp; ring
        have h2 : planeDet (B - A) (A - q1) = ‖B - A‖ * inner ℝ (A - q1) vperp := by
          rw [plane_inner_eq]; unfold planeDet
          simp only [vperp, mkPlane_zero, mkPlane_one, v, PiLp.smul_apply, smul_eq_mul]
          field_simp [hAB_pos.ne']; ring
        rw [h1, h2]
      rw [hdet_swap]
      nlinarith
  rcases htri with ⟨P1, P2, P3, hP1, hP2, hP3, hD_ge⟩
  have hD_pos : 0 < planeDet (P2 - P1) (P3 - P1) := lt_of_lt_of_le (by positivity) hD_ge
  let a := ‖P2 - P3‖
  let b := ‖P3 - P1‖
  let c := ‖P1 - P2‖
  let I := (a / (a + b + c)) • P1 + (b / (a + b + c)) • P2 + (c / (a + b + c)) • P3
  have hball_tri := closedBall_subset_triangle hD_pos
  have hperim_le : a + b + c ≤ 3 * maxWidth K := by
    have ha : a ≤ maxWidth K := by simpa [a, dist_eq_norm] using dist_le_maxWidth hcomp hne hP2 hP3
    have hb : b ≤ maxWidth K := by simpa [b, dist_eq_norm] using dist_le_maxWidth hcomp hne hP3 hP1
    have hc : c ≤ maxWidth K := by simpa [c, dist_eq_norm] using dist_le_maxWidth hcomp hne hP1 hP2
    linarith
  have hperim_pos : 0 < a + b + c := by
    have hD_le : planeDet (P2 - P1) (P3 - P1) ≤ ‖P2 - P1‖ * ‖P3 - P1‖ :=
      le_trans (le_abs_self _) (planeDet_abs_le _ _)
    have hP21 : 0 < ‖P2 - P1‖ := by
      by_contra hle; push Not at hle
      have : ‖P2 - P1‖ = 0 := le_antisymm hle (norm_nonneg _)
      rw [this, zero_mul] at hD_le; linarith
    have hc_pos : 0 < c := by dsimp only [c]; rw [norm_sub_rev]; exact hP21
    have ha_nn : 0 ≤ a := norm_nonneg _
    have hb_nn : 0 ≤ b := norm_nonneg _
    linarith
  have hr_le : (minWidth K) ^ 2 / (6 * maxWidth K) ≤ planeDet (P2 - P1) (P3 - P1) / (a + b + c) := by
    rw [div_le_div_iff₀ (by positivity) hperim_pos]
    calc
      (minWidth K) ^ 2 * (a + b + c)
          ≤ (minWidth K) ^ 2 * (3 * maxWidth K) := mul_le_mul_of_nonneg_left hperim_le (sq_nonneg _)
      _ = ((minWidth K) ^ 2 / 2) * (6 * maxWidth K) := by ring
      _ ≤ planeDet (P2 - P1) (P3 - P1) * (6 * maxWidth K) :=
            mul_le_mul_of_nonneg_right hD_ge (by positivity)
  have hsub_K : convexHull ℝ ({P1, P2, P3} : Set Plane) ⊆ K :=
    convexHull_min (by intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
                       rcases hx with rfl | rfl | rfl <;> assumption) hconv
  exact ⟨I, Subset.trans (Metric.closedBall_subset_closedBall hr_le) (Subset.trans hball_tri hsub_K)⟩

private lemma exists_supporting_unit_of_mem_frontier {K : Set Plane}
    (hcomp : IsCompact K) (hconv : Convex ℝ K) (hint : (interior K).Nonempty)
    {z : Plane} (hz : z ∈ frontier K) :
    ∃ u : Plane, ‖u‖ = 1 ∧ inner ℝ z u = supportFn K u := by
  have hzK : z ∈ K := by
    rw [frontier, hcomp.isClosed.closure_eq] at hz; exact hz.1
  have hzNotInt : z ∉ interior K := by
    rw [frontier] at hz; exact hz.2
  have hdisj : Disjoint (interior K) ({z} : Set Plane) :=
    Set.disjoint_singleton_right.mpr hzNotInt
  obtain ⟨φ, c, hlt, hge⟩ := geometric_hahn_banach_open hconv.interior isOpen_interior
    (convex_singleton z) hdisj
  let v : Plane := (InnerProductSpace.toDual ℝ Plane).symm φ
  have hφ_eq : ∀ x : Plane, φ x = inner ℝ v x := fun x => by
    have h1 := (InnerProductSpace.toDual ℝ Plane).apply_symm_apply φ
    have h2 := congrArg (fun f : StrongDual ℝ Plane => f x) h1
    rw [← h2]; simp [v]
  have hφ_eq' : ∀ x : Plane, φ x = inner ℝ x v := fun x => by
    rw [hφ_eq x, real_inner_comm]
  have hv_ne : v ≠ 0 := by
    intro hv0
    obtain ⟨p, hp⟩ := hint
    have h1 := hlt p hp
    have h2 := hge z (Set.mem_singleton z)
    rw [hφ_eq' p, hv0, inner_zero_right] at h1
    rw [hφ_eq' z, hv0, inner_zero_right] at h2
    linarith
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  let u : Plane := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by
    dsimp only [u]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_pos),
      inv_mul_cancel₀ hv_pos.ne']
  have hcl := closure_interior_eq_of_convex_closed hcomp.isClosed hconv hint
  have hle_K : ∀ x ∈ K, inner ℝ x v ≤ c := by
    intro x hx
    rw [← hcl] at hx
    have hclosed : IsClosed {y : Plane | inner ℝ y v ≤ c} :=
      isClosed_le (continuous_id.inner continuous_const) continuous_const
    exact closure_minimal (fun y hy => by change inner ℝ y v ≤ c; rw [← hφ_eq' y]; exact (hlt y hy).le) hclosed hx
  have hz_ge : c ≤ inner ℝ z v := by rw [← hφ_eq' z]; exact hge z (Set.mem_singleton z)
  have hz_eq : inner ℝ z v = c := le_antisymm (hle_K z hzK) hz_ge
  refine ⟨u, hu, ?_⟩
  refine le_antisymm (inner_le_supportFn hcomp u hzK) ?_
  obtain ⟨m, hmK, hm_eq, _⟩ := supportFn_attained hcomp ⟨z, hzK⟩ u
  rw [← hm_eq]
  dsimp only [u]
  rw [real_inner_smul_right, real_inner_smul_right]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hv_pos.le)
  rw [hz_eq]; exact hle_K m hmK

/-! ### Section 2: Part 1 — Constant-width sets: strict convexity, exposed boundary, and inradius -/

private lemma constantWidth_opposite_eq {K : Set Plane} {w : ℝ} (hcw : HasConstantWidth K w)
    {u x y : Plane} (hu : ‖u‖ = 1) (hxK : x ∈ K) (hyK : y ∈ K)
    (hx : inner ℝ x u = supportFn K u) (hy : inner ℝ y (-u) = supportFn K (-u)) :
    x - y = w • u := by
  obtain ⟨hw_pos, hcomp, hne, hwidth⟩ := hcw
  have hmax : maxWidth K = w := by
    obtain ⟨v, hv, hv_eq, _⟩ := maxWidth_attained hcomp hne
    rw [← hv_eq, hwidth v hv]
  have hnorm_le : ‖x - y‖ ≤ w := by
    rw [← hmax, ← dist_eq_norm]
    exact dist_le_maxWidth hcomp hne hxK hyK
  have hinner : inner ℝ (x - y) u = w := by
    rw [inner_sub_left, hx, ← hwidth u hu, widthIn]
    rw [inner_neg_right] at hy; linarith
  have hsq : ‖(x - y) - w • u‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hw_pos, hu, mul_one,
      real_inner_smul_right, hinner]
    nlinarith [norm_nonneg (x - y)]
  have hzero : ‖(x - y) - w • u‖ = 0 := by
    have hsq0 : ‖(x - y) - w • u‖ ^ 2 = 0 := le_antisymm hsq (sq_nonneg _)
    exact sq_eq_zero_iff.mp hsq0
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

private lemma constantWidth_part1 (S : Set Plane) (w : ℝ) (hcw : HasConstantWidth S w) :
    let K := convexHull ℝ S
    HasConstantWidth K w ∧
    Metric.diam K = w ∧
    IsStrictlyConvexBody K ∧
    (∀ u : Plane, ‖u‖ = 1 → ∃! x : Plane, x ∈ K ∧ inner ℝ x u = supportFn K u) ∧
    frontier K ⊆ S ∧
    (∃ c : Plane, Metric.closedBall c (w / 6) ⊆ K) := by
  intro K
  obtain ⟨hw_pos, hS_comp, hS_ne, hS_width⟩ := hcw
  have hK_comp : IsCompact K := isCompact_convexHull_plane hS_comp
  have hK_conv : Convex ℝ K := convex_convexHull ℝ S
  have hK_ne : K.Nonempty := hS_ne.mono (subset_convexHull ℝ S)
  have hK_cw : HasConstantWidth K w := by
    refine ⟨hw_pos, hK_comp, hK_ne, fun u hu => ?_⟩
    rw [widthIn_convexHull hS_comp hS_ne u]
    exact hS_width u hu
  have hK_min : minWidth K = w := by
    obtain ⟨u, hu, hu_eq, _⟩ := minWidth_attained hK_comp hK_ne
    rw [← hu_eq, hK_cw.2.2.2 u hu]
  have hK_max : maxWidth K = w := by
    obtain ⟨u, hu, hu_eq, _⟩ := maxWidth_attained hK_comp hK_ne
    rw [← hu_eq, hK_cw.2.2.2 u hu]
  have hK_diam : Metric.diam K = w := by
    rw [diam_eq_maxWidth hK_comp hK_ne, hK_max]
  have hK_ball : ∃ c : Plane, Metric.closedBall c (w / 6) ⊆ K := by
    obtain ⟨c, hc⟩ := exists_inscribed_ball_of_widths hK_comp hK_conv hK_ne (by rw [hK_min]; exact hw_pos)
    have hrad : (minWidth K) ^ 2 / (6 * maxWidth K) = w / 6 := by
      rw [hK_min, hK_max]; field_simp [hw_pos.ne']
    rw [hrad] at hc
    exact ⟨c, hc⟩
  have hK_int : (interior K).Nonempty := by
    obtain ⟨c, hc⟩ := hK_ball
    refine ⟨c, mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨w / 6, by positivity, ?_⟩)⟩
    exact Subset.trans Metric.ball_subset_closedBall hc
  have hK_uniq : ∀ u : Plane, ‖u‖ = 1 → ∃! x : Plane, x ∈ K ∧ inner ℝ x u = supportFn K u := by
    intro u hu
    obtain ⟨x, hxK, hx_eq, _⟩ := supportFn_attained hK_comp hK_ne u
    obtain ⟨y, hyK, hy_eq, _⟩ := supportFn_attained hK_comp hK_ne (-u)
    refine ⟨x, ⟨hxK, hx_eq⟩, ?_⟩
    rintro x' ⟨hx'K, hx'_eq⟩
    have h1 := constantWidth_opposite_eq hK_cw hu hx'K hyK hx'_eq hy_eq
    have h2 := constantWidth_opposite_eq hK_cw hu hxK hyK hx_eq hy_eq
    have : x' - y = x - y := h1.trans h2.symm
    exact sub_left_inj.mp this
  have hK_strict : IsStrictlyConvexBody K := by
    refine ⟨hK_comp, hK_conv, hK_int, fun a ha b hb hab t ht0 ht1 => ?_⟩
    by_contra hnot
    let m : Plane := (1 - t) • a + t • b
    have hmK : m ∈ K := hK_conv ha hb (by linarith) ht0.le (by ring)
    have hm_fr : m ∈ frontier K := by
      rw [frontier, hK_comp.isClosed.closure_eq]
      exact ⟨hmK, hnot⟩
    obtain ⟨u, hu, hm_eq⟩ := exists_supporting_unit_of_mem_frontier hK_comp hK_conv hK_int hm_fr
    have ha_le : inner ℝ a u ≤ supportFn K u := inner_le_supportFn hK_comp u ha
    have hb_le : inner ℝ b u ≤ supportFn K u := inner_le_supportFn hK_comp u hb
    have hm_comb : (1 - t) * inner ℝ a u + t * inner ℝ b u = supportFn K u := by
      rw [← hm_eq]
      dsimp only [m]
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have ha_eq : inner ℝ a u = supportFn K u := by nlinarith
    have hb_eq : inner ℝ b u = supportFn K u := by nlinarith
    obtain ⟨x0, _, hx0_uniq⟩ := hK_uniq u hu
    exact hab ((hx0_uniq a ⟨ha, ha_eq⟩).trans (hx0_uniq b ⟨hb, hb_eq⟩).symm)
  have hK_fr_sub : frontier K ⊆ S := by
    intro z hz
    have hzK : z ∈ K := by rw [frontier, hK_comp.isClosed.closure_eq] at hz; exact hz.1
    obtain ⟨u, hu, hz_eq⟩ := exists_supporting_unit_of_mem_frontier hK_comp hK_conv hK_int hz
    obtain ⟨xS, hxS, hxS_eq, _⟩ := supportFn_attained hS_comp hS_ne u
    rw [← supportFn_convexHull hS_comp hS_ne u] at hxS_eq
    obtain ⟨x0, _, hx0_uniq⟩ := hK_uniq u hu
    have hzx : z = xS :=
      (hx0_uniq z ⟨hzK, hz_eq⟩).trans (hx0_uniq xS ⟨subset_convexHull ℝ S hxS, hxS_eq⟩).symm
    rw [hzx]; exact hxS
  exact ⟨hK_cw, hK_diam, hK_strict, hK_uniq, hK_fr_sub, hK_ball⟩

/-! ### Section 3: Part 2 — Automatic convexity of simply connected constant-width shapes -/

private noncomputable def unitRay (t : ℝ) : Plane :=
  mkPlane (Real.cos (2 * Real.pi * t)) (Real.sin (2 * Real.pi * t))

private lemma unitRay_norm (t : ℝ) : ‖unitRay t‖ = 1 := by
  have hsq : ‖unitRay t‖ ^ 2 = 1 := by
    rw [plane_norm_sq]; simp only [unitRay, mkPlane_zero, mkPlane_one]
    exact Real.cos_sq_add_sin_sq _
  nlinarith [norm_nonneg (unitRay t)]

private lemma unitRay_continuous : Continuous unitRay := by
  have h1 : Continuous (fun t : ℝ => ![Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)]) := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact Real.continuous_cos.comp (continuous_const.mul continuous_id)
    · exact Real.continuous_sin.comp (continuous_const.mul continuous_id)
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp h1

private noncomputable def radialRadius (K : Set Plane) (p : Plane) (t : ℝ) : ℝ :=
  sSup {s : ℝ | 0 ≤ s ∧ p + s • unitRay t ∈ K}

private lemma radial_radius_props {K : Set Plane} (hcomp : IsCompact K) (hconv : Convex ℝ K)
    {p : Plane} (hp : p ∈ interior K) :
    Continuous (radialRadius K p) ∧
    (∀ t : ℝ, 0 < radialRadius K p t) ∧
    (∀ t : ℝ, p + radialRadius K p t • unitRay t ∈ frontier K) ∧
    radialRadius K p 1 = radialRadius K p 0 := by
  obtain ⟨r, hr_pos, hball_p⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  obtain ⟨R, hR_sub⟩ := hcomp.isBounded.subset_closedBall p
  have hne_set : ∀ t : ℝ, {s : ℝ | 0 ≤ s ∧ p + s • unitRay t ∈ K}.Nonempty := fun t =>
    ⟨r / 2, by positivity, hball_p (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by positivity), unitRay_norm, mul_one]; linarith)⟩
  have hbdd_set : ∀ t : ℝ, BddAbove {s : ℝ | 0 ≤ s ∧ p + s • unitRay t ∈ K} := fun t => by
    refine ⟨R, fun s hs => ?_⟩
    have hmem := hR_sub hs.2
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hs.1, unitRay_norm, mul_one] at hmem
    exact hmem
  have hρ_ge : ∀ t : ℝ, r / 2 ≤ radialRadius K p t := fun t =>
    le_csSup (hbdd_set t) ⟨by positivity, hball_p (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by positivity), unitRay_norm, mul_one]; linarith)⟩
  have hρ_pos : ∀ t : ℝ, 0 < radialRadius K p t := fun t => lt_of_lt_of_le (by positivity) (hρ_ge t)
  have hρ_mem : ∀ t : ℝ, p + radialRadius K p t • unitRay t ∈ K := by
    intro t
    have hcont_s : Continuous (fun s : ℝ => p + s • unitRay t) :=
      Continuous.add continuous_const (Continuous.smul continuous_id continuous_const)
    have hclosed : IsClosed {s : ℝ | 0 ≤ s ∧ p + s • unitRay t ∈ K} :=
      (isClosed_le continuous_const continuous_id).inter (hcomp.isClosed.preimage hcont_s)
    exact (hclosed.csSup_mem (hne_set t) (hbdd_set t)).2
  have hρ_fr : ∀ t : ℝ, p + radialRadius K p t • unitRay t ∈ frontier K := by
    intro t
    rw [frontier, hcomp.isClosed.closure_eq]
    refine ⟨hρ_mem t, fun hint => ?_⟩
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
    have hmem : p + (radialRadius K p t + δ / 2) • unitRay t ∈ K := by
      apply hδ_ball
      rw [Metric.mem_ball, dist_eq_norm]
      have hdiff : (p + (radialRadius K p t + δ / 2) • unitRay t) -
          (p + radialRadius K p t • unitRay t) = (δ / 2) • unitRay t := by module
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), unitRay_norm, mul_one]
      linarith
    have hle : radialRadius K p t + δ / 2 ≤ radialRadius K p t :=
      le_csSup (hbdd_set t) ⟨by linarith [hρ_pos t], hmem⟩
    linarith
  have hρ_10 : radialRadius K p 1 = radialRadius K p 0 := by
    unfold radialRadius
    have hu : unitRay 1 = unitRay 0 := by
      apply plane_ext <;> simp [unitRay, mkPlane_zero, mkPlane_one, Real.cos_two_pi, Real.sin_two_pi]
    rw [hu]
  have hρ_cont : Continuous (radialRadius K p) := by
    rw [continuous_iff_continuousAt]
    intro t
    rw [Metric.continuousAt_iff]
    intro ε hε
    set sUp : ℝ := radialRadius K p t + ε / 2
    have hsUp_nn : 0 ≤ sUp := by dsimp only [sUp]; linarith [hρ_pos t]
    have hUp_not : p + sUp • unitRay t ∉ K := by
      intro hmem
      have hle : sUp ≤ radialRadius K p t := le_csSup (hbdd_set t) ⟨hsUp_nn, hmem⟩
      dsimp only [sUp] at hle; linarith
    have hray_cont : ∀ s : ℝ, Continuous (fun x : ℝ => p + s • unitRay x) := fun s =>
      (continuous_const_add p).comp (unitRay_continuous.const_smul s)
    have hUp_open : IsOpen ((fun x : ℝ => p + sUp • unitRay x) ⁻¹' Kᶜ) :=
      hcomp.isClosed.isOpen_compl.preimage (hray_cont sUp)
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.isOpen_iff.mp hUp_open t hUp_not
    set sLo : ℝ := max (r / 4) (radialRadius K p t - ε / 2)
    have hsLo_lt : sLo < radialRadius K p t := max_lt (by linarith [hρ_ge t]) (by linarith)
    have hsLo_nn : 0 ≤ sLo := le_trans (by positivity) (le_max_left _ _)
    have hLo_int : p + sLo • unitRay t ∈ interior K := by
      set θ : ℝ := sLo / radialRadius K p t
      have hθ0 : 0 ≤ θ := div_nonneg hsLo_nn (hρ_pos t).le
      have hθ1 : θ < 1 := (div_lt_one (hρ_pos t)).mpr hsLo_lt
      have heq : (1 - θ) • p + θ • (p + radialRadius K p t • unitRay t) = p + sLo • unitRay t := by
        rw [smul_add, smul_smul, ← add_assoc, ← add_smul, sub_add_cancel, one_smul]
        congr 2; dsimp only [θ]; field_simp [(hρ_pos t).ne']
      rw [← heq]
      exact mem_interior_segment_of_mem_interior hconv hp (hρ_mem t) hθ0 hθ1
    have hLo_open : IsOpen ((fun x : ℝ => p + sLo • unitRay x) ⁻¹' interior K) :=
      isOpen_interior.preimage (hray_cont sLo)
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.isOpen_iff.mp hLo_open t hLo_int
    refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun x hx => ?_⟩
    have hx1 : x ∈ Metric.ball t δ₁ := Metric.ball_subset_ball (min_le_left _ _) hx
    have hx2 : x ∈ Metric.ball t δ₂ := Metric.ball_subset_ball (min_le_right _ _) hx
    have hlo : sLo ≤ radialRadius K p x := le_csSup (hbdd_set x) ⟨hsLo_nn, interior_subset (hδ₂ hx2)⟩
    have hup : radialRadius K p x ≤ sUp := by
      by_contra hgt; push Not at hgt
      have hsUp_in : p + sUp • unitRay x ∈ K := by
        set θ : ℝ := sUp / radialRadius K p x
        have hθ0 : 0 ≤ θ := div_nonneg hsUp_nn (hρ_pos x).le
        have hθ1 : θ ≤ 1 := (div_le_one (hρ_pos x)).mpr hgt.le
        have heq : (1 - θ) • p + θ • (p + radialRadius K p x • unitRay x) = p + sUp • unitRay x := by
          rw [smul_add, smul_smul, ← add_assoc, ← add_smul, sub_add_cancel, one_smul]
          congr 2; dsimp only [θ]; field_simp [(hρ_pos x).ne']
        rw [← heq]
        exact hconv (interior_subset hp) (hρ_mem x) (by linarith) hθ0 (by ring)
      exact hδ₁ hx1 hsUp_in
    rw [Real.dist_eq, abs_lt]
    have hge_lo : radialRadius K p t - ε / 2 ≤ sLo := le_max_right _ _
    dsimp only [sUp] at hup
    constructor <;> linarith
  exact ⟨hρ_cont, hρ_pos, hρ_fr, hρ_10⟩

private lemma simplyConnected_constantWidth_convex (S : Set Plane) (w : ℝ)
    (hcw : HasConstantWidth S w) (hsc : SimplyConnectedSpace S) :
    S = convexHull ℝ S ∧ IsStrictlyConvexBody S := by
  obtain ⟨hK_cw, _, hK_strict, _, hK_fr_sub, _⟩ := constantWidth_part1 S w hcw
  set K := convexHull ℝ S
  have hS_eq : S = K := by
    refine Subset.antisymm (subset_convexHull ℝ S) ?_
    by_contra hnot
    rw [Set.not_subset] at hnot
    rcases hnot with ⟨p, hpK, hpNotS⟩
    have hpInt : p ∈ interior K := by
      by_contra hnotInt
      have hpFr : p ∈ frontier K := by
        rw [frontier, hK_strict.1.isClosed.closure_eq]
        exact ⟨hpK, hnotInt⟩
      exact hpNotS (hK_fr_sub hpFr)
    -- Radial boundary loop γ : Path x₀ x₀ inside S
    obtain ⟨hρ_cont, hρ_pos, hρ_fr, hρ_10⟩ := radial_radius_props hK_strict.1 hK_strict.2.1 hpInt
    let x₀ : S := ⟨p + radialRadius K p 0 • unitRay 0, hK_fr_sub (hρ_fr 0)⟩
    let γ : Path x₀ x₀ :=
      { toFun := fun t => ⟨p + radialRadius K p t.1 • unitRay t.1, hK_fr_sub (hρ_fr t.1)⟩
        continuous_toFun := Continuous.subtype_mk
          (continuous_const.add ((hρ_cont.comp continuous_subtype_val).smul
            (unitRay_continuous.comp continuous_subtype_val))) _
        source' := rfl
        target' := Subtype.ext (by
          change p + radialRadius K p 1 • unitRay 1 = p + radialRadius K p 0 • unitRay 0
          have hu : unitRay 1 = unitRay 0 := by
            apply plane_ext <;> simp [unitRay, mkPlane_zero, mkPlane_one, Real.cos_two_pi, Real.sin_two_pi]
          rw [hρ_10, hu]) }
    -- Radial projection π : C(S, Circle)
    have hnorm_pos : ∀ x : S, 0 < ‖x.1 - p‖ := fun x =>
      norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hpNotS (h ▸ x.2))
    let π_complex : S → ℂ := fun x =>
      Complex.ofReal ((x.1 - p).ofLp 0 / ‖x.1 - p‖) +
        Complex.ofReal ((x.1 - p).ofLp 1 / ‖x.1 - p‖) * Complex.I
    have hπ_norm : ∀ x : S, ‖π_complex x‖ = 1 := by
      intro x
      have hpos := hnorm_pos x
      have hsq : ‖π_complex x‖ ^ 2 = 1 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        have hre : (π_complex x).re = (x.1 - p).ofLp 0 / ‖x.1 - p‖ := by simp [π_complex]
        have him : (π_complex x).im = (x.1 - p).ofLp 1 / ‖x.1 - p‖ := by simp [π_complex]
        rw [hre, him]
        have hnsq := plane_norm_sq (x.1 - p)
        field_simp [hpos.ne']
        nlinarith
      nlinarith [norm_nonneg (π_complex x)]
    have hπ_cont : Continuous π_complex := by
      have hsub : Continuous (fun x : S => x.1 - p) := Continuous.sub continuous_subtype_val continuous_const
      have h0 : Continuous (fun x : S => (x.1 - p).ofLp 0) :=
        ((continuous_apply 0).comp (EuclideanSpace.equiv (Fin 2) ℝ).continuous).comp hsub
      have h1 : Continuous (fun x : S => (x.1 - p).ofLp 1) :=
        ((continuous_apply 1).comp (EuclideanSpace.equiv (Fin 2) ℝ).continuous).comp hsub
      have hn : Continuous (fun x : S => ‖x.1 - p‖) := hsub.norm
      have hne0 : ∀ x : S, ‖x.1 - p‖ ≠ 0 := fun x => (hnorm_pos x).ne'
      exact Continuous.add
        (Complex.continuous_ofReal.comp (Continuous.div h0 hn hne0))
        (Continuous.mul (Complex.continuous_ofReal.comp (Continuous.div h1 hn hne0)) continuous_const)
    let π : C(S, Circle) :=
      ⟨fun x => ⟨π_complex x, mem_sphere_zero_iff_norm.mpr (hπ_norm x)⟩,
        hπ_cont.subtype_mk _⟩
    have hπ_γ : ∀ t : unitInterval, π (γ t) = Circle.exp (2 * Real.pi * t.1) := by
      intro t
      apply Subtype.ext
      rw [Circle.coe_exp, Complex.exp_mul_I]
      have hdiff : (γ t).1 - p = radialRadius K p t.1 • unitRay t.1 := by simp [γ]
      have hnorm : ‖(γ t).1 - p‖ = radialRadius K p t.1 := by
        rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (hρ_pos t.1), unitRay_norm, mul_one]
      apply Complex.ext
      · change (π_complex (γ t)).re =
          (Complex.cos ((2 * Real.pi * t.1 : ℝ) : ℂ) + Complex.sin ((2 * Real.pi * t.1 : ℝ) : ℂ) * Complex.I).re
        have hre : (π_complex (γ t)).re = ((γ t).1 - p).ofLp 0 / ‖(γ t).1 - p‖ := by simp [π_complex]
        rw [hre, hnorm, hdiff]
        simp only [PiLp.smul_apply, smul_eq_mul, unitRay, mkPlane_zero, Complex.add_re,
          Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, Complex.cos_ofReal_re,
          Complex.sin_ofReal_im, sub_zero]
        field_simp [(hρ_pos t.1).ne']; ring
      · change (π_complex (γ t)).im =
          (Complex.cos ((2 * Real.pi * t.1 : ℝ) : ℂ) + Complex.sin ((2 * Real.pi * t.1 : ℝ) : ℂ) * Complex.I).im
        have him : (π_complex (γ t)).im = ((γ t).1 - p).ofLp 1 / ‖(γ t).1 - p‖ := by simp [π_complex]
        rw [him, hnorm, hdiff]
        simp only [PiLp.smul_apply, smul_eq_mul, unitRay, mkPlane_one, Complex.add_im,
          Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, Complex.cos_ofReal_im,
          Complex.sin_ofReal_re, zero_add, add_zero]
        field_simp [(hρ_pos t.1).ne']
    have hπ_x0 : π x₀ = 1 := by
      have := hπ_γ 0
      simpa [γ, x₀, Circle.exp_zero] using this
    -- Simply connectedness gives a path homotopy F : γ ~ refl x₀
    have hhom : γ.Homotopic (Path.refl x₀) :=
      (simply_connected_iff_paths_homotopic'.mp hsc).2 γ (Path.refl x₀)
    obtain ⟨F⟩ := hhom
    let H : C(unitInterval × unitInterval, Circle) := π.comp F.toContinuousMap
    let f0 : C(unitInterval, ℝ) := ⟨fun t => 2 * Real.pi * t.1, continuous_const.mul continuous_subtype_val⟩
    have hH0 : ∀ t : unitInterval, H (0, t) = Circle.exp (f0 t) := fun t => by
      have hF0t : F (0, t) = γ t := F.map_zero_left t
      change π (F (0, t)) = Circle.exp (2 * Real.pi * t.1)
      rw [hF0t, hπ_γ t]
    let L : C(unitInterval × unitInterval, ℝ) := Circle.isCoveringMap_exp.liftHomotopy H f0 hH0
    have hL_lifts : ∀ s t : unitInterval, Circle.exp (L (s, t)) = H (s, t) := fun s t =>
      congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts H f0 hH0) (s, t)
    have hL_zero : ∀ t : unitInterval, L (0, t) = 2 * Real.pi * t.1 := fun t =>
      Circle.isCoveringMap_exp.liftHomotopy_zero H f0 hH0 t
    -- Edge 1: s ↦ L (s, 0) is constant = 0
    have hL_s0 : ∀ s : unitInterval, L (s, 0) = 0 := by
      have heq := Circle.isCoveringMap_exp.eq_of_comp_eq
        (g₁ := fun s : unitInterval => L (s, 0)) (g₂ := fun _ : unitInterval => (0 : ℝ))
        (L.continuous.comp (continuous_id.prodMk continuous_const)) continuous_const
        (by
          funext s
          change Circle.exp (L (s, 0)) = Circle.exp 0
          rw [hL_lifts s 0, Circle.exp_zero]
          have hFs0 : F (s, 0) = x₀ := (F.prop' s 0 (Or.inl rfl)).trans γ.source
          change π (F (s, 0)) = 1
          rw [hFs0, hπ_x0])
        0 (by rw [hL_zero 0]; simp)
      exact fun s => congrFun heq s
    -- Edge 2: s ↦ L (s, 1) is constant = 2π
    have hL_s1 : ∀ s : unitInterval, L (s, 1) = 2 * Real.pi := by
      have heq := Circle.isCoveringMap_exp.eq_of_comp_eq
        (g₁ := fun s : unitInterval => L (s, 1)) (g₂ := fun _ : unitInterval => 2 * Real.pi)
        (L.continuous.comp (continuous_id.prodMk continuous_const)) continuous_const
        (by
          funext s
          change Circle.exp (L (s, 1)) = Circle.exp (2 * Real.pi)
          rw [hL_lifts s 1, Circle.exp_two_pi]
          have hFs1 : F (s, 1) = x₀ := (F.prop' s 1 (Or.inr rfl)).trans γ.target
          change π (F (s, 1)) = 1
          rw [hFs1, hπ_x0])
        0 (by rw [hL_zero 1]; simp)
      exact fun s => congrFun heq s
    -- Edge 3: t ↦ L (1, t) is constant = L (1, 0) = 0
    have hL_1t : ∀ t : unitInterval, L (1, t) = 0 := by
      have heq := Circle.isCoveringMap_exp.eq_of_comp_eq
        (g₁ := fun t : unitInterval => L (1, t)) (g₂ := fun _ : unitInterval => (0 : ℝ))
        (L.continuous.comp (continuous_const.prodMk continuous_id)) continuous_const
        (by
          funext t
          change Circle.exp (L (1, t)) = Circle.exp 0
          rw [hL_lifts 1 t, Circle.exp_zero]
          have hF1t : F (1, t) = x₀ := F.map_one_left t
          change π (F (1, t)) = 1
          rw [hF1t, hπ_x0])
        0 (hL_s0 1)
      exact fun t => congrFun heq t
    have hcontra : (2 * Real.pi : ℝ) = 0 := (hL_s1 1).symm.trans (hL_1t 1)
    linarith [Real.pi_pos]
  exact ⟨hS_eq, hS_eq.symm ▸ hK_strict⟩

/-! ### Section 4: Part 3 — Two-tile contact lemma and uniform-area local finiteness -/

private lemma strictlyConvex_two_tile_contact {K₁ K₂ : Set Plane}
    (h1 : IsStrictlyConvexBody K₁) (h2 : IsStrictlyConvexBody K₂)
    (hdisj : Disjoint (interior K₁) (interior K₂)) :
    (K₁ ∩ K₂).Subsingleton := by
  obtain ⟨φ, c, hlt, hge⟩ := geometric_hahn_banach_open h1.2.1.interior isOpen_interior
    h2.2.1.interior hdisj
  have hcl1 := closure_interior_eq_of_convex_closed h1.1.isClosed h1.2.1 h1.2.2.1
  have hcl2 := closure_interior_eq_of_convex_closed h2.1.isClosed h2.2.1 h2.2.2.1
  have hle1 : ∀ x ∈ K₁, φ x ≤ c := fun x hx => by
    rw [← hcl1] at hx
    exact closure_minimal (fun y hy => (hlt y hy).le) (isClosed_le φ.continuous continuous_const) hx
  have hge2 : ∀ y ∈ K₂, c ≤ φ y := fun y hy => by
    rw [← hcl2] at hy
    exact closure_minimal hge (isClosed_le continuous_const φ.continuous) hy
  intro a ha b hb
  by_contra hab
  have ha_eq : φ a = c := le_antisymm (hle1 a ha.1) (hge2 a ha.2)
  have hb_eq : φ b = c := le_antisymm (hle1 b hb.1) (hge2 b hb.2)
  have hm_int : (1 - (1 / 2 : ℝ)) • a + (1 / 2 : ℝ) • b ∈ interior K₁ :=
    h1.2.2.2 a ha.1 b hb.1 hab (1 / 2) (by norm_num) (by norm_num)
  have hm_lt : φ ((1 - (1 / 2 : ℝ)) • a + (1 / 2 : ℝ) • b) < c := hlt _ hm_int
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ha_eq, hb_eq] at hm_lt
  linarith

private lemma strictlyConvex_widths_pos {K : Set Plane} (hK : IsStrictlyConvexBody K) :
    0 < minWidth K ∧ 0 < maxWidth K ∧ minWidth K ≤ maxWidth K := by
  obtain ⟨p, hp⟩ := hK.2.2.1
  obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  have hne : K.Nonempty := ⟨p, interior_subset hp⟩
  obtain ⟨u, hu, hu_eq, _⟩ := minWidth_attained hK.1 hne
  obtain ⟨_, _, _, hmax_le⟩ := maxWidth_attained hK.1 hne
  have hmin_pos : 0 < minWidth K := by
    rw [← hu_eq, widthIn]
    have hp1 : p + (r / 2) • u ∈ K := hball (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by positivity), hu, mul_one]; linarith)
    have hp2 : p + (r / 2) • (-u) ∈ K := hball (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by positivity), norm_neg, hu, mul_one]; linarith)
    have h1 := inner_le_supportFn hK.1 u hp1
    have h2 := inner_le_supportFn hK.1 (-u) hp2
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu] at h1
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_neg, hu,
      inner_neg_right] at h2
    linarith
  have hle : minWidth K ≤ maxWidth K := by rw [← hu_eq]; exact hmax_le u hu
  exact ⟨hmin_pos, lt_of_lt_of_le hmin_pos hle, hle⟩

private lemma strictlyConvex_local_finiteness (ι : Type) (K : ι → Set Plane) (ε ρ : ℝ)
    (hε : 0 < ε) (hρ : 0 < ρ)
    (hK : ∀ i, IsStrictlyConvexBody (K i))
    (hvol : ∀ i, ENNReal.ofReal ε ≤ volume (K i))
    (hround : ∀ i, ρ ≤ roundness (K i))
    (hdisj : Pairwise (fun i j => Disjoint (interior (K i)) (interior (K j))))
    (x₀ : Plane) (R : ℝ) (hR : 0 < R) :
    {i : ι | (K i ∩ Metric.closedBall x₀ R).Nonempty}.Finite := by
  set ρ' : ℝ := min ρ 1
  have hρ'_pos : 0 < ρ' := lt_min hρ one_pos
  have hρ'_le1 : ρ' ≤ 1 := min_le_right ρ 1
  have hround' : ∀ i, ρ' ≤ roundness (K i) := fun i => le_trans (min_le_left ρ 1) (hround i)
  set w₀ : ℝ := Real.sqrt (ε / Real.pi)
  have hw₀_pos : 0 < w₀ := Real.sqrt_pos.mpr (div_pos hε Real.pi_pos)
  set r₀ : ℝ := (ρ' ^ 2 / 6) * w₀
  have hr₀_pos : 0 < r₀ := by positivity
  set δ : ℝ := (ρ' ^ 2 / 6) * r₀
  have hδ_pos : 0 < δ := by positivity
  have hδ_le_r₀ : δ ≤ r₀ := by
    have : ρ' ^ 2 / 6 ≤ 1 := by nlinarith
    dsimp only [δ]; nlinarith
  -- Every tile K i intersecting closedBall x₀ R contains an open ball of radius δ
  -- inside interior (K i) ∩ closedBall x₀ (R + 2 * r₀)
  have hball_in : ∀ i : ι, (K i ∩ Metric.closedBall x₀ R).Nonempty →
      ∃ z : Plane, Metric.ball z δ ⊆ interior (K i) ∧
        Metric.ball z δ ⊆ Metric.closedBall x₀ (R + 2 * r₀) := by
    intro i ⟨q, hqK, hqB⟩
    have hKi := hK i
    obtain ⟨hmin_pos, hmax_pos, hle⟩ := strictlyConvex_widths_pos hKi
    have hne : (K i).Nonempty := ⟨q, hqK⟩
    -- Lower bound maxWidth (K i) ≥ w₀ from volume (K i) ≥ ε
    have hmax_ge : w₀ ≤ maxWidth (K i) := by
      have hsub : K i ⊆ Metric.closedBall q (maxWidth (K i)) := fun y hy => by
        rw [Metric.mem_closedBall]
        exact dist_le_maxWidth hKi.1 hne hy hqK
      have hv1 : ENNReal.ofReal ε ≤ volume (Metric.closedBall q (maxWidth (K i))) :=
        le_trans (hvol i) (measure_mono hsub)
      rw [volume_closedBall_plane q hmax_pos.le] at hv1
      have hreal : ε ≤ Real.pi * (maxWidth (K i)) ^ 2 :=
        (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hv1
      have hdiv : ε / Real.pi ≤ (maxWidth (K i)) ^ 2 := (div_le_iff₀ Real.pi_pos).mpr (by linarith)
      calc
        w₀ = Real.sqrt (ε / Real.pi) := rfl
        _ ≤ Real.sqrt ((maxWidth (K i)) ^ 2) := Real.sqrt_le_sqrt hdiv
        _ = maxWidth (K i) := Real.sqrt_sq hmax_pos.le
    -- Inscribed ball closedBall c r_in ⊆ K i with r_in ≥ (ρ'^2 / 6) * maxWidth (K i)
    obtain ⟨c, hc_ball⟩ := exists_inscribed_ball_of_widths hKi.1 hKi.2.1 hne hmin_pos
    set r_in : ℝ := (minWidth (K i)) ^ 2 / (6 * maxWidth (K i))
    have hmin_ge : ρ' * maxWidth (K i) ≤ minWidth (K i) :=
      (le_div_iff₀ hmax_pos).mp (hround' i)
    have hr_in_ge : (ρ' ^ 2 / 6) * maxWidth (K i) ≤ r_in := by
      dsimp only [r_in]
      rw [le_div_iff₀ (by positivity)]
      have hsq : (ρ' * maxWidth (K i)) ^ 2 ≤ (minWidth (K i)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hmin_ge 2
      nlinarith
    have hr_in_ge_r₀ : r₀ ≤ r_in :=
      le_trans (mul_le_mul_of_nonneg_left hmax_ge (by positivity)) hr_in_ge
    -- Homothety from q toward c with factor λ = min 1 (r₀ / maxWidth (K i))
    set lam : ℝ := min 1 (r₀ / maxWidth (K i))
    have hlam_pos : 0 < lam := lt_min one_pos (div_pos hr₀_pos hmax_pos)
    have hlam_le1 : lam ≤ 1 := min_le_left _ _
    have hlam_mul_max : lam * maxWidth (K i) ≤ r₀ := by
      have := min_le_right (1 : ℝ) (r₀ / maxWidth (K i))
      exact (le_div_iff₀ hmax_pos).mp this
    have hδ_le_lam_r : δ ≤ lam * r_in := by
      by_cases hcase : 1 ≤ r₀ / maxWidth (K i)
      · have hlam1 : lam = 1 := min_eq_left hcase
        rw [hlam1, one_mul]
        exact le_trans hδ_le_r₀ hr_in_ge_r₀
      · push Not at hcase
        have hlam2 : lam = r₀ / maxWidth (K i) := min_eq_right hcase.le
        rw [hlam2]
        calc
          δ = r₀ * (ρ' ^ 2 / 6) := by dsimp only [δ]; ring
          _ = (r₀ / maxWidth (K i)) * ((ρ' ^ 2 / 6) * maxWidth (K i)) := by
                field_simp [hmax_pos.ne']
          _ ≤ (r₀ / maxWidth (K i)) * r_in :=
                mul_le_mul_of_nonneg_left hr_in_ge (by positivity)
    let z : Plane := (1 - lam) • q + lam • c
    refine ⟨z, ?_, ?_⟩
    · have hsubK : Metric.ball z δ ⊆ K i := fun y hy => by
        rw [Metric.mem_ball, dist_eq_norm] at hy
        let w : Plane := c + lam⁻¹ • (y - z)
        have hw_ball : w ∈ Metric.closedBall c r_in := by
          rw [Metric.mem_closedBall, dist_eq_norm]
          have hdiff : w - c = lam⁻¹ • (y - z) := by simp [w]
          rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlam_pos)]
          calc
            lam⁻¹ * ‖y - z‖ ≤ lam⁻¹ * δ := mul_le_mul_of_nonneg_left hy.le (inv_nonneg.mpr hlam_pos.le)
            _ ≤ lam⁻¹ * (lam * r_in) := mul_le_mul_of_nonneg_left hδ_le_lam_r (inv_nonneg.mpr hlam_pos.le)
            _ = r_in := by field_simp [hlam_pos.ne']
        have hy_eq : y = (1 - lam) • q + lam • w := by
          dsimp only [w, z]
          rw [smul_add, smul_smul, mul_inv_cancel₀ hlam_pos.ne', one_smul]
          abel
        rw [hy_eq]
        exact hKi.2.1 hqK (hc_ball hw_ball) (by linarith) hlam_pos.le (by ring)
      exact interior_maximal hsubK Metric.isOpen_ball
    · intro y hy
      rw [Metric.mem_ball, dist_eq_norm] at hy
      rw [Metric.mem_closedBall, dist_eq_norm] at hqB ⊢
      have hcK : c ∈ K i := hc_ball (Metric.mem_closedBall_self (by positivity))
      have hcq : ‖c - q‖ ≤ maxWidth (K i) := by
        rw [← dist_eq_norm]; exact dist_le_maxWidth hKi.1 hne hcK hqK
      have hzq : ‖z - q‖ = lam * ‖c - q‖ := by
        have hdiff : z - q = lam • (c - q) := by dsimp only [z]; module
        rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos hlam_pos]
      have htri : ‖y - x₀‖ ≤ ‖y - z‖ + ‖z - q‖ + ‖q - x₀‖ := by
        have h1 : y - x₀ = (y - z) + (z - q) + (q - x₀) := by abel
        rw [h1]
        exact le_trans (norm_add_le _ _) (add_le_add (norm_add_le _ _) le_rfl)
      have hzq_le : ‖z - q‖ ≤ r₀ := by
        rw [hzq]
        exact le_trans (mul_le_mul_of_nonneg_left hcq hlam_pos.le) hlam_mul_max
      linarith
  -- Pack volumes of disjoint open balls of radius δ inside closedBall x₀ (R + 2 * r₀)
  let Sidx : Set ι := {i : ι | (K i ∩ Metric.closedBall x₀ R).Nonempty}
  by_contra hinf
  have hS_inf : Sidx.Infinite := hinf
  obtain ⟨N, hN⟩ := exists_nat_gt ((R + 2 * r₀) ^ 2 / δ ^ 2)
  obtain ⟨F, hF_sub, hF_card⟩ := hS_inf.exists_subset_card_eq N
  have hpair_disj : (F : Set ι).PairwiseDisjoint (fun i => interior (K i) ∩ Metric.closedBall x₀ (R + 2 * r₀)) :=
    fun i _ j _ hij => (hdisj hij).mono Set.inter_subset_left Set.inter_subset_left
  have hmeas : ∀ i ∈ F, MeasurableSet (interior (K i) ∩ Metric.closedBall x₀ (R + 2 * r₀)) :=
    fun _ _ => isOpen_interior.measurableSet.inter Metric.isClosed_closedBall.measurableSet
  have hsum_le : (∑ i ∈ F, volume (interior (K i) ∩ Metric.closedBall x₀ (R + 2 * r₀))) ≤
      volume (Metric.closedBall x₀ (R + 2 * r₀)) := by
    rw [← measure_biUnion_finset hpair_disj hmeas]
    exact measure_mono (Set.iUnion₂_subset fun _ _ => Set.inter_subset_right)
  have hterm_ge : ∀ i ∈ F, ENNReal.ofReal (Real.pi * δ ^ 2) ≤
      volume (interior (K i) ∩ Metric.closedBall x₀ (R + 2 * r₀)) := by
    intro i hi
    obtain ⟨z, hz1, hz2⟩ := hball_in i (hF_sub hi)
    rw [← volume_ball_plane z hδ_pos.le]
    exact measure_mono (Set.subset_inter hz1 hz2)
  have htot : (F.card : ENNReal) * ENNReal.ofReal (Real.pi * δ ^ 2) ≤
      ENNReal.ofReal (Real.pi * (R + 2 * r₀) ^ 2) := by
    calc
      (F.card : ENNReal) * ENNReal.ofReal (Real.pi * δ ^ 2)
          = ∑ _i ∈ F, ENNReal.ofReal (Real.pi * δ ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ F, volume (interior (K i) ∩ Metric.closedBall x₀ (R + 2 * r₀)) :=
            Finset.sum_le_sum hterm_ge
      _ ≤ volume (Metric.closedBall x₀ (R + 2 * r₀)) := hsum_le
      _ = ENNReal.ofReal (Real.pi * (R + 2 * r₀) ^ 2) :=
            volume_closedBall_plane x₀ (by positivity)
  rw [hF_card, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)] at htot
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp htot
  have hreal2 : (N : ℝ) * δ ^ 2 ≤ (R + 2 * r₀) ^ 2 := by nlinarith [Real.pi_pos]
  have hreal3 : (N : ℝ) ≤ (R + 2 * r₀) ^ 2 / δ ^ 2 := (le_div_iff₀ (sq_pos_of_pos hδ_pos)).mpr hreal2
  linarith

/-! ### Section 5: Parts 4 & 5a — Main impossibility theorems -/

private lemma frontier_infinite_of_strictlyConvex {K : Set Plane} (hK : IsStrictlyConvexBody K) :
    (frontier K).Infinite := by
  obtain ⟨p, hp⟩ := hK.2.2.1
  obtain ⟨_, hρ_pos, hρ_fr, _⟩ := radial_radius_props hK.1 hK.2.1 hp
  let g : ℝ → Plane := fun t => p + radialRadius K p t • unitRay t
  have hg_maps : Set.MapsTo g (Set.Icc (0 : ℝ) (1 / 2)) (frontier K) := fun t _ => hρ_fr t
  have hg_inj : Set.InjOn g (Set.Icc (0 : ℝ) (1 / 2)) := by
    intro t₁ ht₁ t₂ ht₂ heq
    have hdiff : radialRadius K p t₁ • unitRay t₁ = radialRadius K p t₂ • unitRay t₂ := add_left_cancel heq
    have hnorm := congrArg norm hdiff
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (hρ_pos t₁),
      abs_of_pos (hρ_pos t₂), unitRay_norm, unitRay_norm, mul_one, mul_one] at hnorm
    rw [hnorm] at hdiff
    have hu : unitRay t₁ = unitRay t₂ := smul_right_injective Plane (hρ_pos t₂).ne' hdiff
    have hcos : Real.cos (2 * Real.pi * t₁) = Real.cos (2 * Real.pi * t₂) := by
      have := congrArg (fun v : Plane => v.ofLp 0) hu
      simpa [unitRay, mkPlane_zero] using this
    have ht1_mem : 2 * Real.pi * t₁ ∈ Set.Icc (0 : ℝ) Real.pi :=
      ⟨by nlinarith [ht₁.1, Real.pi_pos], by nlinarith [ht₁.2, Real.pi_pos]⟩
    have ht2_mem : 2 * Real.pi * t₂ ∈ Set.Icc (0 : ℝ) Real.pi :=
      ⟨by nlinarith [ht₂.1, Real.pi_pos], by nlinarith [ht₂.2, Real.pi_pos]⟩
    have h2pi := Real.strictAntiOn_cos.injOn ht1_mem ht2_mem hcos
    exact mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) h2pi
  exact (Set.Icc_infinite (by norm_num : (0 : ℝ) < 1 / 2)).image hg_inj |>.mono
    (Set.image_subset_iff.mpr hg_maps)

private lemma no_tiling_strictlyConvex :
    ¬ ∃ (ι : Type) (K : ι → Set Plane) (ε ρ : ℝ),
      0 < ε ∧ 0 < ρ ∧
      (∀ i, IsStrictlyConvexBody (K i)) ∧
      (∀ i, ENNReal.ofReal ε ≤ volume (K i)) ∧
      (∀ i, ρ ≤ roundness (K i)) ∧
      (⋃ i, K i) = Set.univ ∧
      Pairwise (fun i j => Disjoint (interior (K i)) (interior (K j))) := by
  rintro ⟨ι, K, ε, ρ, hε, hρ, hK, hvol, hround, hcov, hdisj⟩
  have h0_mem : (0 : Plane) ∈ ⋃ i, K i := by rw [hcov]; trivial
  rcases Set.mem_iUnion.mp h0_mem with ⟨i₀, _⟩
  obtain ⟨R0, hR0⟩ := (hK i₀).1.isBounded.subset_closedBall (0 : Plane)
  set R : ℝ := max R0 0 + 1
  have hR_pos : 0 < R := by positivity
  have hKi₀_sub : K i₀ ⊆ Metric.closedBall (0 : Plane) (max R0 0) :=
    Subset.trans hR0 (Metric.closedBall_subset_closedBall (le_max_left R0 0))
  have hloc := strictlyConvex_local_finiteness ι K ε ρ hε hρ hK hvol hround hdisj 0 R hR_pos
  let J : Set ι := {j : ι | (K j ∩ Metric.closedBall (0 : Plane) R).Nonempty} \ {i₀}
  have hJ_fin : J.Finite := hloc.sdiff
  have hU_closed : IsClosed (⋃ j ∈ J, K j) :=
    hJ_fin.isClosed_biUnion fun j _ => (hK j).1.isClosed
  have hfr_sub : frontier (K i₀) ⊆ ⋃ j ∈ J, (K i₀ ∩ K j) := by
    intro p hp
    have hpK : p ∈ K i₀ := by rw [frontier, (hK i₀).1.isClosed.closure_eq] at hp; exact hp.1
    have hpNotInt : p ∉ interior (K i₀) := hp.2
    have hp_in_U : p ∈ ⋃ j ∈ J, K j := by
      rw [← hU_closed.closure_eq, Metric.mem_closure_iff]
      intro δ hδ
      set δ' : ℝ := min δ 1
      have hδ'_pos : 0 < δ' := lt_min hδ one_pos
      have hnot_ball : ¬ Metric.ball p δ' ⊆ K i₀ := fun hsub =>
        hpNotInt (mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨δ', hδ'_pos, hsub⟩))
      rw [Set.not_subset] at hnot_ball
      rcases hnot_ball with ⟨y, hy_ball, hy_not⟩
      have hy_cov : y ∈ ⋃ j, K j := by rw [hcov]; trivial
      rcases Set.mem_iUnion.mp hy_cov with ⟨j, hyj⟩
      have hji : j ≠ i₀ := fun h => hy_not (h ▸ hyj)
      have hy_R : y ∈ Metric.closedBall (0 : Plane) R := by
        rw [Metric.mem_closedBall, dist_zero_right]
        have hp_norm : ‖p‖ ≤ max R0 0 := by
          have := hKi₀_sub hpK; rwa [Metric.mem_closedBall, dist_zero_right] at this
        have hyp : ‖y - p‖ < 1 := by
          rw [Metric.mem_ball, dist_eq_norm] at hy_ball
          exact lt_of_lt_of_le hy_ball (min_le_right δ 1)
        have htri : ‖y‖ ≤ ‖y - p‖ + ‖p‖ := by
          have : y = (y - p) + p := by abel
          conv_lhs => rw [this]
          exact norm_add_le _ _
        dsimp only [R]; linarith
      refine ⟨y, Set.mem_biUnion ⟨⟨y, hyj, hy_R⟩, hji⟩ hyj, ?_⟩
      rw [dist_comm]
      exact lt_of_lt_of_le (Metric.mem_ball.mp hy_ball) (min_le_left δ 1)
    rcases Set.mem_iUnion₂.mp hp_in_U with ⟨j, hjJ, hpj⟩
    exact Set.mem_biUnion hjJ ⟨hpK, hpj⟩
  have hfr_fin : (frontier (K i₀)).Finite :=
    (hJ_fin.biUnion fun j hj =>
      (strictlyConvex_two_tile_contact (hK i₀) (hK j)
        (hdisj (Ne.symm (Set.mem_singleton_iff.not.mp hj.2)))).finite).subset hfr_sub
  exact frontier_infinite_of_strictlyConvex (hK i₀) hfr_fin

private lemma no_tiling_manholes :
    ¬ ∃ (ι : Type) (S : ι → Set Plane) (ε : ℝ),
      0 < ε ∧
      (∀ i, ∃ w : ℝ, HasConstantWidth (S i) w) ∧
      (∀ i, SimplyConnectedSpace (S i)) ∧
      (∀ i, ENNReal.ofReal ε ≤ volume (S i)) ∧
      (⋃ i, S i) = Set.univ ∧
      Pairwise (fun i j => Disjoint (interior (S i)) (interior (S j))) := by
  rintro ⟨ι, S, ε, hε, hcw, hsc, hvol, hcov, hdisj⟩
  apply no_tiling_strictlyConvex
  refine ⟨ι, S, ε, 1, hε, one_pos, ?_, hvol, ?_, hcov, hdisj⟩
  · intro i
    obtain ⟨w, hw⟩ := hcw i
    exact (simplyConnected_constantWidth_convex (S i) w hw (hsc i)).2
  · intro i
    obtain ⟨w, hw⟩ := hcw i
    have hmin : minWidth (S i) = w := by
      obtain ⟨u, hu, hu_eq, _⟩ := minWidth_attained hw.2.1 hw.2.2.1
      rw [← hu_eq, hw.2.2.2 u hu]
    have hmax : maxWidth (S i) = w := by
      obtain ⟨u, hu, hu_eq, _⟩ := maxWidth_attained hw.2.1 hw.2.2.1
      rw [← hu_eq, hw.2.2.2 u hu]
    rw [roundness, hmin, hmax, div_self hw.1.ne']

/-! ### Section 6: Part 5b — Regular hexagon tiling and exact roundness √3 / 2 -/

private lemma hexN1_norm : ‖hexN1‖ = 1 := by
  have hsq : ‖hexN1‖ ^ 2 = 1 := by
    rw [plane_norm_sq]; simp [hexN1, mkPlane_zero, mkPlane_one]
  nlinarith [norm_nonneg hexN1]

private lemma hexN2_norm : ‖hexN2‖ = 1 := by
  have hsq : ‖hexN2‖ ^ 2 = 1 := by
    rw [plane_norm_sq]; simp only [hexN2, mkPlane_zero, mkPlane_one]
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith
  nlinarith [norm_nonneg hexN2]

private lemma hexN3_norm : ‖hexN3‖ = 1 := by
  have hsq : ‖hexN3‖ ^ 2 = 1 := by
    rw [plane_norm_sq]; simp only [hexN3, mkPlane_zero, mkPlane_one]
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith
  nlinarith [norm_nonneg hexN3]

private lemma hexN3_eq : hexN3 = hexN2 - hexN1 := by
  apply plane_ext
  · simp [hexN1, hexN2, hexN3, mkPlane_zero]; ring
  · simp [hexN1, hexN2, hexN3, mkPlane_one]

private lemma hex_inner_12 : inner ℝ hexN1 hexN2 = 1 / 2 := by
  rw [plane_inner_eq]; simp [hexN1, hexN2, mkPlane_zero, mkPlane_one]

private lemma regHex_norm_le {x : Plane} (hx : x ∈ regHex) :
    ‖x‖ ≤ 2 / Real.sqrt 3 := by
  rcases hx with ⟨h1, h2, h3⟩
  set u1 : ℝ := inner ℝ x hexN1
  set u2 : ℝ := inner ℝ x hexN2
  set u3 : ℝ := inner ℝ x hexN3
  have hu_rel : u3 = u2 - u1 := by
    dsimp only [u1, u2, u3]; rw [hexN3_eq, inner_sub_right]
  have hu1_eq : u1 = u2 - u3 := by linarith
  have hx0 : x.ofLp 0 = u1 := by
    dsimp only [u1]; rw [plane_inner_eq]; simp [hexN1, mkPlane_zero, mkPlane_one]
  have hx1 : Real.sqrt 3 * x.ofLp 1 = u2 + u3 := by
    dsimp only [u2, u3]; rw [plane_inner_eq, plane_inner_eq]
    simp [hexN2, hexN3, mkPlane_zero, mkPlane_one]; ring
  have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h1sq : u1 ^ 2 ≤ 1 := by nlinarith [abs_le.mp h1]
  have h2sq : u2 ^ 2 ≤ 1 := by nlinarith [abs_le.mp h2]
  have h3sq' : u3 ^ 2 ≤ 1 := by nlinarith [abs_le.mp h3]
  have hq : u2 ^ 2 - u2 * u3 + u3 ^ 2 ≤ 1 := by
    by_cases hprod : 0 ≤ u2 * u3
    · have habs : u2 * u3 = |u2| * |u3| := by rw [← abs_mul, abs_of_nonneg hprod]
      rcases le_total |u2| |u3| with hle | hle <;>
        nlinarith [sq_abs u2, sq_abs u3, abs_nonneg u2, abs_nonneg u3]
    · push Not at hprod
      have : (u2 - u3) ^ 2 = u1 ^ 2 := by rw [hu1_eq]
      nlinarith
  have hnorm3 : 3 * ‖x‖ ^ 2 ≤ 4 := by
    rw [plane_norm_sq, hx0]
    have hx1sq : 3 * (x.ofLp 1) ^ 2 = (u2 + u3) ^ 2 := by
      calc
        3 * (x.ofLp 1) ^ 2 = (Real.sqrt 3 * x.ofLp 1) ^ 2 := by rw [mul_pow, h3sq]
        _ = (u2 + u3) ^ 2 := by rw [hx1]
    rw [hu1_eq]
    nlinarith [hq, hx1sq]
  have hsq : ‖x‖ ^ 2 ≤ (2 / Real.sqrt 3) ^ 2 := by
    rw [div_pow, h3sq]; linarith
  nlinarith [norm_nonneg x, div_nonneg (by norm_num : (0 : ℝ) ≤ 2) h3pos.le]

private lemma closedBall_one_subset_regHex : Metric.closedBall (0 : Plane) 1 ⊆ regHex := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  refine ⟨?_, ?_, ?_⟩
  · exact le_trans (abs_real_inner_le_norm x hexN1) (by rw [hexN1_norm, mul_one]; exact hx)
  · exact le_trans (abs_real_inner_le_norm x hexN2) (by rw [hexN2_norm, mul_one]; exact hx)
  · exact le_trans (abs_real_inner_le_norm x hexN3) (by rw [hexN3_norm, mul_one]; exact hx)

private lemma regHex_convex : Convex ℝ regHex := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_, ?_, ?_⟩
  · rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    calc
      |a * inner ℝ x hexN1 + b * inner ℝ y hexN1|
          ≤ |a * inner ℝ x hexN1| + |b * inner ℝ y hexN1| := abs_add_le _ _
      _ = a * |inner ℝ x hexN1| + b * |inner ℝ y hexN1| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hx.1 ha)
            (mul_le_mul_of_nonneg_left hy.1 hb)
      _ = 1 := by linarith
  · rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    calc
      |a * inner ℝ x hexN2 + b * inner ℝ y hexN2|
          ≤ |a * inner ℝ x hexN2| + |b * inner ℝ y hexN2| := abs_add_le _ _
      _ = a * |inner ℝ x hexN2| + b * |inner ℝ y hexN2| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hx.2.1 ha)
            (mul_le_mul_of_nonneg_left hy.2.1 hb)
      _ = 1 := by linarith
  · rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    calc
      |a * inner ℝ x hexN3 + b * inner ℝ y hexN3|
          ≤ |a * inner ℝ x hexN3| + |b * inner ℝ y hexN3| := abs_add_le _ _
      _ = a * |inner ℝ x hexN3| + b * |inner ℝ y hexN3| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hx.2.2 ha)
            (mul_le_mul_of_nonneg_left hy.2.2 hb)
      _ = 1 := by linarith

private lemma regHex_compact : IsCompact regHex := by
  have hclosed : IsClosed regHex := by
    have h1 : IsClosed {x : Plane | |inner ℝ x hexN1| ≤ 1} :=
      isClosed_le (continuous_abs.comp (continuous_id.inner continuous_const)) continuous_const
    have h2 : IsClosed {x : Plane | |inner ℝ x hexN2| ≤ 1} :=
      isClosed_le (continuous_abs.comp (continuous_id.inner continuous_const)) continuous_const
    have h3 : IsClosed {x : Plane | |inner ℝ x hexN3| ≤ 1} :=
      isClosed_le (continuous_abs.comp (continuous_id.inner continuous_const)) continuous_const
    exact h1.inter (h2.inter h3)
  have hsub : regHex ⊆ Metric.closedBall (0 : Plane) (2 / Real.sqrt 3) := fun x hx => by
    rw [Metric.mem_closedBall, dist_zero_right]; exact regHex_norm_le hx
  exact (isCompact_closedBall (0 : Plane) (2 / Real.sqrt 3)).of_isClosed_subset hclosed hsub

private lemma regHex_simplyConnected : SimplyConnectedSpace regHex := by
  rw [simply_connected_iff_paths_homotopic']
  refine ⟨?_, ?_⟩
  · have hne : regHex.Nonempty := ⟨0, closedBall_one_subset_regHex (Metric.mem_closedBall_self zero_le_one)⟩
    have hpc : IsPathConnected regHex := regHex_convex.isPathConnected hne
    exact isPathConnected_iff_pathConnectedSpace.mp hpc
  · intro x y p₁ p₂
    refine ⟨{
      toFun := fun st =>
        ⟨(1 - st.1.1) • (p₁ st.2).1 + st.1.1 • (p₂ st.2).1,
          regHex_convex (p₁ st.2).2 (p₂ st.2).2 (sub_nonneg.mpr st.1.2.2) st.1.2.1 (by ring)⟩
      continuous_toFun := Continuous.subtype_mk
        (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
            (continuous_subtype_val.comp (p₁.continuous.comp continuous_snd))).add
          ((continuous_subtype_val.comp continuous_fst).smul
            (continuous_subtype_val.comp (p₂.continuous.comp continuous_snd)))) _
      map_zero_left := fun t => Subtype.ext (by simp)
      map_one_left := fun t => Subtype.ext (by simp)
      prop' := fun s t ht => by
        rcases ht with rfl | rfl
        · apply Subtype.ext
          change (1 - s.1) • (p₁ 0).1 + s.1 • (p₂ 0).1 = (p₁ 0).1
          rw [p₁.source, p₂.source]; module
        · apply Subtype.ext
          change (1 - s.1) • (p₁ 1).1 + s.1 • (p₂ 1).1 = (p₁ 1).1
          rw [p₁.target, p₂.target]; module }⟩

private lemma regHex_volume_ge_one : ENNReal.ofReal 1 ≤ volume regHex := by
  calc
    ENNReal.ofReal 1 ≤ ENNReal.ofReal (Real.pi * 1 ^ 2) :=
      ENNReal.ofReal_le_ofReal (by linarith [Real.pi_gt_three])
    _ = volume (Metric.closedBall (0 : Plane) 1) := (volume_closedBall_plane 0 zero_le_one).symm
    _ ≤ volume regHex := measure_mono closedBall_one_subset_regHex

private lemma regHex_widths :
    minWidth regHex = 2 ∧ maxWidth regHex = 4 / Real.sqrt 3 ∧
      roundness regHex = Real.sqrt 3 / 2 := by
  have hne : regHex.Nonempty := ⟨0, closedBall_one_subset_regHex (Metric.mem_closedBall_self zero_le_one)⟩
  have h3pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  -- minWidth regHex = 2
  have hmin : minWidth regHex = 2 := by
    obtain ⟨u, hu, hu_eq, hmin_le⟩ := minWidth_attained regHex_compact hne
    refine le_antisymm ?_ ?_
    · calc
        minWidth regHex ≤ widthIn regHex hexN1 := hmin_le hexN1 hexN1_norm
        _ ≤ 2 := by
            unfold widthIn
            obtain ⟨x, hx, hx_eq, _⟩ := supportFn_attained regHex_compact hne hexN1
            obtain ⟨y, hy, hy_eq, _⟩ := supportFn_attained regHex_compact hne (-hexN1)
            rw [← hx_eq, ← hy_eq, inner_neg_right]
            linarith [(abs_le.mp hx.1).2, (abs_le.mp hy.1).1]
    · rw [← hu_eq, widthIn]
      have hu_mem : u ∈ regHex := closedBall_one_subset_regHex (by
        rw [Metric.mem_closedBall, dist_zero_right, hu])
      have hnu_mem : -u ∈ regHex := closedBall_one_subset_regHex (by
        rw [Metric.mem_closedBall, dist_zero_right, norm_neg, hu])
      have h1 := inner_le_supportFn regHex_compact u hu_mem
      have h2 := inner_le_supportFn regHex_compact (-u) hnu_mem
      rw [real_inner_self_eq_norm_sq, hu] at h1
      rw [real_inner_self_eq_norm_sq, norm_neg, hu] at h2
      linarith
  -- maxWidth regHex = 4 / √3
  have hmax : maxWidth regHex = 4 / Real.sqrt 3 := by
    obtain ⟨u, hu, hu_eq, hmax_le⟩ := maxWidth_attained regHex_compact hne
    refine le_antisymm ?_ ?_
    · rw [← hu_eq, widthIn]
      obtain ⟨x, hx, hx_eq, _⟩ := supportFn_attained regHex_compact hne u
      obtain ⟨y, hy, hy_eq, _⟩ := supportFn_attained regHex_compact hne (-u)
      rw [← hx_eq, ← hy_eq]
      have h1 : inner ℝ x u ≤ 2 / Real.sqrt 3 :=
        le_trans (real_inner_le_norm x u) (by rw [hu, mul_one]; exact regHex_norm_le hx)
      have h2 : inner ℝ y (-u) ≤ 2 / Real.sqrt 3 :=
        le_trans (real_inner_le_norm y (-u)) (by rw [norm_neg, hu, mul_one]; exact regHex_norm_le hy)
      have h4 : 2 / Real.sqrt 3 + 2 / Real.sqrt 3 = 4 / Real.sqrt 3 := by ring
      linarith
    · let e2 : Plane := mkPlane 0 1
      have he2 : ‖e2‖ = 1 := by
        have hsq : ‖e2‖ ^ 2 = 1 := by rw [plane_norm_sq]; simp [e2, mkPlane_zero, mkPlane_one]
        nlinarith [norm_nonneg e2]
      let vtop : Plane := mkPlane 0 (2 / Real.sqrt 3)
      have hvtop_mem : vtop ∈ regHex := by
        refine ⟨?_, ?_, ?_⟩
        · rw [plane_inner_eq]; simp [vtop, hexN1, mkPlane_zero, mkPlane_one]
        · rw [plane_inner_eq]; simp only [vtop, hexN2, mkPlane_zero, mkPlane_one, zero_mul, zero_add]
          have : 2 / Real.sqrt 3 * (Real.sqrt 3 / 2) = 1 := by field_simp [h3pos.ne']
          rw [this, abs_one]
        · rw [plane_inner_eq]; simp only [vtop, hexN3, mkPlane_zero, mkPlane_one, zero_mul, zero_add]
          have : 2 / Real.sqrt 3 * (Real.sqrt 3 / 2) = 1 := by field_simp [h3pos.ne']
          rw [this, abs_one]
      have hvbot_mem : -vtop ∈ regHex := by
        refine ⟨?_, ?_, ?_⟩ <;>
        · rw [inner_neg_left, abs_neg]
          first | exact hvtop_mem.1 | exact hvtop_mem.2.1 | exact hvtop_mem.2.2
      have h1 := inner_le_supportFn regHex_compact e2 hvtop_mem
      have h2 := inner_le_supportFn regHex_compact (-e2) hvbot_mem
      have hi1 : inner ℝ vtop e2 = 2 / Real.sqrt 3 := by
        rw [plane_inner_eq]; simp [vtop, e2, mkPlane_zero, mkPlane_one]
      have hi2 : inner ℝ (-vtop) (-e2) = 2 / Real.sqrt 3 := by
        rw [inner_neg_left, inner_neg_right, neg_neg, hi1]
      have hw_ge : 4 / Real.sqrt 3 ≤ widthIn regHex e2 := by
        unfold widthIn
        have h4 : 2 / Real.sqrt 3 + 2 / Real.sqrt 3 = 4 / Real.sqrt 3 := by ring
        linarith
      exact le_trans hw_ge (hmax_le e2 he2)
  have hround : roundness regHex = Real.sqrt 3 / 2 := by
    rw [roundness, hmin, hmax]
    field_simp [h3pos.ne']
    ring
  exact ⟨hmin, hmax, hround⟩

private lemma hexCenter_norm_sq (z : ℤ × ℤ) :
    ‖hexCenter z‖ ^ 2 = 4 * ((z.1 : ℝ) ^ 2 + (z.1 : ℝ) * (z.2 : ℝ) + (z.2 : ℝ) ^ 2) := by
  unfold hexCenter
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    hexN1_norm, hexN2_norm, mul_one, mul_one, sq_abs, sq_abs,
    real_inner_smul_left, real_inner_smul_right, hex_inner_12]
  ring

private lemma hexCenter_sub (z₁ z₂ : ℤ × ℤ) :
    hexCenter z₁ - hexCenter z₂ = hexCenter (z₁.1 - z₂.1, z₁.2 - z₂.2) := by
  unfold hexCenter
  push_cast
  module

private lemma hex_voronoi_strict {x : Plane} (hx : x ∈ interior regHex) {a b : ℤ}
    (hab : (a, b) ≠ (0, 0)) :
    ‖x‖ ^ 2 < ‖x - hexCenter (a, b)‖ ^ 2 := by
  -- Strict interior inequalities |inner x hexN_k| < 1
  obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  have hlt : ∀ n : Plane, ‖n‖ = 1 → (∀ y ∈ regHex, |inner ℝ y n| ≤ 1) → |inner ℝ x n| < 1 := by
    intro n hn hbd
    have hp : x + (r / 2) • n ∈ regHex := hball (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by positivity), hn, mul_one]; linarith)
    have hm : x - (r / 2) • n ∈ regHex := hball (by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by positivity), hn, mul_one]; linarith)
    have h1 := (abs_le.mp (hbd _ hp)).2
    have h2 := (abs_le.mp (hbd _ hm)).1
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn] at h1
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn] at h2
    rw [abs_lt]
    constructor <;> linarith
  have hu1 : |inner ℝ x hexN1| < 1 := hlt hexN1 hexN1_norm (fun y hy => hy.1)
  have hu2 : |inner ℝ x hexN2| < 1 := hlt hexN2 hexN2_norm (fun y hy => hy.2.1)
  have hu3 : |inner ℝ x hexN3| < 1 := hlt hexN3 hexN3_norm (fun y hy => hy.2.2)
  set u1 : ℝ := inner ℝ x hexN1
  set u2 : ℝ := inner ℝ x hexN2
  have hu3_eq : inner ℝ x hexN3 = u2 - u1 := by rw [hexN3_eq, inner_sub_right]
  rw [hu3_eq] at hu3
  -- Reduce to 2 * inner x (hexCenter (a, b)) < ‖hexCenter (a, b)‖^2
  rw [norm_sub_sq_real, hexCenter_norm_sq]
  have hinner : inner ℝ x (hexCenter (a, b)) = 2 * ((a : ℝ) * u1 + (b : ℝ) * u2) := by
    unfold hexCenter
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    ring
  rw [hinner]
  -- Need: (a : ℝ) * u1 + (b : ℝ) * u2 < (a : ℝ)^2 + (a : ℝ)*(b : ℝ) + (b : ℝ)^2
  suffices h : (a : ℝ) * u1 + (b : ℝ) * u2 < (a : ℝ) ^ 2 + (a : ℝ) * (b : ℝ) + (b : ℝ) ^ 2 by linarith
  have hkey : ∀ (p q : ℤ) (v1 v2 : ℝ), (p, q) ≠ (0, 0) → 0 ≤ p →
      |v1| < 1 → |v2| < 1 → |v2 - v1| < 1 →
      (p : ℝ) * v1 + (q : ℝ) * v2 < (p : ℝ) ^ 2 + (p : ℝ) * (q : ℝ) + (q : ℝ) ^ 2 := by
    intro p q v1 v2 hpq hp hv1 hv2 hv3
    have hv1' := abs_lt.mp hv1
    have hv2' := abs_lt.mp hv2
    have hv3' := abs_lt.mp hv3
    by_cases hq : 0 ≤ q
    · have hp_r : (0 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      have hq_r : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      have h1_lt : (p : ℝ) * v1 + (q : ℝ) * v2 < (p : ℝ) + (q : ℝ) := by
        by_cases hp0 : p = 0
        · subst hp0
          have hq_pos : (0 : ℝ) < (q : ℝ) := by
            have : q ≠ 0 := fun h => hpq (Prod.ext rfl h)
            exact_mod_cast (by omega : (0 : ℤ) < q)
          nlinarith
        · have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < p)
          nlinarith
      have hp2 : p ≤ p ^ 2 := by by_cases h0 : p = 0 <;> nlinarith
      have hq2 : q ≤ q ^ 2 := by by_cases h0 : q = 0 <;> nlinarith
      have hge : (p : ℤ) + q ≤ p ^ 2 + p * q + q ^ 2 := by nlinarith
      have hge_r : (p : ℝ) + (q : ℝ) ≤ (p : ℝ) ^ 2 + (p : ℝ) * (q : ℝ) + (q : ℝ) ^ 2 := by
        exact_mod_cast hge
      linarith
    · push Not at hq
      set c : ℤ := -q
      have hc_pos : 0 < c := by omega
      have hc_r : (0 : ℝ) < (c : ℝ) := Int.cast_pos.mpr hc_pos
      have hq_eq : (q : ℝ) = -(c : ℝ) := by dsimp only [c]; push_cast; ring
      rw [hq_eq]
      by_cases hpc : c ≤ p
      · have hdiff_nn : (0 : ℝ) ≤ (p : ℝ) - (c : ℝ) := by exact_mod_cast (by omega : 0 ≤ p - c)
        have hlt1 : (p : ℝ) * v1 + -(c : ℝ) * v2 < (p : ℝ) := by
          have : (p : ℝ) * v1 + -(c : ℝ) * v2 = ((p : ℝ) - (c : ℝ)) * v1 - (c : ℝ) * (v2 - v1) := by ring
          rw [this]; nlinarith
        have hge : p ≤ p ^ 2 + p * (-c) + (-c) ^ 2 := by
          have h1' : p - c ≤ (p - c) ^ 2 := by by_cases h0 : p = c <;> nlinarith
          have h2' : c ≤ p * c := by nlinarith
          nlinarith
        have hge_r : (p : ℝ) ≤ (p : ℝ) ^ 2 + (p : ℝ) * -(c : ℝ) + (-(c : ℝ)) ^ 2 := by
          exact_mod_cast hge
        linarith
      · push Not at hpc
        have hdiff_pos : (0 : ℝ) < (c : ℝ) - (p : ℝ) := by exact_mod_cast (by omega : 0 < c - p)
        have hp_r : (0 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
        have hlt1 : (p : ℝ) * v1 + -(c : ℝ) * v2 < (c : ℝ) := by
          have : (p : ℝ) * v1 + -(c : ℝ) * v2 = (p : ℝ) * (v1 - v2) - ((c : ℝ) - (p : ℝ)) * v2 := by ring
          rw [this]; nlinarith
        have hge : c ≤ p ^ 2 + p * (-c) + (-c) ^ 2 := by
          have h1' : c - p ≤ (c - p) ^ 2 := by nlinarith
          have h2' : p ≤ p * c := by nlinarith
          nlinarith
        have hge_r : (c : ℝ) ≤ (p : ℝ) ^ 2 + (p : ℝ) * -(c : ℝ) + (-(c : ℝ)) ^ 2 := by
          exact_mod_cast hge
        linarith
  by_cases ha : 0 ≤ a
  · exact hkey a b u1 u2 hab ha hu1 hu2 hu3
  · push Not at ha
    have hneg := hkey (-a) (-b) (-u1) (-u2)
      (by intro h; apply hab
          exact Prod.ext (by have := congrArg Prod.fst h; omega) (by have := congrArg Prod.snd h; omega))
      (by omega) (by rw [abs_neg]; exact hu1) (by rw [abs_neg]; exact hu2)
      (by
        have h3eq : -u2 - -u1 = -(u2 - u1) := by ring
        rw [h3eq, abs_neg]; exact hu3)
    push_cast at hneg
    linarith

private lemma hexTile_cover : (⋃ z : ℤ × ℤ, hexTile z) = Set.univ := by
  ext x
  simp only [Set.mem_univ, iff_true, Set.mem_iUnion]
  -- Only finitely many lattice points z satisfy ‖x - hexCenter z‖ ≤ ‖x‖
  let N : ℤ := 2 * Int.ceil ‖x‖ + 2
  have hN_pos : 0 < N := by
    have : (0 : ℤ) ≤ Int.ceil ‖x‖ := Int.ceil_nonneg (norm_nonneg x)
    omega
  let B : Finset (ℤ × ℤ) := (Finset.Icc (-N) N) ×ˢ (Finset.Icc (-N) N)
  have h0B : (0, 0) ∈ B := by
    simp only [B, Finset.mem_product, Finset.mem_Icc]
    omega
  obtain ⟨z₀, hz₀B, hz₀_min⟩ := B.exists_min_image (fun z => ‖x - hexCenter z‖ ^ 2) ⟨(0, 0), h0B⟩
  -- In fact z₀ minimizes ‖x - hexCenter z‖^2 over ALL z : ℤ × ℤ
  have hglobal : ∀ z : ℤ × ℤ, ‖x - hexCenter z₀‖ ^ 2 ≤ ‖x - hexCenter z‖ ^ 2 := by
    intro z
    by_cases hzB : z ∈ B
    · exact hz₀_min z hzB
    · have h0_le : ‖x - hexCenter z₀‖ ^ 2 ≤ ‖x‖ ^ 2 := by
        have h := hz₀_min (0, 0) h0B
        have hhc0 : hexCenter (0, 0) = 0 := by unfold hexCenter; simp
        rwa [hhc0, sub_zero] at h
      have hbig : 2 * ‖x‖ < ‖hexCenter z‖ := by
        have hnot : ¬ (|z.1| ≤ N ∧ |z.2| ≤ N) := by
          intro ⟨h1, h2⟩
          apply hzB
          simp only [B, Finset.mem_product, Finset.mem_Icc]
          exact ⟨abs_le.mp h1, abs_le.mp h2⟩
        have hN_gt : 2 * ‖x‖ < (N : ℝ) := by
          dsimp only [N]; push_cast
          linarith [Int.le_ceil ‖x‖]
        have hsq_big : (N : ℝ) ^ 2 < 3 * ((z.1 : ℝ) ^ 2) ∨ (N : ℝ) ^ 2 < 3 * ((z.2 : ℝ) ^ 2) := by
          by_cases h1 : N < |z.1|
          · left
            have h1r : (N : ℝ) < |(z.1 : ℝ)| := by exact_mod_cast h1
            have hN_nn : (0 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_pos.le
            have : (N : ℝ) ^ 2 < (z.1 : ℝ) ^ 2 := by nlinarith [sq_abs (z.1 : ℝ)]
            nlinarith
          · right
            have h2 : N < |z.2| := by
              by_contra h2'; push Not at h1 h2'; exact hnot ⟨h1, h2'⟩
            have h2r : (N : ℝ) < |(z.2 : ℝ)| := by exact_mod_cast h2
            have hN_nn : (0 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_pos.le
            have : (N : ℝ) ^ 2 < (z.2 : ℝ) ^ 2 := by nlinarith [sq_abs (z.2 : ℝ)]
            nlinarith
        have hnorm_sq : (N : ℝ) ^ 2 < ‖hexCenter z‖ ^ 2 := by
          rw [hexCenter_norm_sq]
          have h1 : 4 * ((z.1 : ℝ) ^ 2 + (z.1 : ℝ) * (z.2 : ℝ) + (z.2 : ℝ) ^ 2) =
              ((z.1 : ℝ) + 2 * (z.2 : ℝ)) ^ 2 + 3 * (z.1 : ℝ) ^ 2 := by ring
          have h2 : 4 * ((z.1 : ℝ) ^ 2 + (z.1 : ℝ) * (z.2 : ℝ) + (z.2 : ℝ) ^ 2) =
              (2 * (z.1 : ℝ) + (z.2 : ℝ)) ^ 2 + 3 * (z.2 : ℝ) ^ 2 := by ring
          rcases hsq_big with hlt | hlt
          · nlinarith [sq_nonneg ((z.1 : ℝ) + 2 * (z.2 : ℝ))]
          · nlinarith [sq_nonneg (2 * (z.1 : ℝ) + (z.2 : ℝ))]
        have hN_nn : (0 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_pos.le
        have hlt_N : (N : ℝ) < ‖hexCenter z‖ := by nlinarith [norm_nonneg (hexCenter z)]
        linarith
      have htri : ‖hexCenter z‖ - ‖x‖ ≤ ‖x - hexCenter z‖ := by
        rw [norm_sub_rev]
        exact norm_sub_norm_le _ _
      have hlt : ‖x‖ < ‖x - hexCenter z‖ := by linarith
      have hsq : ‖x‖ ^ 2 ≤ ‖x - hexCenter z‖ ^ 2 := by nlinarith [norm_nonneg x]
      exact le_trans h0_le hsq
  -- Apply optimality against the 6 neighbors z₀ ± (1,0), z₀ ± (0,1), z₀ ± (-1,1)
  let y : Plane := x - hexCenter z₀
  have hstep : ∀ d : ℤ × ℤ, ‖hexCenter d‖ ^ 2 = 4 →
      2 * inner ℝ y (hexCenter d) ≤ 4 := by
    intro d hd
    have hopt : ‖y‖ ^ 2 ≤ ‖y - hexCenter d‖ ^ 2 := by
      have hshift : x - hexCenter (z₀.1 + d.1, z₀.2 + d.2) = y - hexCenter d := by
        dsimp only [y]
        have : hexCenter (z₀.1 + d.1, z₀.2 + d.2) = hexCenter z₀ + hexCenter d := by
          unfold hexCenter; push_cast; module
        rw [this]; abel
      rw [← hshift]
      exact hglobal (z₀.1 + d.1, z₀.2 + d.2)
    rw [norm_sub_sq_real y (hexCenter d), hd] at hopt
    linarith
  have hy_hex : y ∈ regHex := by
    refine ⟨?_, ?_, ?_⟩
    · rw [abs_le]
      have hp := hstep (1, 0) (by rw [hexCenter_norm_sq]; norm_num)
      have hm := hstep (-1, 0) (by rw [hexCenter_norm_sq]; norm_num)
      have hc1 : hexCenter (1, 0) = (2 : ℝ) • hexN1 := by unfold hexCenter; simp
      have hc2 : hexCenter (-1, 0) = (-2 : ℝ) • hexN1 := by unfold hexCenter; simp
      rw [hc1, real_inner_smul_right] at hp
      rw [hc2, real_inner_smul_right] at hm
      constructor <;> linarith
    · rw [abs_le]
      have hp := hstep (0, 1) (by rw [hexCenter_norm_sq]; norm_num)
      have hm := hstep (0, -1) (by rw [hexCenter_norm_sq]; norm_num)
      have hc1 : hexCenter (0, 1) = (2 : ℝ) • hexN2 := by unfold hexCenter; simp
      have hc2 : hexCenter (0, -1) = (-2 : ℝ) • hexN2 := by unfold hexCenter; simp
      rw [hc1, real_inner_smul_right] at hp
      rw [hc2, real_inner_smul_right] at hm
      constructor <;> linarith
    · rw [abs_le]
      have hp := hstep (-1, 1) (by rw [hexCenter_norm_sq]; norm_num)
      have hm := hstep (1, -1) (by rw [hexCenter_norm_sq]; norm_num)
      have hc1 : hexCenter (-1, 1) = (2 : ℝ) • hexN3 := by
        rw [hexN3_eq]; unfold hexCenter; push_cast; module
      have hc2 : hexCenter (1, -1) = (-2 : ℝ) • hexN3 := by
        rw [hexN3_eq]; unfold hexCenter; push_cast; module
      rw [hc1, real_inner_smul_right] at hp
      rw [hc2, real_inner_smul_right] at hm
      constructor <;> linarith
  exact ⟨z₀, y, hy_hex, sub_add_cancel x (hexCenter z₀)⟩

private lemma hexTile_disjoint_interiors :
    Pairwise (fun z₁ z₂ : ℤ × ℤ => Disjoint (interior (hexTile z₁)) (interior (hexTile z₂))) := by
  intro z₁ z₂ hne
  rw [Set.disjoint_left]
  intro x hx1 hx2
  have h1 : x - hexCenter z₁ ∈ interior regHex := by
    have heq : (fun y : Plane => y + hexCenter z₁) ⁻¹' hexTile z₁ = regHex := by
      ext y; simp [hexTile]
    have hcont : Continuous (fun y : Plane => y + hexCenter z₁) := continuous_id.add continuous_const
    have hmem : x - hexCenter z₁ ∈ (fun y : Plane => y + hexCenter z₁) ⁻¹' interior (hexTile z₁) := by
      simpa [sub_add_cancel] using hx1
    exact (preimage_interior_subset_interior_preimage hcont).trans (by rw [heq]) hmem
  have h2 : x - hexCenter z₂ ∈ interior regHex := by
    have heq : (fun y : Plane => y + hexCenter z₂) ⁻¹' hexTile z₂ = regHex := by
      ext y; simp [hexTile]
    have hcont : Continuous (fun y : Plane => y + hexCenter z₂) := continuous_id.add continuous_const
    have hmem : x - hexCenter z₂ ∈ (fun y : Plane => y + hexCenter z₂) ⁻¹' interior (hexTile z₂) := by
      simpa [sub_add_cancel] using hx2
    exact (preimage_interior_subset_interior_preimage hcont).trans (by rw [heq]) hmem
  have hlt1 := hex_voronoi_strict h1 (a := z₂.1 - z₁.1) (b := z₂.2 - z₁.2)
    (fun h => hne (Prod.ext (by have := congrArg Prod.fst h; omega) (by have := congrArg Prod.snd h; omega)))
  have hlt2 := hex_voronoi_strict h2 (a := z₁.1 - z₂.1) (b := z₁.2 - z₂.2)
    (fun h => hne (Prod.ext (by have := congrArg Prod.fst h; omega) (by have := congrArg Prod.snd h; omega)))
  have heq1 : (x - hexCenter z₁) - hexCenter (z₂.1 - z₁.1, z₂.2 - z₁.2) = x - hexCenter z₂ := by
    rw [← hexCenter_sub]; abel
  have heq2 : (x - hexCenter z₂) - hexCenter (z₁.1 - z₂.1, z₁.2 - z₂.2) = x - hexCenter z₁ := by
    rw [← hexCenter_sub]; abel
  rw [heq1] at hlt1
  rw [heq2] at hlt2
  linarith

private lemma hexTile_volume_ge_one (z : ℤ × ℤ) : ENNReal.ofReal 1 ≤ volume (hexTile z) := by
  have heq : hexTile z = (fun y : Plane => y + (-hexCenter z)) ⁻¹' regHex := by
    ext y
    simp only [hexTile, Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨w, hw, rfl⟩; simpa using hw
    · intro hy; exact ⟨y + (-hexCenter z), hy, by abel⟩
  rw [heq, MeasureTheory.measure_preimage_add_right]
  exact regHex_volume_ge_one

private lemma widthIn_translate (S : Set Plane) (hcomp : IsCompact S) (hne : S.Nonempty)
    (c u : Plane) :
    widthIn ((fun x : Plane => x + c) '' S) u = widthIn S u := by
  have hcomp' : IsCompact ((fun x : Plane => x + c) '' S) :=
    hcomp.image (continuous_id.add continuous_const)
  have hne' : ((fun x : Plane => x + c) '' S).Nonempty := hne.image _
  have hsupp : ∀ v : Plane, supportFn ((fun x : Plane => x + c) '' S) v = supportFn S v + inner ℝ c v := by
    intro v
    obtain ⟨x, hxS, hx_eq, hx_max⟩ := supportFn_attained hcomp hne v
    obtain ⟨y, hy', hy_eq, hy_max⟩ := supportFn_attained hcomp' hne' v
    rcases hy' with ⟨x', hx'S, rfl⟩
    refine le_antisymm ?_ ?_
    · rw [← hy_eq, ← hx_eq, inner_add_left]
      exact add_le_add (hx_max x' hx'S) le_rfl
    · rw [← hx_eq, ← inner_add_left]
      exact inner_le_supportFn hcomp' v ⟨x, hxS, rfl⟩
  unfold widthIn
  rw [hsupp u, hsupp (-u), inner_neg_right]
  ring

private lemma hexTile_roundness (z : ℤ × ℤ) : roundness (hexTile z) = Real.sqrt 3 / 2 := by
  have hne : regHex.Nonempty := ⟨0, closedBall_one_subset_regHex (Metric.mem_closedBall_self zero_le_one)⟩
  have hw : ∀ u : Plane, widthIn (hexTile z) u = widthIn regHex u := fun u =>
    widthIn_translate regHex regHex_compact hne (hexCenter z) u
  have hmin : minWidth (hexTile z) = minWidth regHex := by
    unfold minWidth; congr 1; ext r; simp only [Set.mem_image, hw]
  have hmax : maxWidth (hexTile z) = maxWidth regHex := by
    unfold maxWidth; congr 1; ext r; simp only [Set.mem_image, hw]
  rw [roundness, hmin, hmax]
  exact regHex_widths.2.2

end OMA.P_mo_134407

open OMA.S_mo_134407 OMA.P_mo_134407 in
theorem OMA.solution : type_of% @OMA.S_mo_134407.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact constantWidth_part1
  · exact simplyConnected_constantWidth_convex
  · intro K₁ K₂ h1 h2 hdisj; exact strictlyConvex_two_tile_contact h1 h2 hdisj
  · exact strictlyConvex_local_finiteness
  · exact no_tiling_manholes
  · exact no_tiling_strictlyConvex
  · exact ⟨regHex_compact, regHex_convex, regHex_simplyConnected, regHex_volume_ge_one,
      regHex_widths.1, regHex_widths.2.1, regHex_widths.2.2,
      hexTile_cover, hexTile_disjoint_interiors, hexTile_volume_ge_one, hexTile_roundness⟩
