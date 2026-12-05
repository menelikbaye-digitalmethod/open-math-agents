import OMAStatements.S_mo_147221

open Metric Set InnerProductGeometry OMA.S_mo_147221

private lemma quant {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} (hcl : IsClosed K) (hc : Convex ℝ K) {r R : ℝ} (hr : 0 < r) (hR : 0 < R)
    (hin : ball 0 r ⊆ K) (hout : K ⊆ closedBall 0 R) :
    (∀ u : E, ‖u‖ = 1 → r ≤ radial K u ∧ radial K u ≤ R ∧ radial K u • u ∈ K) ∧
    ∀ u v : E, ‖u‖ = 1 → ‖v‖ = 1 →
      |radial K u - radial K v| ≤ R ^ 2 / r * dist u v ∧
      |radial K u - radial K v| ≤ R ^ 2 / r * angle u v := by
  have hnb : K ∈ nhds (0 : E) := Filter.mem_of_superset (ball_mem_nhds _ hr) hin
  have hlo (u : E) (h : ‖u‖ = 1) : 1 / R ≤ gauge K u := by
    simpa only [h] using le_gauge_of_subset_closedBall (x := u) (absorbent_nhds_zero hnb) hR.le hout
  have hp (u : E) (h : ‖u‖ = 1) : 0 < gauge K u := (div_pos one_pos hR).trans_le (hlo u h)
  have hmx (u : E) (h : ‖u‖ = 1) : IsGreatest {t : ℝ | 0 < t ∧ t • u ∈ K} (gauge K u)⁻¹ := by
    have hg := hp u h
    have he (t : ℝ) (ht : 0 ≤ t) : t • u ∈ K ↔ t * gauge K u ≤ 1 := by
      rw [← hcl.closure_eq, ← gauge_le_one_iff_mem_closure hc hnb, gauge_smul_of_nonneg ht]; simp
    exact ⟨⟨inv_pos.mpr hg, (he _ (inv_nonneg.mpr hg.le)).mpr (by rw [inv_mul_cancel₀ hg.ne'])⟩,
      fun t ht => by simpa [one_div] using (le_div_iff₀ hg).mpr ((he _ ht.1.le).mp ht.2)⟩
  have hrad (u : E) (h : ‖u‖ = 1) : radial K u = (gauge K u)⁻¹ := (hmx u h).csSup_eq
  have hlim (u : E) (h : ‖u‖ = 1) : r ≤ radial K u ∧ radial K u ≤ R ∧ radial K u • u ∈ K := by
    rw [hrad u h, ← one_div]
    exact ⟨(le_div_iff₀ (hp u h)).mpr (by simpa [h] using mul_gauge_le_norm (x := u) hin),
      (div_le_iff₀ (hp u h)).mpr (by simpa [mul_comm] using (div_le_iff₀ hR).mp (hlo u h)),
      by simpa [one_div] using (hmx u h).1.2⟩
  refine ⟨hlim, fun u v hu hv => ?_⟩
  have hlip := (hc.lipschitzWith_gauge (r := ⟨r, hr.le⟩) hr hin).dist_le_mul u v
  change dist (gauge K u) (gauge K v) ≤ r⁻¹ * dist u v at hlip
  rw [Real.dist_eq] at hlip
  have he : radial K u - radial K v = (gauge K v - gauge K u) * (radial K u * radial K v) := by
    rw [hrad u hu, hrad v hv]
    field_simp [(hp u hu).ne', (hp v hv).ne']
  obtain ⟨h1u, h2u, _⟩ := hlim u hu
  obtain ⟨h1v, h2v, _⟩ := hlim v hv
  have hnn : 0 ≤ radial K u * radial K v := mul_nonneg (hr.le.trans h1u) (hr.le.trans h1v)
  have hch : |radial K u - radial K v| ≤ R ^ 2 / r * dist u v := by
    calc |radial K u - radial K v|
        = |gauge K u - gauge K v| * (radial K u * radial K v) := by
          rw [he, abs_mul, abs_of_nonneg hnn, abs_sub_comm]
      _ ≤ (r⁻¹ * dist u v) * R ^ 2 := by
          rw [sq]; exact mul_le_mul hlip (mul_le_mul h2u h2v (hr.le.trans h1v) hR.le) hnn (by positivity)
      _ = R ^ 2 / r * dist u v := by ring
  have hca : dist u v ≤ angle u v := by
    let t := angle u v / 2
    have ht : 0 ≤ t := by positivity [angle_nonneg u v]
    have hcos : Real.cos (2 * t) = inner ℝ u v := by
      rw [show 2 * t = angle u v by ring]; simpa [hu, hv] using cos_angle u v
    have hsq := norm_sub_sq_real u v
    rw [hu, hv, ← hcos, Real.cos_two_mul] at hsq
    have hsin := Real.sin_nonneg_of_nonneg_of_le_pi ht (by dsimp [t]; linarith [angle_le_pi u v, Real.pi_pos])
    have hn : ‖u - v‖ = 2 * Real.sin t :=
      (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp (by nlinarith [Real.sin_sq_add_cos_sq t])
    rw [dist_eq_norm, hn, show angle u v = 2 * t by ring]
    exact mul_le_mul_of_nonneg_left (Real.sin_le ht) zero_le_two
  exact ⟨hch, hch.trans (mul_le_mul_of_nonneg_left hca (by positivity))⟩

theorem OMA.solution : type_of% @OMA.S_mo_147221.main := by
  intro E _ _ K hcl hc
  refine ⟨fun _ _ hr hR => quant hcl hc hr hR, fun hi hb => ?_⟩
  obtain ⟨r, hr, hin⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hi)
  obtain ⟨R, hR, hout⟩ := hb.subset_closedBall_lt 0 0
  obtain ⟨_, hl⟩ := quant hcl hc hr hR hin hout
  have hLip : LipschitzOnWith ⟨R ^ 2 / r, by positivity⟩ (radial K) (sphere 0 1) :=
    lipschitzOnWith_iff_dist_le_mul.mpr fun u hu v hv =>
      (hl _ _ (by simpa using hu) (by simpa using hv)).1
  exact ⟨hLip.continuousOn, R ^ 2 / r, by positivity, fun u v hu hv => (hl u v hu hv).2⟩
