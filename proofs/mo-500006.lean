import OMAStatements.S_mo_500006

-- Problem: spines on a spiny ball (MathOverflow 500006)
-- Upstream: formal-conjectures statements/mo-500006.lean (declaration OMA.S_mo_500006.main)
-- Credit: @yhay81
-- Counterexample (Wojowu's comment): away from the poles every spine is the unit tangent segment
-- in the horizontal plane of its circle of latitude, turning counterclockwise; at the poles the
-- spine is tilted, with direction (3/5, 0, ±4/5). Spines at the same height do not meet because
-- p (1 + i T) = q (1 + i U) in ℂ forces T = U and p = q.

namespace OMA.P500006

abbrev E := EuclideanSpace ℝ (Fin 3)

noncomputable def rho (p : E) : ℝ := p 0 ^ 2 + p 1 ^ 2

noncomputable def D0 (p : E) : ℝ := if rho p = 0 then 3 / 5 else -(p 1) / Real.sqrt (rho p)

noncomputable def D1 (p : E) : ℝ := if rho p = 0 then 0 else p 0 / Real.sqrt (rho p)

noncomputable def D2 (p : E) : ℝ := if rho p = 0 then 4 / 5 * p 2 else 0

noncomputable def D (p : E) : E := !₂[D0 p, D1 p, D2 p]

theorem D_apply0 (p : E) : D p 0 = D0 p := rfl
theorem D_apply1 (p : E) : D p 1 = D1 p := rfl
theorem D_apply2 (p : E) : D p 2 = D2 p := rfl

theorem norm_eq_one_iff (v : E) : ‖v‖ = 1 ↔ v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by
  have h := EuclideanSpace.real_norm_sq_eq v
  rw [Fin.sum_univ_three] at h
  constructor
  · intro hv
    rw [← h, hv]; norm_num
  · intro hv
    rw [hv] at h
    have h0 : 0 ≤ ‖v‖ := norm_nonneg v
    nlinarith [sq_nonneg (‖v‖ - 1), sq_nonneg (‖v‖ + 1)]

theorem mem_seg {p x : E} (hx : x ∈ segment ℝ p (p + D p)) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ x 0 = p 0 + t * D0 p ∧ x 1 = p 1 + t * D1 p ∧
      x 2 = p 2 + t * D2 p := by
  rw [segment_eq_image'] at hx
  obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hx
  refine ⟨t, ht0, ht1, ?_, ?_, ?_⟩ <;>
    simp [D_apply0, D_apply1, D_apply2]

theorem sqrt_facts {p : E} (h : rho p ≠ 0) :
    0 < Real.sqrt (rho p) ∧ Real.sqrt (rho p) ^ 2 = rho p := by
  have hr : 0 ≤ rho p := by unfold rho; positivity
  have hr' : 0 < rho p := lt_of_le_of_ne hr (Ne.symm h)
  exact ⟨Real.sqrt_pos.mpr hr', Real.sq_sqrt hr⟩

theorem ext3 {p q : E} (h0 : p 0 = q 0) (h1 : p 1 = q 1) (h2 : p 2 = q 2) : p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

theorem rho_zero {p : E} (h : rho p = 0) : p 0 = 0 ∧ p 1 = 0 := by
  unfold rho at h
  have a : p 0 ^ 2 = 0 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
  have b : p 1 ^ 2 = 0 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
  exact ⟨pow_eq_zero_iff (n := 2) (by norm_num) |>.mp a, pow_eq_zero_iff (n := 2) (by norm_num) |>.mp b⟩

theorem sphere_iff (p : E) :
    p ∈ Metric.sphere (0 : E) 1 ↔ p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1 := by
  rw [mem_sphere_zero_iff_norm, norm_eq_one_iff]

theorem hnorm : ∀ p ∈ Metric.sphere (0 : E) 1, ‖D p‖ = 1 := by
  intro p hp
  rw [sphere_iff] at hp
  rw [norm_eq_one_iff, D_apply0, D_apply1, D_apply2]
  unfold D0 D1 D2
  split_ifs with hr
  · have h2 : p 2 ^ 2 = 1 := by unfold rho at hr; linarith
    linear_combination (16 / 25 : ℝ) * h2
  · obtain ⟨hs, hs2⟩ := sqrt_facts hr
    rw [div_pow, div_pow, hs2]
    have hr' : rho p ≠ 0 := hr
    field_simp
    unfold rho
    ring

theorem hsph : ∀ p ∈ Metric.sphere (0 : E) 1,
    ∀ x ∈ segment ℝ p (p + D p), ‖x‖ = 1 → x = p := by
  intro p hp x hx hx1
  rw [sphere_iff] at hp
  rw [norm_eq_one_iff] at hx1
  obtain ⟨t, ht0, ht1, e0, e1, e2⟩ := mem_seg hx
  rw [e0, e1, e2] at hx1
  have ht : t = 0 := by
    unfold D0 D1 D2 at hx1
    split_ifs at hx1 with hr
    · obtain ⟨a, b⟩ := rho_zero hr
      have h2 : p 2 ^ 2 = 1 := by rw [a, b] at hp; linarith
      rw [a, b] at hx1
      have : t * (t + 8 / 5) = 0 := by linear_combination hx1 - (1 + 4 / 5 * t) ^ 2 * h2
      rcases mul_eq_zero.mp this with h | h
      · exact h
      · linarith
    · obtain ⟨hs, hs2⟩ := sqrt_facts hr
      have hw : (1 / Real.sqrt (rho p)) ^ 2 * (p 0 ^ 2 + p 1 ^ 2) = 1 := by
        rw [div_pow, hs2, one_pow]; exact one_div_mul_cancel hr
      have r0 : -(p 1) / Real.sqrt (rho p) = -(p 1) * (1 / Real.sqrt (rho p)) := by ring
      have r1 : p 0 / Real.sqrt (rho p) = p 0 * (1 / Real.sqrt (rho p)) := by ring
      rw [r0, r1] at hx1
      have : t ^ 2 = 0 := by linear_combination hx1 - hp - t ^ 2 * hw
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
  subst ht
  exact ext3 (by rw [e0]; ring) (by rw [e1]; ring) (by rw [e2]; ring)

theorem hdisj : ∀ p ∈ Metric.sphere (0 : E) 1, ∀ q ∈ Metric.sphere (0 : E) 1, p ≠ q →
    Disjoint (segment ℝ p (p + D p)) (segment ℝ q (q + D q)) := by
  intro p hp q hq hpq
  rw [Set.disjoint_left]
  intro x hxp hxq
  apply hpq
  rw [sphere_iff] at hp hq
  obtain ⟨t, ht0, ht1, e0, e1, e2⟩ := mem_seg hxp
  obtain ⟨u, hu0, hu1, f0, f1, f2⟩ := mem_seg hxq
  rw [e0] at f0; rw [e1] at f1; rw [e2] at f2
  simp only [D0, D1, D2] at f0 f1 f2
  by_cases hrp : rho p = 0 <;> by_cases hrq : rho q = 0
  · simp only [hrp, hrq, if_true] at f0 f1 f2
    obtain ⟨a, b⟩ := rho_zero hrp
    obtain ⟨c, d⟩ := rho_zero hrq
    have htu : t = u := by rw [a, c] at f0; linarith
    subst htu
    have : (p 2 - q 2) * (1 + 4 / 5 * t) = 0 := by linear_combination f2
    rcases mul_eq_zero.mp this with h | h
    · exact ext3 (by rw [a, c]) (by rw [b, d]) (by linarith)
    · linarith
  · exfalso
    simp only [hrp, hrq, if_true, if_false] at f2
    obtain ⟨a, b⟩ := rho_zero hrp
    have h2 : p 2 ^ 2 = 1 := by rw [a, b] at hp; linarith
    have hr : 0 < rho q := lt_of_le_of_ne (by unfold rho; positivity) (Ne.symm hrq)
    have hq2 : q 2 ^ 2 < 1 := by unfold rho at hr; linarith
    have : q 2 ^ 2 = p 2 ^ 2 * (1 + 4 / 5 * t) ^ 2 := by
      have e : q 2 = p 2 * (1 + 4 / 5 * t) := by linear_combination -f2
      rw [e]; ring
    rw [h2] at this
    nlinarith
  · exfalso
    simp only [hrp, hrq, if_true, if_false] at f2
    obtain ⟨a, b⟩ := rho_zero hrq
    have h2 : q 2 ^ 2 = 1 := by rw [a, b] at hq; linarith
    have hr : 0 < rho p := lt_of_le_of_ne (by unfold rho; positivity) (Ne.symm hrp)
    have hp2 : p 2 ^ 2 < 1 := by unfold rho at hr; linarith
    have : p 2 ^ 2 = q 2 ^ 2 * (1 + 4 / 5 * u) ^ 2 := by
      have e : p 2 = q 2 * (1 + 4 / 5 * u) := by linear_combination f2
      rw [e]; ring
    rw [h2] at this
    nlinarith
  · simp only [hrp, hrq, if_false] at f0 f1 f2
    have h2 : p 2 = q 2 := by linarith
    have hR : rho p = rho q := by unfold rho; rw [h2] at hp; linarith
    rw [hR] at f0 f1
    have hr : 0 < rho q := lt_of_le_of_ne (by unfold rho; positivity) (Ne.symm hrq)
    obtain ⟨hs, hs2⟩ := sqrt_facts hrq
    set s := Real.sqrt (rho q)
    have g0 : p 0 - (t / s) * p 1 = q 0 - (u / s) * q 1 := by
      have r1 : t * (-(p 1) / s) = -((t / s) * p 1) := by ring
      have r2 : u * (-(q 1) / s) = -((u / s) * q 1) := by ring
      linarith
    have g1 : p 1 + (t / s) * p 0 = q 1 + (u / s) * q 0 := by
      have r1 : t * (p 0 / s) = (t / s) * p 0 := by ring
      have r2 : u * (q 0 / s) = (u / s) * q 0 := by ring
      linarith
    set T := t / s
    set U := u / s
    have hT : 0 ≤ T := div_nonneg ht0 hs.le
    have hU : 0 ≤ U := div_nonneg hu0 hs.le
    have hsq : rho p * (1 + T ^ 2) = rho q * (1 + U ^ 2) := by
      calc rho p * (1 + T ^ 2) = (p 0 - T * p 1) ^ 2 + (p 1 + T * p 0) ^ 2 := by unfold rho; ring
        _ = (q 0 - U * q 1) ^ 2 + (q 1 + U * q 0) ^ 2 := by rw [g0, g1]
        _ = rho q * (1 + U ^ 2) := by unfold rho; ring
    rw [hR] at hsq
    have hTU2 : (T - U) * (T + U) = 0 := by
      have : rho q * ((T - U) * (T + U)) = 0 := by linear_combination hsq
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · exact h
    have hTU : T = U := by
      rcases mul_eq_zero.mp hTU2 with h | h
      · linarith
      · linarith
    rw [← hTU] at g0 g1
    have k0 : (p 0 - q 0) * (1 + T ^ 2) = 0 := by linear_combination g0 + T * g1
    have hpos : (1 + T ^ 2) ≠ 0 := by positivity
    have a0 : p 0 = q 0 := by
      rcases mul_eq_zero.mp k0 with h | h
      · linarith
      · exact absurd h hpos
    have a1 : p 1 = q 1 := by rw [a0] at g1; linarith
    exact ext3 a0 a1 h2

end OMA.P500006

open OMA.P500006 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_500006.main) := by
  intro h
  obtain ⟨p, hp, hdp⟩ := h D hnorm hsph hdisj
  rw [sphere_iff] at hp
  have h0 : D p 0 = p 0 := by rw [hdp]
  have h1 : D p 1 = p 1 := by rw [hdp]
  rw [D_apply0] at h0
  rw [D_apply1] at h1
  unfold D0 at h0
  unfold D1 at h1
  by_cases hr : rho p = 0
  · simp only [hr, if_true] at h0
    obtain ⟨a, b⟩ := rho_zero hr
    rw [a] at h0
    norm_num at h0
  · simp only [hr, if_false] at h0 h1
    have : p 0 * (-(p 1) / Real.sqrt (rho p)) + p 1 * (p 0 / Real.sqrt (rho p)) = 0 := by ring
    rw [h0, h1] at this
    exact hr (by unfold rho; linarith)
