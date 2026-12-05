import OMAStatements.S_mo_447167
import Mathlib

-- Problem: a cubic in two variables has at most one strict local minimum (MathOverflow 447167)
-- Restrict to the line through two strict local minima p ≠ q: g(t) = f(p + t (q - p)) is a cubic
-- in t with strict local minima at t = 0 and t = 1, and an interior maximum on [0, 1]. Its
-- quadratic derivative vanishes at three distinct points, so g is constant, contradicting
-- strictness.

open OMA.S_mo_447167 in
theorem OMA.solution : type_of% @OMA.S_mo_447167.main := by
  intro c p q hp hq
  by_contra hpq
  have hqp : 0 < ‖q - p‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hpq))
  set g : ℝ → ℝ := fun t => cubic c (p + t • (q - p)) with hgdef
  set x0 := p.1 with hx0
  set y0 := p.2 with hy0
  set dx := q.1 - p.1 with hdx
  set dy := q.2 - p.2 with hdy
  set a0 := cubic c p with ha0
  set a1 := c 1 * dx + c 2 * dy + 2 * c 3 * x0 * dx + c 4 * (x0 * dy + y0 * dx) +
    2 * c 5 * y0 * dy + 3 * c 6 * x0 ^ 2 * dx + c 7 * (2 * x0 * dx * y0 + x0 ^ 2 * dy) +
    c 8 * (dx * y0 ^ 2 + 2 * x0 * y0 * dy) + 3 * c 9 * y0 ^ 2 * dy with ha1
  set a2 := c 3 * dx ^ 2 + c 4 * dx * dy + c 5 * dy ^ 2 + 3 * c 6 * x0 * dx ^ 2 +
    c 7 * (dx ^ 2 * y0 + 2 * x0 * dx * dy) + c 8 * (x0 * dy ^ 2 + 2 * dx * y0 * dy) +
    3 * c 9 * y0 * dy ^ 2 with ha2
  set a3 := c 6 * dx ^ 3 + c 7 * dx ^ 2 * dy + c 8 * dx * dy ^ 2 + c 9 * dy ^ 3 with ha3
  have hg : ∀ t, g t = a0 + a1 * t + a2 * t ^ 2 + a3 * t ^ 3 := by
    intro t
    simp only [hgdef, ha0, ha1, ha2, ha3, hx0, hy0, hdx, hdy, cubic, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
    ring
  have hd : ∀ t, HasDerivAt g (a1 + 2 * a2 * t + 3 * a3 * t ^ 2) t := by
    intro t
    have e : g = fun t => a0 + a1 * t + a2 * t ^ 2 + a3 * t ^ 3 := funext hg
    rw [e]
    have h1 := ((hasDerivAt_id t).const_mul a1).const_add a0
    have h2 := (hasDerivAt_pow 2 t).const_mul a2
    have h3 := (hasDerivAt_pow 3 t).const_mul a3
    refine ((h1.add h2).add h3).congr_deriv ?_
    simp only [id, mul_one, Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl,
      show (3 : ℕ) - 1 = 2 from rfl, pow_one]
    ring
  -- strict local minima of g at 0 and 1
  have hdist : ∀ t, dist (p + t • (q - p)) p = |t| * ‖q - p‖ := by
    intro t; rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  have hdist1 : ∀ t, dist (p + t • (q - p)) q = |t - 1| * ‖q - p‖ := by
    intro t
    rw [dist_eq_norm, show p + t • (q - p) - q = (t - 1) • (q - p) by
      rw [sub_smul, one_smul]; abel, norm_smul, Real.norm_eq_abs]
  have hs0 : ∃ δ > 0, ∀ t : ℝ, t ≠ 0 → |t| < δ → g 0 < g t := by
    obtain ⟨ε, hε, h⟩ := hp
    refine ⟨ε / ‖q - p‖, div_pos hε hqp, fun t ht0 ht => ?_⟩
    have hne : p + t • (q - p) ≠ p := by
      intro h'
      have := hdist t
      rw [h', dist_self] at this
      have : |t| * ‖q - p‖ ≠ 0 := mul_ne_zero (abs_ne_zero.2 ht0) hqp.ne'
      simp_all
    have hlt : dist (p + t • (q - p)) p < ε := by
      rw [hdist t]; rwa [lt_div_iff₀ hqp] at ht
    have := h _ hne hlt
    simpa [hgdef] using this
  have hs1 : ∃ δ > 0, ∀ t : ℝ, t ≠ 1 → |t - 1| < δ → g 1 < g t := by
    obtain ⟨ε, hε, h⟩ := hq
    refine ⟨ε / ‖q - p‖, div_pos hε hqp, fun t ht0 ht => ?_⟩
    have hne : p + t • (q - p) ≠ q := by
      intro h'
      have := hdist1 t
      rw [h', dist_self] at this
      have : |t - 1| * ‖q - p‖ ≠ 0 :=
        mul_ne_zero (abs_ne_zero.2 (sub_ne_zero.2 ht0)) hqp.ne'
      simp_all
    have hlt : dist (p + t • (q - p)) q < ε := by
      rw [hdist1 t]; rwa [lt_div_iff₀ hqp] at ht
    have := h _ hne hlt
    have e1 : g 1 = cubic c q := by simp [hgdef]
    rw [e1]
    exact this
  obtain ⟨δ0, hδ0, h0⟩ := hs0
  obtain ⟨δ1, hδ1, h1⟩ := hs1
  have hmin0 : IsLocalMin g 0 := by
    refine Metric.eventually_nhds_iff.2 ⟨δ0, hδ0, fun t ht => ?_⟩
    rw [Real.dist_eq, sub_zero] at ht
    by_cases ht0 : t = 0
    · rw [ht0]
    · exact (h0 t ht0 ht).le
  have hmin1 : IsLocalMin g 1 := by
    refine Metric.eventually_nhds_iff.2 ⟨δ1, hδ1, fun t ht => ?_⟩
    rw [Real.dist_eq] at ht
    by_cases ht0 : t = 1
    · rw [ht0]
    · exact (h1 t ht0 ht).le
  have hcont : ContinuousOn g (Set.Icc 0 1) :=
    fun t _ => (hd t).continuousAt.continuousWithinAt
  obtain ⟨s, hsI, hsmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.2 zero_le_one) hcont
  have hs0' : s ≠ 0 := by
    intro hs
    set t := min (δ0 / 2) (1 / 2)
    have ht0 : 0 < t := by positivity
    have ht1 : t ≤ 1 / 2 := min_le_right _ _
    have htd : t ≤ δ0 / 2 := min_le_left _ _
    have := h0 t ht0.ne' (by rw [abs_of_pos ht0]; linarith)
    have := hsmax (show t ∈ Set.Icc (0 : ℝ) 1 from ⟨ht0.le, by linarith⟩)
    rw [hs] at this
    simp only [Set.mem_setOf_eq] at this
    linarith
  have hs1' : s ≠ 1 := by
    intro hs
    set t := 1 - min (δ1 / 2) (1 / 2)
    have hm0 : 0 < min (δ1 / 2) (1 / 2) := by positivity
    have hm1 : min (δ1 / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
    have hmd : min (δ1 / 2) (1 / 2) ≤ δ1 / 2 := min_le_left _ _
    have htl : t < 1 := by simp only [t]; linarith
    have := h1 t htl.ne (by
      rw [show t - 1 = -min (δ1 / 2) (1 / 2) by simp [t], abs_neg, abs_of_pos hm0]; linarith)
    have := hsmax (show t ∈ Set.Icc (0 : ℝ) 1 from ⟨by simp only [t]; linarith, htl.le⟩)
    rw [hs] at this
    simp only [Set.mem_setOf_eq] at this
    linarith
  have hsint : 0 < s ∧ s < 1 :=
    ⟨lt_of_le_of_ne hsI.1 (Ne.symm hs0'), lt_of_le_of_ne hsI.2 hs1'⟩
  have hmaxs : IsLocalMax g s := hsmax.isLocalMax (Icc_mem_nhds hsint.1 hsint.2)
  have e0 := hmin0.hasDerivAt_eq_zero (hd 0)
  have e1 := hmin1.hasDerivAt_eq_zero (hd 1)
  have es := hmaxs.hasDerivAt_eq_zero (hd s)
  simp only [mul_zero, add_zero, zero_pow two_ne_zero, mul_one, one_pow] at e0 e1
  have ha3 : a3 * (s * (s - 1)) = 0 := by linear_combination es / 3 - s * e1 / 3 + (s - 1) * e0 / 3
  rcases mul_eq_zero.1 ha3 with h3 | h3
  · have h2 : a2 = 0 := by linear_combination e1 / 2 - e0 / 2 - 3 * h3 / 2
    set t := δ0 / 2 with htd
    have ht0 : 0 < t := by positivity
    have := h0 t ht0.ne' (by rw [abs_of_pos ht0, htd]; linarith)
    rw [hg, hg, e0, h2, h3] at this
    simp at this
  · rcases mul_eq_zero.1 h3 with h4 | h4
    · exact hs0' h4
    · exact hs1' (by linarith)
