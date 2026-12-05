import OMAStatements.S_mo_351201
import Mathlib

namespace MO351201

open Filter Topology Asymptotics OMA.S_mo_351201

noncomputable def w (x : ℝ) : ℝ := Real.sin x⁻¹
noncomputable def K (u v : ℝ) : ℝ := u ^ 2 * v / (u ^ 2 + v ^ 2)
noncomputable def Ku (u v : ℝ) : ℝ := 2 * u * v ^ 3 / (u ^ 2 + v ^ 2) ^ 2
noncomputable def Kv (u v : ℝ) : ℝ := u ^ 2 * (u ^ 2 - v ^ 2) / (u ^ 2 + v ^ 2) ^ 2

/-- The example: `f (x, y) = x⁴ K(y, sin (1/x))` with `K(u, v) = u²v/(u²+v²)`. -/
noncomputable def f (p : ℝ × ℝ) : ℝ := p.1 ^ 4 * K p.2 (w p.1)

lemma K_zero_left (v : ℝ) : K 0 v = 0 := by simp [K]
lemma K_zero_right (u : ℝ) : K u 0 = 0 := by simp [K]

lemma K_hasDerivAt_u (u v : ℝ) : HasDerivAt (fun u => K u v) (Ku u v) u := by
  by_cases hv : v = 0
  · subst hv
    have : (fun u => K u 0) = fun _ => (0 : ℝ) := funext K_zero_right
    rw [this]
    simpa [Ku] using hasDerivAt_const u (0 : ℝ)
  · have hv2 : 0 < v ^ 2 := lt_of_le_of_ne (sq_nonneg v) (Ne.symm (pow_ne_zero 2 hv))
    have hd : u ^ 2 + v ^ 2 ≠ 0 := by positivity
    have h := ((hasDerivAt_pow 2 u).mul_const v).div ((hasDerivAt_pow 2 u).add_const (v ^ 2)) hd
    show HasDerivAt (fun u => u ^ 2 * v / (u ^ 2 + v ^ 2)) (Ku u v) u
    refine h.congr_deriv ?_
    unfold Ku
    field_simp
    ring

lemma K_hasDerivAt_v (u v : ℝ) : HasDerivAt (fun v => K u v) (Kv u v) v := by
  by_cases hu : u = 0
  · subst hu
    have : (fun v => K 0 v) = fun _ => (0 : ℝ) := funext K_zero_left
    rw [this]
    simpa [Kv] using hasDerivAt_const v (0 : ℝ)
  · have hu2 : 0 < u ^ 2 := lt_of_le_of_ne (sq_nonneg u) (Ne.symm (pow_ne_zero 2 hu))
    have hd : u ^ 2 + v ^ 2 ≠ 0 := by positivity
    have h := ((hasDerivAt_id' v).const_mul (u ^ 2)).div
      ((hasDerivAt_pow 2 v).const_add (u ^ 2)) hd
    show HasDerivAt (fun v => u ^ 2 * v / (u ^ 2 + v ^ 2)) (Kv u v) v
    refine h.congr_deriv ?_
    unfold Kv
    field_simp
    ring

lemma abs_K_le (u v : ℝ) : |K u v| ≤ |u| := by
  rcases eq_or_lt_of_le (add_nonneg (sq_nonneg u) (sq_nonneg v)) with h | h
  · simp [K, ← h]
  · unfold K
    rw [abs_div, abs_of_pos h, div_le_iff₀ h, abs_mul, abs_pow]
    have ha := abs_nonneg u
    have hb := abs_nonneg v
    have e1 : u ^ 2 = |u| ^ 2 := (sq_abs u).symm
    have e2 : v ^ 2 = |v| ^ 2 := (sq_abs v).symm
    rw [e1, e2]
    nlinarith [mul_nonneg ha (sq_nonneg (|u| - |v|)), mul_nonneg (mul_nonneg ha ha) hb]

lemma abs_Ku_le (u v : ℝ) : |Ku u v| ≤ 1 := by
  rcases eq_or_lt_of_le (add_nonneg (sq_nonneg u) (sq_nonneg v)) with h | h
  · simp [Ku, ← h]
  · unfold Ku
    have h2 : 0 < (u ^ 2 + v ^ 2) ^ 2 := by positivity
    rw [abs_div, abs_of_pos h2, div_le_iff₀ h2, one_mul, abs_mul, abs_mul, abs_pow]
    have ha := abs_nonneg u
    have hb := abs_nonneg v
    have e1 : u ^ 2 = |u| ^ 2 := (sq_abs u).symm
    have e2 : v ^ 2 = |v| ^ 2 := (sq_abs v).symm
    rw [e1, e2, abs_two]
    nlinarith [sq_nonneg (|u| ^ 2), mul_nonneg (sq_nonneg |u|) (sq_nonneg |v|),
      mul_nonneg (sq_nonneg |v|) (sq_nonneg (|u| - |v|))]

lemma abs_Kv_le (u v : ℝ) : |Kv u v| ≤ 1 := by
  rcases eq_or_lt_of_le (add_nonneg (sq_nonneg u) (sq_nonneg v)) with h | h
  · simp [Kv, ← h]
  · unfold Kv
    have h2 : 0 < (u ^ 2 + v ^ 2) ^ 2 := by positivity
    rw [abs_div, abs_of_pos h2, div_le_iff₀ h2, one_mul, abs_mul, abs_of_nonneg (sq_nonneg u)]
    have h3 : |u ^ 2 - v ^ 2| ≤ u ^ 2 + v ^ 2 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg u, sq_nonneg v]
    have h4 : u ^ 2 ≤ u ^ 2 + v ^ 2 := by nlinarith [sq_nonneg v]
    calc u ^ 2 * |u ^ 2 - v ^ 2| ≤ (u ^ 2 + v ^ 2) * (u ^ 2 + v ^ 2) :=
          mul_le_mul h4 h3 (abs_nonneg _) h.le
      _ = (u ^ 2 + v ^ 2) ^ 2 := by ring

/-- The partial derivative in `y`. -/
noncomputable def fy (p : ℝ × ℝ) : ℝ := p.1 ^ 4 * Ku p.2 (w p.1)

open Classical in
/-- The partial derivative in `x`. -/
noncomputable def fx (p : ℝ × ℝ) : ℝ :=
  if p.1 = 0 then 0
  else 4 * p.1 ^ 3 * K p.2 (w p.1) + p.1 ^ 4 * (Kv p.2 (w p.1) * (Real.cos p.1⁻¹ * -(p.1 ^ 2)⁻¹))

lemma w_hasDerivAt {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt w (Real.cos x⁻¹ * -(x ^ 2)⁻¹) x :=
  (Real.hasDerivAt_sin x⁻¹).comp x (hasDerivAt_inv hx)

lemma hasLineDeriv_y (p : ℝ × ℝ) : HasLineDerivAt ℝ f (fy p) p ((0 : ℝ), (1 : ℝ)) := by
  unfold HasLineDerivAt
  have e : (fun t : ℝ => f (p + t • ((0 : ℝ), (1 : ℝ)))) =
      fun t => p.1 ^ 4 * K (p.2 + t) (w p.1) := by
    funext t; simp [f]
  rw [e]
  have h1 : HasDerivAt (fun u => K u (w p.1)) (Ku p.2 (w p.1)) (p.2 + 0) := by
    rw [add_zero]; exact K_hasDerivAt_u _ _
  exact (h1.comp_const_add p.2 0).const_mul (p.1 ^ 4)

lemma slice_x_hasDerivAt (y x : ℝ) :
    HasDerivAt (fun x => x ^ 4 * K y (w x)) (fx (x, y)) x := by
  by_cases hx : x = 0
  · subst hx
    simp only [fx, if_pos rfl]
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    have hb : (fun h : ℝ => (0 + h) ^ 4 * K y (w (0 + h)) - 0 ^ 4 * K y (w 0) - h • (0 : ℝ))
        =O[𝓝 0] fun h : ℝ => h ^ 4 := by
      refine IsBigO.of_bound |y| (Eventually.of_forall fun h => ?_)
      simp only [zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
        sub_zero, smul_zero, norm_mul, Real.norm_eq_abs]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (abs_K_le _ _) (abs_nonneg _)
    exact hb.trans_isLittleO (isLittleO_pow_id (by norm_num))
  · have hw := w_hasDerivAt hx
    have hK := (K_hasDerivAt_v y (w x)).comp x hw
    have h := (hasDerivAt_pow 4 x).mul hK
    refine h.congr_deriv ?_
    first
      | (simp [fx, hx]; ring)
      | simp [fx, hx]

lemma hasLineDeriv_x (p : ℝ × ℝ) : HasLineDerivAt ℝ f (fx p) p ((1 : ℝ), (0 : ℝ)) := by
  unfold HasLineDerivAt
  have e : (fun t : ℝ => f (p + t • ((1 : ℝ), (0 : ℝ)))) =
      fun t => (p.1 + t) ^ 4 * K p.2 (w (p.1 + t)) := by
    funext t; simp [f]
  rw [e]
  have h1 := slice_x_hasDerivAt p.2 (p.1 + 0)
  have h2 := h1.comp_const_add p.1 0
  simpa using h2

lemma abs_fy_le (p : ℝ × ℝ) : |fy p| ≤ ‖p‖ ^ 4 := by
  unfold fy
  rw [abs_mul, abs_pow]
  calc |p.1| ^ 4 * |Ku p.2 (w p.1)| ≤ |p.1| ^ 4 * 1 :=
        mul_le_mul_of_nonneg_left (abs_Ku_le _ _) (by positivity)
    _ ≤ ‖p‖ ^ 4 := by
        rw [mul_one]
        exact pow_le_pow_left₀ (abs_nonneg _) (norm_fst_le p) 4

lemma abs_fx_le (p : ℝ × ℝ) : |fx p| ≤ 4 * ‖p‖ ^ 4 + ‖p‖ ^ 2 := by
  have hx : |p.1| ≤ ‖p‖ := norm_fst_le p
  have hy : |p.2| ≤ ‖p‖ := norm_snd_le p
  have hn : 0 ≤ ‖p‖ := norm_nonneg p
  unfold fx
  split_ifs with h0
  · rw [abs_zero]; positivity
  · have hxpos : 0 < |p.1| := abs_pos.mpr h0
    have t1 : |4 * p.1 ^ 3 * K p.2 (w p.1)| ≤ 4 * ‖p‖ ^ 4 := by
      rw [abs_mul, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      have := abs_K_le p.2 (w p.1)
      calc 4 * |p.1| ^ 3 * |K p.2 (w p.1)| ≤ 4 * ‖p‖ ^ 3 * ‖p‖ := by
            gcongr
            exact this.trans hy
        _ = 4 * ‖p‖ ^ 4 := by ring
    have t2 : |p.1 ^ 4 * (Kv p.2 (w p.1) * (Real.cos p.1⁻¹ * -(p.1 ^ 2)⁻¹))| ≤ ‖p‖ ^ 2 := by
      rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_pow, abs_inv, abs_pow]
      have hc := Real.abs_cos_le_one p.1⁻¹
      have hk := abs_Kv_le p.2 (w p.1)
      have hx2 : 0 < |p.1| ^ 2 := by positivity
      calc |p.1| ^ 4 * (|Kv p.2 (w p.1)| * (|Real.cos p.1⁻¹| * (|p.1| ^ 2)⁻¹))
          ≤ |p.1| ^ 4 * (1 * (1 * (|p.1| ^ 2)⁻¹)) := by gcongr
        _ = |p.1| ^ 2 := by field_simp
        _ ≤ ‖p‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hx 2
    calc |4 * p.1 ^ 3 * K p.2 (w p.1) + p.1 ^ 4 * (Kv p.2 (w p.1) * (Real.cos p.1⁻¹ * -(p.1 ^ 2)⁻¹))|
        ≤ |4 * p.1 ^ 3 * K p.2 (w p.1)| +
            |p.1 ^ 4 * (Kv p.2 (w p.1) * (Real.cos p.1⁻¹ * -(p.1 ^ 2)⁻¹))| := abs_add_le _ _
      _ ≤ 4 * ‖p‖ ^ 4 + ‖p‖ ^ 2 := add_le_add t1 t2

lemma fx_zero : fx 0 = 0 := by simp [fx]
lemma fy_zero : fy 0 = 0 := by simp [fy]

lemma diff_of_bound (g : ℝ × ℝ → ℝ) (g0 : g 0 = 0) (n : ℕ) (hn : 1 < n) (m : ℕ) (hm : 1 < m)
    (C : ℝ) (hg : ∀ p, |g p| ≤ C * ‖p‖ ^ n + ‖p‖ ^ m) : DifferentiableAt ℝ g 0 := by
  refine ⟨0, ?_⟩
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  simp only [zero_add, g0, sub_zero, ContinuousLinearMap.zero_apply]
  have h1 : (fun p : ℝ × ℝ => g p) =O[𝓝 0] fun p => C * ‖p‖ ^ n + ‖p‖ ^ m := by
    refine IsBigO.of_bound 1 (Eventually.of_forall fun p => ?_)
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact (hg p).trans (le_abs_self _)
  refine h1.trans_isLittleO ?_
  exact ((isLittleO_norm_pow_id hn).const_mul_left C).add (isLittleO_norm_pow_id hm)

lemma def1 : TwiceDiffDef1 f 0 := by
  intro v hv
  rcases hv with rfl | hv
  · refine ⟨Eventually.of_forall fun p => (hasLineDeriv_x p).lineDifferentiableAt, ?_⟩
    have e : (fun p => lineDeriv ℝ f p ((1 : ℝ), (0 : ℝ))) = fx :=
      funext fun p => (hasLineDeriv_x p).lineDeriv
    rw [e]
    exact diff_of_bound fx fx_zero 4 (by norm_num) 2 (by norm_num) 4 abs_fx_le
  · rw [Set.mem_singleton_iff] at hv
    subst hv
    refine ⟨Eventually.of_forall fun p => (hasLineDeriv_y p).lineDifferentiableAt, ?_⟩
    have e : (fun p => lineDeriv ℝ f p ((0 : ℝ), (1 : ℝ))) = fy :=
      funext fun p => (hasLineDeriv_y p).lineDeriv
    rw [e]
    exact diff_of_bound fy fy_zero 4 (by norm_num) 4 (by norm_num) 0
      (fun p => by simpa using abs_fy_le p)

lemma not_diff (t : ℝ) (ht : t ≠ 0) (hs : Real.sin t⁻¹ = 0) (hc : Real.cos t⁻¹ ≠ 0) :
    ¬ DifferentiableAt ℝ f (t, 0) := by
  intro hd
  have hF := hd.hasFDerivAt
  set L := fderiv ℝ f (t, 0)
  -- derivative along (1,0) is 0
  have hx0 : HasLineDerivAt ℝ f 0 (t, 0) ((1 : ℝ), (0 : ℝ)) := by
    unfold HasLineDerivAt
    have e : (fun s : ℝ => f ((t, 0) + s • ((1 : ℝ), (0 : ℝ)))) = fun _ => (0 : ℝ) := by
      funext s; simp [f, K_zero_left]
    rw [e]; exact hasDerivAt_const _ _
  have hy0 : HasLineDerivAt ℝ f 0 (t, 0) ((0 : ℝ), (1 : ℝ)) := by
    unfold HasLineDerivAt
    have e : (fun s : ℝ => f ((t, 0) + s • ((0 : ℝ), (1 : ℝ)))) = fun _ => (0 : ℝ) := by
      funext s; simp [f, w, hs, K_zero_right]
    rw [e]; exact hasDerivAt_const _ _
  have L10 : L ((1 : ℝ), (0 : ℝ)) = 0 := (hF.hasLineDerivAt _).unique hx0
  have L01 : L ((0 : ℝ), (1 : ℝ)) = 0 := (hF.hasLineDerivAt _).unique hy0
  have L11 : L ((1 : ℝ), (1 : ℝ)) = 0 := by
    have : ((1 : ℝ), (1 : ℝ)) = ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) := by simp
    rw [this, map_add, L10, L01, add_zero]
  have hd11 := hF.hasLineDerivAt ((1 : ℝ), (1 : ℝ))
  rw [L11] at hd11
  unfold HasLineDerivAt at hd11
  rw [hasDerivAt_iff_tendsto_slope_zero] at hd11
  -- the slope of w at t
  have hwt := w_hasDerivAt ht
  rw [hasDerivAt_iff_tendsto_slope_zero] at hwt
  set c := Real.cos t⁻¹ * -(t ^ 2)⁻¹ with hcdef
  have hc0 : c ≠ 0 := by
    rw [hcdef]; exact mul_ne_zero hc (neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2 ht)))
  have wt : w t = 0 := hs
  set q : ℝ → ℝ := fun s => s⁻¹ • (w (t + s) - w t) with hq
  have hlim : Tendsto (fun s : ℝ => (t + s) ^ 4 * (q s / (1 + q s ^ 2))) (𝓝[≠] 0)
      (𝓝 (t ^ 4 * (c / (1 + c ^ 2)))) := by
    have ht' : Tendsto (fun s : ℝ => t + s) (𝓝[≠] 0) (𝓝 t) := by
      have : Tendsto (fun s : ℝ => t + s) (𝓝 0) (𝓝 (t + 0)) :=
        tendsto_const_nhds.add tendsto_id
      rw [add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine (ht'.pow 4).mul (hwt.div (tendsto_const_nhds.add (hwt.pow 2)) ?_)
    positivity
  have heq : (fun s : ℝ => s⁻¹ • (f ((t, 0) + (0 + s) • ((1 : ℝ), (1 : ℝ))) -
      f ((t, 0) + (0 : ℝ) • ((1 : ℝ), (1 : ℝ))))) =ᶠ[𝓝[≠] 0]
      fun s => (t + s) ^ 4 * (q s / (1 + q s ^ 2)) := by
    filter_upwards [self_mem_nhdsWithin] with s hs0
    have hs0' : s ≠ 0 := hs0
    simp only [hq, wt, sub_zero, smul_eq_mul, zero_add, zero_smul, add_zero]
    simp only [f, Prod.smul_mk, smul_eq_mul, mul_one, Prod.mk_add_mk, add_zero, zero_add, K,
      K_zero_left, mul_zero, sub_zero]
    have hW : w (t + s) = s * (s⁻¹ * w (t + s)) := by field_simp
    set W := s⁻¹ * w (t + s)
    rw [hW]
    have h1 : 0 < 1 + W ^ 2 := by positivity
    field_simp
    ring
  have h0 := (hd11.congr' heq)
  have := tendsto_nhds_unique h0 hlim
  have hpos : 0 < 1 + c ^ 2 := by positivity
  have : t ^ 4 * (c / (1 + c ^ 2)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 4 ht) (div_ne_zero hc0 hpos.ne')
  exact this (by linarith [‹(0 : ℝ) = t ^ 4 * (c / (1 + c ^ 2))›])

lemma not_def2 : ¬ TwiceDiffDef2 f 0 := by
  rintro ⟨hdiff, -⟩
  have hseq : Tendsto (fun j : ℕ => ((((j : ℝ) * Real.pi)⁻¹, (0 : ℝ)) : ℝ × ℝ)) atTop
      (𝓝 ((0 : ℝ), (0 : ℝ))) := by
    refine Tendsto.prodMk_nhds ?_ tendsto_const_nhds
    exact tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const Real.pi_pos)
  have hev := (hseq.eventually hdiff).and (eventually_ge_atTop 1)
  obtain ⟨j, hj, hj1⟩ := hev.exists
  have hjpos : (0 : ℝ) < j := by exact_mod_cast hj1
  have ht : ((j : ℝ) * Real.pi)⁻¹ ≠ 0 := inv_ne_zero (mul_pos hjpos Real.pi_pos).ne'
  refine not_diff _ ht ?_ ?_ hj
  · rw [inv_inv]; exact Real.sin_nat_mul_pi j
  · rw [inv_inv, Real.cos_nat_mul_pi]
    exact pow_ne_zero _ (by norm_num)

theorem solution : type_of% @OMA.S_mo_351201.main := ⟨f, def1, not_def2⟩

end MO351201

theorem OMA.solution : type_of% @OMA.S_mo_351201.main := MO351201.solution
