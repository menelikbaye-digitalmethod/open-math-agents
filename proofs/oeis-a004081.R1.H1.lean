import OMAReductions.R_oeis_a004081_R1

-- Credit: @JohannesDav

namespace CantrellMid
open OMA.S_oeis_a004081 Filter
open scoped Topology

noncomputable def mid (m : ℕ) : ℝ := m+1/2
noncomputable def corr (A t : ℝ) : ℝ := 1/(24*t^2)+A/t^4
noncomputable def seq (A : ℝ) (m : ℕ) : ℝ :=
  harmonicReal m - Real.log (mid m) - corr A (mid m)

private theorem harmonic_cast (m : ℕ) : harmonicReal m = (harmonic m : ℝ) := by
  simp [harmonicReal, harmonic_eq_sum_Icc, one_div]

private theorem seq_tendsto (A : ℝ) : Tendsto (seq A) atTop (𝓝 eulerGamma) := by
  have upper : Tendsto (fun m : ℕ => harmonicReal m - Real.log (m:ℝ)) atTop
      (𝓝 Real.eulerMascheroniConstant) := by
    simpa only [harmonic_cast] using Real.tendsto_harmonic_sub_log
  have lower : Tendsto (fun m : ℕ => harmonicReal m - Real.log ((m:ℝ)+1)) atTop
      (𝓝 Real.eulerMascheroniConstant) := by
    simpa only [harmonic_cast] using Real.tendsto_harmonic_sub_log_add_one
  have cent : Tendsto (fun m : ℕ => harmonicReal m - Real.log (mid m)) atTop
      (𝓝 Real.eulerMascheroniConstant) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower upper
    · filter_upwards with m
      exact sub_le_sub_left (Real.log_le_log (by dsimp [mid]; positivity)
        (by dsimp [mid]; linarith)) _
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
      exact sub_le_sub_left (Real.log_le_log (by exact_mod_cast Nat.zero_lt_of_lt hm)
        (by dsimp [mid]; linarith)) _
  have mt : Tendsto mid atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have mi : Tendsto (fun m : ℕ => (mid m)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp mt
  have ct : Tendsto (fun m : ℕ => corr A (mid m)) atTop (𝓝 0) := by
    convert (tendsto_const_nhds (x := (24:ℝ)⁻¹)).mul (mi.pow 2) |>.add
      ((tendsto_const_nhds (x := A)).mul (mi.pow 4)) using 1
    · ext m
      simp [corr, div_eq_mul_inv, mul_inv_rev, mul_comm, inv_pow]
    · simp
  rw [show eulerGamma = Real.eulerMascheroniConstant from upper.limUnder_eq]
  unfold seq
  simpa only [seq,sub_zero] using cent.sub ct

theorem sandwich_of_mono (h : Monotone (seq 0)) (h' : Antitone (seq (-(1/96)))) (m : ℕ) :
    let t := mid m
    1/(24*t^2)-1/(96*t^4) ≤ harmonicReal m - Real.log t - eulerGamma ∧
      harmonicReal m - Real.log t - eulerGamma ≤ 1/(24*t^2) := by
  have hu := h.ge_of_tendsto (seq_tendsto _) m
  have hl := h'.le_of_tendsto (seq_tendsto _) m
  dsimp only [seq,corr] at hu hl
  dsimp only
  constructor
  · rw [show -(1 / 96 : ℝ) / mid m ^ 4 = -(1/(96*mid m^4)) by ring] at hl
    linarith
  · simp only [zero_div, add_zero] at hu
    linarith
end CantrellMid


namespace CantrellMid
open OMA.S_oeis_a004081
private noncomputable def q (A x : ℝ) := x^2/24+A*x^4
private noncomputable def g (A u : ℝ) :=
  2*u-Real.log (1+u)+Real.log (1-u)+q A (2*u/(1-u))-q A (2*u/(1+u))

private theorem qderiv (A x : ℝ) : HasDerivAt (q A) (2*x/24+4*A*x^3) x := by
  unfold q
  convert (((hasDerivAt_id x).pow 2).div_const 24).add
    (((hasDerivAt_id x).pow 4).const_mul A) using 1 <;> first | rfl | (dsimp; ring)

private theorem gderiv (A u : ℝ) (h : u ∈ Set.Ioo (-1:ℝ) 1) :
    HasDerivAt (g A) (2-1/(1+u)-1/(1-u)
      +(2*(2*u/(1-u))/24+4*A*(2*u/(1-u))^3)*(2/(1-u)^2)
      -(2*(2*u/(1+u))/24+4*A*(2*u/(1+u))^3)*(2/(1+u)^2)) u := by
  have ha : 1+u ≠ 0 := by linarith [h.1]
  have hb : 1-u ≠ 0 := by linarith [h.2]
  have a := (hasDerivAt_id u).const_add 1
  have b := (hasDerivAt_id u).const_sub 1
  have n := (hasDerivAt_id u).const_mul 2
  have d := (((n.sub (a.log ha)).add (b.log hb)).add
    ((qderiv A _).comp u (n.div b hb))).sub ((qderiv A _).comp u (n.div a ha))
  convert d using 1
  all_goals first | rfl | (dsimp; field_simp; ring)

theorem step_sign (u : ℝ) (hu : 0 ≤ u) (hu' : u < 1) :
    0 ≤ g 0 u ∧ g (-(1/96)) u ≤ 0 := by
  have inc (x : ℝ) (hx : x ∈ Set.Icc 0 u) : x ∈ Set.Ioo (-1:ℝ) 1 :=
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have cont (A : ℝ) : ContinuousOn (g A) (Set.Icc 0 u) :=
    fun x hx => (gderiv A x (inc x hx)).continuousAt.continuousWithinAt
  have p : MonotoneOn (g 0) (Set.Icc 0 u) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc ..) (cont _) (fun x hx => (gderiv _ x (inc x (interior_subset hx))).differentiableAt.differentiableWithinAt)
    intro x hx
    rw [interior_Icc] at hx
    have h := inc x ⟨hx.1.le,hx.2.le⟩
    rw [(gderiv 0 x h).deriv]
    have a : 0 < 1-x := by linarith [h.2]
    have b : 0 < 1+x := by linarith [hx.1]
    have eq : 2-1/(1+x)-1/(1-x)
      +(2*(2*x/(1-x))/24+4*0*(2*x/(1-x))^3)*(2/(1-x)^2)
      -(2*(2*x/(1+x))/24+4*0*(2*x/(1+x))^3)*(2/(1+x)^2) =
      2*x^4*(7-3*x^2)/(3*(1-x)^3*(1+x)^3) := by field_simp; ring
    rw [eq]
    have : 0 < 7-3*x^2 := by nlinarith [mul_pos a b]
    positivity
  have n : AntitoneOn (g (-(1/96))) (Set.Icc 0 u) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc ..) (cont _) (fun x hx => (gderiv _ x (inc x (interior_subset hx))).differentiableAt.differentiableWithinAt)
    intro x hx
    rw [interior_Icc] at hx
    have h := inc x ⟨hx.1.le,hx.2.le⟩
    rw [(gderiv _ x h).deriv]
    have a : 0 < 1-x := by linarith [h.2]
    have b : 0 < 1+x := by linarith [hx.1]
    have eq : 2-1/(1+x)-1/(1-x)
      +(2*(2*x/(1-x))/24+4*(-(1/96))*(2*x/(1-x))^3)*(2/(1-x)^2)
      -(2*(2*x/(1+x))/24+4*(-(1/96))*(2*x/(1+x))^3)*(2/(1+x)^2) =
      -(2*x^4*(3*x^6+11*x^2*(1-x^2)+26*x^2+3)/(3*(1-x)^5*(1+x)^5)) := by field_simp; ring
    rw [eq, neg_nonpos]
    have : 0 < 1-x^2 := by nlinarith [mul_pos a b]
    positivity
  have zz (A : ℝ) : g A 0 = 0 := by simp [g,q]
  exact ⟨by simpa only [zz] using p ⟨le_rfl,hu⟩ ⟨hu,le_rfl⟩ hu, by simpa only [zz] using n ⟨le_rfl,hu⟩ ⟨hu,le_rfl⟩ hu⟩

private theorem advance_eq (A : ℝ) (m : ℕ) :
    seq A (m+1)-seq A m = g A (1/(2*((m:ℝ)+1))) := by
  let t := mid m
  let u := 1/(2*((m:ℝ)+1))
  have ht : 0 < t := by dsimp [t,mid]; positivity
  have hu : 0 < u := by dsimp [u]; positivity
  have hm : (0:ℝ) < m+1 := by positivity
  have hn : mid (m+1) = t+1 := by simp [t,mid]; ring
  have ha : 1+u = (t+1)/((m:ℝ)+1) := by dsimp [t,mid,u]; field_simp; ring
  have hb : 1-u = t/((m:ℝ)+1) := by dsimp [t,mid,u]; field_simp; ring
  have hv : 2*u = 1/((m:ℝ)+1) := by dsimp [u]; field_simp
  have hq (x : ℝ) (hx : 0 < x) : q A (1/x) = corr A x := by
    dsimp [q,corr]; field_simp
  have ha' : 2*u/(1+u) = 1/(t+1) := by rw [hv,ha]; field_simp
  have hb' : 2*u/(1-u) = 1/t := by rw [hv,hb]; field_simp
  have hs : harmonicReal (m+1) = harmonicReal m + 1/((m:ℝ)+1) := by
    simp [harmonicReal, Finset.sum_Icc_succ_top]
  change seq A (m+1)-seq A m = g A u
  rw [g, ha',hb', hq _ ht, hq _ (show 0<t+1 by linarith)]
  simp only [seq, hn, ← show t = mid m from rfl, hs,
    hv,ha,hb,Real.log_div ht.ne' hm.ne',
    Real.log_div (show t+1 ≠ 0 by linarith) hm.ne']
  ring

theorem seq_signs : Monotone (seq 0) ∧ Antitone (seq (-(1/96))) := by
  have s (m : ℕ) := step_sign (1/(2*((m:ℝ)+1))) (by positivity)
    (by apply (div_lt_one (by positivity)).mpr; linarith [Nat.cast_nonneg (α := ℝ) m])
  constructor
  · apply monotone_nat_of_le_succ
    intro m
    have h := (s m).1
    rw [← advance_eq] at h
    linarith
  · apply antitone_nat_of_succ_le
    intro m
    have h := (s m).2
    rw [← advance_eq] at h
    linarith

end CantrellMid


namespace CantrellMid
open OMA.S_oeis_a004081

private theorem exp_log_split (a t : ℝ) (ht : 0 < t) :
    Real.exp a = Real.exp eulerGamma * t * Real.exp (a - Real.log t - eulerGamma) := by
  nth_rw 1 [show a = eulerGamma + Real.log t + (a - Real.log t - eulerGamma) by ring]
  rw [Real.exp_add, Real.exp_add, Real.exp_log ht]

theorem from_sandwich (sandwich : ∀ m : ℕ, 1 ≤ m →
    let t : ℝ := m + 1/2
    let v := harmonicReal m - Real.log t - eulerGamma
    1/(24*t^2)-1/(96*t^4) ≤ v ∧ v ≤ 1/(24*t^2)) :
    let c := Real.exp eulerGamma
    16/9 < c ∧ c < 9/5 ∧ ∀ m : ℕ, 1 ≤ m →
      let t : ℝ := m + 1/2
      |Real.exp (harmonicReal m) - c * (t + 1/(24*t))| ≤ 1/(4*(m:ℝ)^2) := by
  let c := Real.exp eulerGamma
  have cp : 0 < c := Real.exp_pos _
  let v₁ := 1 - Real.log (3/2) - eulerGamma
  have hv₁ : 4/243 ≤ v₁ ∧ v₁ ≤ 1/54 := by
    have h := sandwich 1 le_rfl
    norm_num [harmonicReal] at h
    dsimp [v₁]
    exact ⟨h.1, by linarith [h.2]⟩
  have elow : 1 + 4/243 ≤ Real.exp v₁ := by linarith [Real.add_one_le_exp v₁, hv₁.1]
  have ehi : Real.exp v₁ ≤ 54/53 := by
    apply (Real.exp_bound_div_one_sub_of_interval (by linarith [hv₁.1]) (by linarith [hv₁.2])).trans
    apply (div_le_iff₀ (by linarith [hv₁.2])).mpr
    linarith [hv₁.2]
  have split : Real.exp 1 = c*(3/2)*Real.exp v₁ := exp_log_split 1 (3/2) (by norm_num)
  have clo : 16/9 < c := by
    have he := Real.exp_one_gt_d9
    linarith [mul_le_mul_of_nonneg_left ehi (show 0 ≤ c*(3/2) by positivity)]
  have chi : c < 9/5 := by
    have he := Real.exp_one_lt_d9
    linarith [mul_le_mul_of_nonneg_left elow (show 0 ≤ c*(3/2) by positivity)]
  refine ⟨clo,chi,?_⟩
  intro m hm
  let t : ℝ := m + 1/2
  let v := harmonicReal m - Real.log t - eulerGamma
  let s := 1/(24*t^2)
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have ht : 1 ≤ t := by dsimp [t]; linarith
  have tp : 0 < t := by linarith
  have tp2 : 1 ≤ t^2 := one_le_pow₀ ht
  have hs := sandwich m hm
  change s - 1/(96*t^4) ≤ v ∧ v ≤ s at hs
  have vp : 0 ≤ v := by
    apply le_trans _ hs.1
    dsimp [s]
    rw [sub_nonneg]
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right tp2 (sq_nonneg t)]
  have su : s ≤ 1 := by
    dsimp [s]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have ve := Real.exp_bound' vp (hs.2.trans su) (n := 2) (by decide)
  norm_num [Finset.sum_range_succ] at ve
  have hsq : v^2 ≤ s^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hs.2) (show 0 ≤ s+v by linarith [hs.2])]
  have diff : |Real.exp v - (1+s)| ≤ 1/(96*t^4) := by
    rw [abs_le]
    constructor
    · linarith [Real.add_one_le_exp v, hs.1]
    · have eq : 6*s^2 = 1/(96*t^4) := by dsimp [s]; field_simp; ring
      linarith [hs.2, sq_nonneg s]
  have eq : t*(1+s) = t + 1/(24*t) := by dsimp [s]; field_simp
  change |Real.exp (harmonicReal m) - c * (t + 1/(24*t))| ≤ _
  rw [exp_log_split (harmonicReal m) t tp, ← eq]
  change |c*t*Real.exp v-c*(t*(1+s))| ≤ _
  rw [show c*t*Real.exp v-c*(t*(1+s)) = c*t*(Real.exp v-(1+s)) by ring,
    abs_mul, abs_of_pos (mul_pos cp tp)]
  apply (mul_le_mul_of_nonneg_left diff (mul_pos cp tp).le).trans
  have hmpos : 0 < (m:ℝ) := by linarith
  have hm2 : (m:ℝ)^2 ≤ t^2 := by dsimp [t]; nlinarith
  calc
    c*t*(1/(96*t^4)) = c/(96*t^3) := by field_simp
    _ ≤ 1/(4*(m:ℝ)^2) := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      nlinarith [mul_le_mul_of_nonneg_right chi.le (sq_nonneg (m:ℝ)),
        mul_le_mul_of_nonneg_right ht (sq_nonneg t)]

end CantrellMid

theorem OMA.solution : OMA.R_oeis_a004081_R1.H1 := by
  apply CantrellMid.from_sandwich
  intro m _
  exact CantrellMid.sandwich_of_mono CantrellMid.seq_signs.1 CantrellMid.seq_signs.2 m
