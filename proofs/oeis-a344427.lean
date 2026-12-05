import OMAStatements.S_oeis_a344427
import Mathlib

/-!
# Iterating the zeta function on the real line

The key fact is that u (zeta(1+u) - 1) is strictly decreasing for u > 0.  Writing
u (n+1)^(-1-u) = p_n(u) r_n(u) with p_n(u) = n^(-u) - (n+1)^(-u), the p_n form a probability
distribution whose tail n^(-u) decreases with u, while r_n(u) decreases with u and
increases with n (secant slopes of convex functions).  Hence zeta(zeta(x)) > x above the
fixed point.
-/

open Filter Topology

namespace ZetaIt

noncomputable def X (n : ℕ) : ℝ := ((n:ℝ) + 2) / (n + 1)
noncomputable def r (n : ℕ) (u : ℝ) : ℝ := u / (((n:ℝ) + 2) * (X n ^ u - 1))
noncomputable def q (n : ℕ) (u : ℝ) : ℝ := ((n:ℝ) + 1) ^ (-u)
noncomputable def A (u : ℝ) : ℝ := ∑' n : ℕ, ((n:ℝ) + 2) ^ (-(1 + u))

lemma X_gt (n : ℕ) : 1 < X n := by unfold X; rw [lt_div_iff₀ (by positivity)]; linarith

lemma Xpow_gt (n : ℕ) (u : ℝ) (hu : 0 < u) : 0 < X n ^ u - 1 := by
  have := Real.one_lt_rpow (X_gt n) hu; linarith

lemma q_eq (n : ℕ) (u : ℝ) : q n u - q (n + 1) u = ((n:ℝ) + 2) ^ (-u) * (X n ^ u - 1) := by
  unfold q X
  have h2 : (0:ℝ) < (n:ℝ) + 2 := by positivity
  have h1 : (0:ℝ) < (n:ℝ) + 1 := by positivity
  rw [Real.div_rpow h2.le h1.le, Real.rpow_neg h2.le, Real.rpow_neg h1.le, Real.rpow_neg (by positivity)]
  have e : ((n + 1 : ℕ):ℝ) + 1 = n + 2 := by push_cast; ring
  rw [e]
  have a1 : ((n:ℝ) + 2) ^ u ≠ 0 := by positivity
  have a2 : ((n:ℝ) + 1) ^ u ≠ 0 := by positivity
  field_simp

lemma pr_eq (n : ℕ) (u : ℝ) (hu : 0 < u) : (q n u - q (n + 1) u) * r n u = u * ((n:ℝ) + 2) ^ (-(1 + u)) := by
  have h2 : (0:ℝ) < (n:ℝ) + 2 := by positivity
  have h := Xpow_gt n u hu
  rw [q_eq]; unfold r
  rw [neg_add, Real.rpow_add h2, Real.rpow_neg_one]
  field_simp

lemma r_anti_u (n : ℕ) (u v : ℝ) (hu : 0 < u) (huv : u < v) : r n v < r n u := by
  have hX := X_gt n
  set c := Real.log (X n) with hc
  have hc0 : 0 < c := Real.log_pos hX
  have hv : 0 < v := hu.trans huv
  have e : ∀ w : ℝ, X n ^ w = Real.exp (c * w) := fun w => Real.rpow_def_of_pos (by linarith) w
  have h := strictConvexOn_exp.secant_strict_mono (a := 0) (x := c * u) (y := c * v) (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _) (by positivity) (by positivity) (by nlinarith)
  rw [Real.exp_zero, sub_zero, sub_zero, ← e, ← e, div_lt_div_iff₀ (by positivity) (by positivity)] at h
  have hu1 := Xpow_gt n u hu
  have hv1 := Xpow_gt n v hv
  unfold r
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have h3 : c * ((X n ^ u - 1) * v) < c * ((X n ^ v - 1) * u) := by linarith
  have h4 := lt_of_mul_lt_mul_left h3 hc0.le
  have h2 : (0:ℝ) < (n:ℝ) + 2 := by positivity
  nlinarith

lemma slope_eq (n : ℕ) (u : ℝ) : ((n:ℝ) + 2) * (X n ^ u - 1) = (X n ^ (1 + u) - 1 ^ (1 + u)) / (X n - 1) - 1 := by
  have hX := X_gt n
  have h1 : (0:ℝ) < (n:ℝ) + 1 := by positivity
  have e : X n - 1 = 1 / ((n:ℝ) + 1) := by unfold X; field_simp; ring
  rw [Real.one_rpow, Real.rpow_add (by linarith), Real.rpow_one, e]
  have e2 : X n = ((n:ℝ) + 2) / (n + 1) := rfl
  generalize X n ^ u = y
  rw [e2]; field_simp; ring

lemma r_mono_n (n : ℕ) (u : ℝ) (hu : 0 < u) : r n u ≤ r (n + 1) u := by
  have hX := X_gt n
  have hX1 := X_gt (n + 1)
  have hle : X (n + 1) ≤ X n := by
    unfold X; push_cast
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have h := (convexOn_rpow (show (1:ℝ) ≤ 1 + u by linarith)).secant_mono (a := 1) (x := X (n + 1)) (y := X n) (by simp) (by simp; linarith) (by simp; linarith) (by linarith) (by linarith) hle
  have e := slope_eq n u
  have e1 := slope_eq (n + 1) u
  have p0 : 0 < ((n:ℝ) + 2) * (X n ^ u - 1) := mul_pos (by positivity) (Xpow_gt n u hu)
  have p1 : 0 < (((n + 1 : ℕ):ℝ) + 2) * (X (n + 1) ^ u - 1) := mul_pos (by positivity) (Xpow_gt (n + 1) u hu)
  unfold r
  refine div_le_div_of_nonneg_left hu.le p1 ?_
  rw [e, e1]; linarith

lemma r_le (n : ℕ) (u : ℝ) (hu : 0 < u) : 0 ≤ r n u ∧ r n u ≤ 1 := by
  have hX := X_gt n
  have p0 : 0 < ((n:ℝ) + 2) * (X n ^ u - 1) := mul_pos (by positivity) (Xpow_gt n u hu)
  refine ⟨div_nonneg hu.le p0.le, ?_⟩
  unfold r
  rw [div_le_one p0]
  have h := one_add_mul_self_le_rpow_one_add (s := 1 / ((n:ℝ) + 1)) (by have : (0:ℝ) ≤ 1 / ((n:ℝ) + 1) := by positivity
                                                                        linarith) (p := 1 + u) (by linarith)
  have e : 1 + 1 / ((n:ℝ) + 1) = X n := by unfold X; field_simp; ring
  rw [e] at h
  rw [slope_eq, Real.one_rpow]
  have e2 : X n - 1 = 1 / ((n:ℝ) + 1) := by rw [← e]; ring
  rw [e2, le_sub_iff_add_le, le_div_iff₀ (by positivity)]
  linarith

lemma A_summable (u : ℝ) (hu : 0 < u) : Summable (fun n : ℕ => ((n:ℝ) + 2) ^ (-(1 + u))) := by
  have h := (Real.summable_nat_rpow (p := -(1 + u))).2 (by linarith)
  have := (summable_nat_add_iff 2).2 h
  refine this.congr fun n => ?_
  push_cast; rfl

/-- Summation by parts. -/
lemma abel (ρ : ℕ → ℝ) (u : ℝ) (N : ℕ) : ∑ n ∈ Finset.range N, (q n u - q (n + 1) u) * ρ n
    = ρ 0 + ∑ n ∈ Finset.range N, (ρ (n + 1) - ρ n) * q (n + 1) u - ρ N * q N u := by
  induction N with
  | zero => simp [q]
  | succ N ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]; ring

lemma q_tend (u : ℝ) (hu : 0 < u) : Tendsto (fun N : ℕ => q N u) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop hu).comp (tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop)
  exact h

theorem h_anti (u v : ℝ) (hu : 0 < u) (huv : u < v) : v * A v < u * A u := by
  have hv := hu.trans huv
  have su := A_summable u hu
  have sv := A_summable v hv
  -- an intermediate sum
  have hmid : ∀ n : ℕ, (q n v - q (n + 1) v) * r n u = ((n:ℝ) + 2) ^ (-v) * (X n ^ v - 1) * r n u := fun n => by rw [q_eq]
  have pos : ∀ n : ℕ, 0 < q n v - q (n + 1) v := fun n => by
    rw [q_eq]; exact mul_pos (by positivity) (Xpow_gt n v hv)
  have key1 : ∀ n : ℕ, v * ((n:ℝ) + 2) ^ (-(1 + v)) < (q n v - q (n + 1) v) * r n u := fun n => by
    rw [← pr_eq n v hv]
    exact mul_lt_mul_of_pos_left (r_anti_u n u v hu huv) (pos n)
  have key2 : ∀ N : ℕ, ∑ n ∈ Finset.range N, (q n v - q (n + 1) v) * r n u ≤ ∑ n ∈ Finset.range N, (q n u - q (n + 1) u) * r n u + q N u := by
    intro N
    rw [abel, abel]
    have h1 : ∑ n ∈ Finset.range N, (r (n + 1) u - r n u) * q (n + 1) v ≤ ∑ n ∈ Finset.range N, (r (n + 1) u - r n u) * q (n + 1) u := by
      refine Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left ?_ (by have := r_mono_n n u hu; linarith)
      unfold q
      exact Real.rpow_le_rpow_of_exponent_le (by push_cast; have : (0:ℝ) ≤ n := by positivity
                                                 linarith) (by linarith)
    have h2 := r_le N u hu
    have h3 : 0 ≤ q N v := by unfold q; positivity
    have h4 : 0 ≤ q N u := by unfold q; positivity
    nlinarith [mul_nonneg h2.1 h3]
  -- pass to the limit
  have Lu : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, (q n u - q (n + 1) u) * r n u + q N u) atTop (𝓝 (u * A u)) := by
    have h1 := (su.hasSum.tendsto_sum_nat).const_mul u
    have h2 := h1.add (q_tend u hu)
    rw [add_zero] at h2
    refine h2.congr fun N => ?_
    rw [Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun n _ => (pr_eq n u hu).symm
  have Lv : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, v * ((n:ℝ) + 2) ^ (-(1 + v))) atTop (𝓝 (v * A v)) := by
    refine ((sv.hasSum.tendsto_sum_nat).const_mul v).congr fun N => ?_
    rw [Finset.mul_sum]
  set gap := (q 0 v - q 1 v) * r 0 u - v * (((0:ℕ):ℝ) + 2) ^ (-(1 + v)) with hgap
  have hg : 0 < gap := by have := key1 0; rw [hgap]; linarith
  have hle : v * A v + gap ≤ u * A u := by
    refine le_of_tendsto_of_tendsto (Lv.add_const gap) Lu ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    refine le_trans ?_ (key2 N)
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    rw [Finset.sum_range_succ' _ M, Finset.sum_range_succ' _ M]
    have : ∑ k ∈ Finset.range M, v * (((k + 1 : ℕ):ℝ) + 2) ^ (-(1 + v)) ≤ ∑ k ∈ Finset.range M, (q (k + 1) v - q (k + 1 + 1) v) * r (k + 1) u :=
      Finset.sum_le_sum fun k _ => (key1 (k + 1)).le
    rw [hgap]; linarith
  linarith

lemma zeta_eq (x : ℝ) (hx : 1 < x) : OMA.S_oeis_a344427.zetaR x = 1 + A (x - 1) := by
  unfold OMA.S_oeis_a344427.zetaR
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by simpa using hx)]
  have e : ∀ n : ℕ, 1 / ((n:ℂ) + 1) ^ (x:ℂ) = (((((n:ℝ) + 1) ^ (-x) : ℝ)) : ℂ) := by
    intro n
    rw [Real.rpow_neg (by positivity), Complex.ofReal_inv, Complex.ofReal_cpow (by positivity)]
    push_cast; rw [one_div]
  simp_rw [e]
  rw [← Complex.ofReal_tsum, Complex.ofReal_re]
  have hs : Summable (fun n : ℕ => ((n:ℝ) + 1) ^ (-x)) := by
    have h := (Real.summable_nat_rpow (p := -x)).2 (by linarith)
    refine ((summable_nat_add_iff 1).2 h).congr fun n => ?_
    push_cast; rfl
  rw [hs.tsum_eq_zero_add]
  unfold A
  congr 1
  · simp
  · refine tsum_congr fun n => ?_
    push_cast
    congr 1 <;> ring

lemma A_pos (u : ℝ) (hu : 0 < u) : 0 < A u :=
  (A_summable u hu).tsum_pos (fun n => by positivity) 0 (by positivity)

lemma A_anti (u v : ℝ) (hu : 0 < u) (huv : u < v) : A v < A u := by
  have h := h_anti u v hu huv
  have h2 := A_pos v (hu.trans huv)
  by_contra hc
  nlinarith [not_lt.1 hc]

end ZetaIt

open ZetaIt in
theorem OMA.solution : type_of% @OMA.S_oeis_a344427.main := by
  intro α hα hfix s0 hs0
  set Z := OMA.S_oeis_a344427.zetaR with hZ
  have hα0 : 0 < α - 1 := by linarith
  have hAα : A (α - 1) = α - 1 := by have := zeta_eq α hα; rw [← hZ, hfix] at this; linarith
  have Zgt : ∀ x, 1 < x → 1 < Z x := fun x hx => by rw [hZ, zeta_eq x hx]; have := A_pos (x - 1) (by linarith); linarith
  have Zanti : ∀ x y, 1 < x → x < y → Z y < Z x := fun x y hx hxy => by
    rw [hZ, zeta_eq x hx, zeta_eq y (hx.trans hxy)]
    have := A_anti (x - 1) (y - 1) (by linarith) (by linarith); linarith
  have step : ∀ x, α < x → x < Z (Z x) := by
    intro x hx
    have hx1 : 1 < x := hα.trans hx
    have h1 := Zanti α x hα hx
    rw [hfix] at h1
    have hz := zeta_eq x hx1
    rw [← hZ] at hz
    have hw : 0 < A (x - 1) := A_pos _ (by linarith)
    have hlt : A (x - 1) < x - 1 := by linarith
    have h2 := h_anti (A (x - 1)) (x - 1) hw hlt
    have h3 : x - 1 < A (A (x - 1)) := by
      have : A (x - 1) * (x - 1) < A (x - 1) * A (A (x - 1)) := by linarith
      exact lt_of_mul_lt_mul_left this hw.le
    have h4 := zeta_eq (Z x) (Zgt x hx1)
    rw [← hZ] at h4
    have e : Z x - 1 = A (x - 1) := by linarith
    rw [e] at h4
    linarith
  set o := OMA.S_oeis_a344427.orbit s0 with ho
  have osucc : ∀ n, o (n + 1) = Z (o n) := fun n => by
    rw [ho]; unfold OMA.S_oeis_a344427.orbit; rw [Function.iterate_succ_apply']
  have o0 : o 0 = s0 := rfl
  have ev : ∀ n, α < o (2 * n) := by
    intro n
    induction n with
    | zero => rw [mul_zero, o0]; exact hs0
    | succ n ih =>
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, osucc, osucc]
      exact ih.trans (step _ ih)
  have evs : ∀ n, o (2 * n) < o (2 * (n + 1)) := fun n => by
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, osucc, osucc]; exact step _ (ev n)
  have hmono : StrictMono (fun n : ℕ => o (2 * n)) := strictMono_nat_of_lt_succ evs
  have hcont : ∀ x : ℝ, 1 < x → ContinuousAt Z x := by
    intro x hx
    have h1 : ContinuousAt (fun y : ℝ => riemannZeta (y : ℂ)) x := by
      refine ContinuousAt.comp (g := riemannZeta) ?_ Complex.continuous_ofReal.continuousAt
      exact (differentiableAt_riemannZeta (by exact_mod_cast hx.ne')).continuousAt
    exact Complex.continuous_re.continuousAt.comp h1
  have htop : Tendsto (fun n : ℕ => o (2 * n)) atTop atTop := by
    rcases tendsto_atTop_of_monotone hmono.monotone with h | ⟨L, hL⟩
    · exact h
    · exfalso
      have hge : ∀ n, o (2 * n) ≤ L := fun n => hmono.monotone.ge_of_tendsto hL n
      have hαL : α < L := lt_of_lt_of_le (ev 0) (hge 0)
      have hL1 : 1 < L := hα.trans hαL
      have c1 : ContinuousAt (fun x => Z (Z x)) L := ContinuousAt.comp (g := Z) (hcont _ (Zgt L hL1)) (hcont L hL1)
      have h1 : Tendsto (fun n : ℕ => Z (Z (o (2 * n)))) atTop (𝓝 (Z (Z L))) := c1.tendsto.comp hL
      have h2 : Tendsto (fun n : ℕ => o (2 * (n + 1))) atTop (𝓝 L) := hL.comp (tendsto_add_atTop_nat 1)
      have h3 : (fun n : ℕ => Z (Z (o (2 * n)))) = fun n : ℕ => o (2 * (n + 1)) := by
        funext n; rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, osucc, osucc]
      rw [h3] at h1
      have := tendsto_nhds_unique h1 h2
      have := step L hαL
      linarith
  refine ⟨hmono, ?_, ?_, htop, ?_⟩
  · refine strictAnti_nat_of_succ_lt fun n => ?_
    change o (2 * (n + 1) + 1) < o (2 * n + 1)
    rw [osucc, osucc]
    exact Zanti _ _ (hα.trans (ev n)) (evs n)
  · change o (0 + 1) < α
    rw [osucc, o0]
    have := Zanti α s0 hα hs0
    rwa [hfix] at this
  · change Tendsto (fun n : ℕ => o (2 * n + 1)) atTop (𝓝 1)
    have e : ∀ n, o (2 * n + 1) = 1 + A (o (2 * n) - 1) := fun n => by
      rw [osucc, hZ, zeta_eq _ (hα.trans (ev n))]
    simp_rw [e]
    have hlim : Tendsto (fun n : ℕ => A (o (2 * n) - 1)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => (α - 1) * A (α - 1) / (o (2 * n) - 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop (-1) htop)
      refine squeeze_zero (fun n => (A_pos _ (by have := ev n; linarith)).le) (fun n => ?_) h1
      have := h_anti (α - 1) (o (2 * n) - 1) hα0 (by have := ev n; linarith)
      rw [le_div_iff₀ (by have := ev n; linarith)]
      linarith
    simpa using hlim.const_add 1
