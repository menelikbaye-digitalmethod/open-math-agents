import OMAStatements.S_mo_327943
import Mathlib

open Set Filter
open scoped ContDiff Topology

namespace OMA.S_mo_327943

private theorem smooth_at_positive {n : ℕ} {u : ℝ × Space n → ℝ}
    (hu : IsBoundedSolution u) {t : ℝ} (ht : 0 < t) (x : Space n) :
    ContDiffAt ℝ ∞ u (t, x) :=
  hu.1.contDiffAt <| mem_of_superset
    ((isOpen_lt continuous_const continuous_fst).mem_nhds (show (t, x) ∈
      {p : ℝ × Space n | 0 < p.1} from ht)) (fun p hp => show 0 ≤ p.1 from le_of_lt hp)

private theorem second_nonpos {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hmax : ∀ s : ℝ, f s ≤ f 0) : iteratedDeriv 2 f 0 ≤ 0 := by
  by_contra! hp
  have hn : {s : ℝ | 0 < iteratedDeriv 2 f s} ∈ 𝓝 0 :=
    (isOpen_lt continuous_const (hf.continuous_iteratedDeriv' 2)).mem_nhds hp
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hn
  have hconv : StrictConvexOn ℝ (Metric.ball (0 : ℝ) r) f := by
    apply strictConvexOn_of_deriv2_pos' (convex_ball _ _) hf.continuous.continuousOn
    intro s hs
    rw [← iteratedDeriv_eq_iterate]
    exact hsub hs
  have hleft : -(r / 2) ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos (by linarith)]
    linarith
  have hright : r / 2 ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
    linarith
  have hm := hconv.2 hleft hright (show -(r / 2) ≠ r / 2 by linarith)
    (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num)
    (show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num)
  simp only [smul_eq_mul] at hm
  rw [show (1 : ℝ) / 2 * -(r / 2) + 1 / 2 * (r / 2) = 0 by ring] at hm
  linarith [hmax (-(r / 2)), hmax (r / 2)]

private theorem quadratic_second (b c : ℝ) :
    iteratedDeriv 2 (fun s : ℝ => c + b * s + s ^ 2) 0 = 2 := by
  have hd (s : ℝ) :
      HasDerivAt (fun x : ℝ => c + b * x + x ^ 2) (b + 2 * s) s := by
    have h1 : HasDerivAt (fun x : ℝ => c + b * x) b s := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id s).const_mul b).const_add c
    have h2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * s) s := by
      simpa using (hasDerivAt_pow 2 s)
    exact h1.add h2
  have hd' : deriv (fun s : ℝ => c + b * s + s ^ 2) = fun s => b + 2 * s :=
    funext fun s => (hd s).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd']
  simp

private theorem line_penalty {n : ℕ} (x : Space n) (i : Fin n) (a : ℝ) :
    ContDiff ℝ 2 (fun s : ℝ => 1 + ‖x + s • EuclideanSpace.basisFun (Fin n) ℝ i‖ ^ 2 + a) ∧
    iteratedDeriv 2 (fun s : ℝ => 1 + ‖x + s • EuclideanSpace.basisFun (Fin n) ℝ i‖ ^ 2 + a) 0 = 2 := by
  have he : ‖EuclideanSpace.basisFun (Fin n) ℝ i‖ = 1 :=
    (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.norm_eq_one i
  have hEq : (fun s : ℝ => 1 + ‖x + s • EuclideanSpace.basisFun (Fin n) ℝ i‖ ^ 2 + a) =
      fun s : ℝ => (1 + ‖x‖ ^ 2 + a) + (2 * x i) * s + s ^ 2 := by
    funext s
    rw [norm_add_sq_real, real_inner_smul_right, EuclideanSpace.inner_basisFun_real,
      norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs]
    ring
  rw [hEq]
  exact ⟨by fun_prop, quadratic_second _ _⟩

end OMA.S_mo_327943

open OMA.S_mo_327943

theorem OMA.solution : type_of% @OMA.S_mo_327943.main := by
  intro n yPlus yMinus _ hyMinus u₁ u₂ hu₁ hu₂ hu₁initial hu₂initial t₀ ht₀ x₀
  by_contra! hcontra
  obtain ⟨B₁, hB₁, hbound₁⟩ := hu₁.2.1
  obtain ⟨B₂, hB₂, hbound₂⟩ := hu₂.2.1
  let B := B₁ + B₂
  have hB : 0 ≤ B := add_nonneg hB₁ hB₂
  let w : ℝ × Space n → ℝ := fun p => Real.exp (-B * p.1) * (u₂ p - u₁ p)
  have hw (t : ℝ) (ht : 0 ≤ t) (x : Space n) : w (t, x) ≤ B := by
    have he : Real.exp (-B * t) ≤ 1 := Real.exp_le_one_iff.mpr (by rw [neg_mul]; exact neg_nonpos.mpr (mul_nonneg hB ht))
    have hv : u₂ (t, x) - u₁ (t, x) ≤ B := by
      dsimp [B]
      linarith [(abs_le.mp (hbound₁ t ht x)).1, (abs_le.mp (hbound₂ t ht x)).2]
    calc
      _ ≤ Real.exp (-B * t) * B := mul_le_mul_of_nonneg_left hv (Real.exp_nonneg _)
      _ ≤ 1 * B := mul_le_mul_of_nonneg_right he hB
      _ = _ := one_mul _
  have hw0 : 0 < w (t₀, x₀) := mul_pos (Real.exp_pos _) (sub_pos.mpr hcontra)
  let rate : ℝ := 2 * (n : ℝ) + 1
  have hrate : 0 < rate := by dsimp [rate]; positivity
  let scale : ℝ := 1 + ‖x₀‖ ^ 2 + rate * t₀
  have hscale : 0 < scale := by dsimp [scale]; positivity
  let ε := w (t₀, x₀) / (2 * scale)
  have hε : 0 < ε := by dsimp [ε]; positivity
  let g : ℝ × Space n → ℝ := fun p => w p - ε * (1 + ‖p.2‖ ^ 2 + rate * p.1)
  have hpos : 0 < g (t₀, x₀) := by
    change 0 < w (t₀, x₀) - ε * scale
    rw [show ε * scale = w (t₀, x₀) / 2 by dsimp [ε]; field_simp]
    linarith
  let T := t₀ + (B + 1) / (ε * rate) + 1
  let R := ‖x₀‖ + (B + 1) / ε + 1
  have htT : t₀ < T := by dsimp [T]; linarith [show 0 ≤ (B + 1) / (ε * rate) by positivity]
  have hR : 0 < R := by dsimp [R]; positivity
  have hxr : ‖x₀‖ ≤ R := by dsimp [R]; linarith [show 0 ≤ (B + 1) / ε by positivity]
  have hR1 : 1 ≤ R := by dsimp [R]; linarith [norm_nonneg x₀, show 0 ≤ (B + 1) / ε by positivity]
  have hTr : B < ε * (rate * T) := by
    have ht' : (B + 1) / (ε * rate) < T := by dsimp [T]; linarith
    nlinarith only [(div_lt_iff₀ (show 0 < ε * rate by positivity)).mp ht']
  have hRε : B < ε * R := by
    have hr' : (B + 1) / ε < R := by dsimp [R]; linarith [norm_nonneg x₀]
    nlinarith only [(div_lt_iff₀ hε).mp hr']
  have g_initial (x : Space n) : g (0, x) < 0 := by
    have hnon := hyMinus.2.2 x
    dsimp [g, w]
    rw [hu₁initial, hu₂initial]
    simp only [mul_zero, Real.exp_zero, one_mul, add_zero]
    have hp : 0 < ε * (1 + ‖x‖ ^ 2) := by positivity
    linarith
  have g_final (x : Space n) : g (T, x) < 0 := by
    have hp : ε * (rate * T) ≤ ε * (1 + ‖x‖ ^ 2 + rate * T) :=
      mul_le_mul_of_nonneg_left (by linarith [sq_nonneg ‖x‖]) hε.le
    change w (T, x) - ε * (1 + ‖x‖ ^ 2 + rate * T) < 0
    linarith [hw T (ht₀.trans htT.le) x]
  have g_outside (t : ℝ) (ht : 0 ≤ t) (x : Space n) (hx : R < ‖x‖) : g (t, x) < 0 := by
    have hnorm : ‖x‖ ≤ ‖x‖ ^ 2 := by
      nlinarith [mul_nonneg (norm_nonneg x) (sub_nonneg.mpr (hR1.trans hx.le))]
    have hP : ε * R ≤ ε * (1 + ‖x‖ ^ 2 + rate * t) := by
      apply mul_le_mul_of_nonneg_left _ hε.le
      linarith [hx.le.trans hnorm, mul_nonneg hrate.le ht]
    change w (t, x) - ε * (1 + ‖x‖ ^ 2 + rate * t) < 0
    linarith [hw t ht x]
  let K : Set (ℝ × Space n) := Icc 0 T ×ˢ Metric.closedBall 0 R
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have h0mem : (t₀, x₀) ∈ K := ⟨⟨ht₀, htT.le⟩, by simpa [Metric.mem_closedBall] using hxr⟩
  have hKslab : K ⊆ slab n := fun _ hp => hp.1.1
  have hc₁ := hu₁.1.continuousOn.mono hKslab
  have hc₂ := hu₂.1.continuousOn.mono hKslab
  have hcg : ContinuousOn g K := by dsimp [g, w]; fun_prop
  obtain ⟨⟨t, x⟩, hmem, hmax⟩ := hK.exists_isMaxOn ⟨_, h0mem⟩ hcg
  have hgmax : 0 < g (t, x) := hpos.trans_le (hmax h0mem)
  have htlo : 0 < t := by
    by_contra! hn
    have he : t = 0 := le_antisymm hn hmem.1.1
    rw [he] at hgmax
    exact (not_lt_of_ge (g_initial x).le) hgmax
  have hthi : t < T := by
    by_contra! hn
    have he : t = T := le_antisymm hmem.1.2 hn
    rw [he] at hgmax
    exact (not_lt_of_ge (g_final x).le) hgmax
  have hmaxT : IsLocalMax (fun s => g (s, x)) t := by
    apply IsMaxOn.isLocalMax (s := Icc 0 T) _ (Icc_mem_nhds htlo hthi)
    exact fun s hs => hmax ⟨hs, hmem.2⟩
  have hmaxX (y : Space n) : g (t, y) ≤ g (t, x) := by
    by_cases hy : ‖y‖ ≤ R
    · exact hmax ⟨hmem.1, by simpa [Metric.mem_closedBall] using hy⟩
    · exact (g_outside t htlo.le y (lt_of_not_ge hy)).le.trans hgmax.le
  have hvpos : 0 < u₂ (t, x) - u₁ (t, x) := by
    have hpen : 0 < ε * (1 + ‖x‖ ^ 2 + rate * t) := by positivity
    have hwpos : 0 < w (t, x) := by
      change 0 < w (t, x) - ε * (1 + ‖x‖ ^ 2 + rate * t) at hgmax
      linarith
    exact pos_of_mul_pos_right hwpos (Real.exp_nonneg _)
  let E := Real.exp (-B * t)
  let L₁ := lap (fun y => u₁ (t, y)) x
  let L₂ := lap (fun y => u₂ (t, y)) x
  have htime (u : ℝ × Space n → ℝ) (hu : IsBoundedSolution u) :
      HasDerivAt (fun s => u (s, x)) (timeDerivative u t x) t := by
    have hc : ContDiffAt ℝ ∞ (fun s : ℝ => u (s, x)) t :=
      (smooth_at_positive hu htlo x).comp t (by fun_prop)
    exact (hc.differentiableAt (by simp)).hasDerivAt
  have hgt : HasDerivAt (fun s => g (s, x))
      (E * (L₂ - L₁) - E * ((B + u₁ (t, x) + u₂ (t, x)) * (u₂ (t, x) - u₁ (t, x))) - ε * rate) t := by
    have hexp := ((hasDerivAt_id t).const_mul (-B)).exp
    have hp := ((hasDerivAt_id t).const_mul rate).const_add (1 + ‖x‖ ^ 2)
    have hraw : HasDerivAt (fun s => g (s, x))
        (E * (-B * 1) * (u₂ (t, x) - u₁ (t, x)) +
          E * (timeDerivative u₂ t x - timeDerivative u₁ t x) - ε * (rate * 1)) t :=
      (hexp.mul ((htime u₂ hu₂).sub (htime u₁ hu₁))).sub (hp.const_mul ε)
    rw [hu₁.2.2 t htlo x, hu₂.2.2 t htlo x, sq_abs, sq_abs] at hraw
    have heq : E * (-B * 1) * (u₂ (t, x) - u₁ (t, x)) +
        E * ((L₂ - u₂ (t, x) ^ 2) - (L₁ - u₁ (t, x) ^ 2)) - ε * (rate * 1) =
        E * (L₂ - L₁) - E * ((B + u₁ (t, x) + u₂ (t, x)) * (u₂ (t, x) - u₁ (t, x))) - ε * rate := by
      ring
    rw [← heq]
    exact hraw
  have hzero := hmaxT.hasDerivAt_eq_zero hgt
  have hsecond (i : Fin n) :
      E * (iteratedDeriv 2 (fun s : ℝ => u₂ (t, x + s • EuclideanSpace.basisFun (Fin n) ℝ i)) 0 -
            iteratedDeriv 2 (fun s : ℝ => u₁ (t, x + s • EuclideanSpace.basisFun (Fin n) ℝ i)) 0) ≤ 2 * ε := by
    let line := fun s : ℝ => x + s • EuclideanSpace.basisFun (Fin n) ℝ i
    let v₁ := fun s : ℝ => u₁ (t, line s)
    let v₂ := fun s : ℝ => u₂ (t, line s)
    let P := fun s : ℝ => 1 + ‖line s‖ ^ 2 + rate * t
    have smooth_line (u : ℝ × Space n → ℝ) (hu : IsBoundedSolution u) :
        ContDiff ℝ 2 (fun s : ℝ => u (t, line s)) := by
      refine contDiff_iff_contDiffAt.mpr fun s => ?_
      have hc := (smooth_at_positive hu htlo (line s)).comp s
        (show ContDiffAt ℝ ∞ (fun s : ℝ => (t, line s)) s by dsimp [line]; fun_prop)
      exact hc.of_le (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))
    have hv₁ : ContDiff ℝ 2 v₁ := smooth_line u₁ hu₁
    have hv₂ : ContDiff ℝ 2 v₂ := smooth_line u₂ hu₂
    obtain ⟨hp, hp2⟩ := line_penalty x i (rate * t)
    have hp' : ContDiff ℝ 2 P := hp
    have hp2' : iteratedDeriv 2 P 0 = 2 := hp2
    let F := fun s : ℝ => E * (v₂ s - v₁ s) - ε * P s
    have hF : ContDiff ℝ 2 F :=
      (contDiff_const.mul (hv₂.sub hv₁)).sub (contDiff_const.mul hp')
    have hmaxF (s : ℝ) : F s ≤ F 0 := by
      change g (t, line s) ≤ g (t, line 0)
      simpa [line] using hmaxX (line s)
    have hle := second_nonpos hF hmaxF
    change iteratedDeriv 2 ((fun s : ℝ => E * (v₂ - v₁) s) - (fun s : ℝ => ε * P s)) 0 ≤ 0 at hle
    have hA : ContDiffAt ℝ 2 (fun s : ℝ => E * (v₂ - v₁) s) 0 :=
      (contDiff_const.mul (hv₂.sub hv₁)).contDiffAt
    have hB' : ContDiffAt ℝ 2 (fun s : ℝ => ε * P s) 0 := (contDiff_const.mul hp').contDiffAt
    rw [iteratedDeriv_sub hA hB',
      iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
      iteratedDeriv_sub hv₂.contDiffAt hv₁.contDiffAt, hp2'] at hle
    change E * (iteratedDeriv 2 v₂ 0 - iteratedDeriv 2 v₁ 0) ≤ _
    linarith
  have hLap : E * (L₂ - L₁) ≤ 2 * ε * (n : ℝ) := by
    dsimp only [L₂, L₁, lap]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) fun i _ => hsecond i
    simpa [nsmul_eq_mul, mul_comm, mul_left_comm] using hsum
  have hreact : 0 ≤ B + u₁ (t, x) + u₂ (t, x) := by
    dsimp [B]
    linarith [(abs_le.mp (hbound₁ t htlo.le x)).1, (abs_le.mp (hbound₂ t htlo.le x)).1]
  have hterm := mul_nonneg (show 0 ≤ E from Real.exp_nonneg _) (mul_nonneg hreact hvpos.le)
  dsimp only [rate] at hzero
  nlinarith only [hLap, hterm, hzero, hε]
