import OMAStatements.S_mo_422745
import Mathlib

namespace OMA.P_mo_422745

open Filter Topology

/-- the holomorphic function exp(-1/(1-z))/(1+z) on the unit disc -/
noncomputable def H : ℂ → ℂ := fun z => Complex.exp (-(1 - z)⁻¹) * (1 + z)⁻¹

/-- its Taylor coefficients at 0 -/
noncomputable def d (n : ℕ) : ℂ := (n.factorial : ℂ)⁻¹ * iteratedDeriv n H 0

/-- the real coefficient sequence -/
noncomputable def a (n : ℕ) : ℝ := (d n).re

/-- the flat smooth extension -/
noncomputable def F : ℝ → ℝ := fun x => expNegInvGlue (1 - x) * (1 + x)⁻¹

/-- the real analytic function on (-1,1) -/
noncomputable def G : ℝ → ℝ := fun x => Real.exp (-(1 - x)⁻¹) * (1 + x)⁻¹

lemma hdiff : DifferentiableOn ℂ H (Metric.ball 0 1) := by
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  have h1 : 1 - z ≠ 0 := by
    intro h
    have hz1 : z = 1 := (sub_eq_zero.mp h).symm
    rw [hz1] at hz
    simp at hz
  have h2 : 1 + z ≠ 0 := by
    intro h
    have hz1 : z = -1 := eq_neg_of_add_eq_zero_right h
    rw [hz1] at hz
    simp at hz
  exact (((differentiableAt_const _).sub differentiableAt_id).inv h1).neg.cexp.mul
    (((differentiableAt_const _).add differentiableAt_id).inv h2)

lemma hasSumC (x : ℝ) (hx : |x| < 1) :
    HasSum (fun n : ℕ => d n * ((x ^ n : ℝ) : ℂ)) (H x) := by
  have hz : (x : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by simpa using hx
  have := Complex.hasSum_taylorSeries_on_ball hdiff hz
  have e : (fun n : ℕ => d n * ((x ^ n : ℝ) : ℂ))
      = fun n : ℕ => (n.factorial : ℂ)⁻¹ • ((x : ℂ) - 0) ^ n • iteratedDeriv n H 0 := by
    funext n
    simp only [d, smul_eq_mul, sub_zero, Complex.ofReal_pow]
    ring
  rw [e]
  exact this

lemma H_real (x : ℝ) : H x = ((G x : ℝ) : ℂ) := by
  simp [H, G]

lemma hasSumR (x : ℝ) (hx : |x| < 1) : HasSum (fun n : ℕ => a n * x ^ n) (G x) := by
  have := Complex.hasSum_re (hasSumC x hx)
  rw [H_real, Complex.ofReal_re] at this
  have e : (fun n : ℕ => a n * x ^ n) = fun n : ℕ => (d n * ((x ^ n : ℝ) : ℂ)).re := by
    funext n
    rw [Complex.re_mul_ofReal]
    rfl
  rw [e]
  exact this

lemma summ (r : ℝ) (h0 : 0 ≤ r) (h1 : r < 1) : Summable (fun n : ℕ => |a n| * r ^ n) := by
  have hs : Summable (fun n : ℕ => d n * ((r ^ n : ℝ) : ℂ)) :=
    (hasSumC r (by rw [abs_of_nonneg h0]; exact h1)).summable
  have hn := summable_norm_iff.mpr hs
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hn
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h0 n)]
  exact mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (pow_nonneg h0 n)

lemma nodiv : ¬ ∃ L : ℝ, Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, a n) atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have ha : Tendsto a atTop (𝓝 0) := by
    have h1 := hL.comp (tendsto_add_atTop_nat 1)
    have h2 := h1.sub hL
    simpa [Finset.sum_range_succ] using h2
  set ε : ℝ := Real.exp (-1) / 2 with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε < 1 := by
    have : Real.exp (-1) < 1 := by
      have h := Real.exp_lt_exp.mpr (show (-1 : ℝ) < 0 by norm_num)
      rwa [Real.exp_zero] at h
    rw [hε]
    linarith
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ha ε hε0
  set g : ℕ → ℝ := fun n => if n ∈ Finset.range N then |a n| else 0 with hg
  set S : ℝ := ∑ n ∈ Finset.range N, g n with hS
  have hg0 : ∀ n, 0 ≤ g n := by
    intro n
    simp only [hg]
    split_ifs
    · exact abs_nonneg _
    · exact le_rfl
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun n _ => hg0 n)
  have hgS : HasSum g S := by
    apply hasSum_sum_of_ne_finset_zero
    intro n hn
    simp only [hg]
    rw [if_neg hn]
  set δ : ℝ := ε / (S + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ < 1 := by
    rw [hδ, div_lt_one (by linarith)]
    linarith
  have hSδ : S * δ < ε := by
    rw [hδ, mul_div_assoc', div_lt_iff₀ (by linarith)]
    nlinarith
  set x : ℝ := 1 - δ with hx
  have hx0 : 0 < x := by rw [hx]; linarith
  have hx1 : x < 1 := by rw [hx]; linarith
  have hsum := hasSumR (-x) (by rw [abs_neg, abs_of_pos hx0]; exact hx1)
  have hgeo : HasSum (fun n : ℕ => ε * x ^ n + g n) (ε * (1 - x)⁻¹ + S) :=
    ((hasSum_geometric_of_lt_one hx0.le hx1).mul_left ε).add hgS
  have hbound : ∀ n, |a n * (-x) ^ n| ≤ ε * x ^ n + g n := by
    intro n
    have hxn : 0 ≤ x ^ n := pow_nonneg hx0.le n
    have hxn1 : x ^ n ≤ 1 := pow_le_one₀ hx0.le hx1.le
    rw [abs_mul, abs_pow, abs_neg, abs_of_pos hx0]
    by_cases hn : n < N
    · have : g n = |a n| := by simp [hg, hn]
      rw [this]
      have h3 : |a n| * x ^ n ≤ |a n| := mul_le_of_le_one_right (abs_nonneg _) hxn1
      have h4 : 0 ≤ ε * x ^ n := by positivity
      linarith
    · have h3 := hN n (not_lt.mp hn)
      rw [Real.dist_eq, sub_zero] at h3
      have h4 : |a n| * x ^ n ≤ ε * x ^ n := mul_le_mul_of_nonneg_right h3.le hxn
      have := hg0 n
      linarith
  have hle : G (-x) ≤ ε * (1 - x)⁻¹ + S :=
    hasSum_le (fun n => (le_abs_self _).trans (hbound n)) hsum hgeo
  have hG : G (-x) = Real.exp (-(1 + x)⁻¹) * (1 - x)⁻¹ := by
    simp only [G]
    congr 2
    · ring
  have hexp : Real.exp (-1) ≤ Real.exp (-(1 + x)⁻¹) := by
    apply Real.exp_le_exp.mpr
    have : (1 + x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    linarith
  have h1x : 1 - x = δ := by rw [hx]; ring
  rw [hG, h1x] at hle
  have h5 : Real.exp (-(1 + x)⁻¹) ≤ ε + S * δ := by
    have h6 := mul_le_mul_of_nonneg_right hle hδ0.le
    have h7 : Real.exp (-(1 + x)⁻¹) * δ⁻¹ * δ = Real.exp (-(1 + x)⁻¹) := by
      field_simp
    have h8 : (ε * δ⁻¹ + S) * δ = ε + S * δ := by
      field_simp
    rw [h7, h8] at h6
    exact h6
  have h9 : Real.exp (-1) = 2 * ε := by rw [hε]; ring
  linarith

lemma F_eq (x : ℝ) (hx : x ∈ Set.Ico (0 : ℝ) 1) : F x = G x := by
  have h : ¬ (1 - x ≤ 0) := by
    have := hx.2
    intro h'
    linarith
  simp [F, G, expNegInvGlue, h]

lemma F_contDiff (k : ℕ) : ContDiffOn ℝ k F (Set.Icc 0 1) := by
  have h1 : ContDiff ℝ k (fun x : ℝ => expNegInvGlue (1 - x)) :=
    (expNegInvGlue.contDiff (n := k)).comp (contDiff_const.sub contDiff_id)
  have h2 : ContDiffOn ℝ k (fun x : ℝ => (1 + x)⁻¹) (Set.Icc 0 1) :=
    (contDiff_const.add contDiff_id).contDiffOn.inv (fun x hx => by
      have := hx.1
      intro h'
      have h'' : 1 + x = 0 := h'
      linarith)
  exact h1.contDiffOn.mul h2

lemma F_contDiffAt (k : ℕ) : ContDiffAt ℝ k F 1 := by
  have h1 : ContDiff ℝ k (fun x : ℝ => expNegInvGlue (1 - x)) :=
    (expNegInvGlue.contDiff (n := k)).comp (contDiff_const.sub contDiff_id)
  have h2 : ContDiffAt ℝ k (fun x : ℝ => (1 + x)⁻¹) 1 :=
    (contDiff_const.add contDiff_id).contDiffAt.inv (by norm_num)
  exact h1.contDiffAt.mul h2

lemma F_flat (k : ℕ) : iteratedDerivWithin k F (Set.Icc 0 1) 1 = 0 := by
  have hc := F_contDiffAt k
  calc iteratedDerivWithin k F (Set.Icc 0 1) 1 = iteratedDeriv k F 1 :=
        iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one) hc
          (Set.right_mem_Icc.mpr zero_le_one)
    _ = iteratedDerivWithin k F (Set.Ici 1) 1 :=
        (iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 1) hc Set.self_mem_Ici).symm
    _ = iteratedDerivWithin k (0 : ℝ → ℝ) (Set.Ici 1) 1 :=
        iteratedDerivWithin_congr (fun x hx => by
          have hx' : (1 : ℝ) - x ≤ 0 := sub_nonpos.mpr hx
          simp [F, expNegInvGlue.zero_of_nonpos hx']) Set.self_mem_Ici
    _ = 0 := iteratedDerivWithin_const_zero

lemma norad (r : ℝ) (hr : 1 < r) : ¬ Summable (fun n : ℕ => |a n| * r ^ n) := by
  intro hs
  have h1 : Summable (fun n : ℕ => |a n|) := by
    refine Summable.of_nonneg_of_le (fun n => abs_nonneg _) (fun n => ?_) hs
    exact le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hr.le)
  have h2 : Summable a := Summable.of_abs h1
  exact nodiv ⟨_, h2.hasSum.tendsto_sum_nat⟩

end OMA.P_mo_422745

theorem OMA.solution : type_of% @OMA.S_mo_422745.main := by
  intro h
  exact OMA.P_mo_422745.nodiv (h OMA.P_mo_422745.a OMA.P_mo_422745.F
    OMA.P_mo_422745.summ OMA.P_mo_422745.norad
    (fun x hx => by
      rw [OMA.P_mo_422745.F_eq x hx]
      exact OMA.P_mo_422745.hasSumR x (by
        rw [abs_of_nonneg hx.1]
        exact hx.2))
    OMA.P_mo_422745.F_contDiff OMA.P_mo_422745.F_flat)
