import OMAStatements.S_mo_361263
import Mathlib

/-!
Disproof for MathOverflow 361263, in dimension 3.

Ω is the open unit ball of the l^1 norm in R^3 (an octahedron, a bounded Lipschitz domain).
Fix a smooth bump Ψ with Ψ = 1 near 0 and support in the ball of radius 2. Put a_k = 4^(-k),
c_k = (1 - a_k) e_0 and b_k(x) = Ψ(8 (x - c_k) / a_k), supported in the closed ball T_k of
centre c_k and radius a_k / 4. The T_k are pairwise disjoint, contained in Ω, and accumulate
only at the boundary point e_0. The function u = sum of the b_k is smooth in Ω (the sum is
locally finite there), the finite sums are test functions, and since
∫ |∇ b_k|^2 ≤ C a_k^(-2) vol(T_k) = C' a_k is summable, the finite sums converge to u in H^1.
But u(c_k) = 1 and u((1 - a_k / 2) e_0) = 0, both sequences tending to e_0, so u has no
continuous extension to the closure of Ω.
-/

namespace OMA.P361263

open Filter Topology Metric Set MeasureTheory
open scoped ContDiff ENNReal

abbrev E := EuclideanSpace ℝ (Fin 3)

/-- Functions with pairwise disjoint supports and summable squared L^2 norms: the finite sums
converge in L^2 to the pointwise sum. -/
theorem key {F : Type*} [NormedAddCommGroup F] (μ : Measure E) (f : ℕ → E → F)
    (hf : ∀ k, Continuous (f k))
    (hdisj : ∀ x k l, f k x ≠ 0 → f l x ≠ 0 → k = l) (c : ℕ → ℝ≥0∞)
    (hc : ∀ k, ∫⁻ x, ‖f k x‖ₑ ^ 2 ∂μ ≤ c k) (hsum : ∑' k, c k ≠ ⊤) :
    Tendsto (fun n => ∫⁻ x, ‖(∑ k ∈ Finset.range n, f k x) - ∑' k, f k x‖ₑ ^ 2 ∂μ)
      atTop (𝓝 0) := by
  have hpt : ∀ n x, ‖(∑ k ∈ Finset.range n, f k x) - ∑' k, f k x‖ₑ ^ 2
      ≤ ∑' k, ‖f (k + n) x‖ₑ ^ 2 := by
    intro n x
    by_cases h : ∃ k0, f k0 x ≠ 0
    · obtain ⟨k0, hk0⟩ := h
      have hz : ∀ l, l ≠ k0 → f l x = 0 := fun l hl => by
        by_contra h'; exact hl (hdisj x l k0 h' hk0)
      have hU : ∑' k, f k x = f k0 x := tsum_eq_single k0 (fun l hl => hz l hl)
      by_cases hn : k0 < n
      · have hS : ∑ k ∈ Finset.range n, f k x = f k0 x :=
          Finset.sum_eq_single_of_mem k0 (Finset.mem_range.2 hn) (fun l _ hl => hz l hl)
        rw [hS, hU, sub_self]; simp
      · have hS : ∑ k ∈ Finset.range n, f k x = 0 :=
          Finset.sum_eq_zero (fun l hl => hz l (by have := Finset.mem_range.1 hl; omega))
        rw [hS, hU, zero_sub, enorm_neg]
        have h2 : k0 = (k0 - n) + n := by omega
        calc ‖f k0 x‖ₑ ^ 2 = ‖f ((k0 - n) + n) x‖ₑ ^ 2 := by rw [← h2]
          _ ≤ _ := ENNReal.le_tsum (f := fun k => ‖f (k + n) x‖ₑ ^ 2) (k0 - n)
    · push Not at h
      simp [h]
  have hle : ∀ n, ∫⁻ x, ‖(∑ k ∈ Finset.range n, f k x) - ∑' k, f k x‖ₑ ^ 2 ∂μ
      ≤ ∑' k, c (k + n) := by
    intro n
    calc _ ≤ ∫⁻ x, ∑' k, ‖f (k + n) x‖ₑ ^ 2 ∂μ := lintegral_mono (hpt n)
      _ = ∑' k, ∫⁻ x, ‖f (k + n) x‖ₑ ^ 2 ∂μ :=
          lintegral_tsum (fun k => ((hf (k + n)).enorm.measurable.pow_const 2).aemeasurable)
      _ ≤ _ := ENNReal.tsum_le_tsum (fun k => hc (k + n))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (ENNReal.tendsto_sum_nat_add c hsum) (fun n => by simp) hle

theorem lint_bound {F : Type*} [NormedAddCommGroup F] (μ : Measure E) (f : E → F) (T : Set E)
    (hT : MeasurableSet T) (B : ℝ) (hB : ∀ x, ‖f x‖ ≤ B) (h0 : ∀ x, x ∉ T → f x = 0) :
    ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ ≤ ENNReal.ofReal (B ^ 2) * μ T := by
  rw [← lintegral_indicator_const hT]
  apply lintegral_mono
  intro x
  by_cases hx : x ∈ T
  · rw [indicator_of_mem hx]
    show ‖f x‖ₑ ^ 2 ≤ _
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hB x) 2)
  · simp [h0 x hx]

noncomputable def Psi : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩

noncomputable def a (k : ℕ) : ℝ := (1 / 4 : ℝ) ^ k

noncomputable def e0 : E := EuclideanSpace.single 0 1

noncomputable def cen (k : ℕ) : E := (1 - a k) • e0

noncomputable def b (k : ℕ) (x : E) : ℝ := Psi ((a k / 8)⁻¹ • (x - cen k))

def T (k : ℕ) : Set E := closedBall (cen k) (a k / 4)

noncomputable def y (k : ℕ) : E := (1 - a k / 2) • e0

def Om : Set E := {x | ∑ i, |x i| < 1}

theorem a_pos (k : ℕ) : 0 < a k := by unfold a; positivity

theorem a_le_one (k : ℕ) : a k ≤ 1 := by
  unfold a; exact pow_le_one₀ (by norm_num) (by norm_num)

theorem a_anti {k l : ℕ} (h : k ≤ l) : a l ≤ a k := by
  unfold a; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h

theorem a_lt {k l : ℕ} (h : k < l) : a l ≤ a k / 4 := by
  have h1 : a l ≤ a (k + 1) := a_anti h
  have h2 : a (k + 1) = a k / 4 := by unfold a; rw [pow_succ]; ring
  linarith

theorem a_tendsto : Tendsto a atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

theorem e0_apply (i : Fin 3) : e0 i = if i = 0 then 1 else 0 := by
  simp [e0]

theorem cen_apply (k : ℕ) (i : Fin 3) : cen k i = (1 - a k) * (if i = 0 then 1 else 0) := by
  simp [cen, e0_apply]

theorem y_apply (k : ℕ) (i : Fin 3) : y k i = (1 - a k / 2) * (if i = 0 then 1 else 0) := by
  simp [y, e0_apply]

theorem coord {k : ℕ} {x : E} (hx : x ∈ T k) (i : Fin 3) : |x i - cen k i| ≤ a k / 4 := by
  have h1 : ‖(x - cen k) i‖ ≤ ‖x - cen k‖ := PiLp.norm_apply_le (x - cen k) i
  have h2 : ‖x - cen k‖ ≤ a k / 4 := by
    have := mem_closedBall.1 hx
    rwa [dist_eq_norm] at this
  have h3 : ‖(x - cen k) i‖ = |x i - cen k i| := by simp [Real.norm_eq_abs]
  linarith

theorem coord0 {k : ℕ} {x : E} (hx : x ∈ T k) :
    3 / 4 * a k ≤ 1 - x 0 ∧ 1 - x 0 ≤ 5 / 4 * a k := by
  have h := coord hx 0
  rw [cen_apply] at h
  simp only [if_true, mul_one] at h
  rw [abs_le] at h
  constructor <;> linarith [h.1, h.2]

theorem T_disj {k l : ℕ} {x : E} (hk : x ∈ T k) (hl : x ∈ T l) : k = l := by
  have h1 := coord0 hk
  have h2 := coord0 hl
  rcases lt_trichotomy k l with h | h | h
  · have := a_lt h
    linarith [a_pos k, a_pos l, h1.1, h2.2]
  · exact h
  · have := a_lt h
    linarith [a_pos k, a_pos l, h1.2, h2.1]

theorem T_sub (k : ℕ) : T k ⊆ Om := by
  intro x hx
  have h0 := coord hx 0
  have h1 := coord hx 1
  have h2 := coord hx 2
  rw [cen_apply] at h0 h1 h2
  simp at h0 h1 h2
  have ha := a_pos k
  have ha1 := a_le_one k
  rw [abs_le] at h0
  show ∑ i, |x i| < 1
  rw [Fin.sum_univ_three]
  have : |x 0| ≤ 1 - a k + a k / 4 := by rw [abs_le]; constructor <;> linarith [h0.1, h0.2]
  linarith

theorem cen_mem (k : ℕ) : cen k ∈ T k := by
  have := a_pos k
  simp [T]
  positivity

theorem y_notMem (k l : ℕ) : y k ∉ T l := by
  intro h
  have h1 := coord0 h
  rw [y_apply] at h1
  simp only [if_true, mul_one] at h1
  rcases lt_trichotomy k l with h' | h' | h'
  · have := a_lt h'
    linarith [a_pos k, a_pos l, h1.1, h1.2]
  · subst h'
    linarith [a_pos k, h1.1, h1.2]
  · have := a_lt h'
    linarith [a_pos k, a_pos l, h1.1, h1.2]

theorem y_mem (k : ℕ) : y k ∈ Om := by
  show ∑ i, |y k i| < 1
  rw [Fin.sum_univ_three]
  simp only [y_apply]
  have ha := a_pos k
  have ha1 := a_le_one k
  simp
  rw [abs_lt]; constructor <;> linarith

theorem b_smooth (k : ℕ) : ContDiff ℝ ∞ (b k) := by
  unfold b
  have h : ContDiff ℝ ∞ (fun x : E => (a k / 8)⁻¹ • (x - cen k)) := by fun_prop
  exact Psi.contDiff.comp h

theorem b_zero (k : ℕ) (x : E) (hx : x ∉ T k) : b k x = 0 := by
  unfold b
  apply Psi.zero_of_le_dist
  have ha := a_pos k
  have h1 : a k / 4 < ‖x - cen k‖ := by
    have : ¬ dist x (cen k) ≤ a k / 4 := fun h => hx (mem_closedBall.2 h)
    rw [dist_eq_norm] at this
    exact not_le.1 this
  rw [dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg (by positivity)]
  show (2 : ℝ) ≤ (a k / 8)⁻¹ * ‖x - cen k‖
  rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
  linarith

theorem tsupp_b (k : ℕ) : tsupport (b k) ⊆ T k := by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  by_contra h
  exact hx (b_zero k x h)

theorem fderiv_zero (k : ℕ) (x : E) (hx : x ∉ T k) : fderiv ℝ (b k) x = 0 := by
  by_contra h
  exact hx (tsupp_b k (support_fderiv_subset ℝ (Function.mem_support.2 h)))

theorem b_cen (k : ℕ) : b k (cen k) = 1 := by
  unfold b
  apply Psi.one_of_mem_closedBall
  simp [Psi]

theorem b_le (k : ℕ) (x : E) : ‖b k x‖ ≤ 1 * (a k / 8)⁻¹ := by
  have ha := a_pos k
  have ha1 := a_le_one k
  have h1 : ‖b k x‖ ≤ 1 := by
    unfold b
    rw [Real.norm_of_nonneg Psi.nonneg]
    exact Psi.le_one
  have h2 : (1 : ℝ) ≤ (a k / 8)⁻¹ := by
    rw [one_le_inv₀ (by positivity)]; linarith
  linarith

theorem fderiv_le : ∃ M : ℝ, 0 ≤ M ∧ ∀ k x, ‖fderiv ℝ (b k) x‖ ≤ M * (a k / 8)⁻¹ := by
  have hc : Continuous (fderiv ℝ (Psi : E → ℝ)) :=
    (Psi.contDiff (n := 1)).continuous_fderiv (by simp)
  obtain ⟨M, hM⟩ := hc.bounded_above_of_compact_support (Psi.hasCompactSupport.fderiv (𝕜 := ℝ))
  refine ⟨M, (norm_nonneg _).trans (hM 0), fun k x => ?_⟩
  have ha := a_pos k
  have h1 : HasFDerivAt (fun x : E => (a k / 8)⁻¹ • (x - cen k))
      ((a k / 8)⁻¹ • ContinuousLinearMap.id ℝ E) x :=
    ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const (cen k)).fun_const_smul ((a k / 8)⁻¹)
  have h2 : HasFDerivAt (Psi : E → ℝ) (fderiv ℝ (Psi : E → ℝ) ((a k / 8)⁻¹ • (x - cen k)))
      ((a k / 8)⁻¹ • (x - cen k)) :=
    ((Psi.contDiff (n := 1)).differentiable (by simp)).differentiableAt.hasFDerivAt
  have h3 : fderiv ℝ (b k) x = (fderiv ℝ (Psi : E → ℝ) ((a k / 8)⁻¹ • (x - cen k))).comp
      ((a k / 8)⁻¹ • ContinuousLinearMap.id ℝ E) := (h2.comp x h1).fderiv
  rw [h3]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have h4 : ‖(a k / 8)⁻¹ • ContinuousLinearMap.id ℝ E‖ ≤ (a k / 8)⁻¹ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le
  exact mul_le_mul (hM _) h4 (norm_nonneg _) ((norm_nonneg _).trans (hM 0))

theorem bound_c (B : ℝ) (k : ℕ) :
    ENNReal.ofReal ((B * (a k / 8)⁻¹) ^ 2) * (volume.restrict Om) (T k)
      ≤ ENNReal.ofReal (B ^ 2 * a k) * volume (ball (0 : E) 1) := by
  have ha := a_pos k
  have h1 : (volume.restrict Om) (T k) ≤ volume (T k) :=
    Measure.le_iff'.1 Measure.restrict_le_self _
  have h2 : volume (T k) = ENNReal.ofReal ((a k / 4) ^ 3) * volume (ball (0 : E) 1) := by
    unfold T
    rw [Measure.addHaar_closedBall volume (cen k) (by positivity)]
    simp
  calc _ ≤ ENNReal.ofReal ((B * (a k / 8)⁻¹) ^ 2) * volume (T k) := by gcongr
    _ = _ := by
      rw [h2, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      field_simp
      ring

theorem sum_ne_top (A : ℝ) (hA : 0 ≤ A) (V : ℝ≥0∞) (hV : V ≠ ⊤) :
    ∑' k, ENNReal.ofReal (A * a k) * V ≠ ⊤ := by
  rw [ENNReal.tsum_mul_right]
  apply ENNReal.mul_ne_top _ hV
  have hs : Summable (fun k => A * a k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left A
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg hA (a_pos k).le) hs]
  exact ENNReal.ofReal_ne_top

noncomputable def u (x : E) : ℝ := ∑' k, b k x

noncomputable def phi (n : ℕ) (x : E) : ℝ := ∑ k ∈ Finset.range n, b k x

noncomputable def G (x : E) : E →L[ℝ] ℝ := ∑' k, fderiv ℝ (b k) x

theorem phi_smooth (n : ℕ) : ContDiff ℝ ∞ (phi n) := by
  unfold phi
  exact ContDiff.sum (fun k _ => b_smooth k)

theorem phi_supp (n : ℕ) : HasCompactSupport (phi n) ∧ tsupport (phi n) ⊆ Om := by
  have hK : IsCompact (⋃ k ∈ Finset.range n, T k) :=
    (Finset.range n).isCompact_biUnion (fun k _ => isCompact_closedBall _ _)
  have h0 : ∀ x, x ∉ ⋃ k ∈ Finset.range n, T k → phi n x = 0 := by
    intro x hx
    unfold phi
    apply Finset.sum_eq_zero
    intro k hk
    apply b_zero
    intro h
    exact hx (mem_biUnion hk h)
  refine ⟨HasCompactSupport.intro hK (fun x hx => h0 x hx), ?_⟩
  have h1 : tsupport (phi n) ⊆ ⋃ k ∈ Finset.range n, T k := by
    apply closure_minimal _ hK.isClosed
    intro x hx
    by_contra h
    exact hx (h0 x h)
  refine h1.trans ?_
  intro x hx
  simp only [mem_iUnion] at hx
  obtain ⟨k, -, hk⟩ := hx
  exact T_sub k hk

theorem u_smooth : ContDiffOn ℝ ∞ u Om := by
  intro x hx
  apply ContDiffAt.contDiffWithinAt
  have hx0 : x 0 < 1 := by
    have h1 : ∑ i, |x i| < 1 := hx
    rw [Fin.sum_univ_three] at h1
    linarith [le_abs_self (x 0), abs_nonneg (x 1), abs_nonneg (x 2)]
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < (1 - x 0) / 2 by linarith)
    (show (1 / 4 : ℝ) < 1 by norm_num)
  have hN' : a N < (1 - x 0) / 2 := hN
  have hW : IsOpen {z : E | z 0 < 1 - 5 / 4 * a N} :=
    isOpen_lt (by fun_prop) continuous_const
  have hxW : x ∈ {z : E | z 0 < 1 - 5 / 4 * a N} := by
    show x 0 < 1 - 5 / 4 * a N
    linarith
  have heq : u =ᶠ[𝓝 x] phi N := by
    filter_upwards [hW.mem_nhds hxW] with z hz
    have hz' : z 0 < 1 - 5 / 4 * a N := hz
    unfold u phi
    apply tsum_eq_sum
    intro k hk
    apply b_zero
    intro h
    have h1 := coord0 h
    have h2 : a k ≤ a N := a_anti (by simpa using hk)
    linarith [h1.2]
  exact (phi_smooth N).contDiffAt.congr_of_eventuallyEq heq

theorem u_cen (k : ℕ) : u (cen k) = 1 := by
  unfold u
  rw [tsum_eq_single k, b_cen]
  intro l hl
  apply b_zero
  intro h
  exact hl (T_disj h (cen_mem k))

theorem u_y (k : ℕ) : u (y k) = 0 := by
  unfold u
  have : ∀ l, b l (y k) = 0 := fun l => b_zero l _ (y_notMem k l)
  simp [this]

theorem cen_tendsto : Tendsto cen atTop (𝓝 e0) := by
  have h : Tendsto (fun k => (1 - a k) • e0) atTop (𝓝 ((1 - 0 : ℝ) • e0)) :=
    (tendsto_const_nhds.sub a_tendsto).smul_const e0
  have hc : cen = fun k => (1 - a k) • e0 := rfl
  rw [hc]
  simpa using h

theorem y_tendsto : Tendsto y atTop (𝓝 e0) := by
  have h : Tendsto (fun k => (1 - a k / 2) • e0) atTop (𝓝 ((1 - 0 / 2 : ℝ) • e0)) :=
    (tendsto_const_nhds.sub (a_tendsto.div_const 2)).smul_const e0
  have hc : y = fun k => (1 - a k / 2) • e0 := rfl
  rw [hc]
  simpa using h

theorem Om_open : IsOpen Om := isOpen_lt (by fun_prop) continuous_const

theorem Om_convex : Convex ℝ Om := by
  intro x hx z hz s t hs ht hst
  have h1 : ∑ i, |x i| < 1 := hx
  have h2 : ∑ i, |z i| < 1 := hz
  show ∑ i, |(s • x + t • z) i| < 1
  rw [Fin.sum_univ_three] at *
  have key : ∀ i : Fin 3, |(s • x + t • z) i| ≤ s * |x i| + t * |z i| := by
    intro i
    have : (s • x + t • z) i = s * x i + t * z i := by simp
    rw [this]
    calc |s * x i + t * z i| ≤ |s * x i| + |t * z i| := abs_add_le _ _
      _ = s * |x i| + t * |z i| := by rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
  have k0 := key 0
  have k1 := key 1
  have k2 := key 2
  have ht' : t = 1 - s := by linarith
  subst ht'
  have hs1 : s ≤ 1 := by linarith
  nlinarith [mul_nonneg hs (sub_nonneg.2 h1.le), mul_nonneg ht (sub_nonneg.2 h2.le)]

theorem Om_bounded : Bornology.IsBounded Om := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : E)]
  refine ⟨3, fun x hx => ?_⟩
  have h1 : ∑ i, |x i| < 1 := hx
  rw [Fin.sum_univ_three] at h1
  rw [mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  have a0 := abs_nonneg (x 0)
  have a1 := abs_nonneg (x 1)
  have a2 := abs_nonneg (x 2)
  rw [Real.sqrt_le_left (by norm_num)]
  nlinarith [sq_abs (x 0), sq_abs (x 1), sq_abs (x 2)]

theorem Om_lip : OMA.S_mo_361263.LipschitzBoundary Om := by
  intro p hp
  have hsum : ∑ i, |p i| = 1 := by
    have h1 : p ∈ closure Om := hp.1
    have h2 : p ∉ Om := by
      have := hp.2
      rwa [Om_open.interior_eq] at this
    have h3 : closure Om ⊆ {x : E | ∑ i, |x i| ≤ 1} :=
      closure_minimal (fun x (hx : ∑ i, |x i| < 1) => (le_of_lt hx : ∑ i, |x i| ≤ 1)) (isClosed_le (by fun_prop) continuous_const)
    have h4 : ∑ i, |p i| ≤ 1 := h3 h1
    have h5 : ¬ ∑ i, |p i| < 1 := h2
    linarith
  obtain ⟨i, hi⟩ : ∃ i, p i ≠ 0 := by
    by_contra h
    push Not at h
    simp [h] at hsum
  obtain ⟨σ, hσ, hσp⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ σ * p i = |p i| := by
    rcases lt_or_gt_of_ne hi with h | h
    · exact ⟨-1, Or.inr rfl, by rw [abs_of_neg h]; ring⟩
    · exact ⟨1, Or.inl rfl, by rw [abs_of_pos h]; ring⟩
  have hσ2 : σ * σ = 1 := by rcases hσ with h | h <;> subst h <;> norm_num
  refine ⟨|p i|, abs_pos.2 hi, σ • EuclideanSpace.single i 1, ?_, 3,
    fun z => 1 - ∑ j, |z j|, ?_, ?_⟩
  · rw [norm_smul, PiLp.norm_single]
    rcases hσ with h | h <;> subst h <;> simp
  · apply LipschitzWith.of_dist_le_mul
    intro z w
    have hj : ∀ j : Fin 3, |z j - w j| ≤ dist z w := by
      intro j
      have h1 : ‖(z - w) j‖ ≤ ‖z - w‖ := PiLp.norm_apply_le (z - w) j
      rw [dist_eq_norm]
      simpa [Real.norm_eq_abs] using h1
    rw [Real.dist_eq, Fin.sum_univ_three, Fin.sum_univ_three]
    have h0 := hj 0
    have h1 := hj 1
    have h2 := hj 2
    have c0 := abs_abs_sub_abs_le_abs_sub (z 0) (w 0)
    have c1 := abs_abs_sub_abs_le_abs_sub (z 1) (w 1)
    have c2 := abs_abs_sub_abs_le_abs_sub (z 2) (w 2)
    rw [abs_le] at c0 c1 c2 ⊢
    simp only [NNReal.coe_ofNat]
    constructor <;> linarith [c0.1, c0.2, c1.1, c1.2, c2.1, c2.2]
  · intro x hx
    have hin : inner ℝ (σ • EuclideanSpace.single i (1 : ℝ)) x = σ * x i := by
      rw [inner_smul_left, EuclideanSpace.inner_single_left]
      simp
    rw [hin]
    have hxi : |x i - p i| < |p i| := by
      have h1 : ‖(x - p) i‖ ≤ ‖x - p‖ := PiLp.norm_apply_le (x - p) i
      have h2 : ‖x - p‖ < |p i| := by
        have := mem_ball.1 hx
        rwa [dist_eq_norm] at this
      have h3 : ‖(x - p) i‖ = |x i - p i| := by simp [Real.norm_eq_abs]
      linarith
    have hpos : |x i| = σ * x i := by
      rw [abs_lt] at hxi
      rcases hσ with h | h <;> subst h
      · rw [one_mul] at hσp ⊢
        exact abs_of_pos (by linarith [hxi.1, hxi.2])
      · have : x i < 0 := by linarith [hxi.1, hxi.2]
        rw [abs_of_neg this]; ring
    have hcoord : ∀ j, (x - (σ * x i) • σ • EuclideanSpace.single i (1 : ℝ)) j
        = if j = i then 0 else x j := by
      intro j
      by_cases hji : j = i
      · subst hji
        simp
        linear_combination (-(x j)) * hσ2
      · simp [hji]
    have hs : ∑ j, |(x - (σ * x i) • σ • EuclideanSpace.single i (1 : ℝ)) j| + |x i|
        = ∑ j, |x j| := by
      simp only [hcoord]
      rw [← Finset.add_sum_erase Finset.univ (fun j => |x j|) (Finset.mem_univ i),
        ← Finset.add_sum_erase Finset.univ (fun j => |if j = i then (0 : ℝ) else x j|)
          (Finset.mem_univ i)]
      have : ∑ j ∈ Finset.univ.erase i, |if j = i then (0 : ℝ) else x j|
          = ∑ j ∈ Finset.univ.erase i, |x j| :=
        Finset.sum_congr rfl (fun j hj => by rw [if_neg (Finset.ne_of_mem_erase hj)])
      rw [this]
      simp
    show ∑ j, |x j| < 1 ↔ _
    constructor
    · intro h; linarith
    · intro h; linarith

end OMA.P361263

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_361263.main) := by
  open OMA.P361263 MeasureTheory in
  intro h
  have hmem : OMA.S_mo_361263.MemH10 Om u := by
    obtain ⟨M, hM0, hM⟩ := fderiv_le
    have hV : volume (Metric.ball (0 : E) 1) ≠ ⊤ := measure_ball_lt_top.ne
    refine ⟨phi, G, fun n => ⟨phi_smooth n, phi_supp n⟩, ?_, ?_⟩
    · refine key (volume.restrict Om) b (fun k => (b_smooth k).continuous) ?_
        (fun k => ENNReal.ofReal (1 ^ 2 * a k) * volume (Metric.ball (0 : E) 1)) ?_ ?_
      · intro x k l hk hl
        refine T_disj (x := x) ?_ ?_
        · by_contra h'; exact hk (b_zero k x h')
        · by_contra h'; exact hl (b_zero l x h')
      · intro k
        exact (lint_bound _ (b k) (T k) Metric.isClosed_closedBall.measurableSet _
          (b_le k) (b_zero k)).trans (bound_c 1 k)
      · exact sum_ne_top _ (by norm_num) _ hV
    · have hfd : ∀ n x, fderiv ℝ (phi n) x = ∑ k ∈ Finset.range n, fderiv ℝ (b k) x := by
        intro n x
        unfold phi
        exact fderiv_fun_sum (fun k _ => ((b_smooth k).differentiable (by simp)).differentiableAt)
      have hk := key (volume.restrict Om) (fun k => fderiv ℝ (b k))
        (fun k => (b_smooth k).continuous_fderiv (by simp)) (by
          intro x k l hk hl
          refine T_disj (x := x) ?_ ?_
          · by_contra h'; exact hk (fderiv_zero k x h')
          · by_contra h'; exact hl (fderiv_zero l x h'))
        (fun k => ENNReal.ofReal (M ^ 2 * a k) * volume (Metric.ball (0 : E) 1))
        (fun k => (lint_bound _ (fderiv ℝ (b k)) (T k) Metric.isClosed_closedBall.measurableSet _
          (hM k) (fderiv_zero k)).trans (bound_c M k))
        (sum_ne_top _ (by positivity) _ hV)
      refine hk.congr (fun n => ?_)
      refine MeasureTheory.lintegral_congr (fun x => ?_)
      rw [hfd]
      rfl
  obtain ⟨v, hv, hvu⟩ := h 3 Om Om_open
    (Om_convex.isConnected ⟨cen 0, T_sub 0 (cen_mem 0)⟩) Om_bounded Om_lip u u_smooth hmem
  have hcl : e0 ∈ closure Om :=
    mem_closure_of_tendsto y_tendsto (Filter.Eventually.of_forall y_mem)
  have hc := hv e0 hcl
  have h1 : Filter.Tendsto (fun k => v (cen k)) Filter.atTop (nhds (v e0)) :=
    hc.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨cen_tendsto,
      Filter.Eventually.of_forall (fun k => subset_closure (T_sub k (cen_mem k)))⟩)
  have h2 : Filter.Tendsto (fun k => v (y k)) Filter.atTop (nhds (v e0)) :=
    hc.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨y_tendsto,
      Filter.Eventually.of_forall (fun k => subset_closure (y_mem k))⟩)
  have h1' : (fun k => v (cen k)) = fun _ => (1 : ℝ) := by
    funext k; rw [hvu _ (T_sub k (cen_mem k)), u_cen]
  have h2' : (fun k => v (y k)) = fun _ => (0 : ℝ) := by
    funext k; rw [hvu _ (y_mem k), u_y]
  rw [h1'] at h1
  rw [h2'] at h2
  have e1 := tendsto_nhds_unique h1 tendsto_const_nhds
  have e2 := tendsto_nhds_unique h2 tendsto_const_nhds
  rw [e1] at e2
  norm_num at e2
