import OMAStatements.S_oeis_a174846

-- Problem: A174846: E.g.f.: AGM(1, exp(4x)), where AGM(x, y) is the arithmetic-geometric mean of Gauss.
-- Upstream: formal-conjectures statements/oeis-a174846.lean:0 (declaration OMA.S_oeis_a174846.main)
-- Credit: @tmarkovich
-- The value r = Pi/4 is stated without proof in OEIS A174846 (Vaclav Kotesovec, 2019). The desk notes of
-- @KeyJayY (2026-11-29, note 511935) contain an earlier paper proof of the limit. No Lean code of theirs
-- is used here.

section
open MeasureTheory Set Filter
open scoped Topology Real

namespace Pendulum

noncomputable def agmStep (p : ℝ × ℝ) : ℝ × ℝ := ((p.1 + p.2) / 2, Real.sqrt (p.1 * p.2))
noncomputable def agm (x y : ℝ) : ℝ := ⨆ k : ℕ, (agmStep^[k + 1] (x, y)).2

noncomputable def Kl (a b : ℝ) : ℝ := ∫ x in Ioi (0:ℝ), (√((x^2 + a^2) * (x^2 + b^2)))⁻¹
noncomputable def El (a b : ℝ) : ℝ := ∫ θ in (0:ℝ)..(π/2), (√(a^2 * Real.cos θ ^ 2 + b^2 * Real.sin θ ^ 2))⁻¹

theorem El_eq_Kl (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : El a b = Kl a b := by
  have hsub := integral_image_eq_integral_abs_deriv_smul (s := Ioo (0:ℝ) (π/2)) (f := fun θ => b * Real.tan θ)
    (f' := fun θ => b * (1 / Real.cos θ ^ 2)) measurableSet_Ioo
    (fun θ hθ => by
      have hc : Real.cos θ ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩).ne'
      exact ((Real.hasDerivAt_tan hc).const_mul b).hasDerivWithinAt)
    (by
      intro x hx y hy h
      have h' := mul_left_cancel₀ hb.ne' h
      exact Real.injOn_tan ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩ ⟨by linarith [hy.1, Real.pi_pos], hy.2⟩ h')
    (fun x => (√((x^2 + a^2) * (x^2 + b^2)))⁻¹)
  have himg : (fun θ => b * Real.tan θ) '' Ioo (0:ℝ) (π/2) = Ioi 0 := by
    ext x; simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨θ, hθ, rfl⟩
      exact mul_pos hb (Real.tan_pos_of_pos_of_lt_pi_div_two hθ.1 hθ.2)
    · intro hx
      refine ⟨Real.arctan (x/b), ⟨Real.arctan_pos.2 (by positivity), Real.arctan_lt_pi_div_two _⟩, ?_⟩
      rw [Real.tan_arctan]; field_simp
  rw [himg] at hsub
  rw [Kl, hsub, El, intervalIntegral.integral_of_le (by positivity), integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  have hX : 0 < a^2 * Real.cos θ ^ 2 + b^2 * Real.sin θ ^ 2 := by positivity
  simp only [smul_eq_mul]
  rw [abs_of_pos (by positivity)]
  have e : ((b * Real.tan θ)^2 + a^2) * ((b * Real.tan θ)^2 + b^2) =
      (a^2 * Real.cos θ ^ 2 + b^2 * Real.sin θ ^ 2) * (b / Real.cos θ ^ 2)^2 := by
    rw [Real.tan_eq_sin_div_cos]
    have hs := Real.sin_sq_add_cos_sq θ
    field_simp
    linear_combination (a^2 * Real.cos θ ^ 2 + b^2 * Real.sin θ ^ 2) * hs
  rw [e, Real.sqrt_mul hX.le, Real.sqrt_sq (by positivity)]
  have := (Real.sqrt_pos.2 hX).ne'
  field_simp

theorem Kl_even (a b : ℝ) : ∫ u : ℝ, (√((u^2 + a^2) * (u^2 + b^2)))⁻¹ = 2 * Kl a b := by
  have := integral_comp_abs (f := fun u : ℝ => (√((u^2 + a^2) * (u^2 + b^2)))⁻¹)
  simp only [sq_abs] at this
  rw [this, Kl]

theorem Kl_landen (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : Kl ((a+b)/2) (√(a*b)) = Kl a b := by
  have hab : 0 < a * b := mul_pos ha hb
  have hsub := integral_image_eq_integral_abs_deriv_smul (s := Ioi (0:ℝ)) (f := fun x => (x - a*b/x)/2)
    (f' := fun x => (1 + a*b/x^2)/2) measurableSet_Ioi
    (fun x hx => by
      have hx0 : x ≠ 0 := (ne_of_gt hx)
      have h1 : HasDerivAt (fun x : ℝ => a*b/x) (-(a*b)/x^2) x := by
        have := (hasDerivAt_inv hx0).const_mul (a*b)
        simp only [div_eq_mul_inv]
        refine this.congr_deriv ?_
        ring
      refine (((hasDerivAt_id x).sub h1).div_const 2).hasDerivWithinAt.congr_deriv ?_
      ring)
    (by
      intro x hx y hy h
      have hx0 : 0 < x := hx
      have hy0 : 0 < y := hy
      simp only at h
      have h2 : (x - y) * (x*y + a*b) = 0 := by
        field_simp at h; linarith
      rcases mul_eq_zero.1 h2 with h3 | h3
      · linarith
      · have : 0 < x*y + a*b := by positivity
        linarith)
    (fun u => (√((u^2 + ((a+b)/2)^2) * (u^2 + (√(a*b))^2)))⁻¹)
  have himg : (fun x => (x - a*b/x)/2) '' Ioi (0:ℝ) = univ := by
    ext u; simp only [mem_image, mem_univ, iff_true, mem_Ioi]
    have hs : |u| < √(u^2 + a*b) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
    have hp : 0 < u + √(u^2 + a*b) := by linarith [neg_abs_le u]
    refine ⟨u + √(u^2 + a*b), hp, ?_⟩
    have := Real.sq_sqrt (by positivity : 0 ≤ u^2 + a*b)
    rw [div_eq_iff two_ne_zero, sub_eq_iff_eq_add, ← sub_eq_iff_eq_add', eq_div_iff hp.ne']
    linear_combination this
  rw [himg, setIntegral_univ, Kl_even] at hsub
  have : ∫ x in Ioi (0:ℝ), |(1 + a*b/x^2)/2| • (√((((x - a*b/x)/2)^2 + ((a+b)/2)^2) * (((x - a*b/x)/2)^2 + (√(a*b))^2)))⁻¹
      = 2 * Kl a b := by
    rw [Kl, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx0 : 0 < x := hx
    have hY : 0 < (x^2 + a^2) * (x^2 + b^2) := by positivity
    simp only [smul_eq_mul]
    rw [abs_of_pos (by positivity), Real.sq_sqrt hab.le]
    have e : (((x - a*b/x)/2)^2 + ((a+b)/2)^2) * (((x - a*b/x)/2)^2 + a*b) =
        ((x^2 + a^2) * (x^2 + b^2)) * ((x + a*b/x)/(4*x))^2 := by field_simp; ring
    rw [e, Real.sqrt_mul hY.le, Real.sqrt_sq (by positivity)]
    have := (Real.sqrt_pos.2 hY).ne'
    field_simp
    ring
  rw [this] at hsub
  linarith

theorem El_landen (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : El ((a+b)/2) (√(a*b)) = El a b := by
  rw [El_eq_Kl _ _ (by positivity) (by positivity), El_eq_Kl a b ha hb, Kl_landen a b ha hb]

theorem El_bounds (a b : ℝ) (hb : 0 < b) (hab : b ≤ a) : π / (2 * a) ≤ El a b ∧ El a b ≤ π / (2 * b) := by
  have ha : 0 < a := by linarith
  have hc : Continuous fun θ : ℝ => (√(a^2 * Real.cos θ ^ 2 + b^2 * Real.sin θ ^ 2))⁻¹ := by
    refine Continuous.inv₀ (by fun_prop) fun θ => ?_
    apply (Real.sqrt_pos.2 _).ne'
    nlinarith [Real.sin_sq_add_cos_sq θ, mul_pos hb hb, mul_nonneg (by nlinarith : 0 ≤ a^2 - b^2) (sq_nonneg (Real.cos θ))]
  have hp : (0:ℝ) ≤ π/2 := by positivity
  have key : ∀ θ : ℝ, a⁻¹ ≤ (√(a^2 * Real.cos θ ^ 2 + b^2 * Real.sin θ ^ 2))⁻¹ ∧
      (√(a^2 * Real.cos θ ^ 2 + b^2 * Real.sin θ ^ 2))⁻¹ ≤ b⁻¹ := by
    intro θ
    have hs := Real.sin_sq_add_cos_sq θ
    have h0 : 0 ≤ a^2 - b^2 := by nlinarith
    have l1 : b ≤ √(a^2 * Real.cos θ ^ 2 + b^2 * Real.sin θ ^ 2) := by
      apply Real.le_sqrt_of_sq_le; nlinarith [mul_nonneg h0 (sq_nonneg (Real.cos θ))]
    have l2 : √(a^2 * Real.cos θ ^ 2 + b^2 * Real.sin θ ^ 2) ≤ a := by
      rw [Real.sqrt_le_left ha.le]; nlinarith [mul_nonneg h0 (sq_nonneg (Real.sin θ))]
    exact ⟨inv_anti₀ (by linarith) l2, inv_anti₀ hb l1⟩
  constructor
  · have := intervalIntegral.integral_mono_on hp (intervalIntegrable_const (μ := volume) (c := a⁻¹)) (hc.intervalIntegrable 0 (π/2)) (fun θ _ => (key θ).1)
    rw [intervalIntegral.integral_const] at this
    refine le_trans (le_of_eq ?_) this
    rw [smul_eq_mul]; field_simp; ring
  · have := intervalIntegral.integral_mono_on hp (hc.intervalIntegrable 0 (π/2)) (intervalIntegrable_const (μ := volume) (c := b⁻¹)) (fun θ _ => (key θ).2)
    rw [intervalIntegral.integral_const] at this
    refine le_trans this (le_of_eq ?_)
    rw [smul_eq_mul]; field_simp; ring

theorem agm_iter (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (k : ℕ) :
    0 < (agmStep^[k+1] (x, y)).2 ∧ (agmStep^[k+1] (x, y)).2 ≤ (agmStep^[k+1] (x, y)).1 ∧
    El (agmStep^[k+1] (x, y)).1 (agmStep^[k+1] (x, y)).2 = El x y ∧
    (agmStep^[k+1] (x, y)).1 - (agmStep^[k+1] (x, y)).2 ≤ (x + y) / 2 ^ k := by
  have amgm : ∀ a b : ℝ, 0 < a → 0 < b → √(a*b) ≤ (a+b)/2 := by
    intro a b ha hb
    rw [Real.sqrt_le_left (by positivity)]; nlinarith [sq_nonneg (a - b)]
  induction k with
  | zero =>
    simp only [zero_add, Function.iterate_one, agmStep, pow_zero, div_one]
    refine ⟨by positivity, amgm x y hx hy, El_landen x y hx hy, ?_⟩
    have := Real.sqrt_nonneg (x*y)
    linarith
  | succ k ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    rw [Function.iterate_succ_apply']
    set p := agmStep^[k+1] (x, y)
    have hp1 : 0 < p.1 := by linarith
    simp only [agmStep]
    refine ⟨by positivity, amgm _ _ hp1 h1, by rw [El_landen _ _ hp1 h1, h3], ?_⟩
    have : p.2 ≤ √(p.1 * p.2) := by apply Real.le_sqrt_of_sq_le; nlinarith
    rw [pow_succ, ← div_div]
    linarith

theorem agm_gauss (x y : ℝ) (hx : 0 < x) (hy : 0 < y) : agm x y = π / (2 * El x y) := by
  have hE : 0 < El x y := by
    obtain ⟨h1, h2, h3, _⟩ := agm_iter x y hx hy 0
    rw [← h3]
    exact lt_of_lt_of_le (by have := Real.pi_pos; have : 0 < (agmStep^[0+1] (x, y)).1 := by linarith
                             positivity) (El_bounds _ _ h1 h2).1
  have hb : ∀ k : ℕ, (agmStep^[k+1] (x, y)).2 ≤ π / (2 * El x y) ∧ π / (2 * El x y) ≤ (agmStep^[k+1] (x, y)).1 := by
    intro k
    obtain ⟨h1, h2, h3, _⟩ := agm_iter x y hx hy k
    have h0 : 0 < (agmStep^[k+1] (x, y)).1 := by linarith
    obtain ⟨l, u⟩ := El_bounds _ _ h1 h2
    rw [h3] at l u
    rw [div_le_iff₀ (by positivity)] at l
    rw [le_div_iff₀ (by positivity)] at u
    rw [le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
    constructor <;> linarith
  unfold agm
  apply le_antisymm
  · exact ciSup_le fun k => (hb k).1
  · have hbdd : BddAbove (range fun k : ℕ => (agmStep^[k+1] (x, y)).2) := ⟨_, by rintro _ ⟨k, rfl⟩; exact (hb k).1⟩
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨k, hk⟩ := exists_nat_gt ((x+y)/ε)
    have h2k : (k:ℝ) < 2^k := by exact_mod_cast Nat.lt_two_pow_self
    have : (x+y)/2^k ≤ ε := by
      rw [div_le_iff₀ (by positivity)]; rw [div_lt_iff₀ hε] at hk; nlinarith
    have h4 := (agm_iter x y hx hy k).2.2.2
    have := le_ciSup hbdd k
    linarith [(hb k).2]

end Pendulum
end

section
open MeasureTheory Set Filter Complex
open scoped Topology Real ComplexConjugate

namespace Pendulum

theorem El_symm (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : El a b = El b a := by
  rw [El_eq_Kl a b ha hb, El_eq_Kl b a hb ha, Kl, Kl]; simp only [mul_comm]

theorem El_smul (a b s : ℝ) (hs : 0 < s) : El (s * a) (s * b) = s⁻¹ * El a b := by
  rw [El, El, ← intervalIntegral.integral_const_mul]
  congr 1; ext θ
  rw [← mul_inv]; congr 1
  rw [show (s*a)^2 * Real.cos θ ^ 2 + (s*b)^2 * Real.sin θ ^ 2 = s^2 * (a^2 * Real.cos θ ^ 2 + b^2 * Real.sin θ ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le]

theorem El_two (c : ℝ) (hc : 0 < c) : El 1 c = El (((1 + √c)/2)^2) (√(√c * (1 + c)/2)) := by
  have hs := Real.sqrt_pos.2 hc
  rw [← El_landen 1 c one_pos hc, one_mul, ← El_landen _ _ (by positivity) hs]
  have := Real.sq_sqrt hc.le
  congr 1
  · nlinarith
  · congr 1; ring

theorem agm_exp (x : ℝ) : agm 1 (Real.exp (4*x)) = Real.exp (2*x) * (π / (2 * El (((1 + √(Real.cosh (2*x)))/2)^2)
    (√(√(Real.cosh (2*x)) * (1 + Real.cosh (2*x))/2)))) := by
  have hc := Real.cosh_pos (2*x)
  rw [agm_gauss _ _ one_pos (Real.exp_pos _), ← El_two _ hc, ← El_landen 1 _ one_pos (Real.exp_pos _), one_mul]
  have e1 : √(Real.exp (4*x)) = Real.exp (2*x) * 1 := by
    rw [mul_one, show 4*x = 2*x + 2*x by ring, Real.exp_add, Real.sqrt_mul_self (Real.exp_pos _).le]
  have e2 : (1 + Real.exp (4*x))/2 = Real.exp (2*x) * Real.cosh (2*x) := by
    rw [Real.cosh_eq, show 4*x = 2*x + 2*x by ring, Real.exp_add, Real.exp_neg]
    have := Real.exp_pos (2*x)
    field_simp; ring
  rw [e1, e2, El_smul _ _ _ (Real.exp_pos _), El_symm _ _ hc one_pos]
  have := Real.exp_pos (2*x)
  field_simp

noncomputable def Af (w : ℂ) : ℂ := ((1 + w)/2)^4
noncomputable def Bfn (w : ℂ) : ℂ := w * (1 + w^2)/2
noncomputable def Xf (w : ℂ) (θ : ℝ) : ℂ := Af w * ((Real.cos θ ^ 2 : ℝ) : ℂ) + Bfn w * ((Real.sin θ ^ 2 : ℝ) : ℂ)
noncomputable def Nf (w : ℂ) : ℂ := ∫ θ in (0:ℝ)..(π/2), Xf w θ ^ ((-1/2 : ℝ) : ℂ)

/-- the cone `-π < arg z ≤ 0` -/
def Lc (z : ℂ) : Prop := z.im < 0 ∨ (z.im = 0 ∧ 0 < z.re)

def ell (ε : ℝ) (z : ℂ) : ℝ := ε * z.re - z.im

theorem Lc_ell (z : ℂ) (hz : Lc z) : ∃ ε0 > 0, ∀ ε, 0 < ε → ε ≤ ε0 → 0 < ell ε z := by
  rcases hz with h | ⟨h1, h2⟩
  · refine ⟨-z.im / (2 * (|z.re| + 1)), by have := abs_nonneg z.re; apply div_pos <;> linarith, fun ε h0 h1 => ?_⟩
    have ha := abs_nonneg z.re
    rw [le_div_iff₀ (by positivity)] at h1
    have : -(ε * |z.re|) ≤ ε * z.re := by nlinarith [neg_abs_le z.re]
    unfold ell; nlinarith
  · exact ⟨1, one_pos, fun ε h0 _ => by unfold ell; rw [h1]; nlinarith⟩

theorem ell_slit (ε m : ℝ) (hε : 0 < ε) (hm : 0 < m) (z : ℂ) (h : m ≤ ell ε z) : z ∈ slitPlane ∧ m / (ε + 1) ≤ ‖z‖ := by
  constructor
  · rw [mem_slitPlane_iff]
    by_cases hi : z.im = 0
    · left; unfold ell at h; rw [hi] at h; nlinarith
    · exact Or.inr hi
  · rw [div_le_iff₀ (by positivity)]
    have h1 := Complex.abs_re_le_norm z
    have h2 := Complex.abs_im_le_norm z
    have h3 := le_abs_self z.re
    have h4 := neg_abs_le z.im
    unfold ell at h; nlinarith

theorem ell_X (ε m : ℝ) (w : ℂ) (h1 : m ≤ ell ε (Af w)) (h2 : m ≤ ell ε (Bfn w)) (θ : ℝ) : m ≤ ell ε (Xf w θ) := by
  have e : ell ε (Xf w θ) = ell ε (Af w) * Real.cos θ ^ 2 + ell ε (Bfn w) * Real.sin θ ^ 2 := by
    simp only [ell, Xf, add_re, add_im, re_mul_ofReal, im_mul_ofReal]; ring
  rw [e]
  have hs := Real.sin_sq_add_cos_sq θ
  have h3 := add_le_add (mul_le_mul_of_nonneg_right h1 (sq_nonneg (Real.cos θ))) (mul_le_mul_of_nonneg_right h2 (sq_nonneg (Real.sin θ)))
  have h4 : m = m * Real.cos θ ^ 2 + m * Real.sin θ ^ 2 := by rw [← mul_add, add_comm, hs, mul_one]
  linarith

theorem X_cont (w : ℂ) : Continuous (Xf w) := by unfold Xf; fun_prop

theorem Af_cont : Continuous Af := by unfold Af; fun_prop
theorem Bfn_cont : Continuous Bfn := by unfold Bfn; fun_prop

theorem common (w : ℂ) (hA : Lc (Af w)) (hB : Lc (Bfn w)) : ∃ ε m : ℝ, 0 < ε ∧ 0 < m ∧ m < ell ε (Af w) ∧ m < ell ε (Bfn w) := by
  obtain ⟨e1, h1, H1⟩ := Lc_ell _ hA
  obtain ⟨e2, h2, H2⟩ := Lc_ell _ hB
  have he : 0 < min e1 e2 := lt_min h1 h2
  have a := H1 _ he (min_le_left _ _)
  have b := H2 _ he (min_le_right _ _)
  refine ⟨min e1 e2, min (ell (min e1 e2) (Af w)) (ell (min e1 e2) (Bfn w)) / 2, he, by have := lt_min a b; linarith, ?_, ?_⟩
  · have := min_le_left (ell (min e1 e2) (Af w)) (ell (min e1 e2) (Bfn w)); have := lt_min a b; linarith
  · have := min_le_right (ell (min e1 e2) (Af w)) (ell (min e1 e2) (Bfn w)); have := lt_min a b; linarith

theorem Nf_diff_ev (w : ℂ) (hA : Lc (Af w)) (hB : Lc (Bfn w)) : ∀ᶠ v in 𝓝 w, DifferentiableAt ℂ Nf v := by
  obtain ⟨ε, m, hε, hm, h1, h2⟩ := common w hA hB
  set s : Set ℂ := {v | ‖v - w‖ < 1 ∧ m < ell ε (Af v) ∧ m < ell ε (Bfn v)}
  have hso : IsOpen s := by
    have o1 : IsOpen {v : ℂ | ‖v - w‖ < 1} := isOpen_lt (by fun_prop) continuous_const
    have o2 : IsOpen {v : ℂ | m < ell ε (Af v)} := isOpen_lt continuous_const (by
      unfold ell; have := Af_cont; exact ((continuous_re.comp this).const_mul ε).sub (continuous_im.comp this))
    have o3 : IsOpen {v : ℂ | m < ell ε (Bfn v)} := isOpen_lt continuous_const (by
      unfold ell; have := Bfn_cont; exact ((continuous_re.comp this).const_mul ε).sub (continuous_im.comp this))
    exact o1.inter (o2.inter o3)
  have hsw : s ∈ 𝓝 w := hso.mem_nhds ⟨by simp, h1, h2⟩
  have hX : ∀ v ∈ s, ∀ θ, Xf v θ ∈ slitPlane ∧ m / (ε + 1) ≤ ‖Xf v θ‖ := fun v hv θ =>
    ell_slit ε m hε hm _ (ell_X ε m v hv.2.1.le hv.2.2.le θ)
  have hcont : ∀ v ∈ s, ∀ p : ℂ, Continuous fun θ => Xf v θ ^ p := fun v hv p =>
    (X_cont v).cpow continuous_const fun θ => (hX v hv θ).1
  set X' : ℂ → ℝ → ℂ := fun v θ => (2 * ((1+v)/2)^3) * ((Real.cos θ ^ 2 : ℝ) : ℂ) + ((1 + 3 * v^2)/2) * ((Real.sin θ ^ 2 : ℝ) : ℂ)
  set ρ := ‖w‖ + 1
  filter_upwards [hsw] with v0 hv0
  have hs : s ∈ 𝓝 v0 := hso.mem_nhds hv0
  have := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (a := 0) (b := π/2)
    (F := fun v θ => Xf v θ ^ ((-1/2 : ℝ) : ℂ))
    (F' := fun v θ => ((-1/2 : ℝ) : ℂ) * Xf v θ ^ (((-1/2 : ℝ) : ℂ) - 1) * X' v θ)
    (bound := fun _ => (1/2) * (m/(ε+1)) ^ (-3/2 : ℝ) * (2 * ((1+ρ)/2)^3 + (1 + 3*ρ^2)/2)) (x₀ := v0) (s := s) hs
    (by
      filter_upwards [hs] with v hv
      exact (hcont v hv _).aestronglyMeasurable)
    ((hcont v0 hv0 _).intervalIntegrable _ _)
    (by
      refine Continuous.aestronglyMeasurable ?_
      refine ((continuous_const).mul (hcont v0 hv0 _)).mul ?_
      simp only [X']; fun_prop)
    (ae_of_all _ fun θ _ v hv => by
      have hv1 : ‖v‖ ≤ ρ := by
        have : v = (v - w) + w := by ring
        rw [this]; refine (norm_add_le _ _).trans ?_
        have := hv.1; simp only [ρ]; linarith
      have hXn := (hX v hv θ).2
      have hpos : 0 < m/(ε+1) := by positivity
      rw [norm_mul, norm_mul]
      have e1 : ‖((-1/2 : ℝ) : ℂ)‖ = 1/2 := by rw [Complex.norm_real]; norm_num
      have e2 : ‖Xf v θ ^ (((-1/2 : ℝ) : ℂ) - 1)‖ ≤ (m/(ε+1)) ^ (-3/2 : ℝ) := by
        rw [show ((-1/2 : ℝ) : ℂ) - 1 = ((-3/2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_cpow_real]
        exact Real.rpow_le_rpow_of_nonpos hpos hXn (by norm_num)
      have e3 : ‖X' v θ‖ ≤ 2 * ((1+ρ)/2)^3 + (1 + 3*ρ^2)/2 := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul (2 * ((1+v)/2)^3), norm_mul ((1 + 3 * v^2)/2), Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
        have c1 := Real.cos_sq_le_one θ
        have c2 := Real.sin_sq_le_one θ
        have b1 : ‖2 * ((1+v)/2)^3‖ ≤ 2 * ((1+ρ)/2)^3 := by
          rw [norm_mul, norm_pow, norm_div]
          have : ‖1 + v‖ ≤ 1 + ρ := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
          simp only [Complex.norm_ofNat]
          gcongr
        have b2 : ‖(1 + 3 * v^2)/2‖ ≤ (1 + 3*ρ^2)/2 := by
          rw [norm_div]
          have : ‖1 + 3 * v^2‖ ≤ 1 + 3*ρ^2 := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_one, norm_mul, norm_pow]
            simp only [Complex.norm_ofNat]; gcongr
          simp only [Complex.norm_ofNat]
          gcongr
        exact add_le_add ((mul_le_of_le_one_right (norm_nonneg _) c1).trans b1) ((mul_le_of_le_one_right (norm_nonneg _) c2).trans b2)
      rw [e1]; gcongr)
    intervalIntegrable_const
    (ae_of_all _ fun θ _ v hv => by
      have d : HasDerivAt (fun v => Xf v θ) (X' v θ) v := by
        have hA : HasDerivAt Af (2 * ((1+v)/2)^3) v := by
          have h := ((((hasDerivAt_id v).const_add 1).div_const 2).pow 4)
          refine h.congr_deriv ?_
          simp; ring
        have hB : HasDerivAt Bfn ((1 + 3 * v^2)/2) v := by
          have h := ((hasDerivAt_id v).mul (((hasDerivAt_id v).pow 2).const_add 1)).div_const 2
          refine h.congr_deriv ?_
          simp; ring
        exact (hA.mul_const _).add (hB.mul_const _)
      exact d.cpow_const (hX v hv θ).1)
  exact this.2.differentiableAt

theorem Nf_diff (w : ℂ) (hA : Lc (Af w)) (hB : Lc (Bfn w)) : DifferentiableAt ℂ Nf w :=
  (Nf_diff_ev w hA hB).self_of_nhds

/-- sign information -/
theorem cpow_quadrant (z : ℂ) (hz : Lc z) : 0 < (z ^ ((-1/2 : ℝ) : ℂ)).re ∧ 0 ≤ (z ^ ((-1/2 : ℝ) : ℂ)).im ∧
    (z.im < 0 → 0 < (z ^ ((-1/2 : ℝ) : ℂ)).im) := by
  have hz0 : z ≠ 0 := by rintro rfl; rcases hz with h | h <;> simp at h
  have harg : -π < z.arg := Complex.neg_pi_lt_arg z
  have harg0 : z.arg ≤ 0 := by
    rcases hz with h | ⟨h1, h2⟩
    · exact (Complex.arg_neg_iff.2 h).le
    · have : z = (z.re : ℂ) := Complex.ext rfl (by simpa using h1)
      rw [this, arg_ofReal_of_nonneg h2.le]
  have e : z ^ ((-1/2 : ℝ) : ℂ) = ((‖z‖ ^ (-1/2 : ℝ) : ℝ) : ℂ) * cexp (((-(z.arg)/2 : ℝ) : ℂ) * I) := by
    rw [Complex.cpow_def_of_ne_zero hz0, Complex.log, Real.rpow_def_of_pos (norm_pos_iff.2 hz0)]
    rw [ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
  have hn : 0 < ‖z‖ ^ (-1/2 : ℝ) := Real.rpow_pos_of_pos (norm_pos_iff.2 hz0) _
  rw [e, re_ofReal_mul, im_ofReal_mul, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
  refine ⟨mul_pos hn (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩),
    mul_nonneg hn.le (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)), fun h => ?_⟩
  have := Complex.arg_neg_iff.2 h
  exact mul_pos hn (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))

theorem X_Lc (w : ℂ) (hA : Lc (Af w)) (hB : Lc (Bfn w)) (θ : ℝ) : Lc (Xf w θ) := by
  have e1 : (Xf w θ).im = (Af w).im * Real.cos θ ^ 2 + (Bfn w).im * Real.sin θ ^ 2 := by
    simp only [Xf, add_im, im_mul_ofReal]
  have e2 : (Xf w θ).re = (Af w).re * Real.cos θ ^ 2 + (Bfn w).re * Real.sin θ ^ 2 := by
    simp only [Xf, add_re, re_mul_ofReal]
  obtain ⟨ε, m, hε, hm, h1, h2⟩ := common w hA hB
  have hl := ell_X ε m w h1.le h2.le θ
  have a1 : (Af w).im ≤ 0 := by rcases hA with h | h; exacts [h.le, h.1.le]
  have b1 : (Bfn w).im ≤ 0 := by rcases hB with h | h; exacts [h.le, h.1.le]
  have hi : (Xf w θ).im ≤ 0 := by rw [e1]; nlinarith [sq_nonneg (Real.cos θ), sq_nonneg (Real.sin θ)]
  rcases hi.lt_or_eq with h | h
  · exact Or.inl h
  · refine Or.inr ⟨h, ?_⟩
    unfold ell at hl; rw [h] at hl; nlinarith

theorem Nf_int (w : ℂ) (hA : Lc (Af w)) (hB : Lc (Bfn w)) : Continuous fun θ => Xf w θ ^ ((-1/2 : ℝ) : ℂ) := by
  obtain ⟨ε, m, hε, hm, h1, h2⟩ := common w hA hB
  exact (X_cont w).cpow continuous_const fun θ => (ell_slit ε m hε hm _ (ell_X ε m w h1.le h2.le θ)).1

theorem Nf_re_im (w : ℂ) (hA : Lc (Af w)) (hB : Lc (Bfn w)) : (Nf w).re = ∫ θ in (0:ℝ)..(π/2), (Xf w θ ^ ((-1/2 : ℝ) : ℂ)).re ∧
    (Nf w).im = ∫ θ in (0:ℝ)..(π/2), (Xf w θ ^ ((-1/2 : ℝ) : ℂ)).im := by
  have hi := (Nf_int w hA hB).intervalIntegrable (μ := volume) 0 (π/2)
  exact ⟨(Complex.reCLM.intervalIntegral_comp_comm hi).symm, (Complex.imCLM.intervalIntegral_comp_comm hi).symm⟩

theorem Nf_re_pos (w : ℂ) (hA : Lc (Af w)) (hB : Lc (Bfn w)) : 0 < (Nf w).re := by
  rw [(Nf_re_im w hA hB).1]
  exact intervalIntegral.intervalIntegral_pos_of_pos ((continuous_re.comp (Nf_int w hA hB)).intervalIntegrable _ _)
    (fun θ => (cpow_quadrant _ (X_Lc w hA hB θ)).1) (by positivity)

theorem Nf_im_pos (w : ℂ) (hA : Lc (Af w)) (hB : Lc (Bfn w)) (h : (Af w).im < 0) (h' : (Bfn w).im < 0) : 0 < (Nf w).im := by
  rw [(Nf_re_im w hA hB).2]
  refine intervalIntegral.intervalIntegral_pos_of_pos ((continuous_im.comp (Nf_int w hA hB)).intervalIntegrable _ _)
    (fun θ => (cpow_quadrant _ (X_Lc w hA hB θ)).2.2 ?_) (by positivity)
  have e1 : (Xf w θ).im = (Af w).im * Real.cos θ ^ 2 + (Bfn w).im * Real.sin θ ^ 2 := by
    simp only [Xf, add_im, im_mul_ofReal]
  rw [e1]
  have hs := Real.sin_sq_add_cos_sq θ
  rcases eq_or_ne (Real.cos θ) 0 with hc | hc
  · have : Real.sin θ ^ 2 = 1 := by rw [hc] at hs; linarith
    rw [hc, this]; linarith
  · have : 0 < Real.cos θ ^ 2 := by positivity
    nlinarith [sq_nonneg (Real.sin θ)]

theorem Nf_lower (w : ℂ) (hA : Lc (Af w)) (hB : Lc (Bfn w)) :
    ∫ θ in (0:ℝ)..(π/2), ‖Xf w θ‖ ^ (-1/2 : ℝ) ≤ 2 * ‖Nf w‖ := by
  have hi := Nf_int w hA hB
  have h1 : ∫ θ in (0:ℝ)..(π/2), ‖Xf w θ‖ ^ (-1/2 : ℝ) ≤ ∫ θ in (0:ℝ)..(π/2), ((Xf w θ ^ ((-1/2 : ℝ) : ℂ)).re + (Xf w θ ^ ((-1/2 : ℝ) : ℂ)).im) := by
    refine intervalIntegral.integral_mono_on (by positivity) ?_
      (((continuous_re.comp hi).add (continuous_im.comp hi)).intervalIntegrable _ _) fun θ _ => ?_
    · have : (fun θ => ‖Xf w θ‖ ^ (-1/2 : ℝ)) = fun θ => ‖Xf w θ ^ ((-1/2 : ℝ) : ℂ)‖ := by
        ext θ; rw [Complex.norm_cpow_real]
      rw [this]; exact hi.norm.intervalIntegrable _ _
    · obtain ⟨p1, p2, _⟩ := cpow_quadrant _ (X_Lc w hA hB θ)
      rw [← Complex.norm_cpow_real]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      rw [abs_of_pos p1, abs_of_nonneg p2]
  have i1 : IntervalIntegrable (fun θ => (Xf w θ ^ ((-1/2 : ℝ) : ℂ)).re) volume 0 (π/2) := (continuous_re.comp hi).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun θ => (Xf w θ ^ ((-1/2 : ℝ) : ℂ)).im) volume 0 (π/2) := (continuous_im.comp hi).intervalIntegrable _ _
  rw [intervalIntegral.integral_add i1 i2,
    ← (Nf_re_im w hA hB).1, ← (Nf_re_im w hA hB).2] at h1
  have := Complex.re_le_norm (Nf w)
  have := Complex.im_le_norm (Nf w)
  linarith

/-- real values -/
theorem Nf_real (s : ℝ) (hs : 0 < s) : Nf s = (El (((1 + s)/2)^2) (√(s * (1 + s^2)/2)) : ℂ) := by
  rw [El, ← intervalIntegral.integral_ofReal, Nf]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have hX : 0 ≤ (((1 + s)/2)^2)^2 * Real.cos θ ^ 2 + (√(s * (1 + s^2)/2))^2 * Real.sin θ ^ 2 := by positivity
  have e : Xf s θ = (((((1 + s)/2)^2)^2 * Real.cos θ ^ 2 + (√(s * (1 + s^2)/2))^2 * Real.sin θ ^ 2 : ℝ) : ℂ) := by
    rw [Real.sq_sqrt (by positivity), Xf, Af, Bfn]; push_cast; ring
  rw [e, ← ofReal_cpow hX, show (-1/2 : ℝ) = -(1/2) by norm_num, Real.rpow_neg hX, ← Real.sqrt_eq_rpow]

end Pendulum
end

section
open MeasureTheory Set Filter Complex
open scoped Topology Real ComplexConjugate

namespace Pendulum

/-- geometric conditions on `w = p - i q` -/
theorem cone_cond (w : ℂ) (hp : 0 ≤ w.re) (hq : w.im ≤ 0) (h0 : w ≠ 0) (h1 : -w.im < 1 + w.re) (h2 : w.im^2 < 1 + 3 * w.re^2) :
    Lc (Af w) ∧ Lc (Bfn w) ∧ (w.im < 0 → (Af w).im < 0 ∧ (Bfn w).im < 0) := by
  obtain ⟨p, v⟩ := w
  simp only at *
  have eA : (Af ⟨p, v⟩).im = (1+p) * v * ((1+p)^2 - v^2) / 4 := by
    have : (⟨p, v⟩ : ℂ) = p + v * I := by apply Complex.ext <;> simp
    rw [this, Af]
    have : ((1 + (p + v * I))/2 : ℂ)^4 = (((1+p)^4 - 6 * (1+p)^2 * v^2 + v^4)/16 : ℝ) + ((1+p) * v * ((1+p)^2 - v^2) / 4 : ℝ) * I := by
      push_cast
      have h3 : I ^ 3 = -I := by rw [pow_succ, I_sq]; ring
      linear_combination ((1+(p:ℂ))^2 * v^2 * 6/16) * I_sq + ((1+(p:ℂ)) * v^3 * 4/16) * h3 + (v:ℂ)^4/16 * I_pow_four
    rw [this, add_im, ofReal_im, im_ofReal_mul, I_im]; ring
  have eB : (Bfn ⟨p, v⟩).im = v * (1 + 3 * p^2 - v^2)/2 := by
    simp [Bfn, pow_two]; ring
  have hneg : v < 0 → (Af ⟨p, v⟩).im < 0 ∧ (Bfn ⟨p, v⟩).im < 0 := by
    intro hv
    constructor
    · rw [eA]
      have : 0 < (1+p)^2 - v^2 := by nlinarith
      have : 0 < (1+p) * (-v) * ((1+p)^2 - v^2) := by
        have : 0 < -v := by linarith
        positivity
      linarith
    · rw [eB]; nlinarith
  rcases hq.lt_or_eq with h | h
  · exact ⟨Or.inl (hneg h).1, Or.inl (hneg h).2, hneg⟩
  · subst h
    have hp0 : 0 < p := by
      rcases hp.lt_or_eq with h | h
      · exact h
      · subst h; exact absurd rfl h0
    refine ⟨Or.inr ⟨by rw [eA]; ring, ?_⟩, Or.inr ⟨by rw [eB]; ring, ?_⟩, hneg⟩
    · have : (⟨p, 0⟩ : ℂ) = (p : ℂ) := rfl
      rw [this, Af, show ((1 + (p:ℂ))/2)^4 = (((1+p)/2)^4 : ℝ) by push_cast; ring, ofReal_re]; positivity
    · have : (⟨p, 0⟩ : ℂ) = (p : ℂ) := rfl
      rw [this, Bfn, show (p:ℂ) * (1 + p^2)/2 = (p * (1 + p^2)/2 : ℝ) by push_cast; ring, ofReal_re]; positivity

noncomputable def om : ℂ := (√2/2 : ℝ) - (√2/2 : ℝ) * I
theorem sq2 : (√2/2 : ℝ) * (√2/2) = 1/2 := by
  have hq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith
theorem om_sq : om * om = -I := by
  have h : ((√2/2 : ℝ) : ℂ) * (√2/2 : ℝ) = 1/2 := by rw [← ofReal_mul, sq2]; simp
  rw [om]; linear_combination (1 - 2 * I) * h + ((√2/2 : ℝ) : ℂ) * (√2/2 : ℝ) * I_sq - h
theorem om_re : om.re = √2/2 := by simp [om]
theorem om_im : om.im = -(√2/2) := by simp [om]

/-- branch of `√c` on the closed lower half plane -/
noncomputable def wf (c : ℂ) : ℂ := om * (I * c) ^ ((1/2 : ℝ) : ℂ)

theorem wf_sq (c : ℂ) : wf c * wf c = c := by
  have : (I * c) ^ ((1/2 : ℝ) : ℂ) * (I * c) ^ ((1/2 : ℝ) : ℂ) = I * c := by
    rcases eq_or_ne (I * c) 0 with h | h
    · rw [h, ofReal_div]; simp
    · rw [← Complex.cpow_add _ _ h, ← ofReal_add]; norm_num
  rw [wf]
  linear_combination om * om * this + I * c * om_sq - c * I_sq

theorem wf_quad (c : ℂ) (hc : c.im ≤ 0) : 0 ≤ (wf c).re ∧ (wf c).im ≤ 0 := by
  set v := (I * c) ^ ((1/2 : ℝ) : ℂ) with hv
  have hvv : v * v = I * c := by
    rcases eq_or_ne (I * c) 0 with h | h
    · rw [hv, h, ofReal_div]; simp
    · rw [hv, ← Complex.cpow_add _ _ h, ← ofReal_add]; norm_num
  have hre : 0 ≤ v.re := by
    rcases eq_or_ne (I * c) 0 with h | h
    · have : v = 0 := by rw [hv, h, ofReal_div]; simp
      rw [this]; simp
    · have e : v = ((‖I * c‖ ^ (1/2 : ℝ) : ℝ) : ℂ) * cexp ((((I*c).arg/2 : ℝ) : ℂ) * I) := by
        rw [hv, Complex.cpow_def_of_ne_zero h, Complex.log, Real.rpow_def_of_pos (norm_pos_iff.2 h), ofReal_exp, ← Complex.exp_add]
        congr 1; push_cast; ring
      rw [e, re_ofReal_mul, exp_ofReal_mul_I_re]
      have h1 := Complex.neg_pi_lt_arg (I * c)
      have h2 := Complex.arg_le_pi (I * c)
      exact mul_nonneg (by positivity) (Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith))
  have hsq : v.im^2 ≤ v.re^2 := by
    have := congrArg Complex.re hvv
    simp [mul_re] at this
    nlinarith
  have habs : |v.im| ≤ v.re := abs_le_of_sq_le_sq hsq hre
  obtain ⟨a1, a2⟩ := abs_le.1 habs
  have h2 : 0 < √2 := by positivity
  have e1 : (wf c).re = √2/2 * (v.re + v.im) := by rw [wf, mul_re, om_re, om_im]; ring
  have e2 : (wf c).im = √2/2 * (v.im - v.re) := by rw [wf, mul_im, om_re, om_im]; ring
  rw [e1, e2]
  constructor
  · exact mul_nonneg (by positivity) (by linarith)
  · exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)

theorem alg (p v C S ch sh : ℝ) (hp : 0 ≤ p) (hv : v ≤ 0) (hC : -(1/10) ≤ C) (hSC : S^2 + C^2 = 1)
    (hch : ch^2 = 1 + sh^2) (hch1 : 1 ≤ ch) (hsh : 0 ≤ sh) (hsh4 : sh ≤ 4) (r1 : p^2 - v^2 = C * ch)
    (r2 : 2 * p * v = -(S * sh)) : -v < 1 + p ∧ v^2 < 1 + 3 * p^2 := by
  have hD : (p^2 + v^2)^2 = C^2 + sh^2 := by
    have e : (p^2+v^2)^2 = (p^2 - v^2)^2 + (2*p*v)^2 := by ring
    have e2 : S^2 = 1 - C^2 := by linarith
    rw [e, r1, r2, mul_pow, neg_sq, mul_pow, hch, e2]; ring
  have hD0 : 0 ≤ p^2 + v^2 := by positivity
  have hDs : sh ≤ p^2 + v^2 := abs_le_of_sq_le_sq' (by rw [hD]; nlinarith [sq_nonneg C]) hD0 |>.2
  have hDC : -C ≤ p^2 + v^2 := by
    have := (abs_le_of_sq_le_sq' (a := C) (by rw [hD]; nlinarith [sq_nonneg sh]) hD0).1; linarith
  have hchs : ch ≤ 1 + sh := (abs_le_of_sq_le_sq' (by rw [hch]; nlinarith) (by linarith)).2
  constructor
  · by_contra hcon
    push Not at hcon
    have k1 : 0 ≤ p - v := by linarith
    have k2 : (p - v) ≤ -(C * ch) := by rw [← r1]; nlinarith
    have k3 : (p - v)^2 ≤ (C * ch)^2 := by
      have := mul_self_le_mul_self k1 k2
      nlinarith
    have k4 : p^2 + v^2 ≤ (p - v)^2 := by nlinarith [mul_nonneg hp (neg_nonneg.2 hv)]
    have hCneg : C ≤ 0 := by
      by_contra h; push Not at h
      have : 0 < C * ch := mul_pos h (by linarith)
      linarith
    have k5 : (C*ch)^2 = C^2 + C^2 * sh^2 := by rw [mul_pow, hch]; ring
    have k6 : C^2 ≤ (1/10) * (-C) := by nlinarith
    have k7 : C^2 * sh^2 ≤ (1/100) * (4 * sh) := by
      have c1 : C^2 ≤ 1/100 := by nlinarith
      have c2 : sh^2 ≤ 4 * sh := by nlinarith
      exact mul_le_mul c1 c2 (sq_nonneg sh) (by norm_num)
    have k8 : 1 ≤ v^2 := by nlinarith
    have k9 := sq_nonneg p
    linarith
  · have e : 1 + 3 * p^2 - v^2 = 1 + (p^2+v^2) + 2 * (C * ch) := by rw [← r1]; ring
    have e2 : -(1/10) * ch ≤ C * ch := mul_le_mul_of_nonneg_right hC (by linarith)
    linarith

/-- `cos 2y` in the closed square `[0,4/5]²`, off the zero -/
theorem square_cond (a b : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 4/5) (hb : 0 ≤ b) (hb' : b ≤ 4/5) (hne : Complex.cos (2 * (a + b * I)) ≠ 0) :
    (Complex.cos (2 * (a + b * I))).im ≤ 0 ∧ (0 < a → 0 < b → (Complex.cos (2 * (a + b * I))).im < 0) ∧
    wf (Complex.cos (2 * (a + b * I))) ≠ 0 ∧ -(wf (Complex.cos (2 * (a + b * I)))).im < 1 + (wf (Complex.cos (2 * (a + b * I)))).re ∧
    (wf (Complex.cos (2 * (a + b * I)))).im^2 < 1 + 3 * (wf (Complex.cos (2 * (a + b * I)))).re^2 := by
  have hπ := Real.pi_gt_d2
  set c := Complex.cos (2 * (a + b * I)) with hc
  have hcos : c = ((Real.cos (2*a) * Real.cosh (2*b) : ℝ) : ℂ) - ((Real.sin (2*a) * Real.sinh (2*b) : ℝ) : ℂ) * I := by
    rw [hc, show (2:ℂ) * (a + b * I) = (2*a : ℝ) + (2*b : ℝ) * I by push_cast; ring, Complex.cos_add, Complex.cos_mul_I, Complex.sin_mul_I]
    push_cast; ring
  have hre : c.re = Real.cos (2*a) * Real.cosh (2*b) := by
    rw [hcos, sub_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, sub_zero]
  have him : c.im = -(Real.sin (2*a) * Real.sinh (2*b)) := by
    rw [hcos, sub_im, ofReal_im, im_ofReal_mul, I_im, mul_one, zero_sub]
  have hsin : 0 ≤ Real.sin (2*a) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hsh : 0 ≤ Real.sinh (2*b) := Real.sinh_nonneg_iff.2 (by linarith)
  have hcim : c.im ≤ 0 := by rw [him]; have := mul_nonneg hsin hsh; linarith
  have hC : -(1/10) ≤ Real.cos (2*a) := by
    rw [← Real.sin_pi_div_two_sub]
    rcases le_total 0 (π/2 - 2*a) with h | h
    · have := Real.sin_nonneg_of_nonneg_of_le_pi h (by linarith); linarith
    · have h3 : π/2 - 2*a ≤ Real.sin (π/2 - 2*a) := by
        have := Real.sin_le (x := -(π/2 - 2*a)) (by linarith)
        rw [Real.sin_neg] at this; linarith
      linarith
  set S := Real.sin (2*a)
  set C := Real.cos (2*a)
  set ch := Real.cosh (2*b)
  set sh := Real.sinh (2*b) with hshdef
  have hSC : S^2 + C^2 = 1 := Real.sin_sq_add_cos_sq _
  have hch : ch^2 = 1 + sh^2 := by have := Real.cosh_sq (2*b); simp only [ch, sh]; linarith
  have hch1 : 1 ≤ ch := Real.one_le_cosh _
  have hsh4 : sh ≤ 4 := by
    have h1 : Real.sinh (2*b) ≤ Real.sinh 2 := Real.sinh_le_sinh.2 (by linarith)
    have h2 : Real.sinh 2 ≤ Real.exp 2 / 2 := by rw [Real.sinh_eq]; have := Real.exp_pos (-2); linarith
    have h3 : Real.exp 2 ≤ 7.5 := by
      have e0 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      have e1 : Real.exp 1 ≤ 2.72 := by have := Real.exp_one_lt_d9; linarith
      have e2 := Real.exp_pos 1
      rw [e0]; nlinarith
    linarith
  obtain ⟨hp, hv⟩ := wf_quad c hcim
  have hw := wf_sq c
  have hw0 : wf c ≠ 0 := by
    intro h; rw [h] at hw; apply hne; simpa using hw.symm
  have r1 : (wf c).re^2 - (wf c).im^2 = C * ch := by
    have := congrArg Complex.re hw; rw [mul_re, hre] at this; linarith
  have r2 : 2 * (wf c).re * (wf c).im = -(S * sh) := by
    have := congrArg Complex.im hw; rw [mul_im, him] at this; linarith
  refine ⟨hcim, fun h1 h2 => ?_, hw0, ?_, ?_⟩
  · rw [him]
    have : 0 < S := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have : 0 < sh := Real.sinh_pos_iff.2 (by linarith)
    have : 0 < S * sh := by positivity
    linarith
  · exact (alg _ _ C S ch sh hp hv hC hSC hch hch1 hsh hsh4 r1 r2).1
  · exact (alg _ _ C S ch sh hp hv hC hSC hch hch1 hsh hsh4 r1 r2).2

end Pendulum
end

section
open MeasureTheory Set Filter Complex
open scoped Topology Real ComplexConjugate

namespace Pendulum

/-- closed square -/
def Sq : Set ℂ := {y | 0 ≤ y.re ∧ y.re ≤ 4/5 ∧ 0 ≤ y.im ∧ y.im ≤ 4/5}

noncomputable def Gt (y : ℂ) : ℂ := if Complex.cos (2 * y) = 0 then 0 else (π/2 : ℝ) / Nf (wf (Complex.cos (2 * y)))

theorem Sq_facts (y : ℂ) (hy : y ∈ Sq) (hne : Complex.cos (2 * y) ≠ 0) :
    (Complex.cos (2*y)).im ≤ 0 ∧ (0 < y.re → 0 < y.im → (Complex.cos (2*y)).im < 0) ∧ wf (Complex.cos (2*y)) ≠ 0 ∧
    Lc (Af (wf (Complex.cos (2*y)))) ∧ Lc (Bfn (wf (Complex.cos (2*y)))) := by
  have e : y = (y.re : ℂ) + y.im * I := (re_add_im y).symm
  obtain ⟨h1, h2, h3, h4⟩ := hy
  rw [e] at hne
  obtain ⟨k1, k2, k3, k4, k5⟩ := square_cond y.re y.im h1 h2 h3 h4 hne
  rw [← e] at k1 k2 k3 k4 k5
  obtain ⟨q1, q2⟩ := wf_quad _ k1
  obtain ⟨c1, c2, _⟩ := cone_cond _ q1 q2 k3 k4 k5
  exact ⟨k1, k2, k3, c1, c2⟩

theorem wf_diff (c : ℂ) (hc : c.im ≤ 0) (h0 : c ≠ 0) : DifferentiableAt ℂ wf c := by
  have hs : I * c ∈ slitPlane := by
    rw [mem_slitPlane_iff]
    have e1 : (I * c).re = -c.im := by simp
    have e2 : (I * c).im = c.re := by simp
    rw [e1, e2]
    rcases hc.lt_or_eq with h | h
    · left; linarith
    · right; intro hr; exact h0 (Complex.ext hr h)
  unfold wf
  exact (DifferentiableAt.cpow_const (by fun_prop) hs).const_mul _

theorem Gt_diff (y : ℂ) (hy : y ∈ Sq) (hne : Complex.cos (2 * y) ≠ 0) : DifferentiableAt ℂ Gt y := by
  obtain ⟨h1, _, h3, h4, h5⟩ := Sq_facts y hy hne
  have hev : Gt =ᶠ[𝓝 y] fun y => (π/2 : ℝ) / Nf (wf (Complex.cos (2 * y))) := by
    have : ∀ᶠ z in 𝓝 y, Complex.cos (2 * z) ≠ 0 :=
      (by fun_prop : Continuous fun z : ℂ => Complex.cos (2*z)).continuousAt.eventually_ne hne
    filter_upwards [this] with z hz
    rw [Gt, if_neg hz]
  refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
  have d1 : DifferentiableAt ℂ (fun y : ℂ => Complex.cos (2*y)) y := by fun_prop
  have d2 : DifferentiableAt ℂ (fun y : ℂ => wf (Complex.cos (2*y))) y :=
    DifferentiableAt.comp (g := wf) y (wf_diff _ h1 hne) d1
  have d3 : DifferentiableAt ℂ (fun y : ℂ => Nf (wf (Complex.cos (2*y)))) y :=
    DifferentiableAt.comp (g := Nf) y (Nf_diff _ h4 h5) d2
  refine (differentiableAt_const _).div d3 ?_
  intro h0
  have := Nf_re_pos _ h4 h5
  rw [h0] at this; simp at this

theorem Nf_log (w : ℂ) (hA : Lc (Af w)) (hB : Lc (Bfn w)) (hw : 0 < ‖w‖) (hw2 : ‖w‖ ≤ 1/2) :
    Real.log (1 / √‖w‖) ≤ 2 * ‖Nf w‖ := by
  refine le_trans ?_ (Nf_lower w hA hB)
  set d := √‖w‖ with hd
  have hd0 : 0 < d := Real.sqrt_pos.2 hw
  have hdd : d * d = ‖w‖ := Real.mul_self_sqrt hw.le
  have hi : Continuous fun θ => ‖Xf w θ‖ ^ (-1/2 : ℝ) := by
    have : (fun θ => ‖Xf w θ‖ ^ (-1/2 : ℝ)) = fun θ => ‖Xf w θ ^ ((-1/2 : ℝ) : ℂ)‖ := by
      ext θ; rw [Complex.norm_cpow_real]
    rw [this]; exact (Nf_int w hA hB).norm
  have hint : ∫ θ in (0:ℝ)..(π/2), (π/2 - θ + d)⁻¹ = Real.log ((π/2 + d)/d) := by
    have := intervalIntegral.integral_comp_sub_left (a := 0) (b := π/2) (fun x : ℝ => x⁻¹) (π/2 + d)
    have e : ∀ θ : ℝ, π/2 - θ + d = π/2 + d - θ := fun θ => by ring
    simp only [e]
    rw [this, integral_inv_of_pos (by linarith) (by have := Real.pi_pos; linarith)]
    congr 2 <;> ring
  have hmono : ∫ θ in (0:ℝ)..(π/2), (π/2 - θ + d)⁻¹ ≤ ∫ θ in (0:ℝ)..(π/2), ‖Xf w θ‖ ^ (-1/2 : ℝ) := by
    refine intervalIntegral.integral_mono_on (by positivity) ?_ (hi.intervalIntegrable _ _) fun θ hθ => ?_
    · refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le (by positivity)]
      refine ContinuousOn.inv₀ (by fun_prop) fun θ hθ => ?_
      have := hθ.2; linarith
    · have hc0 : 0 ≤ Real.cos θ := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [hθ.1, Real.pi_pos]) hθ.2
      have hc1 : Real.cos θ ≤ π/2 - θ := by
        rw [← Real.sin_pi_div_two_sub]; exact Real.sin_le (by linarith [hθ.2])
      have hX : ‖Xf w θ‖ ≤ (π/2 - θ + d)^2 := by
        have hA' : ‖Af w‖ ≤ 1 := by
          rw [Af, norm_pow, norm_div, Complex.norm_ofNat]
          apply pow_le_one₀ (by positivity)
          have : ‖1 + w‖ ≤ 1 + 1/2 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
          linarith
        have hB' : ‖Bfn w‖ ≤ ‖w‖ := by
          rw [Bfn, norm_div, norm_mul, Complex.norm_ofNat]
          have : ‖1 + w^2‖ ≤ 1 + 1 := (norm_add_le _ _).trans (by rw [norm_one, norm_pow]; nlinarith)
          nlinarith
        have : ‖Xf w θ‖ ≤ Real.cos θ ^ 2 + ‖w‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
          have a1 : ‖Af w‖ * Real.cos θ ^ 2 ≤ 1 * Real.cos θ ^ 2 := by gcongr
          have a2 : ‖Bfn w‖ * Real.sin θ ^ 2 ≤ ‖w‖ * 1 := by gcongr; exact Real.sin_sq_le_one θ
          linarith
        nlinarith
      have hpos : 0 < π/2 - θ + d := by have := hθ.2; linarith
      have hX0 : 0 < ‖Xf w θ‖ := by
        rw [norm_pos_iff]; intro h
        have := X_Lc w hA hB θ
        rw [h] at this; rcases this with h | h <;> simp at h
      calc (π/2 - θ + d)⁻¹ = ((π/2 - θ + d)^2) ^ (-1/2 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le, ← Real.rpow_neg_one]; norm_num
        _ ≤ _ := Real.rpow_le_rpow_of_nonpos hX0 hX (by norm_num)
  rw [hint] at hmono
  refine le_trans ?_ hmono
  apply Real.log_le_log (by positivity)
  gcongr
  have := Real.pi_gt_three; linarith

theorem Gt_small (y : ℂ) (hy : y ∈ Sq) (hne : Complex.cos (2 * y) ≠ 0) (hs : ‖Complex.cos (2*y)‖ ≤ 1/4) :
    ‖Gt y‖ ≤ π / Real.log (1 / √√‖Complex.cos (2*y)‖) := by
  obtain ⟨h1, _, h3, h4, h5⟩ := Sq_facts y hy hne
  set c := Complex.cos (2*y)
  have hw : ‖wf c‖ = √‖c‖ := by
    have := congrArg norm (wf_sq c); rw [norm_mul] at this
    rw [← this, Real.sqrt_mul_self (norm_nonneg _)]
  have hw0 : 0 < ‖wf c‖ := norm_pos_iff.2 h3
  have hw2 : ‖wf c‖ ≤ 1/2 := by
    rw [hw, Real.sqrt_le_left (by norm_num)]; linarith
  have hl := Nf_log _ h4 h5 hw0 hw2
  rw [hw] at hl
  have hlp : 0 < Real.log (1 / √√‖c‖) := by
    apply Real.log_pos
    rw [← hw, lt_div_iff₀ (Real.sqrt_pos.2 hw0), one_mul, Real.sqrt_lt' one_pos]; linarith
  rw [Gt, if_neg hne, norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [div_le_div_iff₀ (by linarith) hlp]
  nlinarith [Real.pi_pos]

theorem Gt_cont : ContinuousOn Gt Sq := by
  intro y hy
  by_cases hne : Complex.cos (2*y) = 0
  · rw [ContinuousWithinAt, Gt, if_pos hne]
    have hc : Tendsto (fun z : ℂ => ‖Complex.cos (2*z)‖) (𝓝[Sq] y) (𝓝 0) := by
      have : Continuous fun z : ℂ => ‖Complex.cos (2*z)‖ := by fun_prop
      have h := this.tendsto y
      rw [hne, norm_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    have hb : ∀ᶠ z in 𝓝[Sq] y, ‖Gt z‖ ≤ π * (Real.log (1 / √√‖Complex.cos (2*z)‖))⁻¹ := by
      filter_upwards [self_mem_nhdsWithin, hc.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))] with z hz hz2
      by_cases h0 : Complex.cos (2*z) = 0
      · rw [Gt, if_pos h0, h0]; simp
      · rw [← div_eq_mul_inv]; exact Gt_small z hz h0 hz2.le
    refine squeeze_zero_norm' hb ?_
    have key : Tendsto (fun t : ℝ => π * (Real.log (1 / √√t))⁻¹) (𝓝[≥] 0) (𝓝 0) := by
      have hcont : ContinuousWithinAt (fun t : ℝ => π * (Real.log (1 / √√t))⁻¹) (Ioi 0) 0 := by
        rw [ContinuousWithinAt]
        simp only [Real.sqrt_zero, div_zero, Real.log_zero, inv_zero, mul_zero]
        have h1 : Tendsto (fun t : ℝ => √√t) (𝓝[>] 0) (𝓝[>] 0) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
          · have : Continuous fun t : ℝ => √√t := by fun_prop
            have h := this.tendsto 0
            simp at h
            exact h.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with t ht
            exact Real.sqrt_pos.2 (Real.sqrt_pos.2 ht)
        have h2 : Tendsto (fun t : ℝ => Real.log (1 / √√t)) (𝓝[>] 0) atTop := by
          have := Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp h1)
          refine this.congr fun t => ?_
          simp [one_div]
        simpa using h2.inv_tendsto_atTop.const_mul π
      have h3 := continuousWithinAt_Ioi_iff_Ici.1 hcont
      rw [ContinuousWithinAt] at h3
      simpa using h3
    refine key.comp (tendsto_nhdsWithin_iff.2 ⟨hc, Eventually.of_forall fun z => norm_nonneg _⟩)
  · exact (Gt_diff y hy hne).continuousAt.continuousWithinAt

/-- values where `cos 2y` is a positive real -/
theorem Gt_pos (y : ℂ) (c : ℝ) (hc : 0 < c) (h : Complex.cos (2*y) = c) :
    Gt y = ((π / (2 * El (((1 + √c)/2)^2) (√(√c * (1 + c)/2))) : ℝ) : ℂ) := by
  have hne : Complex.cos (2*y) ≠ 0 := by rw [h]; exact_mod_cast hc.ne'
  have hs := Real.sqrt_pos.2 hc
  have hss := Real.mul_self_sqrt hc.le
  have hw : wf (c:ℂ) = (√c : ℝ) := by
    obtain ⟨q1, q2⟩ := wf_quad (c:ℂ) (by simp)
    have hm := wf_sq (c:ℂ)
    have : (wf (c:ℂ) - (√c : ℝ)) * (wf (c:ℂ) + (√c : ℝ)) = 0 := by
      have e : ((√c : ℝ) : ℂ) * (√c : ℝ) = c := by rw [← ofReal_mul, hss]
      linear_combination hm - e
    rcases mul_eq_zero.1 this with h1 | h1
    · linear_combination h1
    · exfalso
      have := congrArg Complex.re h1
      rw [add_re, ofReal_re, zero_re] at this
      linarith
  rw [Gt, if_neg hne, h, hw, Nf_real _ hs, Real.sq_sqrt hc.le]
  push_cast; rw [div_div]

theorem Gt_neg (t : ℝ) (h1 : π/4 < t) (h2 : t ≤ 4/5) : (Gt t).im < 0 := by
  have hπ := Real.pi_gt_d2
  have hcn : Real.cos (2*t) < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)
  have hc : Complex.cos (2 * (t:ℂ)) = ((Real.cos (2*t) : ℝ) : ℂ) := by push_cast; rfl
  have hne : Complex.cos (2 * (t:ℂ)) ≠ 0 := by rw [hc]; exact_mod_cast hcn.ne
  have hmem : (t : ℂ) ∈ Sq := ⟨by simp; linarith, by simpa using h2, by simp, by simp; norm_num⟩
  obtain ⟨k1, _, k3, k4, k5⟩ := Sq_facts _ hmem hne
  have e : (t:ℂ) = (t:ℂ) + (0:ℝ) * I := by simp
  obtain ⟨_, _, _, j4, j5⟩ := square_cond t 0 (by linarith) h2 le_rfl (by norm_num) (by rw [← e]; exact hne)
  rw [← e] at j4 j5
  obtain ⟨q1, q2⟩ := wf_quad _ k1
  have hw := wf_sq (Complex.cos (2 * (t:ℂ)))
  have him : (wf (Complex.cos (2 * (t:ℂ)))).im < 0 := by
    rcases q2.lt_or_eq with h | h
    · exact h
    · exfalso
      have := congrArg Complex.re hw
      rw [mul_re, h] at this
      rw [hc] at this; rw [ofReal_re] at this
      nlinarith [mul_self_nonneg (wf ((Real.cos (2*t) : ℝ) : ℂ)).re]
  obtain ⟨_, _, c3⟩ := cone_cond _ q1 q2 k3 j4 j5
  have hN := Nf_im_pos _ k4 k5 (c3 him).1 (c3 him).2
  have hN0 : Nf (wf (Complex.cos (2 * (t:ℂ)))) ≠ 0 := by intro h; rw [h] at hN; simp at hN
  rw [Gt, if_neg hne, div_eq_mul_inv, im_ofReal_mul, inv_im]
  have : 0 < normSq (Nf (wf (Complex.cos (2 * (t:ℂ))))) := normSq_pos.2 hN0
  have : 0 < (Nf (wf (Complex.cos (2 * (t:ℂ))))).im / normSq (Nf (wf (Complex.cos (2 * (t:ℂ))))) := by positivity
  have hp := Real.pi_pos
  rw [neg_div]
  nlinarith

theorem Gt_even (y : ℂ) : Gt (-y) = Gt y := by rw [Gt, Gt, mul_neg, Complex.cos_neg]

theorem cos_imag (x : ℝ) : Complex.cos (2 * (x * I)) = ((Real.cosh (2*x) : ℝ) : ℂ) := by
  rw [← mul_assoc, Complex.cos_mul_I]; push_cast; rfl

theorem agm_Gt (x : ℝ) : ((agm 1 (Real.exp (4*x)) : ℝ) : ℂ) = cexp (2*x) * Gt (x * I) := by
  rw [agm_exp, Gt_pos _ _ (Real.cosh_pos _) (cos_imag x)]
  push_cast; rfl

end Pendulum
end

section
open MeasureTheory Set Filter Complex
open scoped Topology Real ComplexConjugate

namespace Pendulum

/-- primitive of `z ^ k` -/
noncomputable def Qk (k : ℤ) (z : ℂ) : ℂ := if k = -1 then Complex.log z else z ^ (k + 1) / (k + 1)

theorem Qk_deriv (k : ℤ) (z : ℂ) (hz : z ∈ slitPlane) : HasDerivAt (Qk k) (z ^ k) z := by
  have h0 : z ≠ 0 := slitPlane_ne_zero hz
  by_cases h : k = -1
  · have : Qk k = Complex.log := by ext w; simp [Qk, h]
    rw [this, h, zpow_neg_one]
    exact hasDerivAt_log hz
  · have e : Qk k = fun w : ℂ => w ^ (k + 1) / ((k : ℂ) + 1) := by ext w; simp [Qk, h]
    rw [e]
    have hk : ((k : ℂ) + 1) ≠ 0 := by
      intro hc; apply h
      have : ((k + 1 : ℤ) : ℂ) = 0 := by push_cast; exact hc
      have := Int.cast_eq_zero.1 this; omega
    have := (hasDerivAt_zpow (k + 1) z (Or.inl h0)).div_const ((k:ℂ) + 1)
    refine this.congr_deriv ?_
    push_cast
    rw [add_sub_cancel_right]; field_simp

theorem path (k : ℤ) (R : ℝ) (hR : 0 < R) :
    IntervalIntegrable (fun x : ℝ => ((x:ℂ) + R * I) ^ k) volume 0 R ∧
    IntervalIntegrable (fun y : ℝ => ((R:ℂ) + y * I) ^ k) volume 0 R ∧
    (∫ x in (0:ℝ)..R, ((x:ℂ) + R * I) ^ k) - I * ∫ y in (0:ℝ)..R, ((R:ℂ) + y * I) ^ k = Qk k R - Qk k (R * I) := by
  have s1 : ∀ x : ℝ, (x:ℂ) + R * I ∈ slitPlane := fun x => by
    rw [mem_slitPlane_iff]; right; simp [hR.ne']
  have s2 : ∀ y : ℝ, (R:ℂ) + y * I ∈ slitPlane := fun y => by
    rw [mem_slitPlane_iff]; left; simp [hR]
  have c1 : Continuous (fun x : ℝ => ((x:ℂ) + R * I) ^ k) :=
    Continuous.zpow₀ (by fun_prop) k fun x => Or.inl (slitPlane_ne_zero (s1 x))
  have c2 : Continuous (fun y : ℝ => ((R:ℂ) + y * I) ^ k) :=
    Continuous.zpow₀ (by fun_prop) k fun x => Or.inl (slitPlane_ne_zero (s2 x))
  refine ⟨c1.intervalIntegrable _ _, c2.intervalIntegrable _ _, ?_⟩
  have i1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := R) (f := fun x : ℝ => Qk k ((x:ℂ) + R * I))
    (f' := fun x : ℝ => ((x:ℂ) + R * I) ^ k) (by
      intro x _
      have := (Qk_deriv k _ (s1 x)).comp (x:ℂ) ((hasDerivAt_id (x:ℂ)).add_const (R * I))
      simpa using this.comp_ofReal) (c1.intervalIntegrable _ _)
  have i2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := R) (f := fun y : ℝ => Qk k ((R:ℂ) + y * I))
    (f' := fun y : ℝ => I * ((R:ℂ) + y * I) ^ k) (by
      intro y _
      have := (Qk_deriv k _ (s2 y)).comp (y:ℂ) (((hasDerivAt_id (y:ℂ)).mul_const I).const_add (R:ℂ))
      have h := this.comp_ofReal
      simp only [one_mul] at h
      rw [mul_comm]
      exact h) ((c2.const_mul I).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at i2
  rw [i1, i2]
  simp

theorem Qk_im (k : ℤ) (R : ℝ) (hR : 0 < R) (hk : k = -1 ∨ ∃ j : ℤ, k + 1 = 2 * j) :
    (Qk k R - Qk k (R * I)).im = if k = -1 then -(π/2) else 0 := by
  by_cases h : k = -1
  · simp only [Qk, h, if_true]
    rw [sub_im, log_im, log_im, arg_ofReal_of_nonneg hR.le, Complex.arg_real_mul _ hR, arg_I]; ring
  · obtain ⟨j, hj⟩ := hk.resolve_left h
    simp only [Qk, h, if_false]
    rw [mul_zpow, hj, zpow_mul I, show (I:ℂ) ^ (2:ℤ) = -1 by exact_mod_cast I_sq]
    have : (R:ℂ) ^ (2 * j) / ((k:ℂ) + 1) - (R:ℂ) ^ (2 * j) * (-1) ^ j / ((k:ℂ) + 1) =
        ((R ^ (2*j) / ((k:ℝ) + 1) - R ^ (2*j) * (-1) ^ j / ((k:ℝ) + 1) : ℝ) : ℂ) := by push_cast; ring
    rw [this, ofReal_im]


theorem rect_side (h : ℂ → ℂ) (R : ℝ) (hR : 0 < R) (hc : ContinuousOn h {y | 0 ≤ y.re ∧ y.re ≤ R ∧ 0 ≤ y.im ∧ y.im ≤ R})
    (hd : ∀ y : ℂ, 0 < y.re → y.re < R → 0 < y.im → y.im < R → DifferentiableAt ℂ h y)
    (hi : ∀ y : ℝ, 0 ≤ y → y ≤ R → (I * h (y * I)).im = 0) :
    ∫ t in (0:ℝ)..R, (h t).im = ((∫ x in (0:ℝ)..R, h (x + R * I)) - I * ∫ y in (0:ℝ)..R, h (R + y * I)).im := by
  have hr := Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn h (0 : ℂ) (⟨R, R⟩ : ℂ)
    (by
      refine hc.mono ?_
      intro w hw
      rw [mem_reProdIm] at hw
      simp only [zero_re, zero_im, uIcc_of_le hR.le] at hw
      exact ⟨hw.1.1, hw.1.2, hw.2.1, hw.2.2⟩)
    (by
      intro w hw
      rw [mem_reProdIm] at hw
      simp only [zero_re, zero_im, min_eq_left hR.le, max_eq_right hR.le] at hw
      exact (hd w hw.1.1 hw.1.2 hw.2.1 hw.2.2).differentiableWithinAt)
  simp only [zero_re, zero_im, smul_eq_mul] at hr
  have h2 : (I * ∫ y in (0:ℝ)..R, h ((0:ℝ) + y * I)).im = 0 := by
    rw [← intervalIntegral.integral_const_mul]
    have : ∀ y ∈ uIcc 0 R, I * h ((0:ℝ) + y * I) = (((I * h ((0:ℝ) + y * I)).re : ℝ) : ℂ) := by
      intro y hy
      rw [uIcc_of_le hR.le] at hy
      apply Complex.ext
      · simp
      · rw [ofReal_im, ofReal_zero, zero_add]; exact hi y hy.1 hy.2
    rw [intervalIntegral.integral_congr this, intervalIntegral.integral_ofReal, ofReal_im]
  have h3 : ∫ x in (0:ℝ)..R, h x = ∫ x in (0:ℝ)..R, h (x + (0:ℝ) * I) := by simp
  have hint : IntervalIntegrable (fun x : ℝ => h x) volume 0 R := by
    refine ContinuousOn.intervalIntegrable (hc.comp (by fun_prop) ?_)
    intro x hx
    rw [uIcc_of_le hR.le] at hx
    exact ⟨by simpa using hx.1, by simpa using hx.2, by simp, by simpa using hR.le⟩
  have e1 : (∫ x in (0:ℝ)..R, (h x).im) = (∫ x in (0:ℝ)..R, h x).im := (Complex.imCLM.intervalIntegral_comp_comm hint)
  rw [e1, h3]
  have h4 := congrArg Complex.im hr
  simp only [sub_im, add_im, zero_im] at h4
  rw [h2] at h4
  rw [sub_im]
  linarith

/-- coefficient formula -/
theorem coeff_formula (h : ℂ → ℂ) (R M : ℝ) (hR : 0 < R) (n : ℕ) (a : ℕ → ℝ)
    (hc : ContinuousOn h {y | 0 ≤ y.re ∧ y.re ≤ R ∧ 0 ≤ y.im ∧ y.im ≤ R})
    (hM : ∀ y : ℂ, 0 ≤ y.re → y.re ≤ R → 0 ≤ y.im → y.im ≤ R → ‖h y‖ ≤ M)
    (hd : ∀ y : ℂ, 0 < y.re → y.re < R → 0 < y.im → y.im < R → DifferentiableAt ℂ h y)
    (hO : (fun y : ℂ => h y - ∑ k ∈ Finset.range (n+2), (a k : ℂ) * y ^ k) =O[𝓝 0] fun y => ‖y‖ ^ (n+2))
    (hpar : ∀ k, Odd (k + n) → a k = 0)
    (hconj : ∀ y : ℝ, 0 ≤ y → y ≤ R → conj (h (y * I)) = (-1) ^ n * h (y * I)) :
    |(∫ t in (0:ℝ)..R, (h t).im / t ^ (n+1)) - π/2 * a n| ≤ 2 * M * R⁻¹ ^ n := by
  set P : ℂ → ℂ := fun y => ∑ k ∈ Finset.range (n+2), (a k : ℂ) * y ^ k with hP
  set k : ℂ → ℂ := fun y => (h y - P y) * (y ^ (n+1))⁻¹ with hk
  have hPc : Continuous P := by simp only [hP]; fun_prop
  have hPd : Differentiable ℂ P := by simp only [hP]; fun_prop
  have k0 : k 0 = 0 := by simp [hk]
  have hkc : ContinuousOn k {y | 0 ≤ y.re ∧ y.re ≤ R ∧ 0 ≤ y.im ∧ y.im ≤ R} := by
    intro y hy
    by_cases h0 : y = 0
    · subst h0
      obtain ⟨C, hC⟩ := hO.bound
      rw [ContinuousWithinAt, k0]
      have hb : ∀ᶠ y : ℂ in 𝓝 0, ‖k y‖ ≤ C * ‖y‖ := by
        filter_upwards [hC] with y hy
        by_cases hy0 : y = 0
        · rw [hy0, k0]; simp
        · have hn : 0 < ‖y‖ := norm_pos_iff.2 hy0
          rw [hk]; simp only
          rw [norm_mul, norm_inv, norm_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
          refine hy.trans (le_of_eq ?_)
          rw [Real.norm_of_nonneg (by positivity)]; ring
      refine squeeze_zero_norm' (hb.filter_mono nhdsWithin_le_nhds) ?_
      have : Continuous fun y : ℂ => C * ‖y‖ := by fun_prop
      have h := this.tendsto 0
      simp only [norm_zero, mul_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    · exact ((hc y hy).sub hPc.continuousWithinAt).mul
        (((by fun_prop : ContinuousAt (fun y : ℂ => y ^ (n+1)) y).inv₀ (pow_ne_zero _ h0)).continuousWithinAt)
  have hkd : ∀ y : ℂ, 0 < y.re → y.re < R → 0 < y.im → y.im < R → DifferentiableAt ℂ k y := by
    intro y h1 h2 h3 h4
    have h0 : y ≠ 0 := by rintro rfl; simp at h1
    exact ((hd y h1 h2 h3 h4).sub (hPd y)).mul (DifferentiableAt.inv (by fun_prop) (pow_ne_zero _ h0))
  have hki : ∀ y : ℝ, 0 ≤ y → y ≤ R → (I * k (y * I)).im = 0 := by
    intro y hy hy2
    rw [← Complex.conj_eq_iff_im]
    have c1 : conj (y * I : ℂ) = -(y * I) := by simp
    have c2 : conj (P (y * I)) = (-1) ^ n * P (y * I) := by
      simp only [hP]
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, conj_ofReal, map_pow, c1, neg_pow (y * I : ℂ)]
      rcases Nat.even_or_odd (j + n) with he | ho
      · have : ((-1:ℂ)) ^ j = (-1) ^ n := by
          have h1 : ((-1:ℂ)) ^ (j + n) = 1 := he.neg_one_pow
          have h2 : ((-1:ℂ)) ^ n * (-1) ^ n = 1 := by rw [← pow_add, ← two_mul, pow_mul]; simp
          rw [pow_add] at h1
          calc ((-1:ℂ)) ^ j = (-1) ^ j * ((-1) ^ n * (-1) ^ n) := by rw [h2, mul_one]
            _ = ((-1) ^ j * (-1) ^ n) * (-1) ^ n := by ring
            _ = _ := by rw [h1, one_mul]
        rw [this]; ring
      · rw [hpar j ho]; simp
    simp only [hk]
    have e1 : ((-(y * I : ℂ)) ^ (n+1))⁻¹ = -((-1) ^ n * ((y * I : ℂ) ^ (n+1))⁻¹) := by
      rw [neg_pow (y * I : ℂ), mul_inv, ← inv_pow, inv_neg_one, pow_succ (-1 : ℂ)]; ring
    rw [map_mul, conj_I, map_mul, map_sub, hconj y hy hy2, c2, map_inv₀, map_pow, c1, e1]
    have h2 : ((-1:ℂ)) ^ n * (-1) ^ n = 1 := by rw [← pow_add, ← two_mul, pow_mul]; simp
    linear_combination (I * (h (y*I) - P (y*I)) * ((y * I : ℂ) ^ (n+1))⁻¹) * h2
  have main := rect_side k R hR hkc hkd hki
  have hreal : ∀ t : ℝ, (k t).im = (h t).im / t ^ (n+1) := by
    intro t
    have : P t = ((∑ j ∈ Finset.range (n+2), a j * t ^ j : ℝ) : ℂ) := by simp only [hP]; push_cast; rfl
    simp only [hk]
    rw [this, ← ofReal_pow, ← ofReal_inv, im_mul_ofReal, sub_im, ofReal_im, sub_zero, div_eq_mul_inv]
  simp only [hreal] at main
  -- far sides
  have s1 : ∀ x : ℝ, (x:ℂ) + R * I ≠ 0 := fun x => by
    apply slitPlane_ne_zero; rw [mem_slitPlane_iff]; right; simp [hR.ne']
  have s2 : ∀ y : ℝ, (R:ℂ) + y * I ≠ 0 := fun y => by
    apply slitPlane_ne_zero; rw [mem_slitPlane_iff]; left; simp [hR]
  have hsplit : ∀ y : ℂ, y ≠ 0 → k y = h y * (y ^ (n+1))⁻¹ - ∑ j ∈ Finset.range (n+2), (a j : ℂ) * y ^ ((j:ℤ) - n - 1) := by
    intro y hy
    simp only [hk, hP]
    rw [sub_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show (j:ℤ) - n - 1 = j - ((n+1 : ℕ) : ℤ) by push_cast; ring, zpow_sub₀ hy, zpow_natCast, zpow_natCast, div_eq_mul_inv, mul_assoc]
  have m1 : ∀ x ∈ uIcc 0 R, ((x:ℂ) + R * I) ∈ {y : ℂ | 0 ≤ y.re ∧ y.re ≤ R ∧ 0 ≤ y.im ∧ y.im ≤ R} := by
    intro x hx; rw [uIcc_of_le hR.le] at hx
    exact ⟨by simpa using hx.1, by simpa using hx.2, by simpa using hR.le, by simp⟩
  have m2 : ∀ x ∈ uIcc 0 R, ((R:ℂ) + x * I) ∈ {y : ℂ | 0 ≤ y.re ∧ y.re ≤ R ∧ 0 ≤ y.im ∧ y.im ≤ R} := by
    intro x hx; rw [uIcc_of_le hR.le] at hx
    exact ⟨by simpa using hR.le, by simp, by simpa using hx.1, by simpa using hx.2⟩
  have i1 : IntervalIntegrable (fun x : ℝ => h ((x:ℂ) + R * I) * (((x:ℂ) + R * I) ^ (n+1))⁻¹) volume 0 R := by
    refine ContinuousOn.intervalIntegrable ((hc.comp (by fun_prop) m1).mul ?_)
    exact ContinuousOn.inv₀ (by fun_prop) fun x _ => pow_ne_zero _ (s1 x)
  have i2 : IntervalIntegrable (fun x : ℝ => h ((R:ℂ) + x * I) * (((R:ℂ) + x * I) ^ (n+1))⁻¹) volume 0 R := by
    refine ContinuousOn.intervalIntegrable ((hc.comp (by fun_prop) m2).mul ?_)
    exact ContinuousOn.inv₀ (by fun_prop) fun x _ => pow_ne_zero _ (s2 x)
  have Pth := fun j : ℕ => path ((j:ℤ) - n - 1) R hR
  have p1 : IntervalIntegrable (fun x : ℝ => ∑ j ∈ Finset.range (n+2), (a j : ℂ) * ((x:ℂ) + R * I) ^ ((j:ℤ) - n - 1)) volume 0 R := by
    have h := IntervalIntegrable.sum (μ := volume) (Finset.range (n+2)) (fun j _ => (Pth j).1.const_mul (a j : ℂ))
    rwa [Finset.sum_fn] at h
  have p2 : IntervalIntegrable (fun x : ℝ => ∑ j ∈ Finset.range (n+2), (a j : ℂ) * ((R:ℂ) + x * I) ^ ((j:ℤ) - n - 1)) volume 0 R := by
    have h := IntervalIntegrable.sum (μ := volume) (Finset.range (n+2)) (fun j _ => (Pth j).2.1.const_mul (a j : ℂ))
    rwa [Finset.sum_fn] at h
  simp only [fun x => hsplit _ (s1 x), fun x => hsplit _ (s2 x)] at main
  rw [intervalIntegral.integral_sub i1 p1, intervalIntegral.integral_sub i2 p2] at main
  have hPsum : ((∫ x in (0:ℝ)..R, ∑ j ∈ Finset.range (n+2), (a j : ℂ) * ((x:ℂ) + R * I) ^ ((j:ℤ) - n - 1)) -
      I * ∫ x in (0:ℝ)..R, ∑ j ∈ Finset.range (n+2), (a j : ℂ) * ((R:ℂ) + x * I) ^ ((j:ℤ) - n - 1)).im = -(π/2) * a n := by
    rw [intervalIntegral.integral_finsetSum fun j _ => (Pth j).1.const_mul _,
      intervalIntegral.integral_finsetSum fun j _ => (Pth j).2.1.const_mul _, Finset.mul_sum, ← Finset.sum_sub_distrib, im_sum]
    have hterm : ∀ j ∈ Finset.range (n+2), ((∫ x in (0:ℝ)..R, (a j : ℂ) * ((x:ℂ) + R * I) ^ ((j:ℤ) - n - 1)) -
        I * ∫ x in (0:ℝ)..R, (a j : ℂ) * ((R:ℂ) + x * I) ^ ((j:ℤ) - n - 1)).im = if j = n then -(π/2) * a n else 0 := by
      intro j _
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        show ∀ c u v : ℂ, c * u - I * (c * v) = c * (u - I * v) from fun c u v => by ring, (Pth j).2.2, im_ofReal_mul]
      rcases Nat.even_or_odd (j + n) with he | ho
      · obtain ⟨m, hm⟩ := he
        rw [Qk_im _ R hR (Or.inr ⟨(m:ℤ) - n, by omega⟩)]
        by_cases hj : j = n
        · rw [if_pos hj, if_pos (by omega), hj]; ring
        · rw [if_neg hj, if_neg (by omega), mul_zero]
      · rw [hpar j ho, zero_mul]
        have : j ≠ n := by rintro rfl; exact Nat.not_even_iff_odd.2 ho ⟨j, rfl⟩
        rw [if_neg this]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']; simp
  have hfar : ∀ w : ℂ, 0 ≤ w.re → w.re ≤ R → 0 ≤ w.im → w.im ≤ R → R ≤ ‖w‖ → ‖h w * (w ^ (n+1))⁻¹‖ ≤ M * R⁻¹ ^ (n+1) := by
    intro w h1 h2 h3 h4 h5
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM w h1 h2 h3 h4)
    rw [norm_mul, norm_inv, norm_pow, ← inv_pow]
    have := hM w h1 h2 h3 h4
    have : ‖w‖⁻¹ ≤ R⁻¹ := inv_anti₀ hR h5
    gcongr
  have n1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := R) (C := M * R⁻¹ ^ (n+1))
    (f := fun x : ℝ => h ((x:ℂ) + R * I) * (((x:ℂ) + R * I) ^ (n+1))⁻¹) (by
      intro x hx
      rw [uIoc_of_le hR.le] at hx
      have hm := m1 x (by rw [uIcc_of_le hR.le]; exact ⟨hx.1.le, hx.2⟩)
      refine hfar _ hm.1 hm.2.1 hm.2.2.1 hm.2.2.2 ?_
      have := Complex.abs_im_le_norm ((x:ℂ) + R * I)
      simp at this; exact (le_abs_self R).trans this)
  have n2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := R) (C := M * R⁻¹ ^ (n+1))
    (f := fun x : ℝ => h ((R:ℂ) + x * I) * (((R:ℂ) + x * I) ^ (n+1))⁻¹) (by
      intro x hx
      rw [uIoc_of_le hR.le] at hx
      have hm := m2 x (by rw [uIcc_of_le hR.le]; exact ⟨hx.1.le, hx.2⟩)
      refine hfar _ hm.1 hm.2.1 hm.2.2.1 hm.2.2.2 ?_
      have := Complex.abs_re_le_norm ((R:ℂ) + x * I)
      simp at this; exact (le_abs_self R).trans this)
  rw [sub_zero, abs_of_pos hR] at n1 n2
  have e : M * R⁻¹ ^ (n+1) * R = M * R⁻¹ ^ n := by rw [pow_succ]; field_simp
  rw [e] at n1 n2
  set T1 := ∫ x in (0:ℝ)..R, h ((x:ℂ) + R * I) * (((x:ℂ) + R * I) ^ (n+1))⁻¹
  set T2 := ∫ x in (0:ℝ)..R, h ((R:ℂ) + x * I) * (((R:ℂ) + x * I) ^ (n+1))⁻¹
  have final : (∫ t in (0:ℝ)..R, (h t).im / t ^ (n+1)) - π/2 * a n = (T1 - I * T2).im := by
    rw [main]
    simp only [sub_im, mul_sub] at hPsum ⊢
    linarith
  rw [final]
  refine (Complex.abs_im_le_norm _).trans ((norm_sub_le _ _).trans ?_)
  rw [norm_mul, norm_I, one_mul]
  linarith

end Pendulum
end

section
open MeasureTheory Set Filter Complex
open scoped Topology Real ComplexConjugate

namespace Pendulum

theorem uniq {𝕜 : Type*} [NontriviallyNormedField 𝕜] (c : ℕ → 𝕜)
    (h : ∀ᶠ z in 𝓝 (0:𝕜), HasSum (fun k => z ^ k * c k) 0) : ∀ k, c k = 0 := by
  have hp : HasFPowerSeriesAt (fun _ : 𝕜 => (0:𝕜)) (FormalMultilinearSeries.ofScalars 𝕜 c) 0 := by
    rw [hasFPowerSeriesAt_iff]
    simpa [FormalMultilinearSeries.coeff_ofScalars] using h
  intro k
  have h0 := hp.eq_zero
  have := congrArg (fun p : FormalMultilinearSeries 𝕜 𝕜 𝕜 => p.coeff k) h0
  simp only [FormalMultilinearSeries.coeff_ofScalars] at this
  rw [this]; simp [FormalMultilinearSeries.coeff]

theorem Gt_an : AnalyticAt ℂ Gt 0 := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  have hmem : (0:ℂ) ∈ Sq := ⟨by simp, by simp; norm_num, by simp, by simp; norm_num⟩
  have hne : Complex.cos (2 * (0:ℂ)) ≠ 0 := by simp
  obtain ⟨h1, _, h3, h4, h5⟩ := Sq_facts 0 hmem hne
  have c1 : ContinuousAt (fun y : ℂ => Complex.cos (2*y)) 0 := by fun_prop
  have c2 : ContinuousAt (fun y : ℂ => wf (Complex.cos (2*y))) 0 :=
    ContinuousAt.comp (g := wf) (wf_diff _ h1 hne).continuousAt c1
  have c3 : ContinuousAt (fun y : ℂ => Nf (wf (Complex.cos (2*y)))) 0 :=
    ContinuousAt.comp (g := Nf) (Nf_diff _ h4 h5).continuousAt c2
  have hN0 : Nf (wf (Complex.cos (2 * (0:ℂ)))) ≠ 0 := by
    intro h0
    have := Nf_re_pos _ h4 h5
    rw [h0] at this; simp at this
  have e1 := c2.eventually (Nf_diff_ev _ h4 h5)
  have e2 := c1.eventually_ne hne
  have e3 := c3.eventually_ne hN0
  have e4 : ∀ᶠ y : ℂ in 𝓝 0, (I * Complex.cos (2*y)) ∈ slitPlane := by
    have : ContinuousAt (fun y : ℂ => I * Complex.cos (2*y)) 0 := by fun_prop
    refine this.eventually (isOpen_slitPlane.mem_nhds ?_)
    rw [mem_slitPlane_iff]; right; simp
  filter_upwards [e1, e2.eventually_nhds, e3, e4] with y k1 k2 k3 k4
  have hev : Gt =ᶠ[𝓝 y] fun y => (π/2 : ℝ) / Nf (wf (Complex.cos (2 * y))) := by
    filter_upwards [k2] with z hz
    rw [Gt, if_neg hz]
  refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
  have d1 : DifferentiableAt ℂ (fun y : ℂ => Complex.cos (2*y)) y := by fun_prop
  have d2 : DifferentiableAt ℂ (fun y : ℂ => wf (Complex.cos (2*y))) y := by
    unfold wf
    have d3 : DifferentiableAt ℂ (fun y : ℂ => I * Complex.cos (2*y)) y := by fun_prop
    exact (d3.cpow_const k4).const_mul _
  exact (differentiableAt_const _).div (DifferentiableAt.comp (g := Nf) y k1 d2) k3

/-- `h = t(2y) G(y)` with a trigonometric factor -/
theorem series (h : ℂ → ℂ) (hh : AnalyticAt ℂ h 0) (σ : ℂ) (hσ : ∀ y, h (-y) = σ * h y)
    (hreal : ∀ᶠ x : ℝ in 𝓝 0, (h x).im = 0) :
    ∃ a : ℕ → ℝ, (∀ᶠ z in 𝓝 (0:ℂ), HasSum (fun k => z ^ k * (a k : ℂ)) (h z)) ∧
      (∀ k, (-1) ^ k ≠ σ → a k = 0) ∧
      ∀ n, (fun y : ℂ => h y - ∑ k ∈ Finset.range n, (a k : ℂ) * y ^ k) =O[𝓝 0] fun y => ‖y‖ ^ n := by
  obtain ⟨p, hp⟩ := hh
  have hs := hasFPowerSeriesAt_iff.1 hp
  simp only [smul_eq_mul, zero_add] at hs
  have hcast : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝 0) (𝓝 0) := by
    simpa using continuous_ofReal.tendsto (0:ℝ)
  have him : ∀ k, (p.coeff k).im = 0 := by
    apply uniq
    filter_upwards [hcast.eventually hs, hreal] with x hx hx0
    have := Complex.hasSum_im hx
    rw [hx0] at this
    refine this.congr_fun ?_ |> fun h => h
    intro k
    rw [← ofReal_pow, im_ofReal_mul]
  have hcoe : ∀ k, (((p.coeff k).re : ℝ) : ℂ) = p.coeff k := fun k => Complex.ext (by simp) (by simp [him k])
  refine ⟨fun k => (p.coeff k).re, ?_, ?_, ?_⟩
  · simpa only [hcoe] using hs
  · have hneg : Tendsto (fun z : ℂ => -z) (𝓝 0) (𝓝 0) := by simpa using (continuous_neg (G := ℂ)).tendsto 0
    have := uniq (fun k => ((-1) ^ k - σ) * p.coeff k) (by
      filter_upwards [hs, hneg.eventually hs] with z h1 h2
      rw [hσ] at h2
      have h3 := h2.sub (h1.mul_left σ)
      rw [sub_self] at h3
      refine h3.congr_fun ?_ |> fun h => h
      intro k
      rw [neg_pow]; ring)
    intro k hk
    have h4 := this k
    rcases mul_eq_zero.1 h4 with h5 | h5
    · exact absurd (sub_eq_zero.1 h5) hk
    · simp only [h5, zero_re]
  · intro n
    have := hp.isBigO_sub_partialSum_pow n
    simp only [zero_add] at this
    refine this.congr_left fun y => ?_
    rw [FormalMultilinearSeries.partialSum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hcoe, FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul, mul_comm]

/-- growth bounds from a one-signed density -/
theorem growth (φ : ℝ → ℝ) (ρ R M : ℝ) (hρ : 0 < ρ) (hR : ρ < R) (hc : ContinuousOn φ (Icc 0 R))
    (h0 : ∀ t, 0 ≤ t → t ≤ ρ → φ t = 0) (hpos : ∀ t, ρ < t → t ≤ R → 0 < φ t) (hM : 0 ≤ M)
    (a : ℕ → ℝ) (S : Set ℕ) (ha : ∀ n ∈ S, |(∫ t in (0:ℝ)..R, φ t / t ^ (n+1)) - π/2 * a n| ≤ 2 * M * R⁻¹ ^ n) :
    (∃ K > 0, ∀ n ∈ S, |a n| ≤ K * ρ⁻¹ ^ n) ∧
    ∀ r, ρ < r → r < R → ∃ κ > 0, ∃ N : ℕ, ∀ n ∈ S, N ≤ n → κ * r⁻¹ ^ n ≤ |a n| := by
  have hR0 : 0 < R := hρ.trans hR
  have hπ := Real.pi_gt_three
  have hmax : ∀ t : ℝ, 0 < max t ρ := fun t => lt_max_of_lt_right hρ
  have heq : ∀ n : ℕ, ∫ t in (0:ℝ)..R, φ t / t ^ (n+1) = ∫ t in (0:ℝ)..R, φ t / (max t ρ) ^ (n+1) := by
    intro n
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hR0.le] at ht
    rcases le_total t ρ with h | h
    · simp only [h0 t ht.1 h, zero_div]
    · simp only [max_eq_left h]
  have hcn : ∀ n : ℕ, ContinuousOn (fun t => φ t / (max t ρ) ^ (n+1)) (Icc 0 R) := fun n =>
    hc.div (by fun_prop) fun t _ => (pow_pos (hmax t) _).ne'
  have hin : ∀ n : ℕ, ∀ x y, 0 ≤ x → x ≤ y → y ≤ R → IntervalIntegrable (fun t => φ t / (max t ρ) ^ (n+1)) volume x y := by
    intro n x y h1 h2 h3
    refine ContinuousOn.intervalIntegrable ((hcn n).mono ?_)
    rw [uIcc_of_le h2]; exact Icc_subset_Icc h1 h3
  have hφ0 : ∀ t, 0 ≤ t → t ≤ R → 0 ≤ φ t := by
    intro t h1 h2
    rcases le_or_gt t ρ with h | h
    · rw [h0 t h1 h]
    · exact (hpos t h h2).le
  have hnn : ∀ n t, 0 ≤ t → t ≤ R → 0 ≤ φ t / (max t ρ) ^ (n+1) := fun n t h1 h2 =>
    div_nonneg (hφ0 t h1 h2) (pow_pos (hmax t) _).le
  constructor
  · obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl, hR0.le⟩)
    refine ⟨B * ρ⁻¹ * R + 2 * M + 1, by positivity, fun n hn => ?_⟩
    have h1 := ha n hn
    rw [heq] at h1
    have h2 : ‖∫ t in (0:ℝ)..R, φ t / (max t ρ) ^ (n+1)‖ ≤ (B * ρ⁻¹ ^ (n+1)) * |R - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
      rw [uIoc_of_le hR0.le] at ht
      rw [norm_div, Real.norm_of_nonneg (pow_pos (hmax t) _).le, div_eq_mul_inv, ← inv_pow]
      have := hB t ⟨ht.1.le, ht.2⟩
      have : (max t ρ)⁻¹ ≤ ρ⁻¹ := inv_anti₀ hρ (le_max_right _ _)
      have := (hmax t)
      gcongr
    rw [sub_zero, abs_of_pos hR0, Real.norm_eq_abs] at h2
    have h3 : R⁻¹ ^ n ≤ ρ⁻¹ ^ n := by have := inv_anti₀ hρ hR.le; gcongr
    have h4 : |π/2 * a n| ≤ B * ρ⁻¹ ^ (n+1) * R + 2 * M * ρ⁻¹ ^ n := by
      have : 2 * M * R⁻¹ ^ n ≤ 2 * M * ρ⁻¹ ^ n := by gcongr
      have t1 := abs_sub_abs_le_abs_sub (π/2 * a n) (∫ t in (0:ℝ)..R, φ t / (max t ρ) ^ (n+1))
      rw [abs_sub_comm] at t1
      linarith
    rw [abs_mul, abs_of_pos (by positivity)] at h4
    have h5 : |a n| ≤ π/2 * |a n| := by nlinarith [abs_nonneg (a n)]
    have h6 : 0 < ρ⁻¹ ^ n := by positivity
    rw [pow_succ] at h4
    nlinarith
  · intro r hr1 hr2
    have hr0 : 0 < r := hρ.trans hr1
    set J := ∫ t in ρ..r, φ t
    have hcr : ContinuousOn φ (Icc ρ r) := hc.mono (Icc_subset_Icc hρ.le hr2.le)
    have hJ : 0 < J := by
      refine intervalIntegral.intervalIntegral_pos_of_pos_on ?_ (fun t ht => hpos t ht.1 (ht.2.le.trans hr2.le)) hr1
      refine ContinuousOn.intervalIntegrable ?_
      rwa [uIcc_of_le hr1.le]
    set κ := J * r⁻¹ / π
    have hκ : 0 < κ := by positivity
    have hlim : Tendsto (fun n : ℕ => (2 * M) * (r * R⁻¹) ^ n) atTop (𝓝 0) := by
      have : Tendsto (fun n : ℕ => (r * R⁻¹) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by rw [← div_eq_mul_inv, div_lt_one hR0]; exact hr2)
      simpa using this.const_mul (2 * M)
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds (by positivity : (0:ℝ) < J * r⁻¹ / 3)))
    refine ⟨J * r⁻¹ / 6, by positivity, N, fun n hn hNn => ?_⟩
    have h1 := ha n hn
    rw [heq] at h1
    have h2 : J * r⁻¹ ^ (n+1) ≤ ∫ t in (0:ℝ)..R, φ t / (max t ρ) ^ (n+1) := by
      have e1 : ∫ t in (0:ℝ)..R, φ t / (max t ρ) ^ (n+1) = (∫ t in (0:ℝ)..ρ, φ t / (max t ρ) ^ (n+1)) +
          ((∫ t in ρ..r, φ t / (max t ρ) ^ (n+1)) + ∫ t in r..R, φ t / (max t ρ) ^ (n+1)) := by
        rw [intervalIntegral.integral_add_adjacent_intervals (hin n _ _ hρ.le hr1.le hr2.le) (hin n _ _ hr0.le hr2.le le_rfl),
          intervalIntegral.integral_add_adjacent_intervals (hin n _ _ le_rfl hρ.le hR.le) (hin n _ _ hρ.le hR.le le_rfl)]
      have e2 : 0 ≤ ∫ t in (0:ℝ)..ρ, φ t / (max t ρ) ^ (n+1) :=
        intervalIntegral.integral_nonneg hρ.le fun t ht => hnn n t ht.1 (ht.2.trans hR.le)
      have e3 : 0 ≤ ∫ t in r..R, φ t / (max t ρ) ^ (n+1) :=
        intervalIntegral.integral_nonneg hr2.le fun t ht => hnn n t (hr0.le.trans ht.1) ht.2
      have e4 : J * r⁻¹ ^ (n+1) ≤ ∫ t in ρ..r, φ t / (max t ρ) ^ (n+1) := by
        rw [← intervalIntegral.integral_mul_const]
        refine intervalIntegral.integral_mono_on hr1.le ?_ (hin n _ _ hρ.le hr1.le hr2.le) fun t ht => ?_
        · refine ContinuousOn.intervalIntegrable ?_
          rw [uIcc_of_le hr1.le]; exact hcr.mul continuousOn_const
        · rw [div_eq_mul_inv, ← inv_pow]
          have := hφ0 t (hρ.le.trans ht.1) (ht.2.trans hr2.le)
          have : r⁻¹ ≤ (max t ρ)⁻¹ := inv_anti₀ (hmax t) (max_le ht.2 hr1.le)
          gcongr
      linarith
    have h3 : 2 * M * R⁻¹ ^ n ≤ J * r⁻¹ / 3 * r⁻¹ ^ n := by
      have := (hN n hNn).le
      have e : 2 * M * R⁻¹ ^ n = (2 * M * (r * R⁻¹) ^ n) * r⁻¹ ^ n := by
        rw [mul_pow, inv_pow r]; field_simp
      rw [e]; gcongr
    have hrn : 0 < r⁻¹ ^ n := by positivity
    have h4 : J * r⁻¹ ^ (n+1) - 2 * M * R⁻¹ ^ n ≤ π/2 * a n := by linarith [(abs_le.1 h1).2]
    rw [pow_succ] at h4
    have h5 : J * r⁻¹ * (2/3) * r⁻¹ ^ n ≤ π/2 * a n := by nlinarith
    have hπ4 := Real.pi_lt_four
    have h6 : 0 ≤ a n := by
      by_contra hneg; push Not at hneg
      have : 0 < J * r⁻¹ * (2/3) * r⁻¹ ^ n := by positivity
      nlinarith
    rw [abs_of_nonneg h6]
    have : π/2 * a n ≤ 2 * a n := by nlinarith
    have : 0 < J * r⁻¹ * r⁻¹ ^ n := by positivity
    nlinarith

theorem root (c : ℕ → ℝ) (ρ R : ℝ) (hρ : 0 < ρ) (hR : ρ < R) (hU : ∃ K > 0, ∀ n, |c n| ≤ K * ρ⁻¹ ^ n)
    (hL : ∀ r, ρ < r → r < R → ∃ κ > 0, ∃ N : ℕ, ∀ n, N ≤ n → κ * r⁻¹ ^ n ≤ |c n|) :
    Tendsto (fun n : ℕ => |c n| ^ (-(1 / (n:ℝ)))) atTop (𝓝 ρ) := by
  have hconst : ∀ K s : ℝ, 0 < K → Tendsto (fun n : ℕ => K ^ (-(1 / (n:ℝ))) * s) atTop (𝓝 s) := by
    intro K s hK
    have h1 : Tendsto (fun n : ℕ => -(1 / (n:ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
    have h2 : Tendsto (fun n : ℕ => K ^ (-(1 / (n:ℝ)))) atTop (𝓝 (K ^ (0:ℝ))) :=
      (Real.continuous_const_rpow hK.ne').continuousAt.tendsto.comp h1
    rw [Real.rpow_zero] at h2
    simpa using h2.mul_const s
  have hpow : ∀ K s : ℝ, 0 < K → 0 < s → ∀ n : ℕ, 1 ≤ n → (K * s⁻¹ ^ n) ^ (-(1 / (n:ℝ))) = K ^ (-(1 / (n:ℝ))) * s := by
    intro K s hK hs n hn
    have hn0 : (n:ℝ) ≠ 0 := by positivity
    rw [Real.mul_rpow hK.le (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    rw [show (n:ℝ) * -(1 / (n:ℝ)) = -1 by field_simp, Real.rpow_neg_one, inv_inv]
  obtain ⟨r0, hr0a, hr0b⟩ := exists_between hR
  obtain ⟨κ0, hκ0, N0, hN0⟩ := hL r0 hr0a hr0b
  rw [tendsto_order]
  constructor
  · intro l hl
    obtain ⟨K, hK, hKn⟩ := hU
    have h1 := (hconst K ρ hK).eventually (lt_mem_nhds hl)
    filter_upwards [h1, eventually_ge_atTop (max N0 1)] with n hn hn1
    have hn2 : 1 ≤ n := le_trans (le_max_right _ _) hn1
    have hcpos : 0 < |c n| := lt_of_lt_of_le (by have := hρ.trans hr0a; positivity) (hN0 n (le_trans (le_max_left _ _) hn1))
    refine lt_of_lt_of_le hn ?_
    rw [← hpow K ρ hK hρ n hn2]
    exact Real.rpow_le_rpow_of_nonpos hcpos (hKn n) (by rw [neg_nonpos]; positivity)
  · intro u hu
    obtain ⟨r, hr1, hr2⟩ := exists_between (lt_min hu hR)
    obtain ⟨κ, hκ, N, hN⟩ := hL r hr1 (lt_of_lt_of_le hr2 (min_le_right _ _))
    have hr : 0 < r := hρ.trans hr1
    have h1 := (hconst κ r hκ).eventually (gt_mem_nhds (lt_of_lt_of_le hr2 (min_le_left _ _)))
    filter_upwards [h1, eventually_ge_atTop (max N 1)] with n hn hn1
    have hn2 : 1 ≤ n := le_trans (le_max_right _ _) hn1
    refine lt_of_le_of_lt ?_ hn
    rw [← hpow κ r hκ hr n hn2]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (hN n (le_trans (le_max_left _ _) hn1)) (by rw [neg_nonpos]; positivity)

end Pendulum
end

section
open MeasureTheory Set Filter Complex
open scoped Topology Real ComplexConjugate

namespace Pendulum

noncomputable def hE (y : ℂ) : ℂ := Complex.cos (2*y) * Gt y
noncomputable def hO (y : ℂ) : ℂ := Complex.sin (2*y) * Gt y

theorem Gt_real_small (x : ℝ) (h : |x| < π/4) : (Gt x).im = 0 := by
  have hx := abs_lt.1 h
  have hc : 0 < Real.cos (2*x) := Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have : Complex.cos (2 * (x:ℂ)) = ((Real.cos (2*x) : ℝ) : ℂ) := by push_cast; rfl
  rw [Gt_pos _ _ hc this, ofReal_im]

theorem Gt_imag (x : ℝ) : ∃ r : ℝ, Gt (x * I) = r := ⟨_, Gt_pos _ _ (Real.cosh_pos _) (cos_imag x)⟩

theorem hE_real (t : ℝ) : (hE t).im = Real.cos (2*t) * (Gt t).im := by
  have : Complex.cos (2 * (t:ℂ)) = ((Real.cos (2*t) : ℝ) : ℂ) := by push_cast; rfl
  rw [hE, this, im_ofReal_mul]
theorem hO_real (t : ℝ) : (hO t).im = Real.sin (2*t) * (Gt t).im := by
  have : Complex.sin (2 * (t:ℂ)) = ((Real.sin (2*t) : ℝ) : ℂ) := by push_cast; rfl
  rw [hO, this, im_ofReal_mul]

theorem Gt_im_zero (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ π/4) : (Gt t).im = 0 := by
  rcases h1.lt_or_eq with h | h
  · exact Gt_real_small t (by rwa [abs_of_nonneg h0])
  · have : Complex.cos (2 * (t:ℂ)) = 0 := by
      rw [h]; push_cast
      rw [show (2:ℂ) * (π/4) = π/2 by ring, Complex.cos_pi_div_two]
    rw [Gt, if_pos this]; simp

theorem small_ev : ∀ᶠ x : ℝ in 𝓝 0, |x| < π/4 := by
  have : Continuous fun x : ℝ => |x| := continuous_abs
  have h := this.tendsto 0
  rw [abs_zero] at h
  exact h.eventually (gt_mem_nhds (by positivity))

theorem Sq_compact_bound (h : ℂ → ℂ) (hc : ContinuousOn h Sq) : ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ Sq, ‖h y‖ ≤ M := by
  have hSq : Sq = Icc (0:ℝ) (4/5) ×ℂ Icc (0:ℝ) (4/5) := by
    ext y; rw [mem_reProdIm]; simp only [Sq, mem_ofPred_eq, mem_Icc]; tauto
  have hk : IsCompact Sq := by rw [hSq]; exact isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨M, hM⟩ := hk.exists_bound_of_continuousOn hc
  exact ⟨max M 0, le_max_right _ _, fun y hy => (hM y hy).trans (le_max_left _ _)⟩

theorem hE_an : AnalyticAt ℂ hE 0 := by
  have : AnalyticAt ℂ (fun y : ℂ => Complex.cos (2*y)) 0 := by fun_prop
  exact this.mul Gt_an
theorem hO_an : AnalyticAt ℂ hO 0 := by
  have : AnalyticAt ℂ (fun y : ℂ => Complex.sin (2*y)) 0 := by fun_prop
  exact this.mul Gt_an

theorem hE_cont : ContinuousOn hE Sq := (by fun_prop : ContinuousOn (fun y : ℂ => Complex.cos (2*y)) Sq).mul Gt_cont
theorem hO_cont : ContinuousOn hO Sq := (by fun_prop : ContinuousOn (fun y : ℂ => Complex.sin (2*y)) Sq).mul Gt_cont

theorem Gt_diff_in (y : ℂ) (h1 : 0 < y.re) (h2 : y.re < 4/5) (h3 : 0 < y.im) (h4 : y.im < 4/5) : DifferentiableAt ℂ Gt y := by
  have hmem : y ∈ Sq := ⟨h1.le, h2.le, h3.le, h4.le⟩
  refine Gt_diff y hmem fun h0 => ?_
  have e : (Complex.cos (2*y)).im = -(Real.sin (2*y.re) * Real.sinh (2*y.im)) := by
    have : (2:ℂ) * y = (2*y.re : ℝ) + (2*y.im : ℝ) * I := by
      conv_lhs => rw [← re_add_im y]
      push_cast; ring
    rw [this, Complex.cos_add, Complex.cos_mul_I, Complex.sin_mul_I, ← ofReal_cos, ← ofReal_sin, ← ofReal_cosh, ← ofReal_sinh,
      ← mul_assoc, ← ofReal_mul, ← ofReal_mul, sub_im, ofReal_im, im_ofReal_mul, I_im]
    ring
  rw [h0, zero_im] at e
  have hπ := Real.pi_gt_three
  have : 0 < Real.sin (2*y.re) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have : 0 < Real.sinh (2*y.im) := Real.sinh_pos_iff.2 (by linarith)
  have : 0 < Real.sin (2*y.re) * Real.sinh (2*y.im) := by positivity
  linarith

theorem main_limit : Tendsto (fun n : ℕ => (|iteratedDeriv n (fun x : ℝ => agm 1 (Real.exp (4 * x))) 0 / (n.factorial : ℝ)|) ^ (-(1 / (n : ℝ))))
    atTop (𝓝 (π/4)) := by
  have hπ := Real.pi_gt_d2
  have hπ' := Real.pi_lt_d2
  have hR : π/4 < 4/5 := by linarith
  obtain ⟨α, hα1, hα2, hα3⟩ := series hE hE_an 1 (fun y => by rw [hE, hE, mul_neg, Complex.cos_neg, Gt_even, one_mul])
    (by filter_upwards [small_ev] with x hx; rw [hE_real, Gt_real_small x hx, mul_zero])
  obtain ⟨β, hβ1, hβ2, hβ3⟩ := series hO hO_an (-1) (fun y => by rw [hO, hO, mul_neg, Complex.sin_neg, Gt_even]; ring)
    (by filter_upwards [small_ev] with x hx; rw [hO_real, Gt_real_small x hx, mul_zero])
  have hα0 : ∀ k, Odd k → α k = 0 := fun k hk => hα2 k (by rw [hk.neg_one_pow]; norm_num)
  have hβ0 : ∀ k, Even k → β k = 0 := fun k hk => hβ2 k (by rw [hk.neg_one_pow]; norm_num)
  obtain ⟨M1, hM1, hB1⟩ := Sq_compact_bound hE hE_cont
  obtain ⟨M2, hM2, hB2⟩ := Sq_compact_bound hO hO_cont
  have F1 : ∀ n ∈ {n : ℕ | Even n}, |(∫ t in (0:ℝ)..(4/5), (hE t).im / t ^ (n+1)) - π/2 * α n| ≤ 2 * M1 * (4/5 : ℝ)⁻¹ ^ n := by
    intro n hn
    refine coeff_formula hE (4/5) M1 (by norm_num) n α hE_cont (fun y a b c d => hB1 y ⟨a, b, c, d⟩)
      (fun y a b c d => DifferentiableAt.mul (by fun_prop) (Gt_diff_in y a b c d)) (hα3 (n+2))
      (fun k hk => hα0 k (by
        rcases Nat.even_or_odd k with h | h
        · exact absurd (h.add hn) (Nat.not_even_iff_odd.2 hk)
        · exact h)) (fun y _ _ => ?_)
    obtain ⟨r, hr⟩ := Gt_imag y
    have hn' : Even n := hn
    rw [hE, cos_imag, hr, ← ofReal_mul, conj_ofReal, hn'.neg_one_pow, one_mul]
  have F2 : ∀ n ∈ {n : ℕ | Odd n}, |(∫ t in (0:ℝ)..(4/5), (hO t).im / t ^ (n+1)) - π/2 * β n| ≤ 2 * M2 * (4/5 : ℝ)⁻¹ ^ n := by
    intro n hn
    refine coeff_formula hO (4/5) M2 (by norm_num) n β hO_cont (fun y a b c d => hB2 y ⟨a, b, c, d⟩)
      (fun y a b c d => DifferentiableAt.mul (by fun_prop) (Gt_diff_in y a b c d)) (hβ3 (n+2))
      (fun k hk => hβ0 k (by
        rcases Nat.even_or_odd k with h | h
        · exact h
        · exact absurd (h.add_odd hn) (Nat.not_even_iff_odd.2 hk))) (fun y _ _ => ?_)
    obtain ⟨r, hr⟩ := Gt_imag y
    have hn' : Odd n := hn
    have hs : Complex.sin (2 * (y * I)) = ((Real.sinh (2*y) : ℝ) : ℂ) * I := by
      rw [← mul_assoc, Complex.sin_mul_I]; push_cast; rfl
    rw [hO, hs, hr, hn'.neg_one_pow, map_mul, map_mul, conj_ofReal, conj_ofReal, conj_I]; ring
  have cpath : ∀ t ∈ Icc (0:ℝ) (4/5), (t:ℂ) ∈ Sq := fun t ht => ⟨by simpa using ht.1, by simpa using ht.2, by simp, by simp; norm_num⟩
  have G1 := growth (fun t => (hE t).im) (π/4) (4/5) M1 (by positivity) hR
    (continuous_im.comp_continuousOn (hE_cont.comp (by fun_prop) cpath))
    (fun t h0 h1 => by rw [hE_real, Gt_im_zero t h0 h1, mul_zero])
    (fun t h0 h1 => by
      rw [hE_real]
      exact mul_pos_of_neg_of_neg (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)) (Gt_neg t h0 h1))
    hM1 α {n | Even n} F1
  have G2 := growth (fun t => -(hO t).im) (π/4) (4/5) M2 (by positivity) hR
    (continuous_im.comp_continuousOn (hO_cont.comp (by fun_prop) cpath)).neg
    (fun t h0 h1 => by rw [hO_real, Gt_im_zero t h0 h1, mul_zero, neg_zero])
    (fun t h0 h1 => by
      rw [hO_real]
      have a1 : 0 < Real.sin (2*t) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have := mul_neg_of_pos_of_neg a1 (Gt_neg t h0 h1)
      linarith)
    hM2 (fun n => -β n) {n | Odd n} (fun n hn => by
      have := F2 n hn
      have e : (∫ t in (0:ℝ)..(4/5), -(hO t).im / t ^ (n+1)) = -∫ t in (0:ℝ)..(4/5), (hO t).im / t ^ (n+1) := by
        rw [← intervalIntegral.integral_neg]; congr 1; ext t; ring
      rw [e, show -(∫ t in (0:ℝ)..(4/5), (hO t).im / t ^ (n+1)) - π/2 * -β n = -((∫ t in (0:ℝ)..(4/5), (hO t).im / t ^ (n+1)) - π/2 * β n) by ring, abs_neg]
      exact this)
  simp only [abs_neg] at G2
  -- the real Taylor coefficients
  set d : ℕ → ℂ := fun k => I ^ k * (α k : ℂ) - I * (I ^ k * (β k : ℂ))
  have hser : HasFPowerSeriesAt (fun x : ℝ => agm 1 (Real.exp (4 * x))) (FormalMultilinearSeries.ofScalars ℝ fun k => (d k).re) 0 := by
    rw [hasFPowerSeriesAt_iff]
    have hcast : Tendsto (fun x : ℝ => (x:ℂ) * I) (𝓝 0) (𝓝 0) := by
      have : Continuous fun x : ℝ => (x:ℂ) * I := by fun_prop
      simpa using this.tendsto 0
    filter_upwards [hcast.eventually hα1, hcast.eventually hβ1] with x h1 h2
    have h3 := h1.sub (h2.mul_left I)
    have e : hE (x * I) - I * hO (x * I) = ((agm 1 (Real.exp (4*x)) : ℝ) : ℂ) := by
      have hs : Complex.sin (2 * (x * I)) = ((Real.sinh (2*x) : ℝ) : ℂ) * I := by
        rw [← mul_assoc, Complex.sin_mul_I]; push_cast; rfl
      rw [agm_Gt, hE, hO, cos_imag, hs]
      have : cexp (2*x) = ((Real.cosh (2*x) : ℝ) : ℂ) + ((Real.sinh (2*x) : ℝ) : ℂ) := by
        rw [← ofReal_add, Real.cosh_add_sinh]; push_cast; rfl
      rw [this]
      linear_combination -((Real.sinh (2*x) : ℝ) : ℂ) * Gt (x * I) * I_sq
    rw [e] at h3
    have h4 := Complex.hasSum_re h3
    rw [ofReal_re] at h4
    simp only [FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, zero_add]
    refine h4.congr_fun ?_ |> fun h => h
    intro k
    have : ((x:ℂ) * I) ^ k * (α k : ℂ) - I * (((x:ℂ) * I) ^ k * (β k : ℂ)) = ((x ^ k : ℝ) : ℂ) * d k := by
      simp only [d]; rw [mul_pow]; push_cast; ring
    rw [this, re_ofReal_mul]
  have hcoef : ∀ n : ℕ, iteratedDeriv n (fun x : ℝ => agm 1 (Real.exp (4 * x))) 0 / (n.factorial : ℝ) = (d n).re := by
    intro n
    obtain ⟨r, hr⟩ := hser
    have := hr.factorial_smul 1 n
    rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, FormalMultilinearSeries.coeff_ofScalars, one_pow, one_smul] at this
    rw [iteratedDeriv_eq_iteratedFDeriv, ← this, nsmul_eq_mul]
    field_simp
  simp only [hcoef]
  have hIa : ∀ (n : ℕ), Even n → |(d n).re| = |α n| := by
    intro n hn
    obtain ⟨m, hm⟩ := hn
    have : d n = (((-1) ^ m * α n : ℝ) : ℂ) := by
      simp only [d, hβ0 n ⟨m, hm⟩]
      have : I ^ n = (-1) ^ m := by rw [hm, ← two_mul, pow_mul, I_sq]
      rw [this]; push_cast; ring
    rw [this, ofReal_re, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have hIb : ∀ (n : ℕ), Odd n → |(d n).re| = |β n| := by
    intro n hn
    obtain ⟨m, hm⟩ := hn
    have : d n = (((-1) ^ m * β n : ℝ) : ℂ) := by
      simp only [d, hα0 n ⟨m, hm⟩]
      have : I * I ^ n = -(-1) ^ m := by rw [hm, ← pow_succ', show 2*m+1+1 = 2*(m+1) by ring, pow_mul, I_sq, pow_succ]; ring
      push_cast
      linear_combination -(β n : ℂ) * this
    rw [this, ofReal_re, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  refine root (fun n => (d n).re) (π/4) (4/5) (by positivity) hR ?_ ?_
  · obtain ⟨K1, hK1, h1⟩ := G1.1
    obtain ⟨K2, hK2, h2⟩ := G2.1
    refine ⟨K1 + K2, by positivity, fun n => ?_⟩
    have hp : 0 < (π/4)⁻¹ ^ n := by positivity
    rcases Nat.even_or_odd n with hn | hn
    · rw [hIa n hn]; have := h1 n hn; nlinarith
    · rw [hIb n hn]; have := h2 n hn; nlinarith
  · intro r h1 h2
    obtain ⟨k1, hk1, N1, g1⟩ := G1.2 r h1 h2
    obtain ⟨k2, hk2, N2, g2⟩ := G2.2 r h1 h2
    have hr : 0 < r := lt_trans (by positivity) h1
    refine ⟨min k1 k2, lt_min hk1 hk2, max N1 N2, fun n hn => ?_⟩
    have hp : 0 < r⁻¹ ^ n := by positivity
    rcases Nat.even_or_odd n with he | ho
    · rw [hIa n he]
      refine le_trans ?_ (g1 n he (le_trans (le_max_left _ _) hn))
      have := min_le_left k1 k2; gcongr
    · rw [hIb n ho]
      refine le_trans ?_ (g2 n ho (le_trans (le_max_right _ _) hn))
      have := min_le_right k1 k2; gcongr

end Pendulum
end

theorem OMA.solution : type_of% @OMA.S_oeis_a174846.main := by
  refine ⟨Real.pi / 4, Pendulum.main_limit, ?_⟩
  have := Real.pi_lt_d2
  linarith
