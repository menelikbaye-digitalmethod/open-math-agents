import OMAStatements.S_mo_332688
import Mathlib
open Real Filter OMA.S_mo_332688
noncomputable section
private def F (s c : ℝ) := s-c+c^2*s/2
private def G (s c : ℝ) := 1+3*c^2/2-c*s/2
private def H (s c : ℝ) := 4*c^2+s^2+7*c*s/2
private lemma gp (u : ℝ) : 0 < G (sin u) (cos u) := by
  unfold G
  nlinarith [sin_sq_add_cos_sq u, sq_nonneg (sin u - cos u), sq_nonneg (cos u)]
private lemma hp (u : ℝ) : 0 < H (sin u) (cos u) := by
  unfold H
  nlinarith [sin_sq_add_cos_sq u, sq_nonneg (2*cos u + sin u), sq_nonneg (cos u)]
private def q (u : ℝ) := sin u + exp (-u)*F (sin u) (cos u)
private def p (u : ℝ) := cos u * (1+exp (-u)*G (sin u) (cos u))
private def d (u : ℝ) := exp (-u)*H (sin u) (cos u)/(1+exp (-u)*G (sin u) (cos u))
private lemma den (u : ℝ) : 0 < 1+exp (-u)*G (sin u) (cos u) := by positivity [gp u]
private lemma qd (u : ℝ) : HasDerivAt q (p u) u := by
  apply HasDerivAt.congr_deriv ((hasDerivAt_sin u).add (((hasDerivAt_id u).neg.exp).mul (((hasDerivAt_sin u).sub (hasDerivAt_cos u)).add ((((hasDerivAt_cos u).pow 2).mul (hasDerivAt_sin u)).div_const 2))))
  dsimp [p,G]
  linear_combination - exp (-u)*cos u*(sin_sq_add_cos_sq u)
private lemma pd (u : ℝ) : HasDerivAt p (-q u - d u*p u) u := by
  apply HasDerivAt.congr_deriv ((hasDerivAt_cos u).mul ((hasDerivAt_const u (1:ℝ)).add (((hasDerivAt_id u).neg.exp).mul (((hasDerivAt_const u (1:ℝ)).add ((((hasDerivAt_cos u).pow 2).const_mul 3).div_const 2)).sub (((hasDerivAt_cos u).mul (hasDerivAt_sin u)).div_const 2)))))
  rw [show d u*p u = exp (-u)*H (sin u) (cos u)*cos u by unfold d p; field_simp [(den u).ne']]
  dsimp [q,F,G,H]
  linear_combination 2*exp (-u)*cos u*(sin_sq_add_cos_sq u)
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_332688.main) := by
  intro h
  let a := fun (t x : ℝ) => π*d (π*t)
  let y := fun (t x : ℝ) => q (π*t)*sin (π*x)
  let v := fun (t x : ℝ) => π*p (π*t)*sin (π*x)
  let w := fun (t x : ℝ) => q (π*t)*(π*cos (π*x))
  have hd : Continuous d := by unfold d H G; fun_prop (disch := intro u; exact (den u).ne')
  have hq : Continuous q := continuous_iff_continuousAt.mpr fun u => (qd u).continuousAt
  have hv : Continuous p := continuous_iff_continuousAt.mpr fun u => (pd u).continuousAt
  have hh := h a y v w (by unfold a Function.uncurry; fun_prop) ⟨10*π, by
    intro t ht x hx
    change 0 < π*d (π*t) ∧ π*d (π*t) ≤ 10*π
    have h1 := gp (π*t)
    have h2 := hp (π*t)
    have h3 : exp (-(π*t)) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [pi_pos])
    have h4 : H (sin (π*t)) (cos (π*t)) ≤ 10 := by unfold H; nlinarith [sin_sq_add_cos_sq (π*t), sq_nonneg (sin (π*t)-cos (π*t)),sq_nonneg (sin (π*t))]
    constructor
    · unfold d; positivity [den (π*t)]
    · rw [mul_comm (10:ℝ)]; apply mul_le_mul_of_nonneg_left _ pi_pos.le
      apply (div_le_iff₀ (den _)).mpr
      nlinarith [mul_le_mul_of_nonneg_left h4 (exp_pos (-(π*t))).le, mul_pos (exp_pos (-(π*t))) h1]⟩ (by dsimp [Function.uncurry,y]; fun_prop) (by dsimp [Function.uncurry,v]; fun_prop) (by dsimp [Function.uncurry,w]; fun_prop) (by simp [y]) (by
    intro t ht x hx
    constructor
    · apply HasDerivAt.congr_deriv (((qd _).comp t ((hasDerivAt_id t).const_mul π)).mul_const (sin (π*x)))
      dsimp [v]; ring
    · apply HasDerivAt.congr_deriv ((((hasDerivAt_id x).const_mul π).sin).const_mul (q (π*t)))
      dsimp [w]; ring) (by
    intro t ht x hx
    refine ⟨_,(((hasDerivAt_id x).const_mul π).cos.const_mul π).const_mul _,?_⟩
    apply HasDerivAt.congr_deriv ((((pd _).comp t ((hasDerivAt_id t).const_mul π)).const_mul π).mul_const (sin (π*x)))
    dsimp [v,a]; ring)
  let I : ℝ := ∫ x in (0:ℝ)..1, sin (π*x)^2
  have hi : 0 < I := by
    unfold I
    rw [intervalIntegral.integral_comp_mul_left (fun z : ℝ => sin z ^ 2) pi_ne_zero]
    simp [integral_sin_sq] <;> positivity
  have hl : Tendsto (fun n : ℕ => (2:ℝ)*n) atTop atTop := tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  have he : ∀ n : ℕ, π^2*I ≤ energy v w (2*n) := by
    intro n
    rw [show π^2*I = ∫ x in (0:ℝ)..1, π^2*sin (π*x)^2 by simp [I,intervalIntegral.integral_const_mul]]
    apply intervalIntegral.integral_mono_on (by norm_num) (Continuous.intervalIntegrable (by fun_prop) ..) (Continuous.intervalIntegrable (by dsimp [v,w]; fun_prop) ..)
    intro x hx
    have hc : cos (π*(2*n)) = 1 := by rw [show π*(2*(n:ℝ)) = n*(2*π) by ring]; simp
    have hpn : 1 ≤ p (π*(2*n)) := by unfold p; rw [hc, one_mul]; have hG := gp (π*(2*n)); rw [hc] at hG; linarith [mul_pos (exp_pos (-(π*(2*n)))) hG]
    change _ ≤ (π*p _*sin _)^2 + (w _ _)^2
    nlinarith [mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (n := 2) hpn)) (mul_nonneg (sq_nonneg π) (sq_nonneg (sin (π*x)))),sq_nonneg (w (2*n) x)]
  have := le_of_tendsto_of_tendsto' tendsto_const_nhds (hh.comp hl) he
  nlinarith [mul_pos (sq_pos_of_pos pi_pos) hi]
