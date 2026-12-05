import OMAStatements.S_mo_353541

open scoped InnerProductSpace

namespace ZerothOrderProximal

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem weighted_norm_square (θ : ℝ) (v y : E) :
    ‖(1-θ) • v+θ • y‖^2 =
      (1-θ)*‖v‖^2+θ*‖y‖^2-θ*(1-θ)*‖v-y‖^2 := by
  rw [norm_add_sq_real, norm_sub_sq_real]
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left,
    real_inner_smul_right]
  ring

theorem potential_step (F : E → ℝ) (μ L θ : ℝ) (hμ : 0<μ) (hL : 0<L)
    (θ0 : 0≤θ) (θ1 : θ≤1) (scale : θ^2*L=μ) (x y v z p r e : E)
    (mix : x = (1+θ) • y-θ • v)
    (primal : p = y-L⁻¹ • r) (hcert : certified F μ L y p r e) :
    let w := (1-θ) • v+θ • y
    let v' := w-(θ/μ) • r
    potential F μ z p v' ≤ (1-θ)*potential F μ z x v - θ*⟪e,v'-z⟫_ℝ := by
  dsimp only
  let w := (1-θ) • v+θ • y
  let v' := w-(θ/μ) • r
  change potential F μ z p v' ≤ (1-θ)*potential F μ z x v - θ*⟪e,v'-z⟫_ℝ
  have coefficient : θ*(θ/μ) = L⁻¹ := by
    field_simp
    nlinarith [scale]
  have mix_z :
      (1-θ) • (y-x)+θ • (y-z) = θ • (w-z) := by
    rw [mix]
    dsimp [w]
    module
  have update_relation : (1-θ) • (x-p) + θ • (z-p) = -(θ • (v'-z)) := by
    calc
      _ = -((1-θ) • (y-x)+θ • (y-z))+(y-p) := by module
      _ = -(θ • (w-z))+L⁻¹ • r := by rw [mix_z, primal]; abel
      _ = _ := by
        dsimp [v']
        simp only [smul_sub, smul_smul, coefficient]
        abel
  have linear_term : (1-θ)*⟪r,y-x⟫_ℝ+θ*⟪r,y-z⟫_ℝ = θ*⟪r,w-z⟫_ℝ := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, mix_z,
      real_inner_smul_right]
  have error_term : (1-θ)*⟪e,x-p⟫_ℝ+θ*⟪e,z-p⟫_ℝ = -θ*⟪e,v'-z⟫_ℝ := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right,
      update_relation, inner_neg_right, real_inner_smul_right]
    ring
  have f_bound :
      F p ≤ (1-θ)*F x+θ*F z + θ*⟪r,w-z⟫_ℝ - ‖r‖^2/(2*L) -
        (μ/2)*((1-θ)*‖x-y‖^2+θ*‖z-y‖^2) - θ*⟪e,v'-z⟫_ℝ := by
    have hs := add_le_add
      (mul_le_mul_of_nonneg_left (hcert x) (sub_nonneg.mpr θ1))
      (mul_le_mul_of_nonneg_left (hcert z) θ0)
    linarith only [hs,linear_term,error_term]
  have w_coord : w-z = (1-θ) • (v-z)+θ • (y-z) := by
    dsimp [w]
    module
  have w_bound : ‖w-z‖^2 =
      (1-θ)*‖v-z‖^2+θ*‖y-z‖^2-θ*(1-θ)*‖v-y‖^2 := by
    have vector : v-z-(y-z) = v-y := by abel
    rw [w_coord, weighted_norm_square, vector]
  have v_coord : v'-z = (w-z)-(θ/μ) • r := by
    dsimp [v']
    abel
  have v_norm : ‖v'-z‖^2 =
      ‖w-z‖^2-2*(θ/μ)*⟪r,w-z⟫_ℝ+(θ/μ)^2*‖r‖^2 := by
    rw [v_coord, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_right, real_inner_comm]
    ring
  have a : (μ/2)*(2*(θ/μ)) = θ := by field_simp
  have b : (μ/2)*(θ/μ)^2 = 1/(2*L) := by
    field_simp
    nlinarith [scale]
  have scaled : (μ/2)*‖v'-z‖^2 =
      (μ/2)*‖w-z‖^2-θ*⟪r,w-z⟫_ℝ+‖r‖^2/(2*L) := by
    rw [v_norm, mul_add, mul_sub, ← mul_assoc, a, ← mul_assoc, b]
    ring
  have neg1 : 0 ≤ (μ/2)*((1-θ)*‖x-y‖^2) :=
    mul_nonneg (by positivity) (mul_nonneg (sub_nonneg.mpr θ1) (sq_nonneg _))
  have neg2 : 0 ≤ (μ/2)*(θ*(1-θ)*‖v-y‖^2) :=
    mul_nonneg (by positivity) (mul_nonneg (mul_nonneg θ0 (sub_nonneg.mpr θ1)) (sq_nonneg _))
  rw [potential, potential, scaled, w_bound, norm_sub_rev y z]
  linarith only [f_bound,neg1,neg2]


end

end ZerothOrderProximal

open scoped InnerProductSpace

namespace ZerothOrderProximal

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem proximal_model (f regularizer : E → ℝ) (μ L : ℝ) (hL : 0<L) (y p r e gradient subgrad : E)
    (primal : p = y-L⁻¹ • r)
    (balance : gradient+subgrad = r-e)
    (strong : ∀ u, f y + ⟪gradient,u-y⟫_ℝ + (μ/2)*‖u-y‖^2 ≤ f u)
    (smooth : f p ≤ f y + ⟪gradient,p-y⟫_ℝ + (L/2)*‖p-y‖^2)
    (support : ∀ u, regularizer p+⟪subgrad,u-p⟫_ℝ≤regularizer u) :
    certified (fun x => f x+regularizer x) μ L y p r e := by
  intro u
  have interval : (p-y)-(u-y) = p-u := by abel
  have oppose : p-u = -(u-p) := by abel
  have differ : p-u = (y-u) - L⁻¹ • r := by rw [primal]; abel
  have xdiff : p-y = -(L⁻¹ • r) := by rw [primal]; abel
  have linear1 : ⟪gradient,p-y⟫_ℝ-⟪gradient,u-y⟫_ℝ-⟪subgrad,u-p⟫_ℝ =
      ⟪gradient+subgrad,p-u⟫_ℝ := by
    rw [← inner_sub_right, interval, inner_add_left]
    nth_rw 3 [oppose]
    rw [inner_neg_right]
    ring
  have linear2 : ⟪gradient+subgrad,p-u⟫_ℝ =
      ⟪r,y-u⟫_ℝ-L⁻¹*‖r‖^2+⟪e,u-p⟫_ℝ := by
    rw [balance, inner_sub_left, oppose]
    rw [inner_neg_right, inner_neg_right]
    have h : ⟪r,p-u⟫_ℝ = ⟪r,y-u⟫_ℝ-L⁻¹*‖r‖^2 := by
      rw [differ, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    rw [← h, oppose, inner_neg_right]
    ring
  have power : (L/2)*‖p-y‖^2-L⁻¹*‖r‖^2 = -(‖r‖^2/(2*L)) := by
    rw [xdiff,norm_neg,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    field_simp
    ring
  change f p + regularizer p ≤ f u + regularizer u + ⟪r,y-u⟫_ℝ -
    ‖r‖^2/(2*L) - (μ/2)*‖u-y‖^2 + ⟪e,u-p⟫_ℝ
  linarith only [smooth,strong u,support u,linear1,linear2,power]


end

end ZerothOrderProximal

open Finset
open scoped BigOperators

namespace ZerothOrderProximal

noncomputable section

theorem finite_difference_error (L h δ f0 fp fm g ηp ηm : ℝ)
    (hpos : 0<h)
    (plusTaylor : |fp-f0-h*g| ≤ L/2*h^2)
    (minusTaylor : |fm-f0+h*g| ≤ L/2*h^2)
    (plusObs : |ηp|≤δ) (minusObs : |ηm|≤δ) :
    |centered h (fp+ηp) (fm+ηm)-g| ≤ L*h/2+δ/h := by
  have expression :
      centered h (fp+ηp) (fm+ηm)-g =
        ((fp-f0-h*g) - (fm-f0+h*g) + (ηp-ηm))/(2*h) := by
    unfold centered
    field_simp
    ring
  rw [expression,abs_div,abs_of_pos (by positivity : 0<2*h)]
  apply (div_le_iff₀ (by positivity : 0<2*h)).2
  have taylorBound : |(fp-f0-h*g) - (fm-f0+h*g)| ≤ L*h^2 := by
    have h := (abs_sub _ _).trans (add_le_add plusTaylor minusTaylor)
    linarith
  have obsBound : |ηp-ηm|≤2*δ :=
    (abs_sub _ _).trans (by linarith [plusObs,minusObs])
  have goalBound := (abs_add_le _ _).trans (add_le_add taylorBound obsBound)
  convert goalBound using 1
  field_simp

theorem exact_quadratic_difference (c g q h : ℝ) (hn : h≠0) :
    centered h (c+g*h+q*h^2) (c-g*h+q*h^2) = g := by
  unfold centered
  field_simp
  ring

theorem coordinate_error {I : Type*} [Fintype I] (errors : I→ℝ) (b : ℝ)
    (h : ∀ i, |errors i|≤b) :
    (∑ i, (errors i)^2) ≤ (Fintype.card I : ℝ)*b^2 := by
  calc
    _ ≤ ∑ _i : I, b^2 := by
      apply sum_le_sum
      intro i _
      have sq := pow_le_pow_left₀ (abs_nonneg (errors i)) (h i) 2
      simpa only [sq_abs] using sq
    _ = _ := by simp [nsmul_eq_mul]

theorem root_response (u a c : ℝ) (a0 : 0≤a) (c0 : 0≤c)
    (h : u^2≤a^2+c*u) : u≤a+c := by
  by_contra! larger
  have ua : a<u := by linarith
  have ua' : a<u-c := by linarith
  have one := mul_lt_mul_of_pos_right ua' (a0.trans_lt ua)
  have two := mul_le_mul_of_nonneg_left ua.le a0
  nlinarith [one,two]

theorem geometric_bound (q C : ℝ) (q0 : 0≤q) (q1 : q<1) (C0 : 0≤C)
    (u : ℕ→ℝ) (h : ∀ k, u (k+1)≤q*u k+C) :
    ∀ k, u k ≤ q^k*u 0 + C/(1-q) := by
  have den : 0<1-q := sub_pos.mpr q1
  have balance : q*(C/(1-q))+C = C/(1-q) := by
    field_simp
    ring
  intro k
  induction k with
  | zero => simpa using div_nonneg C0 den.le
  | succ k ih =>
    calc
      _ ≤ q*u k+C := h k
      _ ≤ q*(q^k*u 0+C/(1-q))+C :=
        add_le_add (mul_le_mul_of_nonneg_left ih q0) le_rfl
      _ = q^k*q*u 0+(q*(C/(1-q))+C) := by ring
      _ = q^(k+1)*u 0+C/(1-q) := by rw [balance,pow_succ]

theorem sqrt_contraction_gap (θ : ℝ) (θ1 : θ≤1) :
    θ/2≤1-Real.sqrt (1-θ) := by
  have h0 : 0≤1-θ/2 := by linarith
  have hs : Real.sqrt (1-θ) ≤ 1-θ/2 := (Real.sqrt_le_iff).2 ⟨h0,by nlinarith [sq_nonneg θ]⟩
  linarith


end

end ZerothOrderProximal

open scoped InnerProductSpace

namespace ZerothOrderProximal

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem root_potential_step (F : E → ℝ) (μ L θ : ℝ) (hμ : 0<μ) (hL : 0<L)
    (θ0 : 0≤θ) (θ1 : θ≤1) (scale : θ^2*L=μ) (x y v z p r e : E)
    (minimizer : ∀ u, F z≤F u)
    (mix : x=(1+θ) • y-θ • v) (primal : p=y-L⁻¹ • r)
    (hcert : certified F μ L y p r e) :
    let v' := (1-θ) • v+θ • y-(θ/μ) • r
    Real.sqrt (potential F μ z p v') ≤
      Real.sqrt (1-θ)*Real.sqrt (potential F μ z x v)+Real.sqrt (2/L)*‖e‖ := by
  dsimp only
  let v' := (1-θ) • v+θ • y-(θ/μ) • r
  let P0 := potential F μ z x v
  let P1 := potential F μ z p v'
  change Real.sqrt P1≤Real.sqrt (1-θ)*Real.sqrt P0+Real.sqrt (2/L)*‖e‖
  have nonnegative (u w : E) : 0≤potential F μ z u w := by
    unfold potential
    exact add_nonneg (sub_nonneg.mpr (minimizer u)) (mul_nonneg (by positivity) (sq_nonneg _))
  have p0 : 0≤P0 := nonnegative x v
  have p1 : 0≤P1 := nonnegative p v'
  have raw := potential_step F μ L θ hμ hL θ0 θ1 scale x y v z p r e mix primal hcert
  change P1≤(1-θ)*P0-θ*⟪e,v'-z⟫_ℝ at raw
  have cs : -⟪e,v'-z⟫_ℝ≤‖e‖*‖v'-z‖ :=
    (neg_le_abs _).trans (abs_real_inner_le_norm e (v'-z))
  have energy : (μ/2)*‖v'-z‖^2≤P1 := by
    dsimp [P1,potential]
    linarith only [minimizer p]
  have relation : θ^2=μ/L := (eq_div_iff hL.ne').2 scale
  have lhs : 0≤θ*‖v'-z‖ := mul_nonneg θ0 (norm_nonneg _)
  have rhs : 0≤Real.sqrt (2/L)*Real.sqrt P1 := by positivity
  have sq : (θ*‖v'-z‖)^2≤(Real.sqrt (2/L)*Real.sqrt P1)^2 := by
    calc
      _ = (2/L)*((μ/2)*‖v'-z‖^2) := by rw [mul_pow,relation]; ring
      _ ≤ (2/L)*P1 := mul_le_mul_of_nonneg_left energy (by positivity)
      _ = _ := by rw [mul_pow,Real.sq_sqrt (by positivity : 0≤2/L),Real.sq_sqrt p1]
  have size : θ*‖v'-z‖≤Real.sqrt (2/L)*Real.sqrt P1 := by
    simpa only [abs_of_nonneg lhs,abs_of_nonneg rhs] using sq_le_sq.mp sq
  have err : -(θ*⟪e,v'-z⟫_ℝ) ≤ (Real.sqrt (2/L)*‖e‖)*Real.sqrt P1 := by
    calc
      _ ≤ θ*(‖e‖*‖v'-z‖) := by simpa only [mul_neg] using mul_le_mul_of_nonneg_left cs θ0
      _ = ‖e‖*(θ*‖v'-z‖) := by ring
      _ ≤ ‖e‖*(Real.sqrt (2/L)*Real.sqrt P1) := mul_le_mul_of_nonneg_left size (norm_nonneg _)
      _ = _ := by ring
  have h :
      (Real.sqrt P1)^2 ≤ (Real.sqrt (1-θ)*Real.sqrt P0)^2+
        (Real.sqrt (2/L)*‖e‖)*Real.sqrt P1 := by
    rw [Real.sq_sqrt p1,mul_pow,Real.sq_sqrt (sub_nonneg.mpr θ1),Real.sq_sqrt p0]
    linarith only [raw,err]
  exact root_response _ _ _ (by positivity) (by positivity) h

theorem trajectory_bound (F : E → ℝ) (μ L θ : ℝ) (hμ : 0<μ) (hL : 0<L)
    (θ0 : 0<θ) (θ1 : θ≤1) (scale : θ^2*L=μ) (z : E) (minimizer : ∀ u, F z≤F u)
    (x v y r error : ℕ→E) (B : ℝ) (B0 : 0≤B) (bounded : ∀ k, ‖error k‖≤B)
    (mix : ∀ k, x k=(1+θ) • y k-θ • v k)
    (primal : ∀ k, x (k+1)=y k-L⁻¹ • r k)
    (auxiliary : ∀ k, v (k+1)=(1-θ) • v k+θ • y k-(θ/μ) • r k)
    (certificate : ∀ k, certified F μ L (y k) (x (k+1)) (r k) (error k)) :
    ∀ k, Real.sqrt (potential F μ z (x k) (v k)) ≤
      (Real.sqrt (1-θ))^k*Real.sqrt (potential F μ z (x 0) (v 0))+
        Real.sqrt (2/L)*B/(1-Real.sqrt (1-θ)) := by
  apply geometric_bound (Real.sqrt (1-θ)) (Real.sqrt (2/L)*B)
    (Real.sqrt_nonneg _) ((Real.sqrt_lt' (by norm_num : (0:ℝ)<1)).2 (by nlinarith)) (by positivity)
  intro k
  have one := root_potential_step F μ L θ hμ hL θ0.le θ1 scale (x k) (y k)
    (v k) z (x (k+1)) (r k) (error k) minimizer (mix k) (primal k) (certificate k)
  dsimp only at one
  rw [← auxiliary k] at one
  exact one.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (bounded k) (Real.sqrt_nonneg _)))


end

end ZerothOrderProximal

open ZerothOrderProximal in
theorem OMA.solution : type_of% @OMA.S_mo_353541.main :=
  ⟨finite_difference_error, exact_quadratic_difference, fun I _ => @coordinate_error I _,
    fun E _ _ => @proximal_model E _ _, fun E _ _ => @potential_step E _ _,
    fun E _ _ => @root_potential_step E _ _, fun E _ _ => @trajectory_bound E _ _,
    sqrt_contraction_gap⟩
