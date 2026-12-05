import OMAStatements.S_mo_492147

/-!
# A level-26 reduction of Sun's two series for 1/π

On the curve (t,x) = (1/j,1/(j+2)), both sums use the same unweighted period
and its first moment. The degree-3 and degree-5 modular equations supply both
values of j and the curvatures that determine the two linear weights.

Sources: Z.-W. Sun, arXiv:2505.02767, Conjecture 1.2; G. C. Greubel's
eta-product formula for McKay–Thompson series 26A, OEIS A058596.
-/

namespace OMA.R_mo_492147_R1

open OMA.S_mo_492147
open scoped Topology

/-- Sun's binomial first moment along x = 1/(j+2), expressed as a derivative
of the unweighted generating function. -/
def H1 : Prop :=
  let F (j : ℝ) := ∑' n : ℕ, a n (1/(j+2)) / j^n
  ∀ j : ℝ, 8 < j →
    HasDerivAt F ((j * F j - 2*(j^2+j+1) *
      (∑' n : ℕ, (n:ℝ) * (a n (1/(j+2)) / j^n))) / (j*(j+1)*(j+2))) j

/-- The level-26 period parametrization on the increasing real branch.
The exponential coordinate makes reflection about a center r act by t ↦ -t. -/
def H2 : Prop :=
  let J (y : ℝ) :=
    let q := Real.exp (-2 * Real.pi * y)
    let A := Real.exp (2 * Real.pi * y) *
      ∏' n : ℕ, (if 13 ∣ n+1 then 1 else (1 + q^(n+1))^2)
    A - 2 + 1/A
  let F (j : ℝ) := ∑' n : ℕ, a n (1/(j+2)) / j^n
  ∀ r : ℝ, 0 < r →
    let X (t : ℝ) := J (r * Real.exp t)
    ContDiff ℝ 2 X ∧ (1 < 26*r^2 → 2 < X 0) ∧
    ∀ t : ℝ, 1 < 26*(r*Real.exp t)^2 → 8 < X t →
      HasDerivAt X (2*Real.pi*r * Real.exp t *
        (Real.sqrt ((X t+4)*((X t)^3-2*(X t)^2-15*X t-16))/(X t+2)) * F (X t)) t

/-- The degree-3 modular equation for the level-26 eta quotient, paired by Fricke reflection. -/
def H3 : Prop :=
  let J (y : ℝ) :=
    let q := Real.exp (-2 * Real.pi * y)
    let A := Real.exp (2 * Real.pi * y) *
      ∏' n : ℕ, (if 13 ∣ n+1 then 1 else (1 + q^(n+1))^2)
    A - 2 + 1/A
  let X (t : ℝ) := J (Real.sqrt (3/26) * Real.exp t)
  ∀ t : ℝ,
    let s := X t + X (-t)
    let p := X t * X (-t)
    (s+3)^4 + 8*p*(s+3)^2 - p*(p-4)^2 = 0

/-- The degree-5 modular equation for the level-26 eta quotient, paired by Fricke reflection. -/
def H4 : Prop :=
  let J (y : ℝ) :=
    let q := Real.exp (-2 * Real.pi * y)
    let A := Real.exp (2 * Real.pi * y) *
      ∏' n : ℕ, (if 13 ∣ n+1 then 1 else (1 + q^(n+1))^2)
    A - 2 + 1/A
  let X (t : ℝ) := J (Real.sqrt (5/26) * Real.exp t)
  ∀ t : ℝ,
    let s := X t + X (-t)
    let p := X t * X (-t)
    s^6 - 20*s^5 - 36*s^4*p + 150*s^4 + 20*s^3*p^2 + 520*s^3*p
      - 500*s^3 + 20*s^2*p^3 + 924*s^2*p^2 - 1880*s^2*p + 625*s^2
      + 520*s*p^3 - 1380*s*p^2 + 680*s*p - p^5 + 90*p^4 - 397*p^3
      + 540*p^2 - 196*p = 0

section

private lemma a_nonneg {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : 0 ≤ a n x := by
  unfold a
  positivity

private lemma a_bound {x : ℝ} (hx : 0 ≤ x) (hsmall : x ≤ 1/8) (n : ℕ) :
    a n x ≤ (25 / 4 : ℝ) ^ n := by
  let b (i : ℕ) : ℝ := (1/4 : ℝ)^i * n.choose i
  have hchoose (r s : ℕ) : (r.choose s : ℝ) ≤ 2 ^ r := by
    exact_mod_cast Nat.choose_le_two_pow r s
  have hb : ∑ i ∈ Finset.range (n+1), b i = (5/4 : ℝ)^n := by
    have h := add_pow (1/4 : ℝ) 1 n
    norm_num only [one_pow, mul_one, show (1/4 : ℝ) + 1 = 5/4 by norm_num] at h
    exact h.symm
  have hterm (i j : ℕ) :
      (((n.choose i)^2 * (n.choose j)^2 * (i+j).choose i : ℕ) : ℝ) * x^(i+j)
          ≤ (2 : ℝ)^n * b i * (2^n * b j) := by
    push_cast
    have hsq (k : ℕ) : (n.choose k : ℝ)^2 ≤ 2^n * n.choose k := by
      rw [sq]; gcongr; exact hchoose n k
    calc
      _ ≤ (2^n * (n.choose i : ℝ)) * (2^n * n.choose j) * (2:ℝ)^(i+j) *
            (1/8 : ℝ)^(i+j) := by
              gcongr
              · exact hsq i
              · exact hsq j
              · exact hchoose _ _
      _ = _ := by
        rw [mul_assoc _ ((2:ℝ)^(i+j)), ← mul_pow,
          show (2:ℝ)*(1/8)=1/4 by norm_num, pow_add]
        dsimp [b]
        ring
  calc
    a n x ≤ ∑ i ∈ Finset.range (n+1), ∑ j ∈ Finset.range (n+1),
        (2:ℝ)^n*b i*(2^n*b j) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
    _ = (2^n * (5/4:ℝ)^n)^2 := by
      simp only [← Finset.mul_sum, ← Finset.sum_mul, hb, sq]
    _ = _ := by rw [← mul_pow, ← pow_mul, Nat.mul_comm n 2, pow_mul]; norm_num
     
private lemma moments {j : ℝ} (hj : 8 < j) :
    Summable (fun n : ℕ => a n (1/(j+2))/j^n) ∧
    Summable (fun n : ℕ => (n:ℝ)*(a n (1/(j+2))/j^n)) ∧
    0 < ∑' n : ℕ, a n (1/(j+2))/j^n := by
  have hjpos : 0 < j := by linarith
  have hx : 0 ≤ 1/(j+2) := by positivity
  have hx' : 1/(j+2) ≤ (1/8 : ℝ) := by
    apply (div_le_div_iff₀ (by positivity) (by norm_num)).2
    linarith
  let r := (25 / 4 : ℝ)/j
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hr' : r < 1 := by dsimp [r]; rw [div_lt_iff₀ hjpos]; linarith
  have hn (n : ℕ) : 0 ≤ a n (1/(j+2))/j^n := by
    exact div_nonneg (a_nonneg hx n) (by positivity)
  have hle (n : ℕ) : a n (1/(j+2))/j^n ≤ r^n := by
    rw [show r^n = (25/4 : ℝ)^n / j^n from div_pow ..]
    exact div_le_div_of_nonneg_right (a_bound hx hx' n) (by positivity)
  have h0 := (summable_geometric_of_lt_one hr hr').of_nonneg_of_le hn hle
  refine ⟨h0, ?_, h0.tsum_pos hn 0 (by simp [a])⟩
  have h1 : Summable (fun n : ℕ => (n:ℝ)*r^n) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 (r := r)
      (by simpa [Real.norm_eq_abs, abs_of_nonneg hr] using hr')
  exact h1.of_nonneg_of_le (fun n => mul_nonneg (Nat.cast_nonneg _) (hn n))
    (fun n => mul_le_mul_of_nonneg_left (hle n) (Nat.cast_nonneg _))

private lemma second_mul {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    iteratedDeriv 2 (fun t => f t * g t) 0 =
      iteratedDeriv 2 f 0 * g 0 + 2 * deriv f 0 * deriv g 0 + f 0 * iteratedDeriv 2 g 0 := by
  change iteratedDeriv 2 (f*g) 0 = _
  rw [iteratedDeriv_mul hf.contDiffAt hg.contDiffAt]
  norm_num [Finset.sum_range_succ, Nat.choose, iteratedDeriv_zero, iteratedDeriv_one]
  ring

private lemma second_sub_value {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (c : ℝ) :
    iteratedDeriv 2 (fun t => f t-c) 0 = iteratedDeriv 2 f 0 := by
  rw [iteratedDeriv_fun_sub hf.contDiffAt (contDiffAt_const (c := c))]
  simp [iteratedDeriv_const]

/-- Second-order contact of the symmetric pair X(t), X(-t) with a polynomial curve.
    U and V are the divided differences in the sum and the product of this pair. -/
private lemma swap_curvature {X U V : ℝ → ℝ}
    (hX : ContDiff ℝ 2 X) (hU : ContDiff ℝ 2 U) (hV : ContDiff ℝ 2 V)
    (eqn : ∀ t, (X t + X (-t) - 2 * X 0) * U t +
        (X t * X (-t) - (X 0)^2) * V t = 0) :
    (U 0 + X 0 * V 0) * iteratedDeriv 2 X 0 = V 0 * (deriv X 0)^2 := by
  let Y (t : ℝ) := X (-t)
  let S (t : ℝ) := X t + Y t
  let P (t : ℝ) := X t * Y t
  have hY : ContDiff ℝ 2 Y := hX.comp (contDiff_id.neg)
  have hS : ContDiff ℝ 2 S := hX.add hY
  have hP : ContDiff ℝ 2 P := hX.mul hY
  have dx := (hX.differentiable (by norm_num)).differentiableAt (x := 0)
  have dy := (hY.differentiable (by norm_num)).differentiableAt (x := 0)
  have h0 : Y 0 = X 0 := by simp [Y]
  have h1 : deriv Y 0 = -deriv X 0 := by
    simpa [Y, iteratedDeriv_one] using iteratedDeriv_comp_neg 1 X 0
  have h2 : iteratedDeriv 2 Y 0 = iteratedDeriv 2 X 0 := by
    simp [Y, iteratedDeriv_comp_neg]
  have hs1 : deriv S 0 = 0 := by
    rw [show deriv S 0 = _ from deriv_fun_add dx dy, h1]; ring
  have hp1 : deriv P 0 = 0 := by
    rw [show deriv P 0 = _ from deriv_fun_mul dx dy, h1, h0]; ring
  have hs2 : iteratedDeriv 2 S 0 = 2*iteratedDeriv 2 X 0 := by
    rw [show iteratedDeriv 2 S 0 = _ from iteratedDeriv_fun_add hX.contDiffAt hY.contDiffAt, h2]
    ring
  have hp2 : iteratedDeriv 2 P 0 =
      2*X 0*iteratedDeriv 2 X 0 - 2*(deriv X 0)^2 := by
    rw [show iteratedDeriv 2 P 0 = _ from second_mul hX hY, h0, h1, h2]
    ring
  let A (t : ℝ) := S t - 2*X 0
  let B (t : ℝ) := P t - (X 0)^2
  have hA : ContDiff ℝ 2 A := hS.sub contDiff_const
  have hB : ContDiff ℝ 2 B := hP.sub contDiff_const
  have ha : A 0 = 0 := by dsimp [A,S]; rw [h0]; ring
  have hb : B 0 = 0 := by dsimp [B,P]; rw [h0]; ring
  have ha' : deriv A 0 = 0 := by simpa [A, deriv_sub_const] using hs1
  have hb' : deriv B 0 = 0 := by simpa [B, deriv_sub_const] using hp1
  have hfun : (fun t => A t * U t + B t * V t) = (fun _ => 0) := funext eqn
  have h := congrArg (fun f : ℝ → ℝ => iteratedDeriv 2 f 0) hfun
  change iteratedDeriv 2 (fun t => A t * U t + B t * V t) 0 =
      iteratedDeriv 2 (fun _ : ℝ => (0:ℝ)) 0 at h
  rw [iteratedDeriv_fun_add (hA.mul hU).contDiffAt (hB.mul hV).contDiffAt,
    second_mul hA hU, second_mul hB hV, ha, hb, ha', hb',
    show iteratedDeriv 2 A 0 = _ from second_sub_value hS (2*X 0),
    show iteratedDeriv 2 B 0 = _ from second_sub_value hP ((X 0)^2), hs2, hp2] at h
  norm_num [iteratedDeriv_const] at h
  linear_combination h / 2


set_option maxHeartbeats 1200000 in
/-- Diagonal root and second derivative from the degree-3 correspondence. -/
private lemma branch_three {X : ℝ → ℝ} (hX : ContDiff ℝ 2 X) (hpos : 2 < X 0)
    (heq : ∀ t : ℝ,
    let s := X t + X (-t)
    let p := X t * X (-t)
    (s+3)^4 + 8*p*(s+3)^2 - p*(p-4)^2 = 0) :
    X 0 = 9 ∧ iteratedDeriv 2 X 0 = (25/117:ℝ)*(deriv X 0)^2 := by
  let z := X 0
  have hz : 2 < z := hpos
  have hdiag := heq 0
  simp only [neg_zero] at hdiag
  have hfactor : (z-9)*((z+1)*(z^2+z+1)*(z^2+7*z+9)) = 0 := by
    dsimp [z]
    linear_combination -hdiag
  have hother : 0 < (z+1)*(z^2+z+1)*(z^2+7*z+9) := by positivity
  have hj : X 0 = 9 := sub_eq_zero.mp
    ((mul_eq_zero.mp hfactor).resolve_right (ne_of_gt hother))
  refine ⟨hj, ?_⟩
  let S (t : ℝ) := X t + X (-t)
  let P (t : ℝ) := X t * X (-t)
  let U (t : ℝ) :=
    let s := S t
    let p := P t
    192*p + s*(8*p + s*(s+30) + 594) + 10800
  let V (t : ℝ) :=
    let p := P t
    p*(-p-73)-2401
  have hs : ContDiff ℝ 2 S := hX.add (hX.comp contDiff_id.neg)
  have hp : ContDiff ℝ 2 P := hX.mul (hX.comp contDiff_id.neg)
  have hu : ContDiff ℝ 2 U := by dsimp only [U]; fun_prop
  have hv : ContDiff ℝ 2 V := by dsimp only [V]; fun_prop
  have h := swap_curvature hX hu hv (by
    intro t
    rw [hj]
    dsimp [U,V,S,P]
    linear_combination heq t)
  have hu0 : U 0 = 64260 := by norm_num [U,S,P,hj]
  have hv0 : V 0 = -14875 := by norm_num [V,P,hj]
  rw [hj, hu0, hv0] at h
  linarith only [h]

set_option maxHeartbeats 1200000 in
/-- Diagonal root and second derivative from the degree-5 correspondence. -/
private lemma branch_five {X : ℝ → ℝ} (hX : ContDiff ℝ 2 X) (hpos : 2 < X 0)
    (heq : ∀ t : ℝ,
    let s := X t + X (-t)
    let p := X t * X (-t)
    s^6 - 20*s^5 - 36*s^4*p + 150*s^4 + 20*s^3*p^2 + 520*s^3*p
      - 500*s^3 + 20*s^2*p^3 + 924*s^2*p^2 - 1880*s^2*p + 625*s^2
      + 520*s*p^3 - 1380*s*p^2 + 680*s*p - p^5 + 90*p^4 - 397*p^3
      + 540*p^2 - 196*p = 0) :
    X 0 = 16 ∧ iteratedDeriv 2 X 0 = (233/2560:ℝ)*(deriv X 0)^2 := by
  let z := X 0
  have hz : 2 < z := hpos
  have hdiag := heq 0
  simp only [neg_zero] at hdiag
  have hfactor : (z-16)*(z^2*(z-1)*(z+2)^2*(z+3)^2*(z^2+7*z-4)) = 0 := by
    dsimp [z]
    linear_combination -hdiag
  have hz1 : 0 < z-1 := by linarith
  have hz2 : 0 < z^2+7*z-4 := by nlinarith [sq_nonneg z]
  have hother : 0 < z^2*(z-1)*(z+2)^2*(z+3)^2*(z^2+7*z-4) := by positivity
  have hj : X 0 = 16 := sub_eq_zero.mp
    ((mul_eq_zero.mp hfactor).resolve_right (ne_of_gt hother))
  refine ⟨hj, ?_⟩
  let S (t : ℝ) := X t + X (-t)
  let P (t : ℝ) := X t * X (-t)
  let U (t : ℝ) :=
    let s := S t
    let p := P t
    1160*p^3 + 48668*p^2 - 706648*p + s*(20*p^3 + 1564*p^2 - 22104*p +
      s*(20*p^2 - 632*p + s*(-36*p + s*(s+12) + 534) + 16588) + 531441) + 17006112
  let V (t : ℝ) :=
    let p := P t
    p*(p*(p*(-p-166)-5773)+80028)-2125764
  have hs : ContDiff ℝ 2 S := hX.add (hX.comp contDiff_id.neg)
  have hp : ContDiff ℝ 2 P := hX.mul (hX.comp contDiff_id.neg)
  have hu : ContDiff ℝ 2 U := by dsimp only [U]; fun_prop
  have hv : ContDiff ℝ 2 V := by dsimp only [V]; fun_prop
  have h := swap_curvature hX hu hv (by
    intro t
    rw [hj]
    dsimp [U,V,S,P]
    linear_combination heq t)
  have hu0 : U 0 = 37295608896 := by norm_num [U,S,P,hj]
  have hv0 : V 0 = -7439963076 := by norm_num [V,P,hj]
  rw [hj, hu0, hv0] at h
  linarith only [h]

/-- Logarithmic derivative of the algebraic factor in the level-26 period equation. -/
private lemma factor_derivative {j L : ℝ} (hj : 0 < j)
    (hS : 0 < (j+4)*(j^3-2*j^2-15*j-16))
    (hL : 2*((j+4)*(j^3-2*j^2-15*j-16))*((j+2)*L+1) =
      (j+2)*((j^3-2*j^2-15*j-16)+(j+4)*(3*j^2-4*j-15))) :
    HasDerivAt (fun z : ℝ => Real.sqrt ((z+4)*(z^3-2*z^2-15*z-16))/(z+2))
      (L*(Real.sqrt ((j+4)*(j^3-2*j^2-15*j-16))/(j+2))) j := by
  have hz := hasDerivAt_id j
  have hp : HasDerivAt (fun z : ℝ => (z+4)*(z^3-2*z^2-15*z-16))
      ((j^3-2*j^2-15*j-16)+(j+4)*(3*j^2-4*j-15)) j := by
    refine ((hz.add_const 4).mul
      ((((hz.pow 3).sub ((hz.pow 2).const_mul 2)).sub (hz.const_mul 15)).sub_const 16)).congr_deriv ?_
    simp only [Pi.sub_apply, Pi.pow_apply, id_eq]
    ring
  have hd := (hp.sqrt hS.ne').div (hz.add_const 2) (by dsimp; positivity)
  refine hd.congr_deriv ?_
  dsimp
  set S : ℝ := (j+4)*(j^3-2*j^2-15*j-16)
  set R : ℝ := j^3-2*j^2-15*j-16 + (j+4)*(3*j^2-4*j-15)
  have hr := Real.sq_sqrt hS.le
  have hrpos := Real.sqrt_pos.2 hS
  field_simp [ne_of_gt hrpos, show j+2 ≠ 0 by positivity]
  linear_combination -hL - (2*((j+2)*L+1))*hr

/-- Differentiate the period equation at a reflection center. The curvature
of the modular equation eliminates the second derivative of the Hauptmodul. -/
private lemma differentiate_period {F G X : ℝ → ℝ} {j d L C T : ℝ}
    (hX : X 0 = j) (hF : HasDerivAt F d j) (hG : HasDerivAt G (L * G j) j)
    (hpos : 0 < T * G j * F j)
    (hODE : ∀ᶠ t in 𝓝 0, HasDerivAt X (T * Real.exp t * G (X t) * F (X t)) t)
    (hcurv : iteratedDeriv 2 X 0 = C*(deriv X 0)^2) :
    T * G j * (d + (L-C)*F j) = -1 := by
  have hx : HasDerivAt X (T*G j*F j) 0 := by
    simpa only [Real.exp_zero, mul_one, hX] using hODE.self_of_nhds
  have hg := (show HasDerivAt G (L*G j) (X 0) from hX ▸ hG).comp 0 hx
  have hf := (show HasDerivAt F d (X 0) from hX ▸ hF).comp 0 hx
  have hdiff := (((Real.hasDerivAt_exp 0).const_mul T).mul hg).mul hf
  have heq : deriv X =ᶠ[𝓝 0] fun t => T * Real.exp t * G (X t) * F (X t) :=
    hODE.mono fun _ h => h.deriv
  have hsecond := heq.deriv_eq.trans hdiff.deriv
  simp only [Pi.mul_apply, Function.comp_apply, hX, Real.exp_zero, mul_one] at hsecond
  rw [show iteratedDeriv 2 X 0 = deriv (deriv X) 0 by
    rw [show (2:ℕ)=1+1 by rfl, iteratedDeriv_succ, iteratedDeriv_one], hx.deriv] at hcurv
  have hzero : (T*G j*F j) * (T*G j*(d+(L-C)*F j) + 1) = 0 := by
    linear_combination hcurv - hsecond
  have h := (mul_eq_zero.mp hzero).resolve_left (ne_of_gt hpos)
  linarith

/-- Assemble the two moments with their numerical weights. -/
private lemma weighted_sum {j w b F K V : ℝ}
    (hF : HasSum (fun n : ℕ => a n (1/(j+2)) / j^n) F)
    (hK : HasSum (fun n : ℕ => (n:ℝ)*(a n (1/(j+2)) / j^n)) K)
    (hval : w*K + b*F = V) :
    HasSum (fun n : ℕ => (w*(n:ℝ)+b)*a n (1/(j+2))/j^n) V := by
  rw [← hval]
  apply ((hK.mul_left w).add (hF.mul_left b)).congr_fun
  intro n
  change _ = w*((n:ℝ)*(a n (1/(j+2))/j^n)) + b*(a n (1/(j+2))/j^n)
  ring

private lemma eliminate_moments {w b A B D L C f k : ℝ} (hB : B ≠ 0) (hD : D ≠ 0)
    (hperiod : D*((A*f-k)/B + (L-C)*f) = -1)
    (hcancel : w*A+b+w*B*(L-C) = 0) : w*k+b*f = w*B/D := by
  apply (eq_div_iff hD).2
  have h : D*(A*f-k+B*(L-C)*f) = -B := by
    calc
      _ = (D*((A*f-k)/B+(L-C)*f))*B := by field_simp
      _ = -B := by rw [hperiod]; ring
  linear_combination (D*f)*hcancel - w*h

/-- Evaluate a linear combination once its coefficient of the period vanishes. -/
private lemma at_center {X : ℝ → ℝ} {j w b r L C : ℝ} (hMoment : H1)
    (hj : 8 < j) (hr : 0 < r) (hr' : 1 < 26*r^2) (hX : ContDiff ℝ 2 X)
    (hj0 : X 0 = j) (hc : iteratedDeriv 2 X 0 = C*(deriv X 0)^2)
    (hODE : ∀ t : ℝ, 1 < 26*(r*Real.exp t)^2 → 8 < X t →
      HasDerivAt X (2*Real.pi*r * Real.exp t *
        (Real.sqrt ((X t+4)*((X t)^3-2*(X t)^2-15*X t-16))/(X t+2)) *
        (∑' n : ℕ, a n (1/(X t+2)) / (X t)^n)) t)
    (hS : 0 < (j+4)*(j^3-2*j^2-15*j-16))
    (hL : 2*((j+4)*(j^3-2*j^2-15*j-16))*((j+2)*L+1) =
      (j+2)*((j^3-2*j^2-15*j-16)+(j+4)*(3*j^2-4*j-15)))
    (hcancel : w*(j/(2*(j^2+j+1)))+b+w*(j*(j+1)*(j+2)/(2*(j^2+j+1)))*(L-C) = 0) :
    HasSum (fun n : ℕ => (w*(n:ℝ)+b)*a n (1/(j+2))/j^n)
      (w*(j*(j+1)*(j+2)/(2*(j^2+j+1))) /
        (2*Real.pi*r*(Real.sqrt ((j+4)*(j^3-2*j^2-15*j-16))/(j+2)))) := by
  let F (j : ℝ) := ∑' n : ℕ, a n (1/(j+2)) / j^n
  let K := ∑' n : ℕ, (n:ℝ) * (a n (1/(j+2))/j^n)
  let A := j/(2*(j^2+j+1))
  let B := j*(j+1)*(j+2)/(2*(j^2+j+1))
  let G (z : ℝ) := Real.sqrt ((z+4)*(z^3-2*z^2-15*z-16))/(z+2)
  have hjpos : 0 < j := by linarith
  have hB : 0 < B := by dsimp [B]; positivity
  have hG : 0 < G j := div_pos (Real.sqrt_pos.2 hS) (by positivity)
  obtain ⟨h0, h1, hfpos⟩ := moments hj
  have hF : HasDerivAt F ((A*F j-K)/B) j := by
    apply (hMoment j hj).congr_deriv
    dsimp only [A, B]
    change (j*F j-2*(j^2+j+1)*K)/(j*(j+1)*(j+2)) = _
    field_simp [show j^2+j+1 ≠ 0 by positivity, ne_of_gt hjpos,
      show j+1 ≠ 0 by positivity, show j+2 ≠ 0 by positivity]
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, 8 < X t :=
    Filter.Tendsto.eventually_const_lt (hj0 ▸ hj) hX.continuous.continuousAt
  have hbranch : ∀ᶠ t : ℝ in 𝓝 0, 1 < 26*(r*Real.exp t)^2 := by
    have hc' : ContinuousAt (fun t : ℝ => 26*(r*Real.exp t)^2) 0 := by fun_prop
    apply Filter.Tendsto.eventually_const_lt _ hc'
    simpa using hr'
  have hperiod := differentiate_period (G := G) (C := C) hj0 hF
    (factor_derivative hjpos hS hL) (mul_pos (mul_pos (by positivity) hG) hfpos)
    (hbranch.and hnear |>.mono (fun t ht => hODE t ht.1 ht.2)) hc
  exact weighted_sum h0.hasSum h1.hasSum (eliminate_moments hB.ne'
    (ne_of_gt (mul_pos (by positivity) hG)) hperiod hcancel)

end

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_492147.main := by
  intro hMoment hParam hThree hFive
  let J (y : ℝ) :=
    let q := Real.exp (-2 * Real.pi * y)
    let A := Real.exp (2 * Real.pi * y) *
      ∏' n : ℕ, (if 13 ∣ n+1 then 1 else (1 + q^(n+1))^2)
    A - 2 + 1/A
  constructor
  · let r := Real.sqrt (3/26)
    let X (t : ℝ) := J (r * Real.exp t)
    have hr : 0 < r := Real.sqrt_pos.2 (by norm_num)
    have hr2 : r^2 = 3/26 := Real.sq_sqrt (by norm_num)
    have hr' : 1 < 26*r^2 := by rw [hr2]; norm_num
    obtain ⟨hX, hpos, hODE⟩ := hParam r hr
    obtain ⟨hval, hc⟩ := branch_three (X := X) hX (hpos hr') hThree
    have hsum := at_center (w := 7) (b := 1) (L := 51/286) hMoment
      (by norm_num) hr hr' hX hval hc hODE (by norm_num) (by norm_num) (by norm_num)
    convert hsum using 1
    · norm_num
    · have hrad : r * Real.sqrt 5408 = 4 * Real.sqrt 39 := by
        change Real.sqrt (3/26) * Real.sqrt 5408 = _
        rw [← Real.sqrt_mul (by norm_num), show (3/26:ℝ)*5408=4^2*39 by norm_num,
          Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
      norm_num
      rw [show 2*Real.pi*r*(Real.sqrt 5408/11) =
          (2/11:ℝ)*Real.pi*(4*Real.sqrt 39) by rw [← hrad]; ring]
      field_simp
      ring
  · let r := Real.sqrt (5/26)
    let X (t : ℝ) := J (r * Real.exp t)
    have hr : 0 < r := Real.sqrt_pos.2 (by norm_num)
    have hr2 : r^2 = 5/26 := Real.sq_sqrt (by norm_num)
    have hr' : 1 < 26*r^2 := by rw [hr2]; norm_num
    obtain ⟨hX, hpos, hODE⟩ := hParam r hr
    obtain ⟨hval, hc⟩ := branch_five (X := X) hX (hpos hr') hFive
    have hsum := at_center (w := 1365) (b := 181) (L := 1681/23040) hMoment
      (by norm_num) hr hr' hX hval hc hODE (by norm_num) (by norm_num) (by norm_num)
    convert hsum using 1
    · norm_num
    · have hrad : r * Real.sqrt 66560 = 80 * Real.sqrt 2 := by
        change Real.sqrt (5/26) * Real.sqrt 66560 = _
        rw [← Real.sqrt_mul (by norm_num), show (5/26:ℝ)*66560=80^2*2 by norm_num,
          Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
      norm_num
      rw [show 2*Real.pi*r*(Real.sqrt 66560/18) =
          (2/18:ℝ)*Real.pi*(80*Real.sqrt 2) by rw [← hrad]; ring]
      field_simp
      ring

end OMA.R_mo_492147_R1
