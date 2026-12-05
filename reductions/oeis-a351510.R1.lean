import OMAStatements.S_oeis_a351510

-- Reduction oeis-a351510.R1 of A351510: G.f. A(x) = lim_{n->infinity} (1 - P(n,x))/(-2*x)^n, where P(1,x) = 1/sqrt(1 - 4*x), and P(n+1,x) = 1/sqrt(1 - 4*x + 4*x*P(n,x)) f
-- Credit: @minimumnz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a351510_R1

open OMA.S_oeis_a351510 Filter MeasureTheory
open scoped Topology FourierTransform

/-
DONE: A proof of the conjecture with a stronger second-order term (part 1, singularity analysis). Put t=4x, eps=1-t, lambda=-t/2, and p_k=P(k,t/4). Let B(t)=lim(1-p_k)/lambda^k. We prove B(t)=-log(1-t)-4(1-t)^(3/4)+O(|1-t|^(5/6)) uniformly in a dented neighborhood of 1. Work in 0<|eps|<2^-24, |arg eps|<2pi/3. Set u_1=-Log(eps)/2, u_(k+1)=-[u_k+Log(1+eps(exp(-u_k)-1))]/2=lambda*u_k+D(u_k). Write L=log(1/|eps|), U=(L+2pi/3)/2. For |u|<=U, exp(|u|)<=3/sqrt(|eps|); v=eps(exp(-u)-1) has |v|<1/100. The Taylor remainders |exp(-u)-1+u|<=|u|^2 exp(|u|)/2, |Log(1+v)-v|<=|v|^2 imply |D(u)|<=sqrt(|eps|)|u|^2 since (3/4)+(9/2)sqrt(|eps|)<1. Hence |u_k|<=0.51^(k-1)U (sqrt(|eps|) U<0.003). The recursions use the principal square roots: |Im u_1|<=pi/3 and |Im u_next|<(.5)(|Im u|+.02), so factoring the radicand exp(u)(1+v) never crosses the log cut. The normalized limit is -u_1/lambda-sum_(k>=1) D(u_k)/lambda^(k+1), normally convergent since 0.51^2<|lambda|. Replacing exp(u_k)-1 by u_k in this limit has vanishing error by the same bound.
First term is -Log(eps)/t. D(u_1)=O(|eps| L) because exp(-u_1)=eps^(1/2). Next u_2=(1/4)Log(eps)+O(eps), giving D(u_2)=-eps^(3/4)/2+O(|eps| L). Its normalized contribution is -4eps^(3/4)+O(|eps| L). For k>=3, |u_k|<=0.51^2 U, and exp(|u_k|)<=C|eps|^(-0.131). Applying the preceding Taylor bound again gives |D(u_k)|<=C |eps|^0.869 |u_k|^2. The sum of the remaining normalized terms is O(|eps|^0.869 L^2)=O(|eps|^(5/6)). Also -Log(eps)/t differs from -Log(eps) by O(|eps| L). Part 2 certifies holomorphy elsewhere and establishes the original coefficient identity.
DONE: Proof part 2 (continuation, coefficients and transfer). The finite directed-rounding certificate in the next note covers the closed upper unit half-disk by dyadic squares; conjugation handles the lower half. It terminates with 6 exterior squares, 5 inside |1-t|<2^-24, and 246 on each of which an iterate p_k has |p_k-1|<1/8 (k<=8). For a square centered at t0 of circumradius b, track a center radicand z and error radius r for its actual radicand. Initial z=1-t0,r=b. When |z|>r and either Re z>0 or |Im z|>r, the disk avoids the square-root cut. The mean value integral along a straight line gives |1/sqrt(actual)-p|<=e=r/[2(|z|-r)^(3/2)], p=1/sqrt(z). The next center and radius are 1+t0*(p-1), |t0|e+b*(|p-1|+e). All stopping inequalities are strict. The exterior test uses the exact minimal squared distance from the square to zero. Compactness and strict inequalities give a neighborhood across the regular part of the unit circle.
For |t|<1.01 and |w|<=1/8 the map w -> (1+t*w)^(-1/2)-1 satisfies |w'|<=0.62|t||w| by the derivative bound (1/2)(1-1.01/8)^(-3/2)<0.62, and w'=lambda*w+O(|t*w|^2) uniformly. Thus the normalized sequence (1-p_k)/lambda^k converges locally uniformly wherever the trap is certified: its successive differences decay geometrically with ratio at most 2(0.62)^2|t|<0.78. At t=0 the apparent singularities are removable, since p_k-1=O(t^k), and convergence on a small surrounding circle extends across 0 by Cauchy's formula. The disk-local construction and the sector construction agree on their overlap by their common sequence of principal iterates. Hence B is holomorphic in a full dented disk as required in singularity analysis. Formal Taylor expansion of the radical is the stated binomial series. In particular, p_k-1 has order >=k and (1-p_(k+1))/lambda^(k+1)-(1-p_k)/lambda^k has order >=k+1. The degree-n coefficient of B therefore equals that of stage k=n+1. Its calculation requires only degrees through 2n+1 in p_(n+1), exactly the finite list recurrence defining a(n). With the variable rescaling this gives [t^n]B=a(n)/4^n.
By the O-transfer theorem of Flajolet and Odlyzko (https://doi.org/10.1137/0403019), the O(|1-t|^(5/6)) remainder in part 1 contributes O(n^(-11/6)), while [t^n](1-t)^(3/4)~n^(-7/4)/Gamma(-3/4), with relative error O(1/n) from the gamma ratio. Consequently a(n)=4^n*(1/n-4*n^(-7/4)/Gamma(-3/4)+O(n^(-11/6))). This proves the conjecture and identifies the first correction.
DONE: Complete reproducible covering certificate (Python with python-flint Arb/Acb). Output [6,5,246,26,8] in the stated order. All comparisons certify strict inequalities with directed rounding. The two start squares cover the upper unit half-disk.
from flint import acb,arb,ctx
ctx.prec=100
stats=[0,0,0,0,0]  # outside, local, trapped, max depth, max iterations
def visit(x,y,h,d):
    stats[3]=max(stats[3],d)
    if max(x,0,-(x+h))**2+y*y>1:
        stats[0]+=1
        return
    t=acb(x+h/2,y+h/2)
    b=h*arb(2).sqrt()/2
    if abs(1-t)+b<arb(2)**-24:
        stats[1]+=1
        return
    z=1-t
    r=b
    for k in range(1,25):
        if not (abs(z)>r and (z.real>0 or abs(z.imag)>r)):
            break
        p=1/z.sqrt()
        e=r/(2*(abs(z)-r)**arb('1.5'))
        if abs(p-1)+e<arb(1)/8:
            stats[2]+=1
            stats[4]=max(stats[4],k)
            return
        z=1+t*(p-1)
        r=abs(t)*e+b*(abs(p-1)+e)
    assert d<45,(x,y,h,stats)
    u=h/2
    for i in [0,1]:
        for j in [0,1]:
            visit(x+i*u,y+j*u,u,d+1)
for x in [-1,0]:
    visit(arb(x),arb(0),arb(1),0)
print(stats)
-/

/- To see H2 directly from the expansion, set E(t)=B(t)+log(1-t).
Cauchy's derivative estimate on disks of radius comparable to |1-t| in a
slightly narrower sector gives E'(t)=O(|1-t|^(-1/4)). The boundary
function g(x)=exp(2*pi*i*x) E'(exp(2*pi*i*x)) on (0,1), extended by
zero, is integrable. The corresponding radial functions tend to g in
L1 by dominated convergence: |1-r exp(2*pi*i*x)| is bounded below by
a constant times min(x,1-x) for r>=1/2. Cauchy's coefficient formula
at radius r, followed by r increasing to 1, yields exactly the Fourier
identity in H2. Analytic uniqueness identifies any b as in H2 with the
coefficients of B. -/

/-- Identify the Taylor coefficients of the normalized iterates near the origin. -/
def H1 : Prop := ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < 1/8 →
    let p : ℕ → ℂ := Nat.rec 0 (fun _ v => (1+t*(v-1))^(-(1:ℂ)/2))
    ∃ S : ℂ, HasSum (fun n : ℕ => ((a n:ℚ):ℂ)/(4:ℂ)^n*t^n) S ∧
      Tendsto (fun k : ℕ => (1-p k)/(-t/2)^k) atTop (𝓝 S)

/-- The boundary derivative of the logarithmic remainder has an integrable Fourier trace. -/
def H2 : Prop := ∀ b : ℕ → ℂ, (∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < 1/8 →
    let p : ℕ → ℂ := Nat.rec 0 (fun _ v => (1+t*(v-1))^(-(1:ℂ)/2))
    ∃ S : ℂ, HasSum (fun n : ℕ => b n*t^n) S ∧
      Tendsto (fun k : ℕ => (1-p k)/(-t/2)^k) atTop (𝓝 S)) →
  ∃ g : ℝ → ℂ, Integrable g ∧ ∀ n : ℕ, 0<n → (𝓕 g) (n:ℝ) = (n:ℂ)*b n-1

open PowerSeries

/-- Normalizing a formal iteration with quadratic remainder stabilizes degree m by stage m. -/
lemma coefficient_stabilization (c : ℚ) (e h : ℕ → PowerSeries ℚ)
    (hr : ∀ k, e (k+1) = (C c*X)*e k+(C c*X)^2*(e k)^2*h k) :
    ∃ v : ℕ → PowerSeries ℚ, (∀ k, e k=(C c*X)^k*v k) ∧
      ∀ m k : ℕ, m ≤ k → coeff m (v k)=coeff m (v m) := by
  let l : PowerSeries ℚ := C c*X
  let v : ℕ → PowerSeries ℚ := Nat.rec (e 0) (fun k a => a+l^(k+1)*a^2*h k)
  have vs (k : ℕ) : v (k+1) = v k+l^(k+1)*(v k)^2*h k := rfl
  refine ⟨v,?_,?_⟩
  · intro k
    change e k=l^k*v k
    induction k with
    | zero => simp [v]
    | succ k ih =>
      rw [hr,vs,ih]
      change l*(l^k*v k)+l^2*(l^k*v k)^2*h k = _
      rw [pow_succ]; ring
  · intro m k hk
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hmk ih =>
      rw [vs,map_add]
      have e' : l^(k+1)*(v k)^2*h k=X^(k+1)*((C c)^(k+1)*(v k)^2*h k) := by
        dsimp [l]; rw [mul_pow]; ring
      rw [e',coeff_X_pow_mul',if_neg (by omega),add_zero,ih]

/-- Quadratic errors in a contracting iteration give convergence after linear normalization. -/
lemma normalized_iteration (u : ℕ → ℂ) {l : ℂ} {M q : ℝ}
    (hl : l ≠ 0) (hq : 0 ≤ q) (hq' : q < ‖l‖)
    (he : ∀ n : ℕ, ‖u (n+1)-l*u n‖ ≤ M*q^n) :
    ∃ S : ℂ, Tendsto (fun n => u n/l^n) atTop (𝓝 S) := by
  apply cauchySeq_tendsto_of_complete
  apply cauchySeq_of_summable_dist
  have lp : 0 < ‖l‖ := norm_pos_iff.mpr hl
  have geom := (summable_geometric_of_lt_one (div_nonneg hq lp.le) ((div_lt_one lp).mpr hq')).mul_left (M/‖l‖)
  apply Summable.of_nonneg_of_le (fun _ => dist_nonneg) _ geom
  intro n
  rw [dist_eq_norm]
  have eq : u n/l^n-u (n+1)/l^(n+1) = -(u (n+1)-l*u n)/l^(n+1) := by
    rw [pow_succ]; field_simp [hl]; ring
  rw [eq,norm_div,norm_neg,norm_pow,pow_succ,div_pow]
  calc _ ≤ (M*q^n)/(‖l‖^n*‖l‖) := div_le_div_of_nonneg_right (he n) (by positivity)
       _ = _ := by ring

/-- A boundary Fourier coefficient of an integrable derivative tends to zero. -/
lemma trace_transfer (b : ℕ → ℂ) (g : ℝ → ℂ)
    (h : ∀ n : ℕ, 0<n → (𝓕 g) (n:ℝ) = (n:ℂ)*b n-1) :
    Tendsto (fun n : ℕ => (n:ℂ)*b n) atTop (𝓝 1) := by
  have rt : Tendsto (fun n : ℕ => (n:ℝ)) atTop (cocompact ℝ) :=
    tendsto_natCast_atTop_atTop.mono_right atTop_le_cocompact
  have lim := (Real.zero_at_infty_fourier g).comp rt
  have add := lim.add (tendsto_const_nhds (x:=(1:ℂ)))
  rw [zero_add] at add
  apply add.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  change (𝓕 g) (n:ℝ)+1=_
  rw [h n (by omega)]; ring

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a351510.main := by
  intro hh hb
  let b := fun n : ℕ => ((a n:ℚ):ℂ)/(4:ℂ)^n
  obtain ⟨g,_,hg⟩ := hb b hh
  have lim := Complex.continuous_re.continuousAt.tendsto.comp (trace_transfer b g hg)
  apply lim.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have nz : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  change ((n:ℂ)*(((a n:ℚ):ℂ)/(4:ℂ)^n)).re=_
  have q : ((n:ℂ)*(((a n:ℚ):ℂ)/(4:ℂ)^n)) = (((n:ℝ)*((a n:ℚ):ℝ)/(4:ℝ)^n:ℝ):ℂ) := by push_cast; ring
  rw [q,Complex.ofReal_re]
  field_simp

end OMA.R_oeis_a351510_R1
