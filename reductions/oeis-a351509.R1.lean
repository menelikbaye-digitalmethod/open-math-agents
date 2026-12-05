import OMAStatements.S_oeis_a351509

-- Reduction oeis-a351509.R1 of A351509: G.f. A(x) = lim_{n->infinity} (P(n) - 1)/(2*x)^n, where P(1,x) = 1/sqrt(1-4*x), and P(n+1,x) = 1/sqrt(1 - 4*x + 4*x/P(n,x)) for n 
-- Credit: @minimumnz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a351509_R1

open OMA.S_oeis_a351509 Filter MeasureTheory PowerSeries
open scoped Topology FourierTransform

/-
DONE: Full written proof, part 1. Put t=4x, lambda=t/2, q_0=0, q_(k+1)=sqrt(1+t*(q_k-1)). Then q_k=1/P(k,t/4) for k>=1. Let B(t)=lim (1/q_k-1)/lambda^k. The defining coefficientwise limit will equal [t^n]B=a_n/4^n. There is a direct global continuation proof with no numerical check. For |t|<=1,t!=1 put w_k=q_k-1. Since w_(k+1)=t*w_k/(1+sqrt(1+t*w_k)) and Re sqrt(1-t)>0, |w_1|<1. If |w_k|<=d=|w_1|<1, the radicand has Re>=1-d and Re sqrt>=sqrt(1-d), so |w_(k+1)|<=|w_k|/(1+sqrt(1-d)). Every such t thus enters |w|<1/8 in finitely many iterates. This persists on a neighborhood by continuity and avoidance of the cut. Within the trap and |t|<1.01, the square-root derivative gives |w'|<=0.54|t||w| and w'=lambda*w+O(|t*w|^2). Normalized differences are geometrically summable since 2*(0.54)^2*1.01<1. Replacing -w_k by 1/q_k-1 changes the normalized limit by zero. Each finite normalized iterate is removable at t=0, since w_k=O(t^k); convergence across zero follows by the maximum principle on a small circle.
Near t=1 put eps=1-t, s=|eps|<2^-24, |arg eps|<2pi/3 and L=log(1/s). Let u_1=(1/2)Log(eps), U=(L+2pi/3)/2 and u_(k+1)=(u_k+Log(1+eps(exp(-u_k)-1)))/2=lambda*u_k+D(u_k). Then q_k=exp(u_k), since |Im u_1|<=pi/3 and the argument of 1+eps(exp(-u_k)-1) stays below 0.02. For |u|<=U one has exp(|u|)<=3/sqrt(s) and |v|=|eps(exp(-u)-1)|<0.01. By |exp(-u)-1+u|<=|u|^2 exp(|u|)/2 and |Log(1+v)-v|<=|v|^2, the defect D=(Log(1+v)+eps*u)/2 obeys |D(u)|<=sqrt(s)|u|^2. Thus |u_k|<=0.51^(k-1)*U. Telescoping gives B=-u_1/lambda-sum_(k>=1)D(u_k)/lambda^(k+1) normally since 0.51^2<|lambda|. This construction agrees with the regular part, yielding a dented disk about the origin of radius greater than one.
DONE: Full written proof, part 2. The first logarithmic term of B is -Log(eps)/t. Since exp(-u_1)=eps^(-1/2), D(u_1)=eps^(1/2)/2+O(s L). Also u_2=Log(eps)/4+O(s^(1/2)), hence D(u_2)=eps^(3/4)/2+O(s L). For k>=3, exp(|u_k|)<=C*s^(-0.131) as |u_k|<=0.51^2*U. Taylor remainders improve to |D(u_k)|<=C*s^0.869*|u_k|^2. The normalized tail is O(s^0.869 L^2)=O(s^(5/6)). Summing gives B=-Log(eps)-2eps^(1/2)-4eps^(3/4)+O(s^(5/6)). The Flajolet-Odlyzko O-transfer theorem (doi:10.1137/0403019), together with [t^n](1-t)^alpha=Gamma(n-alpha)/(Gamma(-alpha)Gamma(n+1)), proves
a_n = 4^n * (1/n + n^(-3/2)/sqrt(pi) - 4*n^(-7/4)/Gamma(-3/4) + O(n^(-11/6))).
For the catalogue correspondence: q_k has constant term one for k>=1; the square-root branch with constant one is uniquely determined formally since the sum of two such roots is a unit. Thus analytically constructed reciprocals yield the catalogue's unique positive-index family. The normalized difference for -w_k is O(t^(k+1)) and the normalized correction between -w_k and 1/q_k-1 is O(t^k). Hence coefficient m of (P_k-1)/(2x)^k has its final value for every k>m, exactly the catalogue limit. This also gives an unconditional finite evaluation formula for a(m) at k=m+1.

Corollary for the companion product (OEIS A351511). The generating function
C(t)=product p_k(t/4), where here p_k=P(k), has log C=-sum u_k.
Summing u_(k+1)=lambda*u_k+D(u_k) gives log C=-(u_1+sum D(u_k))/(1-lambda).
The estimates above yield log C=-log(eps)-eps^(1/2)-eps^(3/4)+O(|eps|^(5/6)).
The product converges locally uniformly off the critical point by the geometric trap.
Hence C=eps^-1-eps^(-1/2)-eps^(-1/4)+O(|eps|^(-1/6)).
Its n-th coefficient (in t) equals 1-n^(-1/2)/sqrt(pi)-n^(-3/4)/Gamma(1/4)
+O(n^(-5/6)). In particular the original coefficients are asymptotic to 4^n,
proving the companion conjecture on the same iterates.
For the formal H2 below, write E(t)=B(t)+Log(1-t). Cauchy estimates in a
slightly narrower sector give E'(t)=O(|1-t|^(-1/2)). The function
g(x)=exp(2*pi*i*x)*E'(exp(2*pi*i*x)) on (0,1), extended by zero, is integrable.
Its radial approximations converge in L1 by dominated convergence, using
|1-r exp(2*pi*i*x)| >= c*min(x,1-x) for r>=1/2. Cauchy's coefficient formula
and r increasing to one give the asserted Fourier identities.

-/

/-- The finite, stabilized coefficients give the analytic germ of the square-root iteration. -/
def H1 : Prop := ∀ P : ℕ → PowerSeries ℚ, IsP P → ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < 1/8 →
    let q : ℕ → ℂ := Nat.rec 0 (fun _ v => (1+t*(v-1))^((1:ℂ)/2))
    ∃ S : ℂ, HasSum (fun n : ℕ => (((coeff (n+(n+1)) (P (n+1))/2^(n+1):ℚ):ℂ)/(4:ℂ)^n)*t^n) S ∧
      Tendsto (fun k : ℕ => ((q k)⁻¹-1)/(t/2)^k) atTop (𝓝 S)

/-- The derivative of the logarithmic remainder has an integrable boundary trace. -/
def H2 : Prop := ∀ b : ℕ → ℂ, (∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < 1/8 →
    let q : ℕ → ℂ := Nat.rec 0 (fun _ v => (1+t*(v-1))^((1:ℂ)/2))
    ∃ S : ℂ, HasSum (fun n : ℕ => b n*t^n) S ∧
      Tendsto (fun k : ℕ => ((q k)⁻¹-1)/(t/2)^k) atTop (𝓝 S)) →
  ∃ g : ℝ → ℂ, Integrable g ∧ ∀ n : ℕ, 0<n → (𝓕 g) (n:ℝ) = (n:ℂ)*b n-1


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

/-- For the actual catalogue recurrence, every degree stabilizes by stage m+1. -/
lemma actual_stabilization (P : ℕ → PowerSeries ℚ) (hp : IsP P) :
    ∃ b : ℕ → ℚ, ∀ m k : ℕ, m<k → coeff (m+k) (P k) / 2^k=b m := by
  let q : ℕ → PowerSeries ℚ := Nat.rec 0 (fun n _ => (P (n+1))⁻¹)
  let w := fun n => 1-q n
  have qs (n : ℕ) : q (n+1)=(P (n+1))⁻¹ := rfl
  have pc (n : ℕ) : constantCoeff (P (n+1))=1 := by
    rw [←coeff_zero_eq_constantCoeff_apply]
    cases n with
    | zero => exact hp.1.1
    | succ n => exact (hp.2 _ (by omega)).1
  have unit (n : ℕ) : q (n+1)*P (n+1)=1 :=
    PowerSeries.inv_mul_cancel _ (by rw [pc]; norm_num)
  have sq (n : ℕ) : q (n+1)^2=1-4*X*w n := by
    have eq : P (n+1)^2*(1-4*X*w n)=1 := by
      cases n with
      | zero => simpa [w,q] using hp.1.2
      | succ n =>
        have h := (hp.2 (n+1) (by omega)).2
        dsimp only [w]; rw [qs]
        convert h using 2 <;> ring
    calc q (n+1)^2 = q (n+1)^2 * (P (n+1)^2*(1-4*X*w n)) := by rw [eq,mul_one]
         _ = (q (n+1)*P (n+1))^2*(1-4*X*w n) := by ring
         _ = _ := by rw [unit]; ring
  let h := fun n => ((1+q (n+1))⁻¹ : PowerSeries ℚ)
  have hu (n : ℕ) : (1+q (n+1))*h n=1 := by
    apply PowerSeries.mul_inv_cancel
    rw [map_add,map_one,qs,constantCoeff_inv,pc]; norm_num
  have step (n : ℕ) : w (n+1)=2*X*w n+(2*X)^2*(w n)^2*(2*(h n)^2) := by
    have t : w (n+1)*(1+q (n+1))=4*X*w n := by dsimp only [w] at *; linear_combination -(sq n)
    have e : w (n+1)=4*X*w n*h n := by
      calc _ = w (n+1)*((1+q (n+1))*h n) := by rw [hu,mul_one]
           _ = _ := by rw [←mul_assoc,t]
    have g : 2*w (n+1)-(w (n+1))^2=4*X*w n := by
      dsimp only [w]; linear_combination -(sq n)
    have nz : (2:PowerSeries ℚ) ≠ 0 := by
      intro hz
      have bad := congrArg (constantCoeff (R:=ℚ)) hz
      rw [show (2:PowerSeries ℚ)=1+1 by ring,map_add,map_one,map_zero] at bad
      norm_num at bad
    apply mul_left_cancel₀ nz
    calc 2*w (n+1)=4*X*w n+(w (n+1))^2 := by linear_combination g
         _ = _ := by rw [e]; ring
  obtain ⟨v,hv,hstab⟩ := coefficient_stabilization 2 w (fun n => 2*(h n)^2)
    (by simpa only [map_ofNat] using step)
  have hn (k : ℕ) (hk : 0<k) : P k-1=w k*P k := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    dsimp only [w]; linear_combination -(unit j).symm
  have low (m k : ℕ) (hk : m<k) :
      coeff m (v k*P k) = coeff m (v k) := by
    have d : v k*P k = v k+X^k*((C (2:ℚ))^k*v k^2*P k) := by
      have t := hn k (by omega)
      rw [hv k,mul_pow] at t
      linear_combination (v k)*t
    rw [d,map_add,coeff_X_pow_mul',if_neg (by omega),add_zero]
  refine ⟨fun m => coeff m (v m),?_⟩
  intro m k hk
  have t := hn k (by omega)
  rw [hv k,mul_pow] at t
  have eq : P k=1+X^k*(C ((2:ℚ)^k)*(v k*P k)) := by
    rw [map_pow]; linear_combination t
  rw [eq,map_add,coeff_one,if_neg (by omega),zero_add,coeff_X_pow_mul,
    coeff_C_mul,low m k hk,hstab m k hk.le]
  field_simp

lemma unit_root_unique {A p q : PowerSeries ℚ}
    (hp : coeff 0 p=1) (hq : coeff 0 q=1)
    (ep : p^2*A=1) (eq : q^2*A=1) : p=q := by
  have ha : A ≠ 0 := by intro z; rw [z,mul_zero] at ep; exact zero_ne_one ep
  have hsum : p+q ≠ 0 := by
    intro h
    have bad := congrArg (coeff (R:=ℚ) 0) h
    rw [map_add,hp,hq,map_zero] at bad
    norm_num at bad
  have e : (p-q)*(p+q)*A=0 := by linear_combination ep-eq
  exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_right ha)).resolve_right hsum)

lemma family_unique (P Q : ℕ → PowerSeries ℚ) (hp : IsP P) (hq : IsP Q) :
    ∀ n : ℕ, 1≤n → P n=Q n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact unit_root_unique hp.1.1 hq.1.1 hp.1.2 hq.1.2
  | succ n hn ih =>
    obtain ⟨c,e⟩ := hp.2 n hn
    rw [ih] at e
    exact unit_root_unique c (hq.2 n hn).1 e (hq.2 n hn).2

lemma coefficient_limit_value (P : ℕ → PowerSeries ℚ) (a : ℕ → ℝ)
    (hp : IsP P) (ha : IsLimitSeq P a) (m : ℕ) :
    a m = ((coeff (m+(m+1)) (P (m+1))/2^(m+1):ℚ):ℝ) := by
  obtain ⟨b,h⟩ := actual_stabilization P hp
  rw [h m (m+1) (by omega)]
  apply tendsto_nhds_unique (ha m)
  apply (tendsto_const_nhds (x:=(b m:ℝ))).congr'
  filter_upwards [eventually_ge_atTop (m+1)] with k hk
  rw [h m k (by omega)]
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

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a351509.main := by
  intro hh hb P a hp ha
  let c := fun n : ℕ => coeff (n+(n+1)) (P (n+1))/2^(n+1)
  let b := fun n : ℕ => ((c n:ℚ):ℂ)/(4:ℂ)^n
  obtain ⟨g,_,hg⟩ := hb b (hh P hp)
  have lim := Complex.continuous_re.continuousAt.tendsto.comp (trace_transfer b g hg)
  apply Asymptotics.isEquivalent_of_tendsto_one
  apply lim.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have nz : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  change ((n:ℂ)*(((c n:ℚ):ℂ)/(4:ℂ)^n)).re=a n/((4:ℝ)^n/n)
  have q : ((n:ℂ)*(((c n:ℚ):ℂ)/(4:ℂ)^n)) = (((n:ℝ)*((c n:ℚ):ℝ)/(4:ℝ)^n:ℝ):ℂ) := by push_cast; ring
  rw [q,Complex.ofReal_re,coefficient_limit_value P a hp ha n]
  dsimp [c]
  field_simp

end OMA.R_oeis_a351509_R1
