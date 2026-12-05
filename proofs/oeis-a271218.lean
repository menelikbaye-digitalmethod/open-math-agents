import OMAStatements.S_oeis_a271218

/-!
Burns's three asymptotic conjectures for symmetric linear chord diagrams with
no simple link (OEIS A271218). The starting sequence is Burns's exact recurrence.
The two-colored reflected matching count is A047974. The auxiliary four-term
enumeration agrees with Krasko and Omelchenko, EJC 24 (2017), Lemma 3.2.
The proof derives the unrestricted asymptotic recorded by Vaclav Kotesovec
in 2012 from Stirling's formula, the first two Poisson moments and parity.
-/

namespace Burns
noncomputable def rawNorm (m p : ℕ) :=
  ((2*m+p).factorial:ℝ)/(m.factorial:ℝ)/(Real.sqrt m)^p*Real.exp (Real.sqrt m)
lemma base_pos (n : ℕ) : 0 < base n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [base]
  | one => norm_num [base]
  | more n i j => rw [base];positivity
end Burns

open Polynomial Finset
namespace Burns
noncomputable def moment : ℝ[X] →ₗ[ℝ] ℝ :=
  Polynomial.lsum (fun n => (LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight (base n))
lemma moment_mono (n:ℕ) (r:ℝ) : moment (monomial n r)=r*base n := by
  simp [moment,Polynomial.sum_monomial_index]
lemma moment_pow (n:ℕ) : moment (X^n)=base n := by simpa [← C_mul_X_pow_eq_monomial] using moment_mono n 1
lemma gaussian (p:ℝ[X]) : moment (X*p)=moment p+2*moment (derivative p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [mul_add,map_add];linarith
  | monomial n r =>
    rw [←C_mul_X_pow_eq_monomial]
    have push (k:ℕ) : moment (C r*X^k)=r*base k := by rw [C_mul_X_pow_eq_monomial,moment_mono]
    have e : X*(C r*X^n)=C r*X^(n+1) := by ring
    rcases n with _|n
    · rw [e,push,push];simp [base]
    · rw [e,push,push]
      have der : derivative (C r*X^(n+1))=monomial n (r*(n+1)) := by
        rw [C_mul_X_pow_eq_monomial,derivative_monomial];simp
      rw [der,moment_mono,base];ring

noncomputable def M : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X
  | n+2 => X*M (n+1)-M n

lemma M_succ (n:ℕ) : M (n+2)=X*M (n+1)-M n := rfl

lemma derDif (n:ℕ) : derivative (M (n+2))-derivative (M n)=((n:ℝ[X])+2)*M (n+1) := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [M];ring
  | one => norm_num [M,derivative_sub,derivative_mul];ring
  | more n hi hj =>
    have e : M (n+4)-M (n+2)=X*(M (n+3)-M (n+1))-(M (n+2)-M n) := by
      rw [M_succ (n+2),M_succ n];ring
    rw [←map_sub, e,derivative_sub,derivative_mul,derivative_X,one_mul,map_sub,map_sub,hi,hj]
    push_cast
    rw [M_succ (n+1)]
    ring

noncomputable def p (n:ℕ) := moment (M n)
lemma recurP (n:ℕ) : p (n+4)=p (n+3)+2*((n:ℝ)+3)*p (n+2)-p (n+1)+p n := by
  have gg (k:ℕ) : p (k+2)=p (k+1)+2*moment (derivative (M (k+1)))-p k := by
    unfold p;rw [M_succ k,map_sub,gaussian]
  have diff:=congrArg moment (derDif (n+1))
  have scal : (((n+1:ℕ):ℝ[X])+2)*M (n+2)=((n:ℝ)+3) • M (n+2) := by
    rw [Polynomial.smul_eq_C_mul];push_cast;norm_num [Polynomial.C_ofNat];ring_nf;tauto
  rw [map_sub,scal,map_smul] at diff
  change _-_ = ((n:ℝ)+3)*p (n+2) at diff
  linarith [gg (n+2),gg n]

lemma M_small : M 0=1 ∧ M 1=X ∧ M 2=X^2-1 ∧ M 3=X^3-2*X ∧ M 4=X^4-3*X^2+1 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩ <;> simp [M] <;> ring

lemma p_small : p 0=1 ∧ p 1=1 ∧ p 2=2 ∧ p 3=5 ∧ p 4=17 := by
  have m0:moment 1=1:= by simpa [base] using moment_pow 0
  have m1:moment X=1:=by simpa [base] using moment_pow 1
  have two : (2:ℝ[X])*X=(2:ℝ) • X:=by norm_num [Polynomial.smul_eq_C_mul,Polynomial.C_ofNat]
  have three: (3:ℝ[X])*X^2=(3:ℝ) • X^2:=by norm_num [Polynomial.smul_eq_C_mul,Polynomial.C_ofNat]
  obtain ⟨a,b,c,d,e⟩:=M_small
  norm_num [p,a,b,c,d,e,two,three,map_sub,map_add,map_smul,m0,m1,moment_pow,base]

lemma diffDiagrams (n : ℕ) : diagrams (n+1)=p (n+1)-p n := by
  have pp:=p_small
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0|1|2|3 => norm_num [diagrams,pp.1,pp.2.1,pp.2.2.1,pp.2.2.2.1,pp.2.2.2.2]
    | n+4 =>
      rw [diagrams]
      have d0 : diagrams n = if n=0 then 1 else p n-p (n-1) := by
        cases n with
        | zero => simp [diagrams]
        | succ k => simpa using ih k (by omega)
      rw [ih (n+3) (by omega),ih (n+2) (by omega),ih (n+1) (by omega),ih n (by omega),d0]
      cases n with
      | zero =>
        norm_num [pp.1,pp.2.1,pp.2.2.1,pp.2.2.2.1,pp.2.2.2.2,recurP]
      | succ n =>
        simp only [Nat.succ_ne_zero,if_false,Nat.add_one_sub_one]
        obtain h0:=recurP n;obtain h1:=recurP (n+1);obtain h2:=recurP (n+2)
        push_cast at *
        linear_combination -h2 + 2*h1 - h0
end Burns

open Polynomial Finset
namespace Burns

noncomputable def polyTerm (n j : ℕ) : ℝ[X] :=
  if 2*j≤n then (((-1:ℝ)^j*((n-j).choose j:ℝ)) • (X^(n-2*j))) else 0
lemma termZero (n:ℕ) : polyTerm n 0=X^n := by simp [polyTerm]
lemma termStep (n j:ℕ) :
    polyTerm (n+2) (j+1)=X*polyTerm (n+1) (j+1)-polyTerm n j := by
  by_cases h:2*j≤n
  · by_cases t:2*j=n
    · subst n
      have a:2*j+2-(j+1)=j+1 := by omega
      have b:2*j-j=j := by omega
      simp [polyTerm,show ¬2*(j+1)≤2*j+1 by omega,show 2*(j+1)≤2*j+2 by omega,
        a,b,show 2*j+2-2*(j+1)=0 by omega,pow_succ]
    · have a:n+2-(j+1)=(n-j)+1 := by omega
      have b:n+1-(j+1)=n-j := by omega
      have c:n+2-2*(j+1)=n-2*j := by omega
      have d:n-2*j=(n+1-2*(j+1))+1 := by omega
      simp only [polyTerm,if_pos h,if_pos (by omega : 2*(j+1)≤n+1),
        if_pos (by omega : 2*(j+1)≤n+2),a,b,c,Nat.choose_succ_succ',Nat.cast_add]
      rw [d]
      simp only [pow_succ,Polynomial.smul_eq_C_mul,map_mul,map_add,map_pow,map_neg,map_one]
      ring
  · simp [polyTerm,if_neg h,if_neg (by omega : ¬2*(j+1)≤n+1),if_neg (by omega : ¬2*(j+1)≤n+2)]

lemma expansion (n:ℕ) : M n=∑ j ∈ range (n+1),polyTerm n j := by
  induction n using Nat.twoStepInduction with
  | zero => simp [M,termZero]
  | one => norm_num [M,polyTerm,Finset.sum_range_succ]
  | more n hi hj =>
    rw [M_succ,hi,hj]
    rw [Finset.sum_range_succ' (fun j=>polyTerm (n+2) j) (n+2)]
    simp only [termStep,Finset.sum_sub_distrib,←Finset.mul_sum,termZero]
    rw [Finset.sum_range_succ' (fun j=>polyTerm (n+1) j) (n+1)]
    rw [Finset.sum_range_succ (fun i=>polyTerm (n+1) (i+1)) (n+1)]
    rw [Finset.sum_range_succ (fun i=>polyTerm n i) (n+1)]
    have a:polyTerm (n+1) (n+1+1)=0 := by simp [polyTerm,show ¬2*(n+1+1)≤n+1 by omega]
    have b:polyTerm n (n+1)=0 := by simp [polyTerm,show ¬2*(n+1)≤n by omega]
    rw [a,b,termZero]
    ring

noncomputable def term (n j:ℕ):ℝ :=
  if 2*j≤n then ((n-j).choose j:ℝ)*base (n-2*j)/base n else 0
lemma pSum (n:ℕ): p n/base n=∑' j:ℕ,(-1:ℝ)^j*term n j := by
  rw [tsum_eq_sum (s:=range (n+1)) (fun j hj=>by
    have h : ¬2*j≤n := by simp at hj;omega
    simp [term,h])]
  unfold p; rw [expansion,map_sum,Finset.sum_div]
  apply sum_congr rfl
  intro j _
  by_cases h:2*j≤n <;> simp [polyTerm,term,h,moment_pow]; ring
end Burns

open Finset
namespace Burns
noncomputable def bCoef (n k:ℕ) : ℝ :=
  if 2*k≤n then (n.factorial:ℝ)/((k.factorial:ℝ)*((n-2*k).factorial:ℝ)) else 0
lemma coefZero (n:ℕ) : bCoef n 0=1 := by simp [bCoef,Nat.factorial_ne_zero]
lemma coef_step (n k : ℕ) :
    bCoef (n+2) (k+1)=bCoef (n+1) (k+1)+2*((n:ℝ)+1)*bCoef n k := by
  by_cases h:2*k≤n
  · obtain ⟨a,rfl⟩:=Nat.exists_eq_add_of_le h
    cases a with
    | zero =>
      simp only [Nat.add_zero,bCoef,if_pos le_rfl,if_pos (by omega : 2*(k+1)≤2*k+2),
        if_neg (by omega : ¬2*(k+1)≤2*k+1),Nat.sub_self,show 2*k+2-2*(k+1)=0 by omega]
      rw [Nat.factorial_succ (2*k+1),Nat.factorial_succ (2*k),Nat.factorial_succ k]
      push_cast; simp only [Nat.factorial_zero,Nat.cast_one,mul_one,zero_add]
      field_simp;ring
    | succ a =>
      have e2:2*k+(a+1)+2-2*(k+1)=a+1 := by omega
      have e1:2*k+(a+1)+1-2*(k+1)=a := by omega
      have e0:2*k+(a+1)-2*k=a+1 := by omega
      simp only [bCoef,if_pos (by omega : 2*(k+1)≤2*k+(a+1)+2),
        if_pos (by omega : 2*(k+1)≤2*k+(a+1)+1),if_pos (by omega : 2*k≤2*k+(a+1)),e2,e1,e0]
      rw [Nat.factorial_succ (2*k+(a+1)+1),Nat.factorial_succ (2*k+(a+1)),Nat.factorial_succ k,Nat.factorial_succ a]
      push_cast
      field_simp;ring
  · simp [bCoef,if_neg h,if_neg (by omega : ¬2*(k+1)≤n+1),if_neg (by omega : ¬2*(k+1)≤n+2)]
lemma base_sum (n:ℕ) : base n=∑ k∈range (n+1),bCoef n k := by
  induction n using Nat.twoStepInduction with
  | zero => simp [base,coefZero]
  | one => norm_num [base,bCoef,sum_range_succ]
  | more n hi hj =>
    rw [base,hj,hi]
    rw [sum_range_succ' (fun k=>bCoef (n+2) k) (n+2),sum_range_succ' (fun k=>bCoef (n+1) k) (n+1)]
    simp only [coef_step,sum_add_distrib,←mul_sum,coefZero]
    rw [sum_range_succ (fun k=>bCoef (n+1) (k+1)) (n+1),sum_range_succ (fun k=>bCoef n k) (n+1)]
    simp [bCoef,show ¬2*(n+1+1)≤n+1 by omega,show ¬2*(n+1)≤n by omega]
    ring
end Burns

open Filter Topology Finset
namespace Burns
noncomputable def prob (t : ℝ) (j:ℕ) := Real.exp (-t)*t^j/(j.factorial:ℝ)
lemma expSeries (x:ℝ) : HasSum (fun j:ℕ=>x^j/(j.factorial:ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ];exact NormedSpace.expSeries_div_hasSum_exp x
lemma prob_sum (t:ℝ) : HasSum (prob t) 1 := by
  have h:=(expSeries t).mul_left (Real.exp (-t))
  rw [←Real.exp_add,neg_add_cancel,Real.exp_zero] at h
  exact h.congr_fun (fun j=>by unfold prob;ring)
lemma prob_nonneg {t:ℝ} (ht:0≤t) (j:ℕ) : 0≤prob t j := by unfold prob;positivity
lemma prob_succ (t:ℝ) (j:ℕ) : (((j:ℝ)+1)*prob t (j+1))=t*prob t j := by
  unfold prob;rw [Nat.factorial_succ,pow_succ];push_cast;field_simp
lemma prob_first (t:ℝ) : HasSum (fun j:ℕ=>(j:ℝ)*prob t j) t := by
  rw [←hasSum_nat_add_iff' 1]
  simp only [Nat.cast_add,Nat.cast_one,prob_succ,sum_range_one,Nat.cast_zero,zero_mul,sub_zero]
  simpa using (prob_sum t).mul_left t
lemma prob_second (t:ℝ) : HasSum (fun j:ℕ=>((j:ℝ)-1)*(j:ℝ)*prob t j) (t^2) := by
  rw [←hasSum_nat_add_iff' 1]
  simp only [Nat.cast_add,Nat.cast_one,add_sub_cancel_right,sum_range_one,Nat.cast_zero,mul_zero,zero_mul,sub_zero,mul_assoc,prob_succ]
  convert (prob_first t).mul_left t using 1 <;> first | ext j;ring | ring
lemma prob_variance (t:ℝ) : HasSum (fun j:ℕ=>((j:ℝ)-t)^2*prob t j) t := by
  have h:=((prob_second t).add ((prob_first t).mul_left (1-2*t))).add ((prob_sum t).mul_left (t^2))
  convert! h using 1 <;> first | ext j;ring | ring

lemma signed_sum (t:ℝ) : HasSum (fun j:ℕ=>(-1:ℝ)^j*prob t j) (Real.exp (-2*t)) := by
  have h:=(expSeries (-t)).mul_left (Real.exp (-t))
  rw [←Real.exp_add,show -t + -t= -2*t by ring] at h
  refine h.congr_fun (fun j=>?_);unfold prob
  rw [show -t=(-1:ℝ)*t by ring,mul_pow];ring

lemma parity_mass (t:ℝ) (p:ℕ) (hp:p≤1) :
  ∑' d:ℕ,prob t (2*d+p)=(1+(-1:ℝ)^p*Real.exp (-2*t))/2 := by
  have even := (prob_sum t).summable.comp_injective (show Function.Injective (fun d:ℕ=>2*d) by intro a b h;dsimp at h;omega)
  have odd := (prob_sum t).summable.comp_injective (show Function.Injective (fun d:ℕ=>2*d+1) by intro a b h;dsimp at h;omega)
  have e1:=tsum_even_add_odd even odd
  rw [(prob_sum t).tsum_eq] at e1
  let alt:= fun j:ℕ=>(-1:ℝ)^j*prob t j
  have ev : (fun d:ℕ=>alt (2*d))=fun d:ℕ=>prob t (2*d) := by
    ext d;simp [alt,pow_mul]
  have od : (fun d:ℕ=>alt (2*d+1))=fun d:ℕ=> -prob t (2*d+1) := by
    ext d;simp [alt,pow_succ,pow_mul]
  have e2:=tsum_even_add_odd (f:=alt) (ev ▸ even) (od ▸ odd.neg)
  rw [ev,od,tsum_neg,(signed_sum t).tsum_eq] at e2
  interval_cases p <;> simp only [pow_zero,pow_one,one_mul,neg_one_mul,Nat.add_zero] <;> linarith
end Burns

open Filter Topology
namespace Burns
noncomputable def W (m k:ℕ) : ℝ := (m.descFactorial k:ℝ)/(m:ℝ)^k
lemma W_zero (m:ℕ) : W m 0=1 := by simp [W]
lemma W_succ (m k : ℕ) : W m (k+1)=((m-k:ℕ):ℝ)/(m:ℝ)*W m k := by
  simp [W,Nat.descFactorial_succ,pow_succ];ring
lemma W_nonnegative (m k:ℕ) : 0≤W m k := by unfold W; positivity
lemma W_le (m k:ℕ) (hm:0< m) : W m k≤1 := by
  induction k with
  | zero => rw [W_zero]
  | succ k ih =>
    rw [W_succ]
    apply mul_le_one₀ _ (W_nonnegative ..) ih
    apply (div_le_one (by positivity)).mpr;exact_mod_cast Nat.sub_le m k
lemma W_pos {m k:ℕ} (hm:0< m) (hk:k≤ m) : 0<W m k := by
  have h : m.descFactorial k≠0 := fun e=> (Nat.not_lt.mpr hk) (Nat.descFactorial_eq_zero_iff_lt.mp e)
  unfold W;positivity

lemma logstep {m k d:ℕ} (hk:k≤d) (hd:d< m) :
    -(k:ℝ)/((m:ℝ)-d) ≤ Real.log (((m-k:ℕ):ℝ)/(m:ℝ)) ∧
    Real.log (((m-k:ℕ):ℝ)/(m:ℝ)) ≤ -(k:ℝ)/m := by
  have hm:0<(m:ℝ):=by exact_mod_cast (by omega : 0< m)
  have kd : (k:ℝ)≤d := by exact_mod_cast hk
  have dm : (d:ℝ)< m := by exact_mod_cast hd
  have km : (k:ℝ)< m :=by linarith
  rw [Nat.cast_sub (by omega)]
  have pos:0<((m:ℝ)-k)/m:=by positivity
  have a:=Real.one_sub_inv_le_log_of_pos pos
  have b:=Real.log_le_sub_one_of_pos pos
  have eq1 : 1-(((m:ℝ)-k)/m)⁻¹= -(k:ℝ)/(m-k) := by rw [inv_div];field_simp [(sub_pos.mpr km).ne'];ring
  have eq2 : ((m:ℝ)-k)/m-1= -(k:ℝ)/m := by field_simp;ring
  rw [eq1] at a;rw [eq2] at b
  refine ⟨le_trans ?_ a,b⟩
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_nonneg (Nat.cast_nonneg k : (0:ℝ)≤k) (sub_nonneg.mpr kd)]

lemma logbounds (m d:ℕ) (hd:d< m) : ∀ k:ℕ,k≤d →
    -((k:ℝ)*(k-1))/(2*(m-d)) ≤ Real.log (W m k) ∧
    Real.log (W m k) ≤ -((k:ℝ)*(k-1))/(2*m) := by
  intro k
  have hm:0<(m:ℝ):=by exact_mod_cast (by omega : 0< m)
  have dm:(d:ℝ)< m:=by exact_mod_cast hd
  induction k with
  | zero => simp [W_zero]
  | succ k ih =>
    intro hk
    obtain ⟨lb,ub⟩:=ih (by omega)
    have kl : k≤d := by omega
    obtain ⟨ll,uu⟩:=logstep kl hd
    have dk:0 < m-k := by omega
    rw [W_succ,Real.log_mul (by positivity : (((m-k:ℕ):ℝ)/(m:ℝ))≠0) (W_pos (by omega) (by omega)).ne']
    push_cast
    constructor
    · calc
        _ = -(k:ℝ)/((m:ℝ)-d) + -((k:ℝ)*(k-1))/(2*(m-d)) := by field_simp [(sub_pos.mpr dm).ne'];ring
        _ ≤ _ := add_le_add ll lb
    · calc
        _ ≤ _ := add_le_add uu ub
        _ = _ := by field_simp;ring
end Burns

open Filter Topology
namespace Burns
noncomputable def t (m:ℕ) := Real.sqrt m
noncomputable def mid (m:ℕ) := ⌊t m/2⌋₊
lemma tinfty : Tendsto t atTop atTop := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
lemma t_pos {m:ℕ} (hm:0 < m) : 0<t m := by unfold t;positivity
lemma t_sq (m:ℕ) : (t m)^2=(m:ℝ) := Real.sq_sqrt (by positivity)
lemma floorBounds (m:ℕ) : (mid m:ℝ)≤t m/2 ∧ t m/2<(mid m:ℝ)+1 :=
  ⟨Nat.floor_le (by unfold t;positivity),Nat.lt_floor_add_one _⟩
lemma mid_limit : Tendsto (fun m=>(mid m:ℝ)/t m) atTop (𝓝 (1/2:ℝ)) := by
  have invT : Tendsto (fun m=>(1:ℝ)/t m) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tinfty
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (show Tendsto (fun m=>1/2-1/t m) atTop (𝓝 (1/2:ℝ)) by simpa using tendsto_const_nhds.sub invT) tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have h:=floorBounds m;have p:=t_pos hm;rw [le_div_iff₀ p];field_simp [p.ne']; nlinarith
  · filter_upwards [eventually_ge_atTop 1] with m hm
    rw [div_le_iff₀ (t_pos hm)];linarith [(floorBounds m).1]
lemma mid_small : Tendsto (fun m=>(mid m:ℝ)/(m:ℝ)) atTop (𝓝 0) := by
  have u:=mid_limit.div_atTop tinfty
  apply u.congr'
  filter_upwards [eventually_ge_atTop 1] with m hm
  change ((mid m:ℝ)/t m)/t m=(mid m:ℝ)/m
  rw [div_div,←sq,t_sq]
lemma mid_lt : ∀ᶠ m in atTop,mid m < m := by
  filter_upwards [eventually_ge_atTop 1,mid_small.eventually_lt_const (by norm_num : (0:ℝ)<1)] with m hm e
  have q:0<(m:ℝ):=by positivity
  have h:= (div_lt_one q).mp e
  exact_mod_cast h
lemma damp_limit : Tendsto (fun m=>W m (mid m)) atTop (𝓝 (Real.exp (-(1/8:ℝ)))) := by
  have invT : Tendsto (fun m=>(1:ℝ)/t m) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tinfty
  have A : Tendsto (fun m=> -(mid m:ℝ)/t m*((mid m:ℝ)/t m-1/t m)/2) atTop (𝓝 (-(1/8:ℝ))) := by
    convert! ((mid_limit.neg.mul (mid_limit.sub invT)).div_const 2) using 1
    · ext m;ring
    · norm_num
  have B := A.div (tendsto_const_nhds.sub mid_small) (show (1:ℝ)-0≠0 by norm_num)
  simp only [sub_zero,div_one] at B
  have squeeze: Tendsto (fun m=>Real.log (W m (mid m))) atTop (𝓝 (-(1/8:ℝ))) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' B A
    all_goals filter_upwards [eventually_ge_atTop 1,mid_lt] with m hm hd
    · have h:=(logbounds m (mid m) hd (mid m) le_rfl).1
      refine le_trans ?_ h
      apply le_of_eq
      change (-(mid m:ℝ)/t m*((mid m:ℝ)/t m-1/t m)/2)/(1-(mid m:ℝ)/m)=_
      have pos:=t_pos hm; have s:=t_sq m
      have e:(mid m:ℝ)< m:=by exact_mod_cast hd
      have mn:0<(m:ℝ):=by positivity
      field_simp [(sub_pos.mpr e).ne',show 1-(mid m:ℝ)/m≠0 by
        have := (div_lt_one mn).2 e; linarith,pos.ne'];rw [s];ring
    · have h:=(logbounds m (mid m) hd (mid m) le_rfl).2
      apply le_trans h (le_of_eq ?_);rw [←t_sq m];ring
  apply (Real.continuous_exp.continuousAt.tendsto.comp squeeze).congr'
  filter_upwards [eventually_ge_atTop 1,mid_lt] with m hm he
  exact Real.exp_log (W_pos hm he.le)
end Burns

open Filter Topology Finset
namespace Burns

lemma rawTerm (m p d:ℕ) (hm:0 < m) (hp:p≤1) (hd:d≤ m) :
  bCoef (2*m+p) (m-d)/rawNorm m p=
    prob (Real.sqrt m) (2*d+p)*W m d := by
  have h1 : 2*(m-d)≤2*m+p := by omega
  have h2 : 2*m+p-2*(m-d)=2*d+p := by omega
  have f:=Nat.factorial_mul_descFactorial hd
  have freal : ((m-d).factorial:ℝ)*(m.descFactorial d:ℝ)=(m.factorial:ℝ):=by exact_mod_cast f
  have xm:0<(m:ℝ):=by positivity
  have tpos:0<Real.sqrt m := by positivity
  have rn:= Real.sq_sqrt xm.le
  simp only [bCoef,if_pos h1,h2,rawNorm,prob,W,Real.exp_neg,pow_add,pow_mul,rn]
  field_simp
  rw [←freal]

lemma raw_sum (m p:ℕ) (hm:0 < m) (hp:p≤1) : base (2*m+p)/rawNorm m p=
  ∑' d:ℕ,prob (Real.sqrt m) (2*d+p)*W m d := by
  rw [tsum_eq_sum (s:=range (m+1)) (fun d hd=>by
    have h:m<d:=by simp at hd;omega
    simp [W,Nat.descFactorial_of_lt h])]
  have sub:range (m+1) ⊆ range (2*m+p+1) := by apply Finset.range_mono; omega
  have cut : base (2*m+p)=∑ k∈range (m+1),bCoef (2*m+p) k := by
    rw [base_sum]
    apply (sum_subset sub ?_).symm
    intro i _ hi
    have h:¬2*i≤2*m+p := by simp at hi;omega
    simp [bCoef,h]
  rw [cut,←sum_range_reflect (fun k=>bCoef (2*m+p) k) (m+1),sum_div]
  apply sum_congr rfl
  intro i hi
  simp only [Nat.add_one_sub_one]
  apply rawTerm m p i hm hp (by simpa using hi)
end Burns

namespace Burns

lemma increment (m k:ℕ) (hm:0 < m) :
    (m:ℝ)*|W m (k+1)-W m k|≤k := by
  have mp:0<(m:ℝ):=by positivity
  have ht:=W_le m k hm
  have hp:=W_nonnegative m k
  have a : (((m-k:ℕ):ℝ)/(m:ℝ))≤1 := by apply (div_le_one mp).mpr;exact_mod_cast Nat.sub_le m k
  rw [W_succ,abs_of_nonpos (by nlinarith [mul_nonneg (sub_nonneg.mpr a) hp])]
  by_cases hk:k≤ m
  · rw [Nat.cast_sub hk];field_simp [mp.ne'];nlinarith [mul_nonneg (Nat.cast_nonneg k: (0:ℝ)≤k) (sub_nonneg.mpr ht)]
  · rw [Nat.sub_eq_zero_of_le (by omega)];simp
    exact (mul_le_of_le_one_right mp.le ht).trans (by exact_mod_cast (by omega : m≤k))
lemma distanceW (m k l:ℕ) (hm:0 < m) :
  (m:ℝ)*|W m k-W m l|≤|(k:ℝ)-l| *((k:ℝ)+l) := by
  have forward (a s:ℕ) : (m:ℝ)*|W m (a+s)-W m a|≤(s:ℝ)*(2*a+s) := by
    induction s with
    | zero => simp
    | succ s ih =>
      have t:=abs_sub_le (W m (a+s+1)) (W m (a+s)) (W m a)
      have u:=mul_le_mul_of_nonneg_left t (Nat.cast_nonneg m : (0:ℝ)≤ m)
      rw [mul_add] at u
      have b:=increment m (a+s) hm
      push_cast at *
      simp only [Nat.add_assoc] at u b
      nlinarith
  rcases le_total l k with le|le
  · obtain ⟨s,rfl⟩:=Nat.exists_eq_add_of_le le
    rw [Nat.cast_add,add_sub_cancel_left,show |(s:ℝ)|=(s:ℝ) from abs_of_nonneg (Nat.cast_nonneg s)]
    convert forward l s using 1;ring
  · obtain ⟨s,rfl⟩:=Nat.exists_eq_add_of_le le
    rw [abs_sub_comm (W m k),abs_sub_comm (k:ℝ),Nat.cast_add,add_sub_cancel_left,show |(s:ℝ)|=(s:ℝ) from abs_of_nonneg (Nat.cast_nonneg s)]
    convert forward k s using 1;ring
end Burns

open Filter Topology
namespace Burns
noncomputable def major (s x:ℝ) :=
  ((1+(2*s+3)/(2*Real.sqrt s))*(x-s)^2 + (2*s+3)*Real.sqrt s/2+6*s)/(4*s^2)
noncomputable def margin (s:ℝ) := (7*s+(2*s+3)*Real.sqrt s)/(4*s^2)
lemma major_nonneg (s x:ℝ) (h:0≤ s) : 0≤ major s x := by unfold major;positivity
lemma major_sum (s:ℝ) (hs:0< s) : HasSum (fun j:ℕ=>prob s j*major s j) (margin s) := by
  have a:=((prob_variance s).mul_left (1+(2*s+3)/(2*Real.sqrt s))).add
    ((prob_sum s).mul_left ((2*s+3)*Real.sqrt s/2+6*s))
  have b:=a.div_const (4*s^2)
  convert! b using 1
  · ext j;unfold major;ring
  · unfold margin;field_simp [Real.sqrt_pos_of_pos hs |>.ne'];linear_combination (2*s+3)*(Real.sq_sqrt hs.le)

lemma point_error {m p:ℕ} (hm:0 < m) (hp:p≤1) (d:ℕ) :
  |W m d-W m (mid m)| ≤ major (t m) (2*d+p) := by
  let s:=t m
  let l:=mid m
  let j:ℝ:=2*(d:ℝ)+p
  let A:=|j-s|
  have sp:0< s:=t_pos hm
  have u:0<Real.sqrt s:=Real.sqrt_pos_of_pos sp
  have um : (Real.sqrt s)^2=s := Real.sq_sqrt sp.le
  have ts : s^2=(m:ℝ) := t_sq m
  have L : (l:ℝ)≤ s/2 ∧ s/2<(l:ℝ)+1:=floorBounds m
  have P:(p:ℝ)≤1:=by exact_mod_cast hp
  have hj1:j-s≤A:=le_abs_self _
  have hj2:-(j-s)≤A:=neg_le_abs _
  have key:|(d:ℝ)-l| ≤ (A+3)/2 := by rw [abs_le];dsimp [j] at hj1 hj2;constructor <;> linarith
  have key2:(d:ℝ)+l≤(A+2*s)/2 := by dsimp [j] at hj1;linarith
  have non:0≤A:=abs_nonneg _
  have prod:=mul_le_mul key key2 (by positivity) (by positivity)
  have bound:=le_trans (distanceW m d l hm) prod
  have A2 : A^2=(j-s)^2:=sq_abs _
  have Aup : A≤A^2/(2*Real.sqrt s)+Real.sqrt s/2 := by
    rw [←sub_le_iff_le_add,le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (A-Real.sqrt s)]
  change |W m d-W m l| ≤ major s j
  unfold major; rw [le_div_iff₀ (by positivity)]
  have inc:=mul_le_mul_of_nonneg_left Aup (show 0≤2*s+3 by positivity)
  rw [←ts] at bound
  calc
    _ ≤ (A+3)*(A+2*s) := by nlinarith [bound]
    _ ≤ (1+(2*s+3)/(2*Real.sqrt s))*A^2 + (2*s+3)*Real.sqrt s/2+6*s := by
      linear_combination inc
    _ = _ := by rw [A2]

lemma margin_lim : Tendsto (fun m=>margin (t m)) atTop (𝓝 0) := by
  have it:Tendsto (fun m=>(1:ℝ)/t m) atTop (𝓝 0):=tendsto_const_nhds.div_atTop tinfty
  have iu:Tendsto (fun m=>(1:ℝ)/Real.sqrt (t m)) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tinfty)
  have lim:=((it.const_mul 7).add ((iu.const_mul 2).add ((it.mul iu).const_mul 3))).div_const 4
  norm_num at lim
  apply lim.congr'
  filter_upwards [eventually_ge_atTop 1] with m hm
  have sp:=t_pos hm;have up:=Real.sqrt_pos_of_pos sp
  unfold margin
  field_simp [up.ne',sp.ne']
  linear_combination -(2*t m+3)*(Real.sq_sqrt sp.le)
end Burns

open Filter Topology
namespace Burns

lemma approximation (m p:ℕ) (hm:0 < m) (hp:p≤1) :
    |base (2*m+p)/rawNorm m p-(∑' d:ℕ,prob (t m) (2*d+p))*W m (mid m)|≤ margin (t m) := by
  let s:=t m
  let z:=W m (mid m)
  let J:=fun d:ℕ=>2*d+p
  have pos:0<s:=t_pos hm
  have inj:Function.Injective J:=by intro a b e;dsimp [J] at e;omega
  let f:=fun d=>prob s (J d)*W m d
  let g:=fun d=>prob s (J d)*z
  let B:=fun j:ℕ=>prob s j*major s j
  have Apos (j):0≤prob s j := prob_nonneg pos.le j
  have bpos (j):0≤B j := mul_nonneg (Apos j) (major_nonneg s j pos.le)
  have hP:Summable (fun d=>prob s (J d)) := (prob_sum s).summable.comp_injective inj
  have hf:Summable f := hP.of_nonneg_of_le (fun d=>mul_nonneg (Apos _) (W_nonnegative ..))
    (fun d=> mul_le_of_le_one_right (Apos _) (W_le m d hm))
  have hg:Summable g:=hP.mul_right z
  have hB:Summable B:=(major_sum s pos).summable
  have e (d) : ‖f d-g d‖ ≤ B (J d) := by
    change ‖prob s (J d)*W m d-prob s (J d)*z‖≤prob s (J d)*major s (J d)
    rw [←mul_sub,Real.norm_eq_abs,abs_mul,abs_of_nonneg (Apos _)]
    apply mul_le_mul_of_nonneg_left _ (Apos _)
    simpa [J,z,s] using point_error hm hp d
  rw [raw_sum m p hm hp]
  change |(∑' d,f d)-(∑' d,prob s (J d))*z|≤ margin s
  rw [←hP.tsum_mul_right z]
  change |(∑' d,f d)-(∑' d,g d)| ≤ margin s
  rw [←hf.tsum_sub hg,←Real.norm_eq_abs]
  calc
    _ ≤ ∑' d,‖f d-g d‖ := norm_tsum_le_tsum_norm (hf.sub hg).norm
    _ ≤ ∑' j,B j := Summable.tsum_le_tsum_of_inj J inj (fun j _=>bpos j) e (hf.sub hg).norm hB
    _ = _ := (major_sum s pos).tsum_eq

theorem parity_asymptotic (p:ℕ) (hp:p≤1) : Tendsto (fun m=>base (2*m+p)/rawNorm m p) atTop
    (𝓝 (Real.exp (-(1/8:ℝ))/2)) := by
  have E : Tendsto (fun m=>Real.exp (-2*t m)) atTop (𝓝 0) := by
    apply Real.tendsto_exp_atBot.comp
    exact (tendsto_const_mul_atBot_of_neg (by norm_num : (-2:ℝ)<0)).2 tinfty
  have parity : Tendsto (fun m=>∑' d:ℕ,prob (t m) (2*d+p)) atTop (𝓝 (1/2:ℝ)) := by
    simp_rw [parity_mass _ p hp]
    simpa using ((tendsto_const_nhds (x:=(1:ℝ)) (f:=atTop (α:=ℕ))).add (E.const_mul ((-1:ℝ)^p))).div_const 2
  have zero : Tendsto (fun m=>base (2*m+p)/rawNorm m p-(∑' d:ℕ,prob (t m) (2*d+p))*W m (mid m)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' ?_ margin_lim
    filter_upwards [eventually_ge_atTop 1] with m hm
    exact approximation m p hm hp
  convert! zero.add (parity.mul damp_limit) using 1
  · ext m; ring
  · ring
end Burns

open Filter Topology
namespace Burns
lemma stepTerm (n j:ℕ) : term (n+2) (j+1)=
    ((n+1-j:ℕ):ℝ)*base n/(((j:ℝ)+1)*base (n+2))*term n j := by
  by_cases h:2*j≤n
  · have a : n+2-(j+1)=(n-j)+1 := by omega
    have b:n+2-2*(j+1)=n-2*j := by omega
    have c:n+1-j=(n-j)+1 := by omega
    simp only [term,if_pos h,if_pos (by omega : 2*(j+1)≤n+2),a,b,c]
    have eq:=Nat.add_one_mul_choose_eq (n-j) j
    have er: (((n-j+1:ℕ):ℝ))*((n-j).choose j:ℝ)=(((n-j)+1).choose (j+1):ℝ)*(j+1) := by exact_mod_cast eq
    field_simp [ne_of_gt (base_pos n),ne_of_gt (base_pos (n+2))]
    linear_combination (base (n-2*j))* (-er)
  · simp [term,h,show ¬2*(j+1)≤n+2 by omega]
lemma term0 (n:ℕ) : term n 0=1 := by simp [term,(base_pos n).ne']
lemma nonnegTerm (n j:ℕ) : 0≤term n j := by
  unfold term;split_ifs <;> first | exact le_rfl | exact div_nonneg (mul_nonneg (by positivity) (base_pos _).le) (base_pos _).le
noncomputable def dom (j:ℕ) := (1/2:ℝ)^j/(j.factorial:ℝ)
lemma dom_succ (j:ℕ) : dom (j+1)=(1/(2*((j:ℝ)+1)))*dom j := by
  unfold dom;rw [pow_succ,Nat.factorial_succ];push_cast;field_simp
lemma dominate (n j:ℕ) : term n j≤dom j := by
  induction j generalizing n with
  | zero => simp [term0,dom]
  | succ j ih =>
    rcases n with _|n
    · simp [term,dom];positivity
    rcases n with _|n
    · simp [term,dom,show ¬2*(j+1)≤1 by omega];positivity
    rw [stepTerm,dom_succ]
    apply mul_le_mul _ (ih n) (nonnegTerm ..) (by positivity)
    have b:=base_pos (n+2)
    have bj:=base_pos n
    have c : ((n+1-j:ℕ):ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast Nat.sub_le (n+1) j
    have z : 2*((n:ℝ)+1)*base n ≤ base (n+2) := by rw [base];linarith [base_pos (n+1)]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr c) bj.le) (show 0≤(j:ℝ)+1 by positivity),
      mul_nonneg (sub_nonneg.mpr z) (show 0≤(j:ℝ)+1 by positivity)]

lemma term_limit (prev:Tendsto (fun n=>base n/base (n+1)) atTop (𝓝 0)) (j:ℕ) :
    Tendsto (fun n=>term n j) atTop (𝓝 (dom j)) := by
  induction j with
  | zero => simp [term0,dom]
  | succ j ih =>
    apply (tendsto_add_atTop_iff_nat 2).1
    have e : Tendsto (fun n:ℕ=>1-base (n+1)/base (n+2)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub ((tendsto_add_atTop_iff_nat 1).2 prev)
    have frac : Tendsto (fun n:ℕ=>1-(j:ℝ)/((n:ℝ)+1)) atTop (𝓝 1) := by
      have t:Tendsto (fun n:ℕ=>(n:ℝ)+1) atTop atTop:=atTop.tendsto_atTop_add_const_right 1 tendsto_natCast_atTop_atTop
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop t : Tendsto (fun n:ℕ=>(j:ℝ)/((n:ℝ)+1)) atTop (𝓝 0))
    rw [dom_succ]
    have lim:=((frac.mul e).div_const (2*((j:ℝ)+1))).mul ih
    simp only [one_mul] at lim
    apply lim.congr'
    filter_upwards [eventually_ge_atTop j] with n hn
    rw [stepTerm,Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one]
    have b2:=base_pos (n+2)
    have eq:base (n+2)=base (n+1)+2*((n:ℝ)+1)*base n := rfl
    field_simp
    linear_combination ((n:ℝ)+1-j)*term n j*eq

lemma p_limit (prev:Tendsto (fun n=>base n/base (n+1)) atTop (𝓝 0)) :
    Tendsto (fun n=>p n/base n) atTop (𝓝 (Real.exp (-(1/2:ℝ)))) := by
  have h: Tendsto (fun n=>∑' j:ℕ,(-1:ℝ)^j*term n j) atTop (𝓝 (∑' j:ℕ,(-1:ℝ)^j*dom j)) := by
    apply tendsto_tsum_of_dominated_convergence (expSeries (1/2:ℝ)).summable
    · intro j; exact tendsto_const_nhds.mul (term_limit prev j)
    · exact Filter.Eventually.of_forall (fun n j=>by
        rw [Real.norm_eq_abs,abs_mul,abs_pow];simp only [abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg (nonnegTerm n j)]
        exact dominate n j)
  have eq : (∑' j:ℕ,(-1:ℝ)^j*dom j) = Real.exp (-(1/2:ℝ)) := by
    rw [←(expSeries (-(1/2:ℝ))).tsum_eq]
    apply tsum_congr;intro j;unfold dom;rw [show -(1/2:ℝ)=(-1)*(1/2) by ring,mul_pow];ring
  simpa only [←pSum,eq] using h

lemma diagrams_limit (prev:Tendsto (fun n=>base n/base (n+1)) atTop (𝓝 0)) :
    Tendsto (fun n=>diagrams n/base n) atTop (𝓝 (Real.exp (-(1/2:ℝ)))) := by
  apply (tendsto_add_atTop_iff_nat 1).1
  have a:=p_limit prev
  have e:=((tendsto_add_atTop_iff_nat 1).2 a).sub (a.mul prev)
  simp only [mul_zero,sub_zero] at e
  apply e.congr
  intro n;rw [diffDiagrams]
  field_simp [(base_pos n).ne',(base_pos (n+1)).ne']
end Burns

namespace Burns
open Filter Topology

/-- Absolute comparison for unrestricted symmetric matchings. -/
noncomputable def stirlingProfile (n : ℕ) : ℝ :=
  (2:ℝ)^(-(1/2:ℝ)) * Real.exp (-(1/8:ℝ)) *
  (2*(n:ℝ)/Real.exp 1)^((n:ℝ)/2) * Real.exp (Real.sqrt ((n:ℝ)/2))

lemma profile_pos (n : ℕ) (hn : 0 < n) : 0 < stirlingProfile n := by
  unfold stirlingProfile
  positivity

lemma rawNorm_odd (m : ℕ) (hm : 0 < m) :
    rawNorm m 1 / rawNorm m 0 = (2*(m:ℝ)+1)/Real.sqrt m := by
  have h : Real.sqrt (m:ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hm)).ne'
  rw [rawNorm,rawNorm,Nat.factorial_succ]
  push_cast
  simp only [pow_zero, pow_one, div_one, Nat.add_zero]
  field_simp

lemma parity_limit {f : ℕ → ℝ} {c : ℝ}
    (he : Tendsto (fun m => f (2*m)) atTop (𝓝 c))
    (ho : Tendsto (fun m => f (2*m+1)) atTop (𝓝 c)) : Tendsto f atTop (𝓝 c) := by
  rw [Metric.tendsto_atTop] at *
  intro ε hε
  obtain ⟨a,ha⟩ := he ε hε
  obtain ⟨b,hb⟩ := ho ε hε
  refine ⟨2*max a b, fun n hn => ?_⟩
  have hmaxa := le_max_left a b
  have hmaxb := le_max_right a b
  rcases show n = 2*(n/2) ∨ n = 2*(n/2)+1 by omega with h | h
  · simpa only [←h] using ha (n/2) (by omega)
  · simpa only [←h] using hb (n/2) (by omega)

lemma double_factorial_limit :
    Tendsto (fun m : ℕ => ((2*m).factorial:ℝ)/m.factorial /
      (Real.sqrt 2 * (4*(m:ℝ)/Real.exp 1)^m)) atTop (𝓝 1) := by
  have s := Stirling.tendsto_stirlingSeq_sqrt_pi
  have h := (s.comp (tendsto_id.const_mul_atTop' (show 0 < (2:ℕ) by decide))).div s
    (show Real.sqrt Real.pi ≠ 0 by positivity)
  rw [div_self (show Real.sqrt Real.pi ≠ 0 by positivity)] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  have mp : 0 < (m:ℝ) := by exact_mod_cast hm
  change Stirling.stirlingSeq (2*m)/Stirling.stirlingSeq m = _
  unfold Stirling.stirlingSeq
  push_cast
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2) (2*(m:ℝ)), pow_mul,
    show (2*(m:ℝ)/Real.exp 1)^2 = (m/Real.exp 1)*(4*m/Real.exp 1) by ring, mul_pow]
  have h1 : Real.sqrt (2*(m:ℝ)) ≠ 0 := by positivity
  have h2 : m.factorial ≠ 0 := Nat.factorial_ne_zero _
  have h3 : ((m:ℝ)/Real.exp 1)^m ≠ 0 := by positivity
  field_simp

lemma profile_even (m : ℕ) :
    stirlingProfile (2*m) = (1/Real.sqrt 2)*Real.exp (-(1/8:ℝ))*
      (4*(m:ℝ)/Real.exp 1)^m * Real.exp (Real.sqrt m) := by
  unfold stirlingProfile
  push_cast
  rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), ← Real.sqrt_eq_rpow,
    show 2*(m:ℝ)/2=m by ring, Real.rpow_natCast]
  ring_nf

lemma even_base_limit
    (h : Tendsto (fun m => base (2*m+0)/rawNorm m 0) atTop (𝓝 (Real.exp (-(1/8:ℝ))/2))) :
    Tendsto (fun m => base (2*m)/stirlingProfile (2*m)) atTop (𝓝 1) := by
  have cpos := Real.exp_pos (-(1/8:ℝ))
  have q := (h.mul double_factorial_limit).div_const (Real.exp (-(1/8:ℝ))/2)
  rw [mul_one,div_self (by positivity)] at q
  apply q.congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  rw [profile_even,rawNorm]
  simp only [Nat.add_zero,pow_zero,div_one]
  have mp : 0 < (m:ℝ) := by exact_mod_cast hm
  have hfac : (m.factorial:ℝ) ≠ 0 := by positivity
  have hfac2 : ((2*m).factorial:ℝ) ≠ 0 := by positivity
  have hs := Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)
  have he : Real.exp (Real.sqrt (m:ℝ)) ≠ 0 := by positivity
  have hd : (4*(m:ℝ)/Real.exp 1)^m ≠ 0 := by positivity
  field_simp
  ring_nf
  rw [hs]

lemma sqrt_half_increment :
    Tendsto (fun n : ℕ => Real.sqrt (((n:ℝ)+1)/2)-Real.sqrt ((n:ℝ)/2)) atTop (𝓝 0) := by
  have grow : Tendsto (fun n:ℕ => Real.sqrt ((n:ℝ)/2)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num))
  have grow' : Tendsto (fun n:ℕ => Real.sqrt (((n:ℝ)+1)/2) + Real.sqrt ((n:ℝ)/2)) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_left (Real.sqrt_nonneg _)) grow
  have h := tendsto_inv_atTop_zero.comp grow'
  have h' := h.const_mul (1/2:ℝ)
  rw [mul_zero] at h'
  apply h'.congr'
  filter_upwards with n
  have a := Real.sq_sqrt (show (0:ℝ) ≤ ((n:ℝ)+1)/2 by positivity)
  have b := Real.sq_sqrt (show (0:ℝ) ≤ (n:ℝ)/2 by positivity)
  have c : 0 < Real.sqrt (((n:ℝ)+1)/2)+Real.sqrt ((n:ℝ)/2) := by positivity
  change 1/2 * (Real.sqrt (((n:ℝ)+1)/2)+Real.sqrt ((n:ℝ)/2))⁻¹ = _
  field_simp
  nlinarith

lemma half_nat_power (x : ℝ) (hx : 0 ≤ x) (n:ℕ) :
    x^((n:ℝ)/2) = Real.sqrt (x^n) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast_mul hx]
  congr 1
  ring

lemma profile_step (n : ℕ) (hn : 0 < n) :
    stirlingProfile (n+1)/stirlingProfile n/Real.sqrt (2*((n:ℝ)+1)) =
    Real.sqrt ((1+1/(n:ℝ))^n)/Real.sqrt (Real.exp 1) *
      Real.exp (Real.sqrt (((n:ℝ)+1)/2)-Real.sqrt ((n:ℝ)/2)) := by
  let x := 2*(n:ℝ)/Real.exp 1
  let y := 2*((n:ℝ)+1)/Real.exp 1
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have xp : 0 < x := by dsimp [x];positivity
  have yp : 0 < y := by dsimp [y];positivity
  have quot : y/x = 1+1/(n:ℝ) := by dsimp [x,y];field_simp
  have hy : Real.sqrt y = Real.sqrt (2*((n:ℝ)+1))/Real.sqrt (Real.exp 1) :=
    Real.sqrt_div (by positivity) _
  have hratio : Real.sqrt ((1+1/(n:ℝ))^n) = Real.sqrt (y^n)/Real.sqrt (x^n) := by
    rw [←quot, div_pow, Real.sqrt_div (by positivity)]
  unfold stirlingProfile
  push_cast
  change _ * _ * y^(((n:ℝ)+1)/2) * _ / (_ * _ * x^((n:ℝ)/2) * _) / _ = _
  rw [show ((n:ℝ)+1)/2=(n:ℝ)/2+1/2 by ring,Real.rpow_add yp,
    ←Real.sqrt_eq_rpow,half_nat_power y yp.le,half_nat_power x xp.le,hratio,hy,Real.exp_sub]
  have d : Real.sqrt (x^n) ≠ 0 := by positivity
  have c : Real.sqrt (2*((n:ℝ)+1)) ≠ 0 := by positivity
  have k : (2:ℝ)^(-(1/2:ℝ)) ≠ 0 := by positivity
  field_simp

lemma profile_step_limit :
    Tendsto (fun n:ℕ => stirlingProfile (n+1)/stirlingProfile n/Real.sqrt (2*((n:ℝ)+1)))
      atTop (𝓝 1) := by
  have h := (Real.tendsto_one_add_div_pow_exp 1).sqrt
  have h' := (h.div_const (Real.sqrt (Real.exp 1))).mul (Real.continuous_exp.continuousAt.tendsto.comp sqrt_half_increment)
  rw [div_self (by positivity),Real.exp_zero,mul_one] at h'
  exact h'.congr' (by filter_upwards [eventually_gt_atTop 0] with n hn; exact (profile_step n hn).symm)

lemma raw_step_limit :
    Tendsto (fun m:ℕ => rawNorm m 1/rawNorm m 0/Real.sqrt (2*(2*(m:ℝ)+1))) atTop (𝓝 1) := by
  have z := tendsto_const_div_atTop_nhds_zero_nat (𝕜:=ℝ) (1/2)
  have h := (z.const_add 1).sqrt
  rw [add_zero,Real.sqrt_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  rw [rawNorm_odd m hm]
  have mp : 0 < (m:ℝ) := by exact_mod_cast hm
  have q : 1 + (1/2)/(m:ℝ) = ((2*(m:ℝ)+1)^2)/(m*(2*(2*m+1))) := by
    field_simp
  rw [q,Real.sqrt_div (sq_nonneg _),Real.sqrt_sq (by positivity),
    Real.sqrt_mul mp.le]
  ring

lemma raw_pos (m p : ℕ) (hm : 0 < m) : 0 < rawNorm m p := by
  have mp : 0 < (m:ℝ) := by exact_mod_cast hm
  unfold rawNorm
  positivity

set_option maxHeartbeats 600000 in
/-- The parity estimates recover the full absolute and consecutive-term estimates. -/
theorem scalar_limits
    (h : ∀ p : ℕ, p ≤ 1 → Tendsto (fun m => base (2*m+p)/rawNorm m p)
      atTop (𝓝 (Real.exp (-(1/8:ℝ))/2))) :
    Tendsto (fun n => base n/stirlingProfile n) atTop (𝓝 1) ∧
    Tendsto (fun n => base (n+1)/base n/Real.sqrt (2*((n:ℝ)+1))) atTop (𝓝 1) := by
  have ev := even_base_limit (h 0 (by decide))
  have hstep := ((h 1 (by decide)).div (h 0 (by decide)) (by positivity)).mul raw_step_limit
  rw [div_self (by positivity),mul_one] at hstep
  have pair : Tendsto (fun m:ℕ => base (2*m+1)/base (2*m)/Real.sqrt (2*(2*(m:ℝ)+1))) atTop (𝓝 1) := by
    apply hstep.congr'
    filter_upwards [eventually_gt_atTop 0] with m hm
    simp only [Pi.div_apply,Nat.add_zero]
    have b := (base_pos (2*m)).ne'
    have p := (raw_pos m 0 hm).ne'
    have q := (raw_pos m 1 hm).ne'
    field_simp
  have dbl : Tendsto (fun m:ℕ=>2*m) atTop atTop := tendsto_id.const_mul_atTop' (by decide)
  have x := (ev.mul pair).div (profile_step_limit.comp dbl) (by norm_num)
  rw [mul_one, div_one] at x
  have odd : Tendsto (fun m:ℕ => base (2*m+1)/stirlingProfile (2*m+1)) atTop (𝓝 1) := by
    apply x.congr'
    filter_upwards [eventually_gt_atTop 0] with m hm
    simp only [Pi.div_apply, Function.comp_apply]
    push_cast
    have b := (base_pos (2*m)).ne'
    have p := (profile_pos (2*m) (by omega)).ne'
    have q := (profile_pos (2*m+1) (by omega)).ne'
    have c : Real.sqrt (2*(2*(m:ℝ)+1)) ≠ 0 := by positivity
    field_simp
  have tot := parity_limit (f:=fun n=>base n/stirlingProfile n) ev odd
  refine ⟨tot, ?_⟩
  have s : Tendsto (fun n:ℕ=>n+1) atTop atTop := tendsto_add_atTop_nat 1
  have a := ((tot.comp s).div tot (by norm_num)).mul profile_step_limit
  rw [div_one,mul_one] at a
  apply a.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply,Pi.div_apply]
  have b := (base_pos n).ne'
  have p := (profile_pos n hn).ne'
  have q := (profile_pos (n+1) (by omega)).ne'
  field_simp

end Burns

namespace Burns
open Filter Topology
lemma smallPrev (ratio : Tendsto (fun n=>base (n+1)/base n/Real.sqrt (2*((n:ℝ)+1))) atTop (𝓝 1)) :
    Tendsto (fun n=>base n/base (n+1)) atTop (𝓝 0) := by
  have scale : Tendsto (fun n:ℕ=>Real.sqrt (2*((n:ℝ)+1))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Filter.Tendsto.const_mul_atTop (by norm_num : (0:ℝ)<2)
      (atTop.tendsto_atTop_add_const_right 1 tendsto_natCast_atTop_atTop))
  have q : Tendsto (fun n:ℕ=> (1:ℝ)/(base (n+1)/base n/Real.sqrt (2*((n:ℝ)+1)))) atTop (𝓝 1) := by
    have h:=(tendsto_const_nhds (x:=(1:ℝ)) (f:=atTop (α:=ℕ))).div ratio (by norm_num)
    rw [div_one] at h;exact h
  apply (q.div_atTop scale).congr
  intro n
  have e:=base_pos n; have g:=base_pos (n+1)
  have z : 0<Real.sqrt (2*((n:ℝ)+1)) := by positivity
  field_simp

lemma norm_relation (n:ℕ) : normDiagrams n=Real.exp (-(1/2:ℝ))*stirlingProfile n := by
  unfold normDiagrams stirlingProfile
  rw [show -(5/8:ℝ)= -(1/2:ℝ)+ -(1/8:ℝ) by norm_num,Real.exp_add]
  ring

theorem finished : Statement := by
  obtain ⟨absBase,ratio⟩:=scalar_limits parity_asymptotic
  have frac:=diagrams_limit (smallPrev ratio)
  let c:=Real.exp (-(1/2:ℝ))
  have cpos:0<c:=Real.exp_pos _
  change Tendsto (fun n=>diagrams n/base n) atTop (𝓝 c) at frac
  constructor
  · have t:= (frac.mul absBase).div_const c
    rw [mul_one,div_self cpos.ne'] at t
    apply t.congr
    intro n
    rw [norm_relation]
    change diagrams n/base n*(base n/stirlingProfile n)/c=diagrams n/(c*stirlingProfile n)
    field_simp [(base_pos n).ne']
  constructor
  · have limit := (((tendsto_add_atTop_iff_nat 1).2 frac).div frac cpos.ne').mul ratio
    rw [div_self cpos.ne',one_mul] at limit
    apply limit.congr
    intro n
    dsimp
    field_simp [(base_pos n).ne',(base_pos (n+1)).ne']
  · have same : c=1/Real.sqrt (Real.exp 1) := by
      unfold c;rw [Real.exp_neg,Real.exp_half];simp
    rwa [←same]
end Burns

theorem OMA.solution : type_of% @OMA.S_oeis_a271218.main := Burns.finished
