import OMAStatements.S_oeis_a228025

namespace HarmonicMidpoint
open Real Finset

private theorem series_bound (t : ℝ) (ht : 0 ≤ t) (hu : t<1) :
    0 ≤ log (1+t)-log (1-t)-2*t ∧
    log (1+t)-log (1-t)-2*t ≤ (2/3)*t^3/(1-t^2)^2 := by
  let f (n : ℕ) := 2*(1/(2*(n:ℝ)+1))*t^(2*n+1)
  have hf : HasSum f (log (1+t)-log (1-t)) :=
    hasSum_log_sub_log_of_abs_lt_one (by simpa [abs_of_nonneg ht] using hu)
  have tail := (hasSum_nat_add_iff' 1).mpr hf
  have hzero : ∑ i ∈ range 1, f i = 2*t := by simp [f]
  rw [hzero] at tail
  have ht2 : t^2<1 := by nlinarith [mul_pos (by linarith : 0<1-t) (by linarith : 0<1+t)]
  have hg := (hasSum_geometric_of_lt_one (sq_nonneg t) ht2).mul_left ((2/3)*t^3)
  have less (n : ℕ) : f (n+1) ≤ ((2/3)*t^3)*(t^2)^n := by
    have hh : 2*(1/(2*((n+1:ℕ):ℝ)+1)) ≤ 2/3 := by
      rw [mul_one_div,div_le_div_iff₀ (by positivity) (by norm_num)]
      push_cast; linarith [Nat.cast_nonneg (α:=ℝ) n]
    have hpow : t^(2*(n+1)+1)=t^3*(t^2)^n := by rw [←pow_mul,←pow_add]; congr 1; omega
    dsimp only [f]; rw [hpow,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh (by positivity)) (by positivity)
  have lo : 0 ≤ log (1+t)-log (1-t)-2*t := by
    rw [← tail.tsum_eq]; exact tsum_nonneg fun n ↦ by dsimp [f]; positivity
  refine ⟨lo,?_⟩
  have hle := hasSum_le less tail hg
  have hden : 0<1-t^2 := by linarith
  have hz : 0≤(2/3)*t^3 := by positivity
  calc
    _ ≤ (2/3)*t^3/(1-t^2) := by simpa only [div_eq_mul_inv] using hle
    _ ≤ (2/3)*t^3/(1-t^2)^2 := by
      apply div_le_div_of_nonneg_left hz (by positivity)
      nlinarith [mul_nonneg (sq_nonneg t) hden.le]

private lemma step (k : ℕ) :
    let A := 2*(k:ℝ)+1
    let B := 2*((k+1:ℕ):ℝ)+1
    0 ≤ log (B/A)-1/(k+1) ∧ log (B/A)-1/(k+1) ≤ (1/A^2-1/B^2)/6 := by
  let m : ℝ := (k:ℝ)+1
  have mp : 1 ≤ m := by dsimp [m]; linarith [Nat.cast_nonneg (α:=ℝ) k]
  let t := 1/(2*m)
  have tp : 0<t := by dsimp [t]; positivity
  have ts : t<1 := by dsimp [t]; apply (div_lt_iff₀ (by positivity)).mpr; linarith
  have hn := series_bound t tp.le ts
  have eqlog : log ((2*m+1)/(2*m-1))=log (1+t)-log (1-t) := by
    rw [←log_div (by linarith : 1+t ≠ 0) (by linarith : 1-t ≠ 0)]
    congr 1; dsimp [t]; field_simp
  have eqnum : (2/3)*t^3/(1-t^2)^2 = (1/(2*m-1)^2-1/(2*m+1)^2)/6 := by
    dsimp [t]
    have h1 : 2*m-1 ≠ 0 := by linarith
    have h2 : 2*m+1 ≠ 0 := by linarith
    have h3 : 1-4*m^2 ≠ 0 := by nlinarith [sq_nonneg (m-1)]
    have h4 : 1-(1/(2*m))^2 ≠ 0 := by change 1-t^2 ≠ 0; nlinarith [mul_pos (by linarith : 0<1-t) (by linarith : 0<1+t)]
    have hm : m ≠ 0 := by linarith
    have hh : 1-(1/(2*m))^2=((2*m-1)*(2*m+1))/(2*m)^2 := by field_simp; ring
    rw [hh,div_pow,mul_pow]
    field_simp [h1,h2,hm]; ring
  have eqinv : 2*t=1/m := by dsimp [t]; ring
  simp only [Nat.cast_add,Nat.cast_one]
  change 0 ≤ log ((2*m+1)/(2*(k:ℝ)+1))-1/m ∧ _
  rw [show 2*(k:ℝ)+1=2*m-1 by dsimp [m]; ring]
  change 0 ≤ log ((2*m+1)/(2*m-1))-1/m ∧ log ((2*m+1)/(2*m-1))-1/m ≤ _
  rw [eqlog,←eqinv,←eqnum]
  exact hn

theorem block (a b : ℕ) (hab : a ≤ b) :
    0 ≤ Real.log ((2*(b:ℝ)+1)/(2*(a:ℝ)+1))-((harmonic b:ℝ)-(harmonic a:ℝ)) ∧
    Real.log ((2*(b:ℝ)+1)/(2*(a:ℝ)+1))-((harmonic b:ℝ)-(harmonic a:ℝ)) ≤
      (1/(2*(a:ℝ)+1)^2-1/(2*(b:ℝ)+1)^2)/6 := by
  induction b, hab using Nat.le_induction with
  | base => simp [div_self (by positivity : 2*(a:ℝ)+1 ≠ 0)]
  | succ b _ ih =>
    have h := step b
    have ha : 0<2*(a:ℝ)+1 := by positivity
    have hb : 0<2*(b:ℝ)+1 := by positivity
    have hc : 0<2*((b+1:ℕ):ℝ)+1 := by positivity
    dsimp only at h
    rw [Real.log_div hc.ne' hb.ne'] at h
    rw [Real.log_div hb.ne' ha.ne'] at ih
    rw [Real.log_div hc.ne' ha.ne',harmonic_succ]
    push_cast at h ih ⊢
    simp only [one_div] at h ih ⊢
    constructor <;> linarith

end HarmonicMidpoint


namespace IncreasingBlocks
open OMA.S_oeis_a228025 Real
private abbrev h (n : ℕ) : ℝ := harmonic n
private abbrev oddCenter (n : ℕ) : ℝ := 2*n+1
private abbrev candidate (a b : ℕ) := 4*b+1-a

private structure Good (a b : ℕ) : Prop where
  start : 1 ≤ a
  lt : a<b
  double : 2*oddCenter a < oddCenter b
  quad : oddCenter b < 4*oddCenter a
  invariant : (oddCenter a)^2 + (oddCenter b)^2 + 2 = 4*oddCenter a*oddCenter b

private lemma center_step {a b : ℕ} (good : Good a b) :
    oddCenter (candidate a b) = 4*oddCenter b-oddCenter a := by
  have h := good.lt
  dsimp [oddCenter,candidate]
  rw [Nat.cast_sub (by omega : a ≤ 4*b+1)]
  push_cast; ring

private theorem good_step {a b : ℕ} (g : Good a b) : Good b (candidate a b) := by
  have h := g.lt
  have A : 0<oddCenter a := by dsimp [oddCenter]; positivity
  have B : 0<oddCenter b := by dsimp [oddCenter]; positivity
  have S := center_step g
  have H := g.invariant
  refine ⟨by omega,by dsimp [candidate]; omega,?_,?_,?_⟩
  · rw [S]; linarith [g.double]
  · rw [S]; linarith
  · rw [S]; nlinarith

private lemma log_product {A B C : ℝ} (ha : 0<A) (hb : 0<B) (hc : 0<C) :
    log (C/B)-log (B/A) = log (A*C/B^2) := by
  rw [←log_div (div_pos hc hb).ne' (div_pos hb ha).ne']
  congr 1; field_simp

private lemma bracket {a b : ℕ} (g : Good a b) :
    h (candidate a b-1)-h b ≤ h b-h a ∧ h b-h a < h (candidate a b)-h b := by
  let c := candidate a b
  let A := oddCenter a
  let B := oddCenter b
  let C := oddCenter c
  have hab := g.lt
  have hbc : b<c := (good_step g).lt
  have ha : 3 ≤ A := by
    have hh : (1:ℝ) ≤ a := by exact_mod_cast g.start
    dsimp [A,oddCenter]; linarith
  have Hb : 0<B := by dsimp [B,oddCenter]; positivity
  have Hc : 0<C := by dsimp [C,oddCenter]; positivity
  have HA : A*C=B^2+2 := by
    change oddCenter a*oddCenter (candidate a b)=(oddCenter b)^2+2
    rw [center_step g]; nlinarith [g.invariant]
  have hp : oddCenter (c-1)=C-2 := by
    dsimp [C,oddCenter]; rw [Nat.cast_sub (by omega : 1 ≤ c)]; push_cast; ring
  have hp' : 0<C-2 := by rw [←hp]; dsimp [oddCenter]; positivity
  have E₁ := HarmonicMidpoint.block a b hab.le
  change 0 ≤ log (B/A)-(h b-h a) ∧ log (B/A)-(h b-h a) ≤ (1/A^2-1/B^2)/6 at E₁
  have E₂ := HarmonicMidpoint.block b c hbc.le
  change 0 ≤ log (C/B)-(h c-h b) ∧ log (C/B)-(h c-h b) ≤ (1/B^2-1/C^2)/6 at E₂
  have E₃ := (HarmonicMidpoint.block b (c-1) (by omega)).1
  change 0 ≤ log (oddCenter (c-1)/B)-(h (c-1)-h b) at E₃
  rw [hp] at E₃
  have B2 : 1 ≤ B^2 := by
    have hhh : 1≤B := by dsimp [B,oddCenter]; linarith [Nat.cast_nonneg (α:=ℝ) b]
    nlinarith [sq_nonneg (B-1)]
  constructor
  · have logb := log_le_sub_one_of_pos (show 0<A*(C-2)/B^2 by positivity)
    rw [←log_product (by linarith) Hb hp'] at logb
    have expr : A*(C-2)/B^2-1 = -(2*A-2)/B^2 := by field_simp; nlinarith
    rw [expr] at logb
    have bound : 1/(6*A^2) ≤ (2*A-2)/B^2 := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      have hh : B<4*A := g.quad
      have H := pow_le_pow_left₀ Hb.le hh.le 2
      have H' := mul_le_mul_of_nonneg_right (show 4 ≤ 2*A-2 by linarith) (sq_nonneg A)
      nlinarith
    change h (c-1)-h b ≤ h b-h a
    have p : 0≤1/B^2 := by positivity
    rw [show 1/(6*A^2)=1/A^2/6 by ring] at bound
    rw [neg_div] at logb
    linarith [E₁.2]
  · have logc := one_sub_inv_le_log_of_pos (show 0<A*C/B^2 by positivity)
    rw [←log_product (by linarith) Hb Hc,HA] at logc
    have expr : 1-((B^2+2)/B^2)⁻¹=2/(B^2+2) := by field_simp; ring
    rw [expr] at logc
    have bound : 1/(6*B^2)<2/(B^2+2) := by
      apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr; linarith
    have p : 0≤1/C^2 := by positivity
    change h b-h a < h c-h b
    rw [show 1/(6*B^2)=1/B^2/6 by ring] at bound
    linarith [E₁.1,E₂.2]

private lemma harmonic_mono : Monotone harmonic := by
  apply monotone_nat_of_le_succ
  intro n; rw [harmonic_succ]; have hh : (0:ℚ) ≤ ((n+1:ℕ):ℚ)⁻¹ := by positivity
  linarith

private lemma choose_next {a b : ℕ} (g : Good a b) :
    OMA.S_oeis_a228025.next a b=candidate a b := by
  obtain ⟨lo,hi⟩ := bracket g
  let c := candidate a b
  have lower : harmonic (c-1)-harmonic b ≤ harmonic b-harmonic a := by exact_mod_cast lo
  have upper : harmonic b-harmonic a < harmonic c-harmonic b := by exact_mod_cast hi
  have hc : c ∈ {k : ℕ | harmonic b-harmonic a < harmonic k-harmonic b} := upper
  apply le_antisymm (csInf_le' hc)
  apply le_csInf ⟨c,hc⟩
  intro j hj; by_contra! H
  have hd := harmonic_mono (by omega : j ≤ c-1)
  change harmonic b-harmonic a < harmonic j-harmonic b at hj
  linarith

private lemma model (n : ℕ) :
    endpoints n=(companion (n+1),companion (n+2)) ∧ Good (companion (n+1)) (companion (n+2)) := by
  induction n with
  | zero => exact ⟨rfl,⟨by decide,by decide,by norm_num [companion,oddCenter],
      by norm_num [companion,oddCenter],by norm_num [companion,oddCenter]⟩⟩
  | succ n ih =>
    obtain ⟨he,hg⟩ := ih
    constructor
    · rw [endpoints,he]; dsimp only
      rw [choose_next hg]; rfl
    · exact good_step hg

private theorem eq_comp (n : ℕ) : a n=companion (n+2) := by rw [a,(model n).1]

private lemma adjacent (n : ℕ) : Good (a n) (a (n+1)) := by
  rw [eq_comp,eq_comp]; exact (model (n+1)).2

private lemma affine (n : ℕ) : a (n+2)+a n=4*a (n+1)+1 := by
  have h := (adjacent n).lt
  rw [eq_comp,eq_comp,eq_comp] at *
  change companion (n+2)<companion (n+3) at h
  change 4*companion (n+3)+1-companion (n+2)+companion (n+2) = 4*companion (n+3)+1
  omega

end IncreasingBlocks


namespace IncreasingBlocks
open OMA.S_oeis_a228025 PowerSeries Filter Real
open scoped Topology

private lemma recurrence (n : ℕ) :
    (a (n+3):ℤ)=5*a (n+2)-5*a (n+1)+a n := by
  have h0 := affine n
  have h1 := affine (n+1)
  change a (n+3)+a (n+1)=4*a (n+2)+1 at h1
  omega

private noncomputable def lag (j n : ℕ) : ℤ := if j ≤ n then a (n-j+1) else 0
private def atDegree (v : ℤ) (j n : ℕ) := if j=n then v else 0

private lemma coeffLag (j n : ℕ) (v : ℤ) :
    coeff n (C v * (mk (fun k ↦ (a (k+1):ℤ)) * (X : PowerSeries ℤ)^j)) = v*lag j n := by
  rw [coeff_C_mul,coeff_mul_X_pow']; simp only [lag,coeff_mk]

private lemma coeffTerm (j n : ℕ) (v : ℤ) :
    coeff n (C v*(X:PowerSeries ℤ)^j)=atDegree v j n := by
  rw [coeff_C_mul_X_pow]; dsimp [atDegree]; by_cases hn : j=n
  · subst n; simp
  · simp [hn,Ne.symm hn]

private theorem series :
    (let z : PowerSeries ℤ := X
     mk (fun n ↦ (a (n+1):ℤ)) * (1-5*z+5*z^2-z^3) = 20-24*z+5*z^2) := by
  let z := (X:PowerSeries ℤ)
  let F := mk (fun n ↦ (a (n+1):ℤ))
  have D : F*(1-5*z+5*z^2-z^3)=F-C (5:ℤ)*(F*z^1)+C (5:ℤ)*(F*z^2)-C (1:ℤ)*(F*z^3) := by norm_num; ring
  have N : (20:PowerSeries ℤ)-24*z+5*z^2=C (20:ℤ)*z^0-C (24:ℤ)*z^1+C (5:ℤ)*z^2 := by norm_num
  change F*_ = _
  rw [D,N]
  ext n
  simp only [map_add,map_sub,F,z,coeff_mk,coeffLag,coeffTerm]
  by_cases hn : 3 ≤ n
  · have hr := recurrence (n-2)
    rw [show n-2+3=n+1 by omega,show n-2+2=n by omega,show n-2+1=n-1 by omega] at hr
    simp [lag,atDegree,show n ≠ 0 by omega,show n ≠ 1 by omega,show n ≠ 2 by omega,
      show 1 ≤ n by omega,show 2 ≤ n by omega,hn,show n-1+1=n by omega,
      show n-2+1=n-1 by omega,show n-3+1=n-2 by omega,eq_comm (b:=n)]
    linarith
  · interval_cases n <;> simp [lag,atDegree,eq_comp,companion]

private theorem ratio_gap (n : ℕ) :
    (a (n+1):ℝ)/a n-(a (n+2):ℝ)/a (n+1)=1/(a n:ℝ) := by
  let x : ℝ := a n
  let y : ℝ := a (n+1)
  let z : ℝ := a (n+2)
  have hx : (0:ℝ)<x := by dsimp [x]; exact_mod_cast (show 0<a n by have := (adjacent n).start; omega)
  have hy : (0:ℝ)<y := by dsimp [y]; exact_mod_cast (show 0<a (n+1) by have := (adjacent (n+1)).start; omega)
  have hsum : z+x=4*y+1 := by dsimp [x,y,z]; exact_mod_cast affine n
  have hi := (adjacent n).invariant
  change (2*x+1)^2+(2*y+1)^2+2=4*(2*x+1)*(2*y+1) at hi
  have hdet : y^2-x*z=y := by linear_combination hi/4-x*hsum
  change y/x-z/y=1/x
  calc
    _ = (y^2-x*z)/(x*y) := by field_simp
    _ = _ := by rw [hdet]; field_simp

private theorem limits :
    Tendsto (fun n : ℕ ↦ (a (n+1):ℝ)/a n) atTop (𝓝 (2+Real.sqrt 3)) ∧
    Tendsto (fun n : ℕ ↦ (harmonic (a (n+1)):ℝ)-harmonic (a n)) atTop (𝓝 (Real.log (2+Real.sqrt 3))) := by
  let A (n : ℕ) := oddCenter (a n)
  let w (n : ℕ) := (A n)⁻¹
  let r (n : ℕ) := A (n+1)/A n
  have pos (n : ℕ) : 0<A n := by dsimp [A,oddCenter]; positivity
  have large (n : ℕ) : 1<A n := by
    have h : (1:ℝ) ≤ a n := by exact_mod_cast (adjacent n).start
    dsimp [A,oddCenter]; linarith
  have wT : Tendsto w atTop (𝓝 0) := by
    apply tendsto_inv_atTop_zero.comp
    apply tendsto_atTop_mono (f := fun n : ℕ ↦ (n:ℝ)) _ tendsto_natCast_atTop_atTop
    intro n
    have h : n ≤ a n := (strictMono_nat_of_lt_succ fun j ↦ (adjacent j).lt).id_le n
    have hh : (n:ℝ) ≤ a n := by exact_mod_cast h
    dsimp [A,oddCenter]; linarith [Nat.cast_nonneg (α:=ℝ) n]
  have rr (n : ℕ) : r n=2+sqrt (3-2*(w n)^2) := by
    have hi := (adjacent n).invariant
    change A n^2+A (n+1)^2+2=4*A n*A (n+1) at hi
    have hp := (adjacent n).double
    change 2*(A n)<A (n+1) at hp
    have hnum : 0 ≤ r n-2 := by dsimp [r]; linarith [(lt_div_iff₀ (pos n)).2 hp]
    have hsq : (r n-2)^2 = 3-2*(w n)^2 := by
      dsimp [r,w]; field_simp [ne_of_gt (pos n)]; nlinarith
    rw [←hsq,sqrt_sq hnum]; ring
  have rT : Tendsto r atTop (𝓝 (2+sqrt 3)) := by
    have H : Tendsto (fun n ↦ 2+sqrt (3-2*w n^2)) atTop (𝓝 (2+sqrt (3-2*(0:ℝ)^2))) :=
      tendsto_const_nhds.add ((tendsto_const_nhds.sub (tendsto_const_nhds.mul (wT.pow 2))).sqrt)
    simpa only [←rr,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,sub_zero] using H
  constructor
  · have hrew (n : ℕ) : (a (n+1):ℝ)/a n=(r n-w n)/(1-w n) := by
      have hn : (a n:ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt (by have := (adjacent n).start; omega : 0<a n))
      have hD : 1-w n ≠ 0 := by dsimp [w]; have := inv_lt_one_of_one_lt₀ (large n); linarith
      dsimp [r,w,A,oddCenter] at *
      field_simp; ring
    have H := (rT.sub wT).div (tendsto_const_nhds.sub wT) (by norm_num : (1:ℝ)-0 ≠ 0)
    change Tendsto (fun n ↦ (r n-w n)/(1-w n)) atTop (𝓝 (((2+sqrt 3)-0)/(1-0))) at H
    simpa only [←hrew,sub_zero,div_one] using H
  · let d (n : ℕ) := (harmonic (a (n+1)):ℝ)-harmonic (a n)
    have bound (n : ℕ) : 0 ≤ log (r n)-d n ∧ log (r n)-d n ≤ (w n)^2/6 := by
      have E := HarmonicMidpoint.block (a n) (a (n+1)) (adjacent n).lt.le
      refine ⟨E.1,E.2.trans ?_⟩
      change (1/(A n)^2-1/(A (n+1))^2)/6 ≤ ((A n)⁻¹)^2/6
      rw [inv_pow,one_div]
      have hp : 0≤1/(A (n+1))^2 := by positivity
      linarith
    have errT : Tendsto (fun n ↦ log (r n)-d n) atTop (𝓝 0) := by
      apply squeeze_zero (fun n ↦ (bound n).1) (fun n ↦ (bound n).2)
      simpa using (wT.pow 2).div_const 6
    have poslim : 2+sqrt 3 ≠ 0 := by positivity
    have HT := (rT.log poslim).sub errT
    simpa [d,sub_sub_cancel] using HT

theorem result : OMA.S_oeis_a228025.Statement := by
  exact ⟨eq_comp,by rw [eq_comp]; decide,recurrence,series,ratio_gap,limits⟩

end IncreasingBlocks

theorem OMA.solution : type_of% @OMA.S_oeis_a228025.main := IncreasingBlocks.result
