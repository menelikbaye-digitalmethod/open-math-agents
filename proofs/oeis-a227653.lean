import OMAStatements.S_oeis_a227653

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

namespace OMA.S_oeis_a227653

private def f : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | 2 => 8
  | n+3 => 2*f (n+2)+f (n+1)+f n+1

private theorem growth (n : ℕ) : f n+1 ≤ f (n+1) ∧ f (n+1) ≤ 3*f n := by
  match n with
  | 0 | 1 | 2 => decide
  | n+3 =>
    have h₁ := growth n
    have h₂ := growth (n+1)
    have h₃ := growth (n+2)
    simp only [Nat.add_assoc,Nat.reduceAdd] at h₂ h₃
    change 2*f (n+2)+f (n+1)+f n+1+1 ≤ 2*f (n+3)+f (n+2)+f (n+1)+1 ∧
      2*f (n+3)+f (n+2)+f (n+1)+1 ≤ 3*(2*f (n+2)+f (n+1)+f n+1)
    omega

private theorem fsize (n : ℕ) : n+1 ≤ f n := by
  induction n with
  | zero => decide
  | succ n ih => have h := (growth n).1; omega

private def u (n : ℕ) : ℤ := 3*(f n : ℤ)+1
private theorem urec (n : ℕ) : u (n+3) = 2*u (n+2)+u (n+1)+u n := by
  simp [u,f]; ring

private def d (n : ℕ) : ℤ := u n*u (n+2)-(u (n+1))^2
private def e (n : ℕ) : ℤ := u n+u (n+2)-2*u (n+1)

private theorem drec (n : ℕ) : d (n+3) = d n-2*d (n+1)-d (n+2) := by
  unfold d
  rw [urec (n+2),urec (n+1),urec n]; ring

private theorem erec (n : ℕ) : e (n+3) = 2*e (n+2)+e (n+1)+e n := by
  unfold e
  rw [urec (n+2),urec (n+1),urec n]; ring

private theorem e_bounds (n : ℕ) : 9 ≤ e n ∧ e n ≤ e (n+1) ∧ e n ≤ 3*u n := by
  match n with
  | 0 | 1 | 2 => decide
  | n+3 =>
    have h₁ := e_bounds n
    have h₂ := e_bounds (n+1)
    have h₃ := e_bounds (n+2)
    rw [erec (n+1),erec n,urec n]
    simp only [Nat.add_assoc,Nat.reduceAdd] at *
    omega

private theorem det_bound (n : ℕ) : 4*|d (n+3)| ≤ e (n+3) := by
  match n with
  | 0 | 1 | 2 => decide
  | n+3 =>
    have h₁ := det_bound n
    have h₂ := det_bound (n+1)
    have h₃ := det_bound (n+2)
    have inc := (e_bounds (n+4)).2.1
    have H₁ := abs_sub (d (n+3)) (2*d (n+4))
    have H₂ := abs_sub (d (n+3)-2*d (n+4)) (d (n+5))
    rw [abs_mul] at H₁
    norm_num only [abs_of_nonneg (by decide : (0:ℤ) ≤ 2)] at H₁
    rw [drec (n+3),erec (n+3)]
    simp only [Nat.add_assoc,Nat.reduceAdd] at *
    omega

private def center (n : ℕ) : ℤ := 2*(f n : ℤ)+1
private def defect (n : ℕ) := center n*center (n+2)-(center (n+1))^2
private theorem defect_eq (n : ℕ) : 9*defect n = 4*d n+2*e n := by
  unfold defect center d e u; ring

private theorem margins (n : ℕ) : 1 ≤ defect n ∧ defect n+2 ≤ 2*center n := by
  match n with
  | 0 | 1 | 2 => decide
  | n+3 =>
    have h₁ := det_bound n
    have h₂ := abs_le.mp (show |4*d (n+3)| ≤ e (n+3) by rw [abs_mul]; norm_num; exact h₁)
    have h₃ := e_bounds (n+3)
    have h₄ := defect_eq (n+3)
    have h₅ := fsize (n+3)
    unfold u at h₃
    unfold center
    omega

private theorem log_margin {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (x-y)/x ≤ Real.log (x/y) := by
  have h := Real.one_sub_inv_le_log_of_pos (div_pos hx hy)
  convert h using 1
  field_simp

private theorem margin_sufficient {u v w : ℝ} (hu : 0 < u) (hv : 0 < v)
    (h : v < 6*u*w) : 1/u/6 < w/v := by
  calc 1/u/6 = 1/(6*u) := by ring
       _ < w/v := (div_lt_div_iff₀ (by positivity) hv).mpr (by nlinarith only [h])

/-- An integer strictly between the two midpoint products controls both comparisons. -/
private theorem greedy_certificate {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (hb₂ : 2*(b:ℤ)+1 ≤ 3*(2*(a:ℤ)+1))
    (hl : 2 ≤ (2*(b:ℤ)+1)^2-(2*(a:ℤ)+1)*(2*(c:ℤ)+1))
    (hr : (2*(b:ℤ)+1)^2-(2*(a:ℤ)+1)*(2*(c:ℤ)+1)+1 ≤ 2*(2*(a:ℤ)+1)) :
    cut a b = c+1 := by
  let A := 2*(a:ℝ)+1
  let B := 2*(b:ℝ)+1
  let C := 2*(c:ℝ)+1
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hC' : 0 < C+2 := by positivity
  have h₀ : B ≤ 3*A := by dsimp [B,A]; exact_mod_cast hb₂
  have h₁ : 2 ≤ B^2-A*C := by dsimp [A,B,C]; exact_mod_cast hl
  have h₂ : B^2-A*C+1 ≤ 2*A := by dsimp [A,B,C]; exact_mod_cast hr
  have hAB : A ≤ B := by dsimp [A,B]; exact_mod_cast (show 2*a+1 ≤ 2*b+1 by omega)
  have hBB : (1:ℝ) ≤ B := by dsimp [B]; linarith only [Nat.cast_nonneg (α := ℝ) b]
  have hlt₁ : B^2 < 12*A^2 := by
    nlinarith [mul_self_le_mul_self hB.le h₀,sq_pos_of_pos hA]
  have hlt₂ : A*(C+2) < 6*B^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hBB) hB.le]
  have h₃ := margin_sufficient (u := A^2) (by positivity) (by positivity : 0 < B^2) (by nlinarith [mul_nonneg (sq_nonneg A) (sub_nonneg.mpr h₁)] : B^2 < 6*A^2*(B^2-A*C))
  have h₄ := margin_sufficient (u := B^2) (by positivity) (by positivity : 0 < A*(C+2)) (by
    have hδ : 1 ≤ A*(C+2)-B^2 := by nlinarith only [h₂]
    nlinarith [mul_nonneg (sq_nonneg B) (sub_nonneg.mpr hδ)] : A*(C+2) < 6*B^2*(A*(C+2)-B^2))
  have lm := log_margin (sq_pos_of_pos hB) (mul_pos hA hC)
  have ln := log_margin (mul_pos hA hC') (sq_pos_of_pos hB)
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow,Real.log_mul hA.ne' hC.ne'] at lm
  rw [Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_mul hA.ne' hC'.ne'] at ln
  have e₁ := HarmonicMidpoint.block a b hab
  have e₂ := HarmonicMidpoint.block b c hbc
  have e₃ := HarmonicMidpoint.block b (c+1) (by omega)
  change 0 ≤ Real.log (B/A) - _ ∧ Real.log (B/A) - _ ≤ (1/A^2-1/B^2)/6 at e₁
  change 0 ≤ Real.log (C/B) - _ ∧ Real.log (C/B) - _ ≤ (1/B^2-1/C^2)/6 at e₂
  have hc : 2*((c+1:ℕ):ℝ)+1 = C+2 := by simp [C]; ring
  rw [hc] at e₃
  change 0 ≤ Real.log ((C+2)/B) - _ ∧ Real.log ((C+2)/B) - _ ≤ (1/B^2-1/(C+2)^2)/6 at e₃
  rw [Real.log_div hB.ne' hA.ne'] at e₁
  rw [Real.log_div hC.ne' hB.ne'] at e₂
  rw [Real.log_div hC'.ne' hB.ne'] at e₃
  have hlo : (harmonic c:ℝ)-harmonic b < (harmonic b:ℝ)-harmonic a := by
    linarith only [e₁.2,e₂.1,h₃,lm,show 0 ≤ 1/B^2 by positivity]
  have hhi : (harmonic b:ℝ)-harmonic a < (harmonic (c+1):ℝ)-harmonic b := by
    linarith only [e₁.1,e₃.2,h₄,ln,show 0 ≤ 1/(C+2)^2 by positivity]
  apply IsLeast.csInf_eq
  constructor
  · exact_mod_cast hhi
  · intro j hj
    change harmonic b-harmonic a < harmonic j-harmonic b at hj
    by_contra! h
    have hm : Monotone harmonic := monotone_nat_of_le_succ (fun x => by rw [harmonic_succ]; exact le_add_of_nonneg_right (by positivity))
    have h₅ := hm (show j ≤ c by omega)
    have h₆ : harmonic c-harmonic b < harmonic b-harmonic a := by exact_mod_cast hlo
    linarith

private theorem f_cut (n : ℕ) : cut (f n) (f (n+1)) = f (n+2) := by
  let c := f (n+2)-1
  have hc : c+1 = f (n+2) := by have := fsize (n+2); dsimp [c]; omega
  have he : 2*(c:ℤ)+1 = center (n+2)-2 := by unfold center; omega
  have h₁ := (margins n).1
  have h₂ := (margins n).2
  unfold defect at h₁ h₂
  rw [← hc]
  apply greedy_certificate
  · have := (growth n).1; omega
  · have hh : f (n+1)+1 ≤ f (n+2) := (growth (n+1)).1
    omega
  · have hh := (growth n).2; omega
  · rw [he]; change 2 ≤ (center (n+1))^2-center n*(center (n+2)-2)
    linarith only [h₂]
  · rw [he]; change (center (n+1))^2-center n*(center (n+2)-2)+1 ≤ 2*center n
    linarith only [h₁]

private theorem endpoint_eq (n : ℕ) : endpoint n = f n := by
  match n with
  | 0 | 1 => rfl
  | n+2 => rw [endpoint,endpoint_eq n,endpoint_eq (n+1),f_cut]

private theorem base_rec (n : ℕ) :
    (f (n+4):ℤ) = 3*f (n+3)-f (n+2)-f n := by
  simp only [f,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,Nat.add_assoc,Nat.reduceAdd]
  omega

private theorem recurrence (n : ℕ) : term (n+4) = 3*term (n+3)-term (n+2)-term n := by
  simp only [term,endpoint_eq]
  exact base_rec (n+2)

open PowerSeries in
private theorem gf4 (v : ℕ → ℤ)
    (hrec : ∀ n, v (n+4) = 3*v (n+3)-v (n+2)-v n) :
    let x := (PowerSeries.X : PowerSeries ℤ)
    PowerSeries.mk v * (1-3*x+x^2+x^4) =
      C (v 0)*x^0+C (v 1-3*v 0)*x^1+C (v 2-3*v 1+v 0)*x^2+C (v 3-3*v 2+v 1)*x^3 := by
  let s := PowerSeries.mk v
  let x := (PowerSeries.X : PowerSeries ℤ)
  have hd : s*(1-3*x+x^2+x^4) = s-C (3:ℤ)*(s*x^1)+s*x^2+s*x^4 := by simp; ring
  change s*(1-3*x+x^2+x^4) = _
  rw [hd]
  ext j
  simp only [map_add,map_sub,coeff_C_mul,x,coeff_mul_X_pow', coeff_C,s,coeff_mk]
  match j with
  | 0 | 1 | 2 | 3 => norm_num
  | j+4 =>
    simp (disch := omega) only [if_pos,if_neg,Nat.add_sub_cancel,show j+4-3=j+1 by omega,
      show j+4-2=j+2 by omega,show j+4-1=j+3 by omega,add_zero]
    linarith only [hrec j]

open PowerSeries in
private theorem generating :
    (PowerSeries.mk term * (1-3*PowerSeries.X+PowerSeries.X^2+PowerSeries.X^4) =
      (8-3*PowerSeries.X-PowerSeries.X^2-3*PowerSeries.X^3 : PowerSeries ℤ)) := by
  rw [gf4 term recurrence]
  have h₀ : term 0=8 := by rw [term,endpoint_eq]; rfl
  have h₁ : term 1=21 := by rw [term,endpoint_eq]; rfl
  have h₂ : term 2=54 := by rw [term,endpoint_eq]; rfl
  have h₃ : term 3=138 := by rw [term,endpoint_eq]; rfl
  rw [h₀,h₁,h₂,h₃]
  norm_num
  ring

open PowerSeries in
private theorem match_companion (n : ℕ) : term n = companion (n+2) := by
  let x := (PowerSeries.X : PowerSeries ℤ)
  let q := (1-x)*(1-2*x-x^2-x^3)
  let s := PowerSeries.mk (fun j => (f j:ℤ))
  have hq : q = 1-3*x+x^2+x^4 := by dsimp [q]; ring
  have H : s*q = 1 := by
    rw [hq]
    change PowerSeries.mk (fun j => (f j:ℤ))*_ = _
    rw [gf4 _ base_rec]
    norm_num [f]
  have h₀ : constantCoeff q = (1 : ℤˣ) := by simp [q,x]
  have Hs : s = invOfUnit q 1 := by
    calc s = s*(q*invOfUnit q 1) := by rw [mul_invOfUnit _ _ h₀,mul_one]
         _ = _ := by rw [← mul_assoc,H,one_mul]
  rw [term, endpoint_eq]
  change (f (n+2):ℤ) = coeff (n+2) (invOfUnit q 1)
  rw [←Hs,show s = _ from rfl,coeff_mk]

open Filter
open scoped Topology

private def w (n : ℕ) : ℝ := 2*(f n : ℝ)+1
private noncomputable def rat (n : ℕ) : ℝ := w (n+1)/w n

private theorem w_eq (n : ℕ) : w n = (center n : ℝ) := by
  simp [w,center]

private theorem w_pos (n : ℕ) : 0 < w n := by
  dsimp [w]; positivity

private theorem w_recur (n : ℕ) : w (n+3) = 2*w (n+2)+w (n+1)+w n-1 := by
  simp [w,f]; ring

private theorem rat_mono : Monotone rat := by
  apply monotone_nat_of_le_succ
  intro n
  apply (div_le_div_iff₀ (w_pos _) (w_pos _)).mpr
  have h : w n*w (n+2) - (w (n+1))^2 ≥ 1 := by
    simpa only [defect,w_eq,← Int.cast_pow,← Int.cast_mul,← Int.cast_sub] using
      (show (1:ℝ) ≤ (defect n:ℝ) by exact_mod_cast (margins n).1)
  nlinarith only [h]

private theorem w_top : Tendsto w atTop atTop := by
  apply tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ)) _ tendsto_natCast_atTop_atTop
  intro n
  have hu := fsize n
  have hf : n ≤ f n := by omega
  dsimp [w]
  have h₅ : (n:ℝ) ≤ f n := by exact_mod_cast hf
  linarith [Nat.cast_nonneg (α := ℝ) (f n)]

private theorem limits :
    ∃ r : ℝ, 2 < r ∧ r^3 = 2*r^2+r+1 ∧
      Tendsto (fun n : ℕ => (endpoint (n+1):ℝ)/endpoint n) atTop (𝓝 r) ∧
      Tendsto (fun n : ℕ => (harmonic (endpoint (n+1)):ℝ)-harmonic (endpoint n)) atTop
        (𝓝 (Real.log r)) := by
  let r := ⨆ n, rat n
  have hb : BddAbove (Set.range rat) := by
    refine ⟨3,?_⟩
    rintro _ ⟨n,rfl⟩
    apply (div_le_iff₀ (w_pos n)).mpr
    dsimp only [w]
    exact_mod_cast (show 2*f (n+1)+1 ≤ 3*(2*f n+1) by have := (growth n).2; omega)
  have hr : Tendsto rat atTop (𝓝 r) := tendsto_atTop_ciSup rat_mono hb
  have rootgt : 2 < r := lt_of_lt_of_le (by norm_num [rat,w,f] : (2:ℝ) < rat 0) (le_ciSup hb 0)
  have hi : Tendsto (fun n => (w n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp w_top
  have hr' (j : ℕ) : Tendsto (fun n => rat (n+j)) atTop (𝓝 r) :=
    (tendsto_add_atTop_iff_nat j).mpr hr
  have hdiff (n : ℕ) : rat n * rat (n+1) * rat (n+2) - 2*(rat n*rat (n+1)) - rat n =
      1-(w n)⁻¹ := by
    simp only [rat,Nat.add_assoc,Nat.reduceAdd]
    field_simp [(w_pos n).ne',(w_pos (n+1)).ne',(w_pos (n+2)).ne']
    nlinarith only [w_recur n]
  have hroot : r^3 = 2*r^2+r+1 := by
    have H := tendsto_nhds_unique
      (((((hr.mul (hr' 1)).mul (hr' 2)).sub ((hr.mul (hr' 1)).const_mul 2)).sub hr).congr hdiff)
      (tendsto_const_nhds.sub hi)
    linarith only [H]
  have hpos : 0 < r := by linarith
  refine ⟨r,rootgt,hroot,?_,?_⟩
  · have H := (hr.sub hi).div (tendsto_const_nhds.sub hi (a := (1:ℝ))) (by norm_num)
    simp only [sub_zero,div_one] at H
    apply H.congr
    intro n
    change (rat n-(w n)⁻¹)/(1-(w n)⁻¹) = (endpoint (n+1):ℝ)/endpoint n
    rw [endpoint_eq, endpoint_eq]
    simp only [rat,w]
    have hf : (0:ℝ) < f n := by exact_mod_cast (show 0 < f n by have := fsize n; omega)
    have hw₀ : 0 < 2*(f n:ℝ)+1 := by positivity
    have hden : 1-(2*(f n:ℝ)+1)⁻¹ ≠ 0 := by
      rw [ne_eq,sub_eq_zero,eq_comm,inv_eq_one]; linarith
    field_simp
    ring
  · have hw := hr.log hpos.ne'
    have herr : Tendsto (fun n => 1/(w n)^2/6) atTop (𝓝 0) := by
      simpa only [one_div,inv_pow,zero_pow (by decide : 2 ≠ 0),zero_div] using
        (hi.pow 2).div_const 6
    have hlo := hw.sub herr
    rw [sub_zero] at hlo
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hw
    · intro n
      dsimp only
      rw [endpoint_eq,endpoint_eq]
      have he := (HarmonicMidpoint.block _ _ (show f n ≤ f (n+1) by have := (growth n).1; omega)).2
      change Real.log (rat n) - _ ≤ (1/(w n)^2-1/(w (n+1))^2)/6 at he
      change Real.log (rat n) - 1/(w n)^2/6 ≤ _
      linarith only [he,show 0 ≤ 1/(w (n+1))^2 by positivity]
    · intro n
      dsimp only
      rw [endpoint_eq,endpoint_eq]
      have he := (HarmonicMidpoint.block _ _ (show f n ≤ f (n+1) by have := (growth n).1; omega)).1
      change 0 ≤ Real.log (rat n) - _ at he
      change _ ≤ Real.log (rat n)
      linarith only [he]


end OMA.S_oeis_a227653

open OMA.S_oeis_a227653 in
theorem OMA.solution : type_of% @OMA.S_oeis_a227653.main :=
  ⟨match_companion, recurrence, generating, limits⟩
