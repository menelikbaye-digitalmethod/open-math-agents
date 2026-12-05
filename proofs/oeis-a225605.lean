import OMAStatements.S_oeis_a225605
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

namespace TribBlocks
open OMA.S_oeis_a225605

private def h (n : ℕ) := companion (n+3)
private def v (n : ℕ) : ℤ := 2*(h n:ℤ)-1
private def w (n : ℕ) : ℤ := v n+2

private theorem haff (n : ℕ) : h (n+3)+1 = h (n+2)+h (n+1)+h n := by
  change companion ((n+3)+3)+1=companion ((n+3)+2)+companion ((n+3)+1)+companion (n+3)
  generalize n+3=m
  simp only [companion,reduced]
  obtain ⟨u,v,w⟩ := reduced m
  dsimp; omega

private theorem vr (n : ℕ) : v (n+3)=v (n+2)+v (n+1)+v n := by
  have H := haff n
  dsimp [v]; omega

private theorem h_pos (n : ℕ) : 0<h n := by
  simp [h,companion,reduced]

private theorem h_lt (n : ℕ) : h n<h (n+1) := by
  match n with
  | 0 | 1 => decide
  | j+2 =>
    have H := haff j
    change h (j+2)<h (j+3)
    have H₀ := h_pos j
    have H₁ := h_pos (j+1)
    omega

private theorem h_small (n : ℕ) : w (n+1) ≤ 2*w n := by
  have L (j : ℕ) : v (j+1)≤2*v j := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      match j with
      | 0 | 1 | 2 => decide
      | k+3 =>
        have l0 := ih k (by omega)
        have l1 := ih (k+1) (by omega)
        have l2 := ih (k+2) (by omega)
        have H₀ := vr (k+1)
        have H₁ := vr k
        simp only [Nat.add_assoc,Nat.reduceAdd] at *
        linarith
  dsimp [w]; linarith [L n]

private def d (n : ℕ) := v n*v (n+2)-(v (n+1))^2
private def e (n : ℕ) := v (n+2)-2*v (n+1)+v n
private def T (n : ℕ) := w n*w (n+2)-(w (n+1))^2

private theorem dr (n : ℕ) : d (n+3)=d n-d (n+1)-d (n+2) := by
  simp only [d,Nat.add_assoc,Nat.reduceAdd]
  rw [vr (n+2),vr (n+1),vr n]; ring

private theorem er (n : ℕ) : e (n+3)=e n+e (n+1)+e (n+2) := by
  simp only [e,Nat.add_assoc,Nat.reduceAdd]
  rw [vr (n+2),vr (n+1),vr n]; ring

private theorem det_form (n : ℕ) : T n=d n+2*e n := by dsimp [T,w,d,e]; ring

private def Safe (n : ℕ) : Prop :=
  -2*e n+1 ≤ d n ∧ d n ≤ 2*e n-1 ∧
  -2*(v n-e n) ≤ d n ∧ d n ≤ 2*(v n-e n)

private theorem safe (n : ℕ) : Safe (n+3) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 | 2 => unfold Safe; decide +kernel
    | j+3 =>
      obtain ⟨p₀,p₁,p₂,p₃⟩ := ih j (by omega)
      obtain ⟨q₀,q₁,q₂,q₃⟩ := ih (j+1) (by omega)
      obtain ⟨r₀,r₁,r₂,r₃⟩ := ih (j+2) (by omega)
      dsimp only [Safe]
      rw [er (j+3),dr (j+3),vr (j+3)]
      simp only [Nat.add_assoc,Nat.reduceAdd] at *
      exact ⟨by omega,by omega,by omega,by omega⟩

private theorem det_bounds (n : ℕ) : 1≤T n ∧ T n+1≤2*w n := by
  match n with
  | 0 | 1 | 2 => decide +kernel
  | j+3 =>
    obtain ⟨p₀,_,_,p₃⟩ := safe j
    rw [det_form]; dsimp [w]; omega


private theorem log_margin {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (x-y)/x ≤ Real.log (x/y) := by
  have h := Real.one_sub_inv_le_log_of_pos (div_pos hx hy)
  convert h using 1
  field_simp

private theorem margin_sufficient {u v w : ℝ} (_hu : 0 < u) (hv : 0 < v)
    (h : v < 6*u) (hw : 1 ≤ w) : 1/u/6 < w/v := by
  calc 1/u/6 = 1/(6*u) := by ring
       _ < 1/v := one_div_lt_one_div_of_lt hv h
       _ ≤ w/v := div_le_div_of_nonneg_right hw hv.le

/-- An integer strictly between the two midpoint products controls both comparisons. -/
private theorem greedy_certificate {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (hb₂ : 2*(b:ℤ)+1 ≤ 2*(2*(a:ℤ)+1))
    (hl : 1 ≤ (2*(b:ℤ)+1)^2-(2*(a:ℤ)+1)*(2*(c:ℤ)+1))
    (hr : (2*(b:ℤ)+1)^2-(2*(a:ℤ)+1)*(2*(c:ℤ)+1)+1 ≤ 2*(2*(a:ℤ)+1)) :
    cut a b = c+1 := by
  let A := 2*(a:ℝ)+1
  let B := 2*(b:ℝ)+1
  let C := 2*(c:ℝ)+1
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hC' : 0 < C+2 := by positivity
  have h₀ : B ≤ 2*A := by dsimp [B,A]; exact_mod_cast hb₂
  have h₁ : 1 ≤ B^2-A*C := by dsimp [A,B,C]; exact_mod_cast hl
  have h₂ : B^2-A*C+1 ≤ 2*A := by dsimp [A,B,C]; exact_mod_cast hr
  have hAB : A ≤ B := by dsimp [A,B]; exact_mod_cast (show 2*a+1 ≤ 2*b+1 by omega)
  have hBB : (1:ℝ) ≤ B := by dsimp [B]; linarith only [Nat.cast_nonneg (α := ℝ) b]
  have hlt₁ : B^2 < 6*A^2 := by
    nlinarith [mul_self_le_mul_self hB.le h₀,sq_pos_of_pos hA]
  have hlt₂ : A*(C+2) < 6*B^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hBB) hB.le]
  have h₃ := margin_sufficient (u := A^2) (by positivity) (by positivity : 0 < B^2) hlt₁ h₁
  have h₄ := margin_sufficient (u := B^2) (by positivity) (by positivity : 0 < A*(C+2)) hlt₂
    (show 1 ≤ A*(C+2)-B^2 by nlinarith only [h₂])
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
    by_contra! hh
    have hm : Monotone harmonic := monotone_nat_of_le_succ (fun x => by rw [harmonic_succ]; exact le_add_of_nonneg_right (by positivity))
    have h₅ := hm (show j≤c by omega)
    have h₆ : harmonic c-harmonic b < harmonic b-harmonic a := by exact_mod_cast hlo
    linarith

private theorem center_eq (n : ℕ) : w n = 2*(h n:ℤ)+1 := by dsimp [w,v]; ring

private theorem cut_model (n : ℕ) : cut (h n) (h (n+1)) = h (n+2) := by
  let c := h (n+2)-1
  have hab := h_lt n
  have hbc := h_lt (n+1)
  change h (n+1)<h (n+2) at hbc
  have hsucc : c+1=h (n+2) := by dsimp [c]; omega
  have hc : (c:ℤ)+1=(h (n+2):ℤ) := by exact_mod_cast hsucc
  have H := h_small n
  have ⟨l,r⟩ := det_bounds n
  simp only [T,center_eq] at H l r
  rw [←hsucc]
  apply greedy_certificate hab.le (by dsimp [c]; omega) H
  · rw [←hc] at r; nlinarith only [r]
  · rw [←hc] at l; nlinarith only [l]

private theorem model (n : ℕ) : endpoints n=(h n,h (n+1)) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [endpoints,ih]; exact Prod.ext rfl (cut_model n)

private theorem a_eq (n : ℕ) : a n=h (n+1) := by rw [a,model]

private theorem companion_eq (n : ℕ) : a n=companion (n+4) := a_eq n

private theorem recurrence (n : ℕ) : (a (n+4):ℤ)=2*a (n+3)-a n := by
  simp only [a_eq,Nat.add_assoc,Nat.reduceAdd]
  have H₀ := haff (n+1)
  have H₁ := haff (n+2)
  simp only [Nat.add_assoc,Nat.reduceAdd] at H₀ H₁
  omega

open PowerSeries in
private theorem generating :
    (let x : PowerSeries ℤ := X
     mk (fun n ↦ (a (n+1):ℤ)) * (1-2*x+x^4) = 5-x-2*x^2-3*x^3) := by
  let s := PowerSeries.mk (fun n ↦ (a (n+1):ℤ))
  let x := (PowerSeries.X : PowerSeries ℤ)
  have hn : 5-x-2*x^2-3*x^3 =
      C (5:ℤ)*x^0-C (1:ℤ)*x^1-C (2:ℤ)*x^2-C (3:ℤ)*x^3 := by simp
  have hd : s*(1-2*x+x^4) = s-C (2:ℤ)*(s*x^1)+s*x^4 := by simp; ring
  change s*(1-2*x+x^4)=5-x-2*x^2-3*x^3
  rw [hn,hd]
  ext j
  simp only [map_add,map_sub,coeff_C_mul,x,coeff_mul_X_pow',coeff_C,s,coeff_mk]
  match j with
  | 0 | 1 | 2 | 3 => norm_num [a_eq,h,companion,reduced]
  | j+4 =>
    simp (disch := omega) only [if_pos,if_neg,Nat.add_sub_cancel,show j+4-3=j+1 by omega,
      show j+4-2=j+2 by omega,show j+4-1=j+3 by omega,sub_zero]
    have H := recurrence (j+1)
    simp only [Nat.add_assoc,Nat.reduceAdd] at H ⊢
    linarith

open Filter
open scoped Topology

private def f (n : ℕ) := h (n+1)
private def W (n : ℕ) : ℝ := 2*(f n:ℝ)+1
private noncomputable def rat (n : ℕ) : ℝ := W (n+1)/W n

private theorem W_eq (n : ℕ) : W n = (w (n+1):ℝ) := by rw [center_eq]; simp [W,f]

private theorem W_pos (n : ℕ) : 0<W n := by dsimp [W]; positivity

private theorem W_recur (n : ℕ) : W (n+3) = W (n+2)+W (n+1)+W n-4 := by
  have H := haff (n+1)
  have R : (h (n+4):ℝ)+1=h (n+3)+h (n+2)+h (n+1) := by exact_mod_cast H
  simp only [W,f,Nat.add_assoc,Nat.reduceAdd]; linarith

private theorem rat_mono : Monotone rat := by
  apply monotone_nat_of_le_succ; intro n
  apply (div_le_div_iff₀ (W_pos _) (W_pos _)).mpr
  have L : (1:ℝ)≤(T (n+1):ℝ) := by exact_mod_cast (det_bounds (n+1)).1
  simp only [T,Int.cast_sub,Int.cast_pow,Int.cast_mul] at L
  simp only [W_eq,Nat.add_assoc,Nat.reduceAdd] at L ⊢
  nlinarith

private theorem W_top : Tendsto W atTop atTop := by
  apply tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ)) _ tendsto_natCast_atTop_atTop
  intro n
  have hf : n≤f n := (strictMono_nat_of_lt_succ (fun j ↦ h_lt (j+1))).id_le n
  have hc : (n:ℝ)≤f n := by exact_mod_cast hf
  dsimp [W]; linarith [Nat.cast_nonneg (α:=ℝ) (f n)]

private theorem limits :
    ∃ t : ℝ, 1<t ∧ t<2 ∧ t^3=t^2+t+1 ∧
      Tendsto (fun n : ℕ ↦ (a (n+1):ℝ)/a n) atTop (𝓝 t) ∧
      Tendsto (fun n : ℕ ↦ (harmonic (a (n+1)):ℝ)-harmonic (a n)) atTop (𝓝 (Real.log t)) := by
  let t := ⨆ n, rat n
  have h2 (n : ℕ) : rat n≤2 := by
    apply (div_le_iff₀ (W_pos n)).mpr
    rw [W_eq,W_eq]
    exact_mod_cast h_small (n+1)
  have hb : BddAbove (Set.range rat) := ⟨2,by rintro _ ⟨n,rfl⟩; exact h2 n⟩
  have ht : Tendsto rat atTop (𝓝 t) := tendsto_atTop_ciSup rat_mono hb
  have ht₂ : t≤2 := ciSup_le h2
  have ht₁ : 1<t := by
    apply lt_of_lt_of_le _ (le_ciSup hb 0)
    norm_num [rat,W,f,h,companion,reduced]
  have hi : Tendsto (fun n => (W n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp W_top
  have ht' (j : ℕ) : Tendsto (fun n => rat (n+j)) atTop (𝓝 t) :=
    (tendsto_add_atTop_iff_nat j).mpr ht
  have hdiff (n : ℕ) : rat n*rat (n+1)*rat (n+2)-(rat n*rat (n+1)+rat n+1) = -4*(W n)⁻¹ := by
    simp only [rat,Nat.add_assoc,Nat.reduceAdd]
    field_simp [(W_pos n).ne',(W_pos (n+1)).ne',(W_pos (n+2)).ne']
    nlinarith only [W_recur n]
  have hroot : t^3=t^2+t+1 := by
    have H := tendsto_nhds_unique
      ((((ht.mul (ht' 1)).mul (ht' 2)).sub (((ht.mul (ht' 1)).add ht).add_const 1)).congr hdiff)
      (hi.const_mul (-4))
    linarith only [H]
  have htlt : t<2 := by
    apply lt_of_le_of_ne ht₂
    intro hh
    norm_num [hh] at hroot
  refine ⟨t,ht₁,htlt,hroot,?_,?_⟩
  · have H := (ht.sub hi).div (tendsto_const_nhds.sub hi (a := (1:ℝ))) (by norm_num)
    simp only [sub_zero,div_one] at H
    apply H.congr; intro n
    change (rat n-(W n)⁻¹)/(1-(W n)⁻¹) = (a (n+1):ℝ)/a n
    rw [a_eq,a_eq]
    change (rat n-(W n)⁻¹)/(1-(W n)⁻¹) = (f (n+1):ℝ)/f n
    simp only [rat,W]
    have hf : (0:ℝ) < f n := by dsimp [f]; exact_mod_cast h_pos (n+1)
    have hw : 0<2*(f n:ℝ)+1 := by positivity
    have hden : 1-(2*(f n:ℝ)+1)⁻¹ ≠ 0 := by
      rw [ne_eq,sub_eq_zero,eq_comm,inv_eq_one]; linarith
    field_simp; ring
  · have hw := ht.log (by linarith : t≠0)
    have herr : Tendsto (fun n => 1/(W n)^2/6) atTop (𝓝 0) := by
      simpa only [one_div,inv_pow,zero_pow (by decide : 2 ≠ 0),zero_div] using
        (hi.pow 2).div_const 6
    have hlo := hw.sub herr
    rw [sub_zero] at hlo
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hw
    · intro n
      dsimp only; rw [a_eq,a_eq]
      have he := (HarmonicMidpoint.block _ _ (h_lt (n+1)).le).2
      change Real.log (rat n) - _ ≤ (1/(W n)^2-1/(W (n+1))^2)/6 at he
      change Real.log (rat n) - 1/(W n)^2/6 ≤ _
      linarith only [he,show 0 ≤ 1/(W (n+1))^2 by positivity]
    · intro n
      dsimp only; rw [a_eq,a_eq]
      have he := (HarmonicMidpoint.block _ _ (h_lt (n+1)).le).1
      change 0 ≤ Real.log (rat n) - _ at he
      change _ ≤ Real.log (rat n)
      linarith only [he]

theorem result : OMA.S_oeis_a225605.Statement := by
  refine ⟨companion_eq,recurrence,generating,?_,limits⟩
  norm_num [a_eq,h,companion,reduced]

end TribBlocks

theorem OMA.solution : type_of% @OMA.S_oeis_a225605.main := TribBlocks.result
