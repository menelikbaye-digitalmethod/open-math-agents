import OMAStatements.S_oeis_a227804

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

namespace OMA.S_oeis_a227804

/-- Store the shifted endpoint and its first two forward differences. -/
private def state : ℕ → ℕ × ℕ × ℕ
  | 0 => (5,4,3)
  | n+1 => ((state n).1+(state n).2.1,(state n).2.1+(state n).2.2,(state n).1)

private def U (n : ℕ) := (state n).1
private def f (n : ℕ) := U n - 1

private theorem state_pos (n : ℕ) :
    0 < (state n).2.1 ∧ 0 < (state n).2.2 ∧ (state n).2.1 < U n ∧ (state n).2.2 < U n := by
  induction n with
  | zero => decide
  | succ n ih => simp only [U,state] at *; omega

private theorem grow (n : ℕ) : U n < U (n+1) ∧ U (n+1) < 2*U n := by
  obtain ⟨h,_,hd,_⟩ := state_pos n
  simp only [U,state] at *; omega

private theorem u3 (n : ℕ) : U (n+3)+U (n+1) = 2*U (n+2)+U n := by
  simp only [U,state]; omega

private def d (n : ℕ) : ℤ := (U n : ℤ)*U (n+2)-(U (n+1):ℤ)^2

/-- The adjacent two-by-two determinants obey their own signed recurrence. -/
private theorem det4 (n : ℕ) : d (n+4) = d n - d (n+1) - d (n+2) := by
  have r (j : ℕ) : (U (j+3):ℤ) = 2*U (j+2) - U (j+1) + U j := by
    have h : (U (j+3):ℤ)+U (j+1) = 2*U (j+2)+U j := by exact_mod_cast u3 j
    omega
  unfold d
  rw [r (n+3),r (n+2),r (n+1),r n]
  ring

private theorem u4 (n : ℕ) : U n+U (n+1)+U (n+2) ≤ U (n+4) := by
  have h := u3 n
  have hh := u3 (n+1)
  have inc := (grow (n+1)).1
  simp only [Nat.add_assoc, Nat.reduceAdd] at *
  omega

private theorem d_bound (n : ℕ) : 4*|d (n+4)| ≤ (U (n+3):ℤ) := by
  match n with
  | 0 | 1 | 2 | 3 => decide
  | n+4 =>
    have h₀ := d_bound n
    have h₁ := d_bound (n+1)
    have h₂ := d_bound (n+2)
    have hu : (U (n+3):ℤ)+U (n+4)+U (n+5) ≤ U (n+7) := by exact_mod_cast u4 (n+3)
    rw [det4 (n+4)]
    calc 4*|d (n+4) - d (n+4+1) - d (n+4+2)| ≤
           4*(|d (n+4)|+|d (n+5)|+|d (n+6)|) := by
             have h := abs_sub (d (n+4)-d (n+5)) (d (n+6))
             have hh := abs_sub (d (n+4)) (d (n+5))
             simp only [Nat.add_assoc, Nat.reduceAdd] at *
             omega
         _ ≤ _ := by
           simp only [Nat.add_assoc, Nat.reduceAdd] at *
           omega

private def center (n : ℕ) : ℤ := 2*(U n : ℤ)-1
private def defect (n : ℕ) := (center (n+1))^2 - center n * center (n+2)

private theorem defect_formula (n : ℕ) : defect (n+1) = 2*(U n : ℤ)-4*d (n+1) := by
  have h : (U (n+3):ℤ)+U (n+1) = 2*U (n+2)+U n := by exact_mod_cast u3 n
  unfold defect center d
  linarith only [h]

private theorem defect_bounds (n : ℕ) : 1 ≤ defect n ∧ defect n + 1 ≤ 2*center n := by
  match n with
  | 0 | 1 | 2 | 3 => decide
  | n+4 =>
    rw [defect_formula (n+3)]
    have h₁ := d_bound n
    have h₂ := abs_le.mp (show |4*d (n+4)| ≤ (U (n+3):ℤ) by
      rw [abs_mul]; norm_num; exact h₁)
    have hh : (U (n+3):ℤ) < U (n+4) := by exact_mod_cast (grow (n+3)).1
    have hp := (state_pos (n+3)).2.2.1
    unfold center
    simp only [Nat.add_assoc, Nat.reduceAdd] at *
    omega

private theorem f_center (n : ℕ) : (2*(f n : ℤ)+1) = center n := by
  have hh := (state_pos n).2.2.1
  simp only [f,center]; omega

private theorem f_mono (n : ℕ) : f n ≤ f (n+1) := by
  have h := (grow n).1
  unfold f; omega

private theorem f_ratio (n : ℕ) : center (n+1) ≤ 2*center n := by
  have h := (grow n).2
  unfold center; omega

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
    cut a b = c := by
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
  have hhi : (harmonic b:ℝ)-harmonic a ≤ (harmonic (c+1):ℝ)-harmonic b := by
    linarith only [e₁.1,e₃.2,h₄,ln,show 0 ≤ 1/(C+2)^2 by positivity]
  apply IsGreatest.csSup_eq
  constructor
  · exact_mod_cast hlo
  · intro j hj
    change harmonic j-harmonic b < harmonic b-harmonic a at hj
    by_contra! h
    have hm : Monotone harmonic := monotone_nat_of_le_succ (fun x => by rw [harmonic_succ]; exact le_add_of_nonneg_right (by positivity))
    have h₅ := hm (show c+1 ≤ j by omega)
    have h₆ : harmonic b-harmonic a ≤ harmonic (c+1)-harmonic b := by exact_mod_cast hhi
    linarith

private theorem f_cut (n : ℕ) : cut (f n) (f (n+1)) = f (n+2) := by
  apply greedy_certificate (f_mono n) (f_mono (n+1))
  · simpa only [f_center] using f_ratio n
  · simpa only [f_center,defect,Nat.add_assoc,Nat.reduceAdd] using (defect_bounds n).1
  · simpa only [f_center,defect,Nat.add_assoc,Nat.reduceAdd] using (defect_bounds n).2

private theorem endpoint_eq (n : ℕ) : endpoint n = f n := by
  match n with
  | 0 | 1 => rfl
  | n+2 => rw [endpoint,endpoint_eq n,endpoint_eq (n+1),f_cut]

private theorem term_form (n : ℕ) : term n = (U (n+2):ℤ)-1 := by
  have hp := (state_pos (n+2)).2.2.1
  rw [term,endpoint_eq]
  unfold f
  omega

private theorem recurrence (n : ℕ) :
    term (n+4) = 3*term (n+3)-3*term (n+2)+2*term (n+1)-term n := by
  simp only [term_form,Nat.add_assoc,Nat.reduceAdd]
  have h₁ : (U (n+5):ℤ)+U (n+3) = 2*U (n+4)+U (n+2) := by exact_mod_cast u3 (n+2)
  have h₂ : (U (n+6):ℤ)+U (n+4) = 2*U (n+5)+U (n+3) := by exact_mod_cast u3 (n+3)
  omega

open PowerSeries in
private theorem generating :
    (PowerSeries.mk term * (1-3*PowerSeries.X+3*PowerSeries.X^2-2*PowerSeries.X^3+
      PowerSeries.X^4) =
      (15-18*PowerSeries.X+12*PowerSeries.X^2-8*PowerSeries.X^3 : PowerSeries ℤ)) := by
  let s := PowerSeries.mk term
  let x := (PowerSeries.X : PowerSeries ℤ)
  have hnum : 15-18*x+12*x^2-8*x^3 =
      C (15:ℤ)*x^0-C (18:ℤ)*x^1+C (12:ℤ)*x^2-C (8:ℤ)*x^3 := by simp
  have hden : s*(1-3*x+3*x^2-2*x^3+x^4) =
      s-C (3:ℤ)*(s*x^1)+C (3:ℤ)*(s*x^2)-C (2:ℤ)*(s*x^3)+s*x^4 := by simp; ring
  change s*(1-3*x+3*x^2-2*x^3+x^4) = 15-18*x+12*x^2-8*x^3
  rw [hnum,hden]
  ext j
  simp only [map_add,map_sub,coeff_C_mul, x, coeff_mul_X_pow', coeff_C, s,coeff_mk]
  match j with
  | 0 | 1 | 2 | 3 => norm_num [term_form,U,state]
  | j+4 =>
    simp (disch := omega) only [if_pos,if_neg,Nat.add_sub_cancel,show j+4-3=j+1 by omega,
      show j+4-2=j+2 by omega,show j+4-1=j+3 by omega, sub_zero,add_zero]
    linarith only [recurrence j]

end OMA.S_oeis_a227804

open OMA.S_oeis_a227804 in
theorem OMA.solution : type_of% @OMA.S_oeis_a227804.main := ⟨recurrence, generating⟩
