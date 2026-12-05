import OMAStatements.S_mo_470929

/-!
# Positive coefficients in Wang's signed Stirling–Delannoy sum

Source: Zhi Wang, MathOverflow 470929. Lee, Vindas-Meléndez and Wang identify
the regular-snake Ehrhart numerator with the Delannoy row (Theorem 4.8).
Li and Rahmani's width-two pseudoforest result gives another route through
order polynomials. The argument below works directly with the row recurrence.

After replacing the series variable by its square, put U = 1/(1−w) and
V = 1/(1+w). The recurrence puts the normalized numerator in a nonnegative
linear combination of monomials in U and V, including an explicit positive
multiple of U^(2n). The identity 2UV = U+V reduces the mixed poles to pure
ones. Their even coefficients are binomial polynomials in the half-index,
strictly positive in every degree through the pole order minus one.
-/

namespace OMA.Wang
open Polynomial Finset
open scoped Polynomial
open OMA.S_mo_470929

theorem poch_coeff_signed (d j : ℕ) :
    (descPochhammer ℚ d).coeff j = (signedFirst d j : ℚ) := by
  induction d generalizing j with
  | zero =>
    cases j <;> simp [signedFirst, Nat.stirlingFirst, Polynomial.coeff_one]
  | succ d ih =>
    rw [descPochhammer_succ_right, mul_sub, Polynomial.coeff_sub, ← Polynomial.C_eq_natCast,
      Polynomial.coeff_mul_C]
    cases j with
    | zero =>
      cases d with
      | zero => simp [signedFirst, Nat.stirlingFirst]
      | succ k => simp [ih, signedFirst, Nat.stirlingFirst]
    | succ j =>
      rw [Polynomial.coeff_mul_X, ih, ih]
      by_cases h : j < d
      · have e₁ : d+1-(j+1) = d-j := by omega
        have e₂ : d-j = (d-(j+1))+1 := by omega
        simp only [signedFirst, Nat.stirlingFirst_succ_succ, Int.cast_mul, Int.cast_add,
          Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast, Nat.cast_add, Nat.cast_mul,
          e₁, e₂, pow_succ]
        ring
      · by_cases he : j = d
        · subst j; simp [signedFirst, Nat.stirlingFirst_self, Nat.stirlingFirst_eq_zero_of_lt]
        · have hj : d < j := by omega
          simp [signedFirst, Nat.stirlingFirst_eq_zero_of_lt, hj, show d < j+1 by omega,
            show d+1 < j+1 by omega]

noncomputable def targetPoly (n : ℕ) : ℚ[X] :=
  let d := 2*n+2
  ∑ i ∈ range (n+1), C ((delannoy (n-i) i : ℚ) / (d.factorial : ℚ)) *
    (descPochhammer ℚ d).comp (X+C ((d:ℚ)-(i:ℚ)))

theorem targetPoly_eval (n x : ℕ) (hx : n ≤ x) :
    (targetPoly n).eval (x:ℚ) = ∑ i ∈ range (n+1), (delannoy (n-i) i : ℚ) *
      (((x+(2*n+2)-i).choose (2*n+2)):ℚ) := by
  simp only [targetPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X]
  apply sum_congr rfl
  intro i hi
  let d := 2*n+2
  change _ / (d.factorial:ℚ) * (descPochhammer ℚ d).eval ((x:ℚ)+((d:ℚ)-(i:ℚ))) = _
  have hi' : i ≤ x+d := by have := mem_range.mp hi; omega
  rw [show (x:ℚ)+((d:ℚ)-(i:ℚ)) = ((x+d-i : ℕ):ℚ) by push_cast [Nat.cast_sub hi']; ring,
    descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  field_simp; rfl

theorem poch_shift_coeff (d m : ℕ) (u : ℚ) :
    ((descPochhammer ℚ d).comp (X+C u)).coeff m =
      ∑ j ∈ Icc m d, (signedFirst d j : ℚ) * (j.choose m : ℚ) * u^(j-m) := by
  conv_lhs => rw [(descPochhammer ℚ d).as_sum_range_C_mul_X_pow, descPochhammer_natDegree]
  simp only [Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
    Polynomial.X_comp, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_add_C_pow,
    poch_coeff_signed]
  symm
  apply Finset.sum_subset_zero_on_sdiff (s₁ := Icc m d) (s₂ := range (d+1))
  · intro j hj; exact mem_range.mpr (by have := (mem_Icc.mp hj).2; omega)
  · intro j hj
    have h := mem_sdiff.mp hj
    have hjd := mem_range.mp h.1
    have hl : j < m := by by_contra! hh; exact h.2 (mem_Icc.mpr ⟨hh, by omega⟩)
    simp [Nat.choose_eq_zero_of_lt hl]
  · intro j hj; ring

theorem targetPoly_finish
    (h : ∀ n : ℕ, 1 ≤ n → ∀ m : ℕ, m ≤ 2*n+2 → 0 < (targetPoly n).coeff m) :
    ∀ n : ℕ, 1 ≤ n → ∀ m : ℕ, m ≤ 2*n+2 →
    let d := 2*n+2
    0 < ∑ i ∈ range (n+1), ((delannoy (n-i) i : ℚ) / (d : ℚ)) *
      (∑ j ∈ Icc m d, (signedFirst d j : ℚ) * (j.choose m : ℚ) * ((d : ℚ) - (i : ℚ)) ^ (j-m)) := by
  intro n hn m hm
  let d := 2*n+2
  specialize h n hn m hm
  simp only [targetPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, poch_shift_coeff] at h
  have hd : 0 < (d:ℚ) := by dsimp [d]; positivity
  have hf : 0 < (d.factorial:ℚ) := by positivity
  have hp := mul_pos (div_pos hf hd) h
  rw [Finset.mul_sum] at hp
  refine lt_of_lt_of_eq hp ?_
  symm
  apply sum_congr rfl
  intro i hi
  try dsimp only
  change _ / (d:ℚ) * _ = ((d.factorial:ℚ)/d)*(_/(d.factorial:ℚ)*_)
  field_simp

end OMA.Wang

namespace OMA.Wang
open scoped Polynomial PowerSeries

abbrev PS := PowerSeries ℚ
abbrev Poly := Polynomial ℚ

noncomputable def U : PS := PowerSeries.mk 1
noncomputable def V : PS := PowerSeries.rescale (-1 : ℚ) U

theorem U_id : U * (1 - PowerSeries.X) = 1 :=
  PowerSeries.mk_one_mul_one_sub_eq_one ℚ

theorem V_id : V * (1 + PowerSeries.X) = 1 := by
  have h := congrArg (PowerSeries.rescale (-1 : ℚ)) U_id
  simpa [V,PowerSeries.rescale_X] using h

theorem poles_id : (2 : PS)*U*V=U+V := by
  have h := U_id
  have g := V_id
  linear_combination V*h+U*g

noncomputable def binPoly : ℕ → Poly
  | 0 => 1
  | k+1 => binPoly k + Polynomial.C (2/((k:ℚ)+1)) * (Polynomial.X * binPoly k)

theorem binPoly_eval (k x : ℕ) : (binPoly k).eval (x:ℚ) = ((2*x+k).choose k : ℚ) := by
  induction k with
  | zero => simp [binPoly]
  | succ k ih =>
    simp only [binPoly,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,ih]
    have hh := Nat.add_one_mul_choose_eq (2*x+k) k
    have h : ((2*x+k+1 : ℕ):ℚ) * ((2*x+k).choose k : ℚ) =
        ((2*x+(k+1)).choose (k+1):ℚ) * ((k:ℚ)+1) := by exact_mod_cast hh
    push_cast at h
    field_simp
    nlinarith [h]

theorem binPoly_sign (k : ℕ) : (∀ m, 0 ≤ (binPoly k).coeff m) ∧
    ∀ m ≤ k, 0 < (binPoly k).coeff m := by
  induction k with
  | zero =>
    refine ⟨fun m => ?_,fun m hm => ?_⟩
    · simp [binPoly,Polynomial.coeff_one]; split <;> norm_num
    · simp [show m=0 by omega,binPoly]
  | succ k ih =>
    have hpos : 0 < (2:ℚ)/((k:ℚ)+1) := by positivity
    have hzero : (binPoly (k+1)).coeff 0 = (binPoly k).coeff 0 := by
      simp [binPoly]
    have hs (m : ℕ) : (binPoly (k+1)).coeff (m+1) = (binPoly k).coeff (m+1) +
        (2/((k:ℚ)+1))*(binPoly k).coeff m := by
      simp [binPoly,Polynomial.coeff_C_mul]
    constructor
    · rintro (_|m)
      · rw [hzero]; exact ih.1 _
      · rw [hs]; exact add_nonneg (ih.1 _) (mul_nonneg hpos.le (ih.1 _))
    · rintro (_|m) hm
      · rw [hzero]; exact ih.2 0 (by omega)
      · rw [hs]; exact add_pos_of_nonneg_of_pos (ih.1 _) (mul_pos hpos (ih.2 _ (by omega)))

def Good (s : PS) (k : ℕ) : Prop := ∃ H : Poly, (∀ x : ℕ, H.eval (x:ℚ) = PowerSeries.coeff (2*x) s) ∧
    (∀ m, 0 ≤ H.coeff m) ∧ ∀ m < k, 0 < H.coeff m

theorem good_add {s t : PS} {a b : ℕ} (h : Good s a) (g : Good t b) : Good (s+t) (max a b) := by
  obtain ⟨P,hP,nP,pP⟩ := h
  obtain ⟨Q,hQ,nQ,pQ⟩ := g
  refine ⟨P+Q,fun x => by simp [hP,hQ],fun m => by simpa using add_nonneg (nP m) (nQ m),?_⟩
  intro m hm
  rw [Polynomial.coeff_add]
  rcases lt_max_iff.mp hm with h | h
  · exact add_pos_of_pos_of_nonneg (pP m h) (nQ m)
  · exact add_pos_of_nonneg_of_pos (nP m) (pQ m h)

theorem good_scale {s : PS} {k : ℕ} {c : ℚ} (hc : 0<c) (h : Good s k) :
    Good (PowerSeries.C c*s) k := by
  obtain ⟨P,hP,nP,pP⟩ := h
  refine ⟨Polynomial.C c*P,fun x => by simp [hP],fun m => ?_,fun m hm => ?_⟩
  · simpa [Polynomial.coeff_C_mul] using mul_nonneg hc.le (nP m)
  · simpa [Polynomial.coeff_C_mul] using mul_pos hc (pP m hm)

theorem U_good (a : ℕ) : Good (U^(a+1)) (a+1) := by
  refine ⟨binPoly a,?_,(binPoly_sign a).1,fun m hm => (binPoly_sign a).2 m (by omega)⟩
  intro x
  rw [binPoly_eval]
  unfold U
  rw [PowerSeries.mk_one_pow_eq_mk_choose_add]
  simp [Nat.add_comm]

theorem V_good (a : ℕ) : Good (V^(a+1)) (a+1) := by
  obtain ⟨H,hH,nH,pH⟩ := U_good a
  refine ⟨H,fun x => ?_,nH,pH⟩
  rw [hH,V,← map_pow,PowerSeries.coeff_rescale]
  simp [pow_mul]

theorem mixed_good (a b : ℕ) (hab : 0<a+b) : Good (U^a*V^b) (max a b) := by
  induction a generalizing b with
  | zero =>
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b≠0)
    simpa using V_good b
  | succ a ih =>
    induction b with
    | zero => simpa using U_good a
    | succ b jh =>
      have left := ih (b+1) (by omega)
      have right := jh (by omega)
      have h := good_scale (c:=1/2) (by norm_num) (good_add left right)
      have hs : PowerSeries.C (1/2:ℚ) * (U^a * V^(b+1) + U^(a+1) * V^b) =
          U^(a+1) * V^(b+1) := by
        rw [pow_succ,pow_succ]
        have hc : PowerSeries.C (1/2:ℚ) * (2:PS) = 1 := by
          rw [show (2:PS) = PowerSeries.C (2:ℚ) by exact (map_ofNat _ _).symm,←map_mul]
          norm_num
        calc
          _ = (U^a * V^b) * (PowerSeries.C (1/2:ℚ) * (U+V)) := by ring
          _ = _ := by rw [← poles_id]; linear_combination U^a*V^b*U*V*hc
      rw [hs] at h
      convert h using 1; omega

end OMA.Wang

namespace OMA.Wang
open Finset OMA.S_mo_470929
open scoped PowerSeries

@[simp] theorem dleft (k : ℕ) : delannoy 0 k=1 := by rw [delannoy]
@[simp] theorem dright (k : ℕ) : delannoy k 0=1 := by cases k <;> rw [delannoy]

noncomputable def row (n : ℕ) (t : PS) : PS :=
  ∑ i ∈ range (n+1), (delannoy (n-i) i : PS)*t^i

theorem row_first (n : ℕ) (t : PS) : row (n+1) t = 1+
    ∑ i ∈ range (n+1), (delannoy (n-i) (i+1) : PS)*t^(i+1) := by
  unfold row
  rw [sum_range_succ']
  simp [add_comm]

theorem row_last (n : ℕ) (t : PS) : row (n+1) t =
    (∑ i ∈ range (n+1), (delannoy (n+1-i) i : PS)*t^i)+t^(n+1) := by
  unfold row
  rw [sum_range_succ]
  simp

theorem row_recurrence (n : ℕ) (t : PS) :
    row (n+2) t = (1+t)*row (n+1) t + t*row n t := by
  rw [row_first (n+1),sum_range_succ]
  have hterm : ∀ i ∈ range (n+1),
      (delannoy (n+1-i) (i+1):PS)*t^(i+1) =
        (delannoy (n-i) (i+1):PS)*t^(i+1) +
        t*((delannoy (n+1-i) i:PS)*t^i) + t*((delannoy (n-i) i:PS)*t^i) := by
    intro i hi
    have := mem_range.mp hi
    have hE : n+1-i=(n-i)+1 := by omega
    rw [show delannoy (n+1-i) (i+1) = delannoy (n-i) (i+1) +
      delannoy (n+1-i) i + delannoy (n-i) i by rw [hE,delannoy.eq_3]]
    push_cast
    ring
  rw [sum_congr rfl hterm,sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum]
  simp only [Nat.sub_self,dleft,Nat.cast_one,one_mul]
  rw [← row]
  linear_combination -(row_first n t) - t*row_last n t

noncomputable def mix (n : ℕ) : PS :=
  row n (PowerSeries.X^2) * (U*V)^(2*n)

theorem trace_eq : (1+PowerSeries.X^2 : PS)*(U*V)^2 = PowerSeries.C (1/2:ℚ)*(U^2+V^2) := by
  have U2 := congrArg (fun a : PS => a^2) U_id
  have V2 := congrArg (fun a : PS => a^2) V_id
  have hc : 2*PowerSeries.C (1/2:ℚ) = (1:PS) := by
    rw [show (2:PS)=PowerSeries.C (2:ℚ) by exact (map_ofNat _ _).symm,←map_mul]; norm_num
  linear_combination PowerSeries.C (1/2:ℚ)*V^2*U2 + PowerSeries.C (1/2:ℚ)*U^2*V2 -
    (1+PowerSeries.X^2)*U^2*V^2*hc

theorem transfer (n : ℕ) : mix (n+2) =
    (PowerSeries.C (1/2:ℚ)*(U^2+V^2))*mix (n+1) +
    (PowerSeries.C (1/16:ℚ)*(U^2-V^2)^2)*mix n := by
  have hx := trace_eq
  have hy : PowerSeries.X^2*(U*V)^4 = PowerSeries.C (1/16:ℚ)*(U^2-V^2)^2 := by
    have hu := U_id
    have hv := V_id
    have hd : U^2-V^2 = (4:PS)*PowerSeries.X*(U*V)^2 := by
      have U2 := congrArg (fun a : PS => a^2) hu
      have V2 := congrArg (fun a : PS => a^2) hv
      linear_combination V^2*U2-U^2*V2
    rw [hd]
    have hc : (16:PS)*PowerSeries.C (1/16:ℚ) = 1 := by
      rw [show (16:PS)=PowerSeries.C (16:ℚ) by exact (map_ofNat _ _).symm,←map_mul]; norm_num
    linear_combination -(PowerSeries.X^2*(U*V)^4)*hc
  unfold mix
  rw [row_recurrence,←hx,←hy,show 2*(n+2)=2*n+4 by omega,show 2*(n+1)=2*n+2 by omega,pow_add,pow_add]
  ring

end OMA.Wang

namespace OMA.Wang
open scoped PowerSeries
open PowerSeries

inductive Form : PS → Prop
  | zero : Form 0
  | mon (a b : ℕ) : Form (U^a*V^b)
  | add {s t} : Form s → Form t → Form (s+t)
  | scale (c : ℚ) {s} : 0<c → Form s → Form (PowerSeries.C c*s)

theorem Form.monmul {s : PS} (h : Form s) (i j : ℕ) : Form ((U^i*V^j)*s) := by
  induction h with
  | zero => simpa using Form.zero
  | mon a b =>
    convert Form.mon (i+a) (j+b) using 1; ring
  | add hs ht ihs iht =>
    simpa only [mul_add] using Form.add ihs iht
  | scale c hc hf ih =>
    convert Form.scale c hc ih using 1; ring

theorem Form.mul {s t : PS} (h : Form s) (g : Form t) : Form (s*t) := by
  induction h with
  | zero => simpa using Form.zero
  | mon a b => exact g.monmul a b
  | add hs ht ihs iht => simpa only [add_mul] using Form.add ihs iht
  | scale c hc hf ih => simpa only [mul_assoc] using Form.scale c hc ih

theorem form_good {s : PS} (h : Form s) (i j : ℕ) : Good ((U^(i+1)*V^(j+1))*s) 0 := by
  induction h with
  | zero => exact ⟨0,by simp,by simp,by simp⟩
  | mon a b =>
    have hp := mixed_good (i+1+a) (j+1+b) (by omega)
    obtain ⟨H,E,N,P⟩ := hp
    refine ⟨H,?_,N,by simp⟩
    intro x
    rw [E,show U^(i+1+a)*V^(j+1+b) = U^(i+1)*V^(j+1)*(U^a*V^b) by ring]
  | add hs ht ihs iht => simpa only [mul_add,Nat.max_self] using good_add ihs iht
  | scale c hc hf ih =>
    convert good_scale hc ih using 1; ring

noncomputable def P : PS := PowerSeries.C (1/2:ℚ)*U^2
noncomputable def Q : PS := PowerSeries.C (1/2:ℚ)*V^2
noncomputable def R : PS := PowerSeries.C (1/16:ℚ)*(U^2+V^2)^2

theorem forms : Form P ∧ Form Q ∧ Form R := by
  have a : Form (U^2) := by simpa using Form.mon 2 0
  have b : Form (V^2) := by simpa using Form.mon 0 2
  exact ⟨Form.scale _ (by norm_num) a,Form.scale _ (by norm_num) b,
    Form.scale _ (by norm_num) (by simpa only [pow_two] using (a.add b).mul (a.add b))⟩

theorem transfer_pos (n : ℕ) :
    mix (n+2) - P*mix (n+1) = Q*(mix (n+1)-P*mix n) + R*mix n := by
  unfold P Q R
  have hc : PowerSeries.C (1/2:ℚ)*PowerSeries.C (1/2:ℚ) = 4*PowerSeries.C (1/16:ℚ) := by
    rw [← map_mul,show (4:PS)=PowerSeries.C (4:ℚ) from (map_ofNat _ _).symm,←map_mul]
    norm_num
  rw [transfer]
  linear_combination U^2*V^2*mix n*hc

theorem mix_zero : mix 0=1 := by simp [mix,row]
theorem mix_one : mix 1=P+Q := by
  have hh : (2*1:ℕ)=2 := rfl
  rw [mix,hh]
  have he : row 1 (PowerSeries.X^2) = 1+PowerSeries.X^2 := by
    simp [row,Finset.sum_range_succ]
  rw [he,trace_eq]
  unfold P Q
  ring

theorem form_P_pow (n : ℕ) : Form (P^n) := by
  induction n with
  | zero => simpa using Form.mon 0 0
  | succ n ih => rw [pow_succ]; exact ih.mul forms.1

theorem positive_mix (n : ℕ) :
    Form (mix n-P^n) ∧ Form (mix (n+1)-P*mix n) := by
  induction n with
  | zero => simp [mix_zero,mix_one,forms.2.1,Form.zero]
  | succ n ih =>
    have hm : Form (mix n) := by
      convert ih.1.add (form_P_pow n) using 1; ring
    constructor
    · convert (forms.1.mul ih.1).add ih.2 using 1; ring
    · rw [transfer_pos]
      exact (forms.2.1.mul ih.2).add (forms.2.2.mul hm)

theorem pole_main (n : ℕ) : Good ((U^3*V^3)*mix n) (2*n+3) := by
  have hm := form_good (positive_mix n).1 2 2
  have ha := mixed_good (2*n+3) 3 (by omega)
  have hc := good_scale (c:=(1/2:ℚ)^n) (by positivity) ha
  have hE : PowerSeries.C ((1/2:ℚ)^n)*(U^(2*n+3)*V^3) = (U^3*V^3)*P^n := by
    simp only [P,mul_pow,←pow_mul, map_pow]
    ring
  rw [hE] at hc
  have h := good_add hc hm
  convert h using 1
  · ring
  · omega

end OMA.Wang

namespace OMA.Wang
open Finset PowerSeries OMA.S_mo_470929
open scoped PowerSeries Polynomial

noncomputable def doubled : PS →ₐ[ℚ] PS := PowerSeries.expand 2 (by decide)

theorem doubled_U : doubled U = U*V := by
  have h : doubled U * (1 - X^2) = 1 := by
    have h := congrArg doubled U_id
    simpa [doubled,PowerSeries.expand_X] using h
  have g : (U*V)*(1-X^2) = 1 := by
    calc
      _ = (U*(1-X))*(V*(1+X)) := by ring
      _ = _ := by rw [U_id,V_id,mul_one]
  calc
    doubled U = doubled U * ((U*V)*(1-X^2)) := by rw [g,mul_one]
    _ = (U*V)*(doubled U*(1-X^2)) := by ring
    _ = _ := by rw [h,mul_one]

theorem ehr_series (n : ℕ) : (U^3*V^3)*mix n =
    doubled (row n X * U^(2*n+3)) := by
  have he : doubled (row n X) = row n (X^2) := by simp [row,doubled,PowerSeries.expand_X]
  simp only [mix,map_mul,map_pow,he,doubled_U]
  ring

theorem ehr_eval (n x : ℕ) (hx : n ≤ x) :
    PowerSeries.coeff (2*x) ((U^3*V^3)*mix n) =
      ∑ i ∈ range (n+1), (delannoy (n-i) i : ℚ) * (((x+(2*n+2)-i).choose (2*n+2)):ℚ) := by
  rw [ehr_series,doubled,PowerSeries.coeff_expand_mul]
  unfold row
  rw [sum_mul,map_sum]
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  have hd : (delannoy (n-i) i : PS) = PowerSeries.C (delannoy (n-i) i : ℚ) :=
    (map_natCast ..).symm
  rw [hd,show C (delannoy (n-i) i : ℚ)*X^i*U^(2*n+3) =
      C (delannoy (n-i) i : ℚ)*(U^(2*n+3)*X^i) by ring,coeff_C_mul,
      coeff_mul_X_pow',if_pos (by omega)]
  unfold U
  rw [show 2*n+3 = (2*n+2)+1 by omega,PowerSeries.mk_one_pow_eq_mk_choose_add,coeff_mk]
  congr 3
  omega

theorem polynomial_unique {P Q : Poly} (n : ℕ)
    (h : ∀ x : ℕ, n ≤ x → P.eval (x:ℚ) = Q.eval (x:ℚ)) : P=Q := by
  apply Polynomial.eq_of_infinite_eval_eq
  let f (x:ℕ) : ℚ := (x+n : ℕ)
  have hf : Function.Injective f := by intro a b he; dsimp [f] at he; exact_mod_cast Nat.add_right_cancel (by exact_mod_cast he : a+n=b+n)
  apply (Set.infinite_range_of_injective hf).mono
  rintro t ⟨x,rfl⟩
  exact h (x+n) (by omega)

theorem wang_coefficients {T : ℕ → Poly}
    (hT : ∀ (n x : ℕ), n ≤ x → (T n).eval (x:ℚ) =
      ∑ i ∈ range (n+1), (delannoy (n-i) i : ℚ) * (((x+(2*n+2)-i).choose (2*n+2)):ℚ))
    (n m : ℕ) (hm : m ≤ 2*n+2) : 0 < (T n).coeff m := by
  obtain ⟨H,he,_,hpos⟩ := pole_main n
  have eq : T n = H := polynomial_unique n fun x hx => by rw [hT n x hx,he,ehr_eval n x hx]
  rw [eq]
  exact hpos m (by omega)

end OMA.Wang

theorem OMA.solution : type_of% @OMA.S_mo_470929.main :=
  OMA.Wang.targetPoly_finish fun n _ m hm =>
    OMA.Wang.wang_coefficients OMA.Wang.targetPoly_eval n m hm
