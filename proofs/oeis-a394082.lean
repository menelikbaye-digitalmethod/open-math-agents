import OMAStatements.S_oeis_a394082

/-!
# The main diagonal of the four-dimensional Geode

For the array defined by the hyper-Catalan product recursion, n³G(n,n,n,n)
divided by (14¹⁴/10¹⁰)ⁿ tends to 16807√(7/5)/(88800π²). The exact
coefficient identity below uses the number of empty boxes in a uniform
sample of 4n slots. Exponential tilting controls the reciprocal expectation,
and Mathlib's Stirling theorem gives the remaining factorial factor.

Source: https://oeis.org/A394082
-/

/-!
# A coefficient integral for the Geode at every four-arity profile

For a box of arity i its univariate occupancy polynomial is (1+w)^i−1, and
the bivariate factor adds u for the empty selection. The theorem below
recovers the source Geode coefficient as the appropriate multinomial times
the coefficient of w^s in the formal integral of the product over 0≤u≤1.
A derivative followed by endpoint evaluation verifies the source recurrence.
The final theorem expresses the original coefficient as a factorial prefactor
times a uniform finite mean over distinct slot subsets, before any asymptotic estimates.
-/

namespace GeodeIntegral
noncomputable section
open Polynomial OMA.S_oeis_a394082
abbrev W := Polynomial ℚ
abbrev P := Polynomial W

/-- Coefficient of w^s after formally integrating the outer variable on [0,1]. -/
def moment (s : ℕ) (p : P) : ℚ := p.sum (fun j a => a.coeff s / (j+1))

theorem moment_add (s : ℕ) (p q : P) : moment s (p+q)=moment s p+moment s q := by
  apply Polynomial.sum_add_index <;> simp [add_div]

private theorem moment_monomial (s k : ℕ) (a : W) : moment s (monomial k a)=a.coeff s/(k+1) := by
  apply sum_monomial_index
  simp

theorem moment_scale (s j : ℕ) (p : P) : moment s (C (j:W)*p)=j*moment s p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [mul_add,moment_add,moment_add,hp,hq,mul_add]
  | monomial k a =>
    rw [C_mul_monomial,moment_monomial,moment_monomial,coeff_natCast_mul]
    ring

theorem moment_derivative (s : ℕ) (p : P) : moment s (derivative p) =
    (p.eval 1).coeff s-(p.eval 0).coeff s := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [derivative_add,moment_add,hp,hq,eval_add,eval_add,coeff_add,coeff_add];ring
  | monomial j a =>
    rw [derivative_monomial,moment_monomial,eval_monomial,eval_monomial]
    cases j with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,one_pow,mul_one,zero_pow (by omega : k+1≠0),mul_zero,coeff_zero,sub_zero]
      rw [mul_comm, show (k:W)+1=((k+1:ℕ):W) by norm_num,coeff_natCast_mul]
      push_cast
      field_simp

/-- One box of capacity i with a marked empty-box variable. -/
def box (i : ℕ) : P := C (((1:W)+X)^i-1)+X

def profile (a b c d : ℕ) : P := box 2^a * box 3^b * box 4^c * box 5^d

theorem profile_one (a b c d : ℕ) : (profile a b c d).eval 1 =
    (1+X : W)^(2*a+3*b+4*c+5*d) := by
  simp only [profile,box,eval_mul,eval_pow,eval_add,eval_C,eval_X,sub_add_cancel]
  simp [pow_add,pow_mul]

theorem profile_zero_dvd (a b c d : ℕ) : (X:W)^(a+b+c+d) ∣ (profile a b c d).eval 0 := by
  have hh (j : ℕ) : (X:W) ∣ (box j).eval 0 := by
    rw [X_dvd_iff];simp [box,coeff_one_add_X_pow]
  simp only [profile,eval_mul,eval_pow,pow_add]
  exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (pow_dvd_pow_of_dvd (hh 2) a)
    (pow_dvd_pow_of_dvd (hh 3) b)) (pow_dvd_pow_of_dvd (hh 4) c)) (pow_dvd_pow_of_dvd (hh 5) d)

theorem profile_differentiated (a b c d : ℕ) : (profile a b c d).derivative =
    C (a:W)*profile (a-1) b c d + C (b:W)*profile a (b-1) c d +
      C (c:W)*profile a b (c-1) d + C (d:W)*profile a b c (d-1) := by
  have hb (i : ℕ) : derivative (box i) = 1 := by simp [box]
  simp only [profile,derivative_mul,derivative_pow,hb,mul_one]
  ring

theorem moment_recurrence (a b c d s : ℕ) (hs : a+b+c+d=s+1) :
    a*moment s (profile (a-1) b c d)+b*moment s (profile a (b-1) c d)+
      c*moment s (profile a b (c-1) d)+d*moment s (profile a b c (d-1)) =
      ((2*a+3*b+4*c+5*d).choose s:ℚ) := by
  have H := moment_derivative s (profile a b c d)
  have Z := X_pow_dvd_iff.mp (profile_zero_dvd a b c d) s (by omega)
  rw [profile_differentiated] at H
  simpa only [moment_add,moment_scale,profile_one,coeff_one_add_X_pow,Z,sub_zero] using H
end
end GeodeIntegral

namespace GeodeIntegral
open OMA.S_oeis_a394082 Polynomial
noncomputable section

private def scale (s a b c d : ℕ) : ℚ :=
  (s.factorial:ℚ)/(a.factorial*b.factorial*c.factorial*d.factorial)

private theorem fac_ne (n : ℕ) : (n.factorial:ℚ)≠0 := by positivity

private theorem sA (s a b c d : ℕ) : scale s (a+1) b c d * (a+1)=scale s a b c d := by
  dsimp [scale]
  simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  field_simp [fac_ne]
private theorem sB (s a b c d : ℕ) : scale s a (b+1) c d * (b+1)=scale s a b c d := by
  dsimp [scale]
  simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  field_simp [fac_ne]
private theorem sC (s a b c d : ℕ) : scale s a b (c+1) d * (c+1)=scale s a b c d := by
  dsimp [scale]
  simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  field_simp [fac_ne]
private theorem sD (s a b c d : ℕ) : scale s a b c (d+1) * (d+1)=scale s a b c d := by
  dsimp [scale]
  simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  field_simp [fac_ne]

private theorem hyper (s a b c d : ℕ) (hs : a+b+c+d=s+1) :
    scale s a b c d * (2*a+3*b+4*c+5*d).choose s = hyperCatalan a b c d := by
  let k := 2*a+3*b+4*c+5*d
  have h := Nat.choose_mul_factorial_mul_factorial (n:=k) (k:=s) (by dsimp [k];omega)
  have hh : k-s=1+a+2*b+3*c+4*d := by dsimp [k];omega
  rw [hh] at h
  have h' : (k.choose s : ℚ)*s.factorial*(1+a+2*b+3*c+4*d).factorial=k.factorial := by exact_mod_cast h
  change scale s a b c d * (k.choose s : ℚ) = (k.factorial : ℚ)/_
  dsimp [scale]
  push_cast
  field_simp [fac_ne]
  linear_combination h'

def aggregate (a b c d : ℕ) : ℚ :=
  scale (a+b+c+d) a b c d * moment (a+b+c+d) (profile a b c d)

private theorem agg_step (a b c d : ℕ) : aggregate a b c d =
    hyperCatalan (a+1) b c d -
      (if 0 < b then aggregate (a+1) (b-1) c d else 0) -
      (if 0 < c then aggregate (a+1) b (c-1) d else 0) -
      (if 0 < d then aggregate (a+1) b c (d-1) else 0) := by
  let s := a+b+c+d
  let U := scale s (a+1) b c d
  have hs : a+1+b+c+d=s+1 := by dsimp [s];omega
  have H0 := moment_recurrence (a+1) b c d s hs
  rw [Nat.add_sub_cancel] at H0
  have H : U*((a:ℚ)+1)*moment s (profile a b c d) +
      U*b*moment s (profile (a+1) (b-1) c d) +
      U*c*moment s (profile (a+1) b (c-1) d) +
      U*d*moment s (profile (a+1) b c (d-1)) = hyperCatalan (a+1) b c d := by
    rw [← hyper s _ _ _ _ hs,← H0]
    dsimp only [U]
    push_cast
    ring
  rw [show U * ((a:ℚ)+1) = scale s a b c d from sA s a b c d] at H
  have B : U*b * moment s (profile (a+1) (b-1) c d) =
      (if 0 < b then aggregate (a+1) (b-1) c d else 0) := by
    cases b with
    | zero => simp [U]
    | succ b =>
      have he : a+1+b+c+d=s := by dsimp [s];omega
      simp only [Nat.zero_lt_succ,if_true,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,aggregate,he]
      rw [show U*(↑b+1)=_ from sB s (a+1) b c d]
  have C' : U*c * moment s (profile (a+1) b (c-1) d) =
      (if 0 < c then aggregate (a+1) b (c-1) d else 0) := by
    cases c with
    | zero => simp [U]
    | succ c =>
      have he : a+1+b+c+d=s := by dsimp [s];omega
      simp only [Nat.zero_lt_succ,if_true,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,aggregate,he]
      rw [show U*(↑c+1)=_ from sC s (a+1) b c d]
  have D : U*d * moment s (profile (a+1) b c (d-1)) =
      (if 0 < d then aggregate (a+1) b c (d-1) else 0) := by
    cases d with
    | zero => simp [U]
    | succ d =>
      have he : a+1+b+c+d=s := by dsimp [s];omega
      simp only [Nat.zero_lt_succ,if_true,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,aggregate,he]
      rw [show U*(↑d+1)=_ from sD s (a+1) b c d]
  rw [B,C',D] at H
  change scale s a b c d * moment s (profile a b c d)=_
  linarith

/-- Exact coefficient integral of the canonical Geode at every profile. -/
theorem source_aggregate (a b c d : ℕ) : geode a b c d = aggregate a b c d := by
  rw [geode,agg_step]
  by_cases hb : 0 < b <;> by_cases hc : 0 < c <;> by_cases hd : 0 < d <;>
    simp only [hb,hc,hd,↓reduceIte] <;>
    first | rfl | (repeat' first | rw [source_aggregate (a+1) (b-1) c d] | rw [source_aggregate (a+1) b (c-1) d] | rw [source_aggregate (a+1) b c (d-1)])
termination_by b+c+d
decreasing_by all_goals omega

end
end GeodeIntegral

namespace GeodeIntegral
open OMA.S_oeis_a394082
theorem exact_integral (a b c d : ℕ) :
    let s := a+b+c+d
    geode a b c d = ((s.factorial:ℚ)/(a.factorial*b.factorial*c.factorial*d.factorial)) *
      moment s (box 2^a*box 3^b*box 4^c*box 5^d) :=
  source_aggregate a b c d
end GeodeIntegral

namespace GeodeIntegral
open OMA.S_oeis_a394082 Polynomial
noncomputable section

private def tag (k e : ℕ) : P := C ((X:W)^k)*(X:P)^e

private theorem box_sum (i : ℕ) : box i =
    ∑ A : Finset (Fin i), tag A.card (if A=∅ then 1 else 0) := by
  classical
  have powers : (∑ A : Finset (Fin i), (X:W)^A.card) = (1+X)^i := by
    have h := Finset.sum_powerset_apply_card (x:=(Finset.univ : Finset (Fin i))) (fun k => (X:W)^k)
    simpa [add_comm (1:W) X,add_pow,nsmul_eq_mul,mul_comm] using h
  have term (A : Finset (Fin i)) : tag A.card (if A=∅ then 1 else 0) =
      C ((X:W)^A.card)+(if A=∅ then (X:P)-1 else 0) := by
    by_cases h : A=∅ <;> simp [tag,h]
  simp only [term,Finset.sum_add_distrib,←map_sum,powers]
  simp [box];ring

private theorem moment_tag (s k e : ℕ) :
    moment s (tag k e) = if k=s then 1/((e:ℚ)+1) else 0 := by
  unfold tag
  rw [C_mul_X_pow_eq_monomial]
  unfold moment
  rw [sum_monomial_index _ _ (by simp),coeff_X_pow]
  by_cases h : k=s
  · simp [h]
  · simp [h,Ne.symm h]

private theorem moment_sum {ι : Type*} (s : ℕ) (I : Finset ι) (f : ι → P) :
    moment s (∑ i∈I,f i) = ∑ i∈I,moment s (f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [moment]
  | insert a I h ih => rw [Finset.sum_insert h,Finset.sum_insert h,moment_add,ih]

/-- Sampling all slot subsets of a fixed size, weighted by one over the number
of empty boxes plus one. Box labels are retained in the dependent family. -/
theorem sample_formula {ι : Type*} [Fintype ι] [DecidableEq ι] (cap : ι → ℕ) (s : ℕ) :
    moment s (∏ i, box (cap i)) =
    ∑ A : ((i : ι) → Finset (Fin (cap i))),
      if ∑ i, (A i).card = s then 1/((∑ i, (if A i=∅ then 1 else 0 : ℕ) : ℕ) + 1 : ℚ) else 0 := by
  classical
  simp_rw [box_sum]
  rw [Fintype.prod_sum,moment_sum]
  apply Finset.sum_congr rfl
  intro A _
  have ht : (∏ i, tag (A i).card (if A i=∅ then 1 else 0)) =
      tag (∑ i,(A i).card) (∑ i,if A i=∅ then 1 else 0) := by
    simp only [tag,Finset.prod_mul_distrib,←map_prod,Finset.prod_pow_eq_pow_sum]
  rw [ht,moment_tag]

/-- The number of dependent slot subsets with a prescribed total number of selections. -/
theorem sample_count {ι : Type*} [Fintype ι] [DecidableEq ι] (cap : ι → ℕ) (s : ℕ) :
    (Finset.univ.filter (fun A : ((i : ι) → Finset (Fin (cap i))) => (∑ i, (A i).card)=s)).card
       = (∑ i,cap i).choose s := by
  classical
  have one (i : ℕ) : (box i).eval 1 = (1+X : W)^i := by simp [box]
  have left : ((∏ i,box (cap i)).eval 1).coeff s = ((∑ i,cap i).choose s : ℚ) := by
    rw [Polynomial.eval_prod]; simp only [one,Finset.prod_pow_eq_pow_sum,coeff_one_add_X_pow]
  simp_rw [box_sum] at left
  rw [Fintype.prod_sum,Polynomial.eval_finsetSum,finsetSum_coeff] at left
  have term (A : (i : ι) → Finset (Fin (cap i))) :
      ((∏ i,tag (A i).card (if A i=∅ then 1 else 0)).eval 1).coeff s =
       (if ∑ i,(A i).card=s then (1:ℚ) else 0) := by
    rw [Polynomial.eval_prod]
    simp only [tag,eval_mul,eval_C,eval_pow,eval_X,one_pow,mul_one,Finset.prod_pow_eq_pow_sum,coeff_X_pow]
    by_cases h : (∑ i,(A i).card)=s
    · simp [h]
    · simp [h,Ne.symm h]
  simp only [term,Finset.sum_boole] at left
  exact_mod_cast left

abbrev BoxIndex (a b c d : ℕ) := Fin a ⊕ (Fin b ⊕ (Fin c ⊕ Fin d))
def capacity (a b c d : ℕ) : BoxIndex a b c d → ℕ :=
  Sum.elim (fun _ => 2) (Sum.elim (fun _ => 3) (Sum.elim (fun _ => 4) (fun _ => 5)))

/-- Geode coefficients as an unconditional nonnegative sum over distinguishable
subsets of slots across the four arities. -/
theorem source_samples (a b c d : ℕ) :
    let s := a+b+c+d
    let cap := capacity a b c d
    geode a b c d =
      ((s.factorial:ℚ)/(a.factorial*b.factorial*c.factorial*d.factorial)) *
      (∑ A : ((i : BoxIndex a b c d) → Finset (Fin (cap i))),
        if ∑ i, (A i).card=s then 1/((∑ i,(if A i=∅ then 1 else 0 : ℕ) : ℕ)+1 : ℚ)
        else 0) := by
  dsimp only
  rw [←sample_formula,exact_integral]
  congr 2
  simp [capacity,mul_assoc]

end
end GeodeIntegral

namespace GeodeIntegral
open OMA.S_oeis_a394082
noncomputable section

abbrev SlotSample (a b c d : ℕ) :=
  (i : BoxIndex a b c d) → Finset (Fin (capacity a b c d i))

def draws (a b c d : ℕ) : Finset (SlotSample a b c d) :=
  Finset.univ.filter (fun A => ∑ i,(A i).card=a+b+c+d)

def empties {a b c d : ℕ} (A : SlotSample a b c d) : ℕ :=
  ∑ i,if A i=∅ then 1 else 0

/-- The uniform mean of the reciprocal of one plus the number of empty boxes,
over all choices of exactly as many slots as there are boxes. -/
def inverseMean (a b c d : ℕ) : ℚ :=
  (∑ A∈draws a b c d, 1/((empties A:ℚ)+1))/(draws a b c d).card

theorem draws_card (a b c d : ℕ) :
    (draws a b c d).card=(2*a+3*b+4*c+5*d).choose (a+b+c+d) := by
  rw [draws,sample_count]
  congr 1
  simp [capacity,Fintype.sum_sum_type,add_assoc,Nat.mul_comm]

private theorem fac_ne' (i : ℕ) : (i.factorial:ℚ) ≠ 0 := by positivity

theorem exact_urn (a b c d : ℕ) : geode a b c d =
    ((2*a+3*b+4*c+5*d).factorial:ℚ)/
      ((a+2*b+3*c+4*d).factorial*a.factorial*b.factorial*c.factorial*d.factorial) *
      inverseMean a b c d := by
  let s := a+b+c+d
  let k := 2*a+3*b+4*c+5*d
  have hsk : s≤k := by dsimp [s,k];omega
  have hrem : k-s=a+2*b+3*c+4*d := by dsimp [s,k];omega
  have h' := Nat.choose_mul_factorial_mul_factorial hsk
  have hf : (k.choose s : ℚ)*s.factorial*(a+2*b+3*c+4*d).factorial=k.factorial := by
    rw [hrem] at h'
    exact_mod_cast h'
  have hc : (0:ℚ)<k.choose s := by exact_mod_cast Nat.choose_pos hsk
  have hsum := source_samples a b c d
  change geode a b c d=_ * (∑ A : SlotSample a b c d,
    if ∑ i,(A i).card=s then 1/((empties A:ℚ)+1) else 0) at hsum
  rw [hsum,inverseMean,draws_card]
  dsimp only [draws]
  rw [Finset.sum_filter]
  set w := ∑ A : SlotSample a b c d, if ∑ i,(A i).card=s then 1/((empties A:ℚ)+1) else 0
  change (s.factorial:ℚ)/(a.factorial*b.factorial*c.factorial*d.factorial)*w =
    (k.factorial:ℚ)/((a+2*b+3*c+4*d).factorial*a.factorial*b.factorial*c.factorial*d.factorial) *
      (w/k.choose s)
  field_simp [fac_ne',hc.ne']
  linear_combination w*hf

end
end GeodeIntegral

/-! Exponential concentration for the fixed-size Geode diagonal sample and convergence of its scaled reciprocal mean. -/

namespace GeodeIntegral
noncomputable section
def used {a b c d : ℕ} (A : SlotSample a b c d) : ℕ := ∑ i,(A i).card
def base (i : ℕ) (z : ℝ) : ℝ := (7/5:ℝ)^i-1+z

theorem tilt_sum (n : ℕ) (z : ℝ) :
    (∑ A : SlotSample n n n n,(2/5:ℝ)^used A * z^empties A) =
    (base 2 z * base 3 z * base 4 z * base 5 z)^n := by
  classical
  have single (i : ℕ) : (∑ A : Finset (Fin i), (2/5:ℝ)^A.card*z^(if A=∅ then 1 else 0 : ℕ)) = base i z := by
    have powers : (∑ A : Finset (Fin i),(2/5:ℝ)^A.card) = (7/5:ℝ)^i := by
      have h := Finset.sum_powerset_apply_card (x:=(Finset.univ : Finset (Fin i))) (fun k => (2/5:ℝ)^k)
      rw [show (7/5:ℝ)=2/5+1 by norm_num,add_pow]
      simpa [nsmul_eq_mul,mul_comm] using h
    have one (A : Finset (Fin i)) : (2/5:ℝ)^A.card*z^(if A=∅ then 1 else 0 : ℕ) =
        (2/5:ℝ)^A.card+(if A=∅ then z-1 else 0) := by by_cases h:A=∅ <;> simp [h]
    simp only [one,Finset.sum_add_distrib,powers]
    simp [base];ring
  have h := Fintype.prod_sum (fun (i : BoxIndex n n n n) (A : Finset (Fin (capacity n n n n i))) =>
      (2/5:ℝ)^A.card*z^(if A=∅ then 1 else 0 : ℕ))
  simp only [single,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum] at h
  change _ = (∑ A : SlotSample n n n n, (2/5:ℝ)^used A*z^empties A) at h
  rw [←h]
  simp [capacity,mul_pow,mul_assoc]
end
end GeodeIntegral

namespace GeodeIntegral
noncomputable section
def mass (n j : ℕ) : ℝ := ((14*n).choose j : ℝ)*(2/5:ℝ)^j

private theorem ratio {n j : ℕ} (hj : j≤14*n) :
    5*(j+1:ℝ)*mass n (j+1)=2*(14*n-j:ℝ)*mass n j := by
  have h := congrArg (fun k:ℕ => (k:ℝ)) (Nat.choose_succ_right_eq (14*n) j)
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub hj,Nat.cast_ofNat] at h
  unfold mass
  rw [pow_succ]
  linear_combination 2*(2/5:ℝ)^j*h

private theorem best_mass {n j : ℕ} (hj : j≤14*n) : mass n j ≤ mass n (4*n) := by
  have non (i:ℕ) : 0≤ mass n i := by unfold mass;positivity
  by_cases h : j≤ 4*n
  · have up (i:ℕ) (hi:j≤ i) (hh:i≤ 4*n) : mass n j≤ mass n i := by
      induction i,hi using Nat.le_induction with
      | base => rfl
      | succ i hi IH =>
        apply (IH (by omega)).trans
        apply le_of_mul_le_mul_left (a:=5*((i:ℝ)+1)) _ (by positivity)
        rw [ratio (by omega)]
        apply mul_le_mul_of_nonneg_right _ (non i)
        have t : (i:ℝ)+1≤ 4*n := by exact_mod_cast hh
        linarith
    exact up _ h le_rfl
  · have down (i:ℕ) (hi:4*n≤ i) (hh:i≤14*n) : mass n i≤ mass n (4*n) := by
      induction i,hi using Nat.le_induction with
      | base => rfl
      | succ i hi IH =>
        apply le_trans _ (IH (by omega))
        apply le_of_mul_le_mul_left (a:=5*((i:ℝ)+1)) _ (by positivity)
        rw [ratio (by omega)]
        apply mul_le_mul_of_nonneg_right _ (non i)
        have t : 4*(n:ℝ)≤ i := by exact_mod_cast hi
        linarith
    exact down _ (by omega) hj

theorem mode_bound (n : ℕ) : (7/5:ℝ)^(14*n) ≤ (14*n+1:ℝ)*mass n (4*n) := by
  rw [show (7/5:ℝ)=2/5+1 by norm_num,add_pow]
  calc
    _ = ∑ j∈Finset.range (14*n+1), mass n j := by simp [mass,mul_comm]
    _ ≤ ∑ _j∈Finset.range (14*n+1), mass n (4*n) :=
      Finset.sum_le_sum fun j hj => best_mass (by simpa using Finset.mem_range.mp hj)
    _ = _ := by simp [nsmul_eq_mul]
end
end GeodeIntegral

namespace GeodeIntegral
noncomputable section
def tiltBase (t : ℝ) := base 2 (Real.exp t)*base 3 (Real.exp t)*base 4 (Real.exp t)*base 5 (Real.exp t)
def growth (a t : ℝ) := tiltBase t / ((7/5:ℝ)^14*Real.exp (t*a))
def tail (n : ℕ) (a t : ℝ) :=
  (draws n n n n).filter fun A => 0≤t*((empties A:ℝ)-a*n)

theorem tail_bound (n : ℕ) (a t : ℝ) :
   ((tail n a t).card:ℝ) / (draws n n n n).card ≤ (14*n+1:ℝ)*(growth a t)^n := by
  classical
  let U := draws n n n n
  let S := tail n a t
  let f := fun A : SlotSample n n n n => (2/5:ℝ)^used A*(Real.exp t)^empties A
  let h := (2/5:ℝ)^(4*n)
  let v := (Real.exp (t*a))^n
  have nonA (A : SlotSample n n n n) : 0≤f A := by dsimp [f]; positivity
  have hs (A) (hA:A∈S) : h*v ≤ f A := by
    obtain ⟨hm,ht⟩ := Finset.mem_filter.mp hA
    have he : used A=4*n := by
      have H := (Finset.mem_filter.mp hm).2
      change used A=n+n+n+n at H
      omega
    dsimp [v,h,f]
    rw [he]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← Real.exp_nat_mul,← Real.exp_nat_mul,Real.exp_le_exp]
    change 0 ≤ t*((empties A:ℝ)-a*n) at ht
    nlinarith
  have total : (S.card:ℝ)*h*v ≤ (tiltBase t)^n := calc
    _ = ∑ _A∈S, h*v := by simp [nsmul_eq_mul,mul_assoc]
    _ ≤ ∑ A∈S,f A := Finset.sum_le_sum hs
    _ ≤ ∑ A,f A := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun A _ _=>nonA A)
    _ = _ := tilt_sum n (Real.exp t)
  have dc : U.card=(14*n).choose (4*n) := by
    simpa [U,show 2*n+3*n+4*n+5*n=14*n by omega,show n+n+n+n=4*n by omega] using draws_card n n n n
  have dcpos : 0<(U.card:ℝ) := by rw [dc];exact_mod_cast Nat.choose_pos (by omega : 4*n≤14*n)
  have hm : ((7/5:ℝ)^14)^n ≤ (14*n+1:ℝ)*U.card*h := by
    rw [dc,←pow_mul]
    simpa [mass,h,mul_assoc] using mode_bound n
  have hn : 0≤(S.card:ℝ) := by positivity
  have vpos : 0<v := by dsimp [v]; positivity
  have hpos : 0<h := by dsimp [h]; positivity
  change (S.card:ℝ)/U.card ≤ (14*n+1:ℝ)*(growth a t)^n
  rw [growth,div_pow,mul_pow]
  rw [div_le_iff₀ dcpos]
  rw [mul_div_assoc',div_mul_eq_mul_div,le_div_iff₀ (mul_pos (by positivity) vpos)]
  apply le_of_mul_le_mul_right (a:=h) _ hpos
  calc
    _ = (S.card:ℝ)*v*h*(((7/5:ℝ)^14)^n) := by dsimp [v];ring
    _ ≤ (S.card:ℝ)*v*h*((14*n+1:ℝ)*U.card*h) :=
      mul_le_mul_of_nonneg_left hm (mul_nonneg (mul_nonneg hn vpos.le) hpos.le)
    _ = ((S.card:ℝ)*h*v)*((14*n+1:ℝ)*U.card*h) := by ring
    _ ≤ _ := by
      have H := mul_le_mul_of_nonneg_right total (mul_nonneg (mul_nonneg (by positivity : 0≤(14*n+1:ℝ)) dcpos.le) hpos.le)
      linarith only [show (tiltBase t)^n*((14*n+1:ℝ)*U.card*h) = (14*n+1:ℝ)*(tiltBase t)^n*U.card*h by ring,H]
end
end GeodeIntegral

open Filter Topology
namespace GeodeIntegral
noncomputable section
def center : ℝ := 22200/16807

theorem growth_zero (a : ℝ) : growth a 0=1 := by norm_num [growth,tiltBase,base]

theorem growth_deriv (a : ℝ) : HasDerivAt (growth a) (center-a) 0 := by
  have h (i:ℕ) : HasDerivAt (fun t:ℝ=>base i (Real.exp t)) 1 0 := by
    simpa [base] using (Real.hasDerivAt_exp (0:ℝ)).const_add ((7/5:ℝ)^i-1)
  have den := (((hasDerivAt_id (0:ℝ)).mul_const a).exp).const_mul ((7/5:ℝ)^14)
  have H := ((((h 2).mul (h 3)).mul (h 4)).mul (h 5)).div den (by norm_num)
  apply H.congr_deriv
  simp [base,center]
  ring

theorem tilts {e : ℝ} (he : 0<e) :
    (∃ t:ℝ, 0<t ∧ 0<growth (center+e) t ∧ growth (center+e) t<1) ∧
    (∃ t:ℝ, t<0 ∧ 0<growth (center-e) t ∧ growth (center-e) t<1) := by
  have near (a : ℝ) : ∀ᶠ t in 𝓝 (0:ℝ), 0<growth a t :=
    (growth_deriv a).continuousAt.tendsto.eventually_const_lt (by rw [growth_zero];norm_num)
  constructor
  · have H := (growth_deriv (center+e)).tendsto_slope_zero_right.eventually_lt_const (show center-(center+e)<0 by linarith)
    have mem : ∀ᶠ t in 𝓝[>] (0:ℝ), 0<t := self_mem_nhdsWithin
    obtain ⟨t,ht,hv,hp⟩ := (mem.and (H.and (nhdsWithin_le_nhds (near _)))).exists
    refine ⟨t,ht,hp,?_⟩
    simp only [zero_add,growth_zero,smul_eq_mul] at hv
    have hh : 0<t⁻¹ := inv_pos.mpr ht
    by_contra! h
    exact (not_lt_of_ge (mul_nonneg hh.le (sub_nonneg.mpr h))) hv
  · have H := (growth_deriv (center-e)).tendsto_slope_zero_left.eventually_const_lt (show 0<center-(center-e) by linarith)
    have mem : ∀ᶠ t in 𝓝[<] (0:ℝ), t<0 := self_mem_nhdsWithin
    obtain ⟨t,ht,hv,hp⟩ := (mem.and (H.and (nhdsWithin_le_nhds (near _)))).exists
    refine ⟨t,ht,hp,?_⟩
    simp only [zero_add,growth_zero,smul_eq_mul] at hv
    have hh : t⁻¹<0 := inv_lt_zero.mpr ht
    by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hh.le (sub_nonneg.mpr h))) hv
end
end GeodeIntegral

open Filter Topology
namespace GeodeIntegral
noncomputable section
def scaled (n : ℕ) := (n:ℝ)*(inverseMean n n n n : ℝ)
def prob (n : ℕ) (a t : ℝ) := ((tail n a t).card:ℝ)/(draws n n n n).card
def value {n : ℕ} (A : SlotSample n n n n) : ℝ := (n:ℝ)/((empties A:ℝ)+1)

theorem scaled_eq (n:ℕ) : scaled n = (∑ A∈draws n n n n, value A) / (draws n n n n).card := by
  simp [scaled,inverseMean,value,div_eq_mul_inv,←Finset.mul_sum,mul_assoc]

private theorem dpos (n:ℕ) : 0<((draws n n n n).card:ℝ) := by
  rw [draws_card]
  exact_mod_cast Nat.choose_pos (by omega : n+n+n+n ≤ 2*n+3*n+4*n+5*n)

theorem upper_scaled {n : ℕ} (hn : 0<n) {a t:ℝ} (ha : 0<a) (ht : t<0) :
    scaled n ≤ (n:ℝ)*prob n a t+1/a := by
  classical
  let U := draws n n n n
  have un : (U.card:ℝ) ≠ 0 := (dpos n).ne'
  have hle (A : SlotSample n n n n) : value A ≤ (if 0≤t*((empties A:ℝ)-a*n) then (n:ℝ) else 0) + 1/a := by
    have he : 0≤(empties A:ℝ) := by positivity
    split_ifs with h
    · apply le_trans _ (le_add_of_nonneg_right (by positivity))
      unfold value;rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) he]
    · have v : a*n < (empties A:ℝ) := by nlinarith [le_of_not_ge h,ht]
      simp only [zero_add,value]
      rw [div_le_div_iff₀ (by positivity) ha]
      linarith
  rw [scaled_eq]
  change (∑ A∈U,value A)/(U.card:ℝ) ≤ _
  have hsum := Finset.sum_le_sum (s:=U) (fun A _=>hle A)
  rw [Finset.sum_add_distrib] at hsum
  simp only [Finset.sum_ite,Finset.sum_const,mul_zero,add_zero,nsmul_eq_mul] at hsum
  change (∑ A∈U,value A) ≤ ((tail n a t).card:ℝ)*n+U.card*(1/a) at hsum
  rw [div_le_iff₀ (dpos n)]
  unfold prob
  have eq : ((n:ℝ)*((tail n a t).card/(U.card:ℝ))+1/a)*U.card =
      ((tail n a t).card:ℝ)*n+U.card*(1/a) := by field_simp [un]
  exact hsum.trans_eq eq.symm

theorem lower_scaled {n : ℕ} (hn : 0<n) {a t:ℝ} (ha : 0<a) (ht : 0<t) :
    (1-prob n a t)/(a+1/(n:ℝ)) ≤ scaled n := by
  classical
  let U := draws n n n n
  let b := 1/(a+1/(n:ℝ))
  have bn : 0≤b := by dsimp [b];positivity
  have un : (U.card:ℝ) ≠ 0 := (dpos n).ne'
  have hle (A : SlotSample n n n n) : b ≤ value A + (if 0≤t*((empties A:ℝ)-a*n) then b else 0) := by
    split_ifs with h
    · exact le_add_of_nonneg_left (by unfold value;positivity)
    · have hn' : 0<(n:ℝ) := by exact_mod_cast hn
      have v : (empties A:ℝ)<a*n := by nlinarith [le_of_not_ge h,ht]
      simp only [add_zero,b,value]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      field_simp
      nlinarith
  have hsum := Finset.sum_le_sum (s:=U) (fun A _=>hle A)
  rw [Finset.sum_add_distrib] at hsum
  simp only [Finset.sum_ite,Finset.sum_const,mul_zero,add_zero,nsmul_eq_mul] at hsum
  change (U.card:ℝ)*b ≤ (∑ A∈U,value A) + (tail n a t).card*b at hsum
  rw [scaled_eq]
  change (1-(tail n a t).card/(U.card:ℝ))/(a+1/(n:ℝ)) ≤ (∑ A∈U,value A)/(U.card:ℝ)
  rw [le_div_iff₀ (dpos n)]
  have eq : (1-(tail n a t).card/(U.card:ℝ))/(a+1/(n:ℝ))*U.card =
      (U.card:ℝ)*b-(tail n a t).card*b := by dsimp [b];field_simp [un]
  linarith

end
end GeodeIntegral

open Filter Topology
namespace GeodeIntegral
noncomputable section
private theorem vanish {a t:ℝ} (hp : 0 < growth a t) (hr : growth a t<1) :
    Tendsto (fun n:ℕ=>(n:ℝ)*prob n a t) atTop (𝓝 0) ∧ Tendsto (fun n:ℕ=>prob n a t) atTop (𝓝 0) := by
  let r := growth a t
  have H1 := tendsto_self_mul_const_pow_of_lt_one hp.le hr
  have H2 := tendsto_pow_const_mul_const_pow_of_lt_one 2 hp.le hr
  have X : Tendsto (fun n:ℕ=>(n:ℝ)*((14*n+1:ℝ)*r^n)) atTop (𝓝 0) := by
    convert (H2.const_mul 14).add H1 using 1
    · ext n;dsimp [r];ring
    · norm_num
  have H := squeeze_zero (fun n:ℕ=>mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (show 0≤prob n a t by unfold prob;positivity))
    (fun n=>mul_le_mul_of_nonneg_left (tail_bound n a t) (Nat.cast_nonneg (α:=ℝ) n)) X
  refine ⟨H,squeeze_zero' (Eventually.of_forall fun n=>by unfold prob;positivity) ?_ H⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h : (1:ℝ)≤n := by exact_mod_cast hn
  exact le_mul_of_one_le_left (by unfold prob;positivity) h

theorem reciprocal_limit : Tendsto (fun n:ℕ=>(n:ℝ)*(inverseMean n n n n:ℝ)) atTop
    (𝓝 ((16807:ℝ)/22200)) := by
  have cp : 0<center := by norm_num [center]
  have c0 : (16807:ℝ)/22200=1/center := by norm_num [center]
  rw [c0]
  change Tendsto scaled atTop (𝓝 (1/center))
  rw [tendsto_order]
  constructor
  · intro b hb
    have C : ContinuousAt (fun e:ℝ=>1/(center+e)) 0 := by fun_prop (disch:=positivity)
    have T : ∀ᶠ e in 𝓝 (0:ℝ), b<1/(center+e) := C.tendsto.eventually_const_lt (by simpa using hb)
    have M : ∀ᶠ e in 𝓝[>] (0:ℝ), 0<e := self_mem_nhdsWithin
    obtain ⟨e,he,hb'⟩ := (M.and (nhdsWithin_le_nhds T)).exists
    obtain ⟨t,ht,hp,hr⟩ := (tilts he).1
    have H := (vanish hp hr).2
    have V := (tendsto_const_nhds (x:=center+e)).add (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ))
    have LT := ((tendsto_const_nhds (x:=(1:ℝ))).sub H).div V (by simpa using (show center+e≠0 by positivity))
    simp only [sub_zero,add_zero] at LT
    filter_upwards [LT.eventually_const_lt hb',eventually_ge_atTop 1] with n h hn
    exact h.trans_le (lower_scaled (by omega) (by positivity) ht)
  · intro b hb
    have C : ContinuousAt (fun e:ℝ=>1/(center-e)) 0 := by fun_prop (disch:=positivity)
    have T : ∀ᶠ e in 𝓝 (0:ℝ), 1/(center-e)<b := C.tendsto.eventually_lt_const (by simpa using hb)
    have T' : ∀ᶠ e in 𝓝 (0:ℝ), e<center := gt_mem_nhds cp
    have M : ∀ᶠ e in 𝓝[>] (0:ℝ), 0<e := self_mem_nhdsWithin
    obtain ⟨e,he,hb',he'⟩ := (M.and (nhdsWithin_le_nhds (T.and T'))).exists
    obtain ⟨t,ht,hp,hr⟩ := (tilts he).2
    have H := (vanish hp hr).1
    have LT := H.add (tendsto_const_nhds (x:=1/(center-e)))
    rw [zero_add] at LT
    filter_upwards [LT.eventually_lt_const hb',eventually_ge_atTop 1] with n h hn
    exact (upper_scaled (by omega) (by linarith) ht).trans_lt h

end
end GeodeIntegral

namespace GeodeStirling
open Filter Topology Stirling

private theorem factorial_scale {k n : ℕ} (hk : 0<k) (hn : 0<n) :
    ((k*n).factorial : ℝ) = stirlingSeq (k*n) * Real.sqrt k * Real.sqrt (2*n) *
      (((k:ℝ)^k)^n * (((n:ℝ)/Real.exp 1)^n)^k) := by
  have T : stirlingSeq (k*n) * (Real.sqrt (2*(k*n:ℕ)) *
      (((k*n:ℕ):ℝ)/Real.exp 1)^(k*n)) = (k*n).factorial := by
    unfold stirlingSeq
    field_simp
  rw [← T]
  push_cast
  rw [show 2*((k:ℝ)*n) = k*(2*n) by ring,Real.sqrt_mul (by positivity)]
  rw [show (k:ℝ)*n/Real.exp 1 = k*(n/Real.exp 1) by ring,mul_pow,
    pow_mul, Nat.mul_comm k n, pow_mul]
  ring

private theorem normalized_eq {n : ℕ} (hn : 0<n) :
    (n:ℝ)^2 * (14*n).factorial / ((10*n).factorial * (n.factorial:ℝ)^4) /
       (((14:ℝ)^14/10^10)^n) =
    Real.sqrt (7/5) / 4 * (stirlingSeq (14*n) / (stirlingSeq (10*n) * stirlingSeq n^4)) := by
  have f1 := factorial_scale (k:=1) (n:=n) (by decide) hn
  simp only [Nat.cast_one,Real.sqrt_one,mul_one,one_pow,one_mul,pow_one] at f1
  rw [factorial_scale (k:=14) (by decide) hn, factorial_scale (k:=10) (by decide) hn,f1]
  have s : Real.sqrt (7/5) * Real.sqrt 10 = Real.sqrt 14 := by
    rw [← Real.sqrt_mul (by norm_num)];norm_num
  have t : (Real.sqrt (2*(n:ℝ)))^4=4*(n:ℝ)^2 := by
    rw [show 4=2*2 by decide,pow_mul,Real.sq_sqrt (by positivity)];ring
  have sn : 0 < stirlingSeq n := by
    cases n with
    | zero => omega
    | succ n => exact stirlingSeq'_pos n
  have sk : 0 < stirlingSeq (10*n) := by
    have := sqrt_pi_le_stirlingSeq (n:=10*n) (by positivity)
    exact lt_of_lt_of_le (Real.sqrt_pos.mpr Real.pi_pos) this
  push_cast
  rw [← s,div_pow ((14:ℝ)^14) (10^10) n]
  have hpA : 0 < (((14:ℝ)^14)^n) := by positivity
  have hpB : 0 < (((10:ℝ)^10)^n) := by positivity
  have hpZ : 0 < (((n:ℝ)/Real.exp 1)^n) := by positivity
  generalize (((14:ℝ)^14)^n) = A at hpA ⊢
  generalize (((10:ℝ)^10)^n) = B at hpB ⊢
  generalize (((n:ℝ)/Real.exp 1)^n) = Z at hpZ ⊢
  have hroot : 0 < Real.sqrt (2*(n:ℝ)) := by positivity
  field_simp [ne_of_gt hpA,ne_of_gt hpB,ne_of_gt hpZ,ne_of_gt sn,ne_of_gt sk,ne_of_gt hroot]
  rw [mul_comm (n:ℝ) 2,t]
  ring

/-- The Stirling factor for the full four-arity diagonal. -/
theorem diagonal_factor :
    Tendsto (fun n : ℕ => (n:ℝ)^2 * (14*n).factorial /
      ((10*n).factorial * (n.factorial:ℝ)^4) / (((14:ℝ)^14/10^10)^n))
      atTop (𝓝 (Real.sqrt (7/5)/(4*Real.pi^2))) := by
  have H := tendsto_stirlingSeq_sqrt_pi
  have Hk (k : ℕ) (hk : 0<k) : Tendsto (fun n : ℕ => stirlingSeq (k*n)) atTop (𝓝 (Real.sqrt Real.pi)) :=
    H.comp (tendsto_atTop_mono (fun n : ℕ => by nlinarith : ∀ n : ℕ, n≤k*n) tendsto_id)
  have HP := Real.sqrt_pos.mpr Real.pi_pos
  have V := (Hk 14 (by decide)).div ((Hk 10 (by decide)).mul (H.pow 4)) (by positivity)
  have R := (tendsto_const_nhds (x:=Real.sqrt (7/5)/4)).mul V
  have S : Real.sqrt (7/5)/4 * (Real.sqrt Real.pi/(Real.sqrt Real.pi * Real.sqrt Real.pi^4)) =
      Real.sqrt (7/5)/(4*Real.pi^2) := by
    rw [show Real.sqrt Real.pi^4=Real.pi^2 from (pow_mul (Real.sqrt Real.pi) 2 2).trans (congrArg (fun x:ℝ=>x^2) (Real.sq_sqrt Real.pi_pos.le))]
    field_simp
  rw [S] at R
  exact R.congr' (eventually_atTop.2 ⟨1,fun n hn => (normalized_eq (by omega : 0<n)).symm⟩)

end GeodeStirling

namespace GeodeAsymptotic
open Filter Topology GeodeIntegral OMA.S_oeis_a394082
/-- The diagonal has the explicit positive leading constant of the Geode asymptotic. -/
theorem exact_constant : Tendsto
    (fun n : ℕ => (n:ℝ)^3 * (a n:ℝ) / (((14:ℝ)^14/10^10)^n))
    atTop (𝓝 (16807*Real.sqrt (7/5)/(88800*Real.pi^2))) := by
  have T := GeodeStirling.diagonal_factor.mul reciprocal_limit
  rw [show Real.sqrt (7/5)/(4*Real.pi^2) * ((16807:ℝ)/22200) =
      16807*Real.sqrt (7/5)/(88800*Real.pi^2) by ring] at T
  apply T.congr' (Eventually.of_forall fun n=>?_)
  have E := exact_urn n n n n
  have h14 : 2*n+3*n+4*n+5*n=14*n := by omega
  have h10 : n+2*n+3*n+4*n=10*n := by omega
  rw [h14,h10] at E
  change _=(n:ℝ)^3*(geode n n n n : ℝ)/_
  rw [E]
  push_cast
  ring
end GeodeAsymptotic

theorem OMA.solution : type_of% @OMA.S_oeis_a394082.main :=
  ⟨_,by positivity,GeodeAsymptotic.exact_constant⟩
