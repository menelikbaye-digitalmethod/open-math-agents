import OMAStatements.S_mo_491655
import Mathlib

/-!
# Two bivariate periods for Zhi-Wei Sun's Apéry-type congruences

Source: https://mathoverflow.net/questions/491655 and OEIS A383274.
The original two-binomial sum is the constant term of a three-variable
Laurent polynomial Λ raised to n. Subtracting 1 and taking the constant
term in z gives a bivariate central trinomial moment. The exact Newton
expansion gives the unweighted sum. In characteristic p the two top moments
are powers of the trinomial discriminant, which gives the weighted trace.
-/

noncomputable section
namespace OMA.R_mo_491655_R1
open Finset LaurentPolynomial AddMonoidAlgebra
open scoped BigOperators

/-- The integer bivariate periods have the three predicted CM values modulo p². -/
def H1 : Prop := ∀ p : ℕ, p.Prime → Odd p →
  let xu : LaurentPolynomial (LaurentPolynomial ℤ) := (1+T 1)*(1+2*T (-1))
  let xv : LaurentPolynomial (LaurentPolynomial ℤ) := (1+T 1)*2*T (-1)
  let yu : LaurentPolynomial (LaurentPolynomial ℤ) := C ((1+T 1)*(1+2*T (-1)))
  let yv : LaurentPolynomial (LaurentPolynomial ℤ) := C ((1+T 1)*2*T (-1))
  let A := xu*yu+xv*yv-1
  let B := xv*yu
  let E := xu*yv
  let seq (k : ℕ) : LaurentPolynomial (LaurentPolynomial ℤ) := ∑ j ∈ range (k/2+1),
    (k.choose (2*j):LaurentPolynomial (LaurentPolynomial ℤ))*(Nat.centralBinom j:LaurentPolynomial (LaurentPolynomial ℤ))*(B*E)^j*A^(k-2*j)
  let S := ∑ k ∈ range p, (p.choose (k+1):ℤ)*(((seq k).coeff 0).coeff 0)
  (∀ x y : ℤ, (p%20=1 ∨ p%20=9) → (p:ℤ)=x^2+5*y^2 → S ≡ 4*x^2-2*p [ZMOD (p:ℤ)^2]) ∧
  (∀ x y : ℤ, (p%20=3 ∨ p%20=7) → 2*(p:ℤ)=x^2+5*y^2 → S ≡ 2*x^2-2*p [ZMOD (p:ℤ)^2]) ∧
  ((p%20=11 ∨ p%20=13 ∨ p%20=17 ∨ p%20=19) → S ≡ 0 [ZMOD (p:ℤ)^2])

/-- The discriminant period vanishes modulo p when −5 splits. -/
def H2 : Prop := ∀ p m : ℕ, p.Prime → 2*m+1=p → (p%20=1 ∨ p%20=3 ∨ p%20=7 ∨ p%20=9) →
  let xu : LaurentPolynomial (LaurentPolynomial ℤ) := (1+T 1)*(1+2*T (-1))
  let xv : LaurentPolynomial (LaurentPolynomial ℤ) := (1+T 1)*2*T (-1)
  let yu : LaurentPolynomial (LaurentPolynomial ℤ) := C ((1+T 1)*(1+2*T (-1)))
  let yv : LaurentPolynomial (LaurentPolynomial ℤ) := C ((1+T 1)*2*T (-1))
  let A := xu*yu+xv*yv-1
  let B := xv*yu
  let E := xu*yv
  let D := A^2-4*B*E
  let W : ℤ := -3*(((D^m).coeff 0).coeff 0)-8*(((A*D^(m-1)).coeff 0).coeff 0)
  W ≡ 0 [ZMOD (p:ℤ)]

-- Hockey-stick summation gives the integer Newton moments. Differentiation in characteristic p isolates the two top moments.
theorem geom_newton  {R : Type} [CommRing R] (v : R) (m : ℕ) :
    ∑ n ∈ range m, v^n = ∑ k ∈ range m, (m.choose (k+1):R)*(v-1)^k := by
  have h := congrArg (Polynomial.eval (v-1))
    (Polynomial.geom_sum_X_comp_X_add_one_eq_sum (R:=R) m)
  simpa [Polynomial.eval_comp,Polynomial.eval_finsetSum,Polynomial.eval_pow] using h

theorem geom_weighted  (p : ℕ) [Fact p.Prime] :
   (∑ n ∈ range p, (8*(n:Polynomial (ZMod p))+5)*Polynomial.X^n) =
     -3*(Polynomial.X-1)^(p-1)-8*(Polynomial.X-1)^(p-2) := by
  have hp := (Fact.out : p.Prime).two_le
  have hx : (Polynomial.X:Polynomial (ZMod p)) - 1 ≠ 0 :=
    by simpa using Polynomial.X_sub_C_ne_zero (1:ZMod p)
  have hg : (∑ n ∈ range p,(Polynomial.X:Polynomial (ZMod p))^n) = (Polynomial.X-1)^(p-1) := by
    apply mul_right_cancel₀ hx
    rw [geom_sum_mul,← pow_succ,show p-1+1=p by omega,sub_pow_char,one_pow]
  have hd := congrArg Polynomial.derivative hg
  simp only [Polynomial.derivative_sum,Polynomial.derivative_pow,Polynomial.derivative_X,Polynomial.derivative_sub,Polynomial.derivative_one,sub_zero,mul_one] at hd
  have hn : ((p-1:ℕ):Polynomial (ZMod p)) = -1 := by
    rw [Nat.cast_sub (by omega : 1≤p),Nat.cast_one,CharP.cast_eq_zero _ p,zero_sub]
  have hh (i : ℕ) : (Polynomial.X:Polynomial (ZMod p))*((i:Polynomial (ZMod p))*Polynomial.X^(i-1)) = (i:Polynomial (ZMod p))*Polynomial.X^i := by
    cases i with
    | zero => simp
    | succ n => simp only [Nat.succ_sub_one,pow_succ]; ring
  have dh := congrArg (fun z : Polynomial (ZMod p) => Polynomial.X*z) hd
  simp only [Finset.mul_sum,Polynomial.C_eq_natCast,hh,hn] at dh
  have he : (Polynomial.X-1:Polynomial (ZMod p))^(p-1) = (Polynomial.X-1)^(p-2)*(Polynomial.X-1) := by
    rw [← pow_succ]; congr 1; omega
  calc
    _ = 8*(∑ n ∈ range p, (n:Polynomial (ZMod p))*Polynomial.X^n)+5*(∑ n ∈ range p, Polynomial.X^n) := by
      simp only [Finset.mul_sum,← Finset.sum_add_distrib]; apply sum_congr rfl; intros; ring
    _ = _ := by
      rw [dh,hg,he]
      change 8*(Polynomial.X*(-1*(Polynomial.X-1)^(p-2)))+5*((Polynomial.X-1)^(p-2)*(Polynomial.X-1)) = _
      ring

theorem cast_ne {p : ℕ} [Fact p.Prime]  {k : ℕ} (hk : k<p) (h0 : k≠0) : (k:ZMod p)≠0 := by
  rw [ne_eq,ZMod.natCast_eq_zero_iff]
  exact fun hd => (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hd).not_gt hk

-- Evaluate the required ordinary and central binomial coefficients in characteristic p.
theorem choose_top {p : ℕ} [Fact p.Prime]  (k : ℕ) (hk : k < p) : ((p-1).choose k : ZMod p) = (-1)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : k < p := by omega
    have hz := cast_ne hk (Nat.succ_ne_zero k)
    have h := congrArg (fun t:ℕ => (t:ZMod p)) (Nat.choose_succ_right_eq (p-1) k)
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,
      Nat.cast_sub (show k≤p-1 by omega),Nat.cast_sub (show 1 ≤ p by omega),ZMod.natCast_self,
      zero_sub,ih h1] at h
    apply mul_right_cancel₀ hz
    simp only [Nat.cast_succ]
    calc
      _ = (-1:ZMod p)^k * (-1-(k:ZMod p)) := h
      _ = _ := by simp only [pow_succ]; ring

theorem choose_second {p : ℕ} [Fact p.Prime]  (k : ℕ) (hk : k ≤ p-2) :
    ((p-2).choose k : ZMod p) = (-1)^k*((k:ZMod p)+1) := by
  have hp := (Fact.out : p.Prime).two_le
  have he : p-2+1=p-1 := by omega
  have h := congrArg (fun t:ℕ => (t:ZMod p)) (Nat.choose_mul_succ_eq (p-2) k)
  simp only [he,Nat.cast_mul,Nat.cast_sub (show k ≤ p-1 by omega),choose_top (p:=p) k (by omega),
    Nat.cast_sub (show 1 ≤ p by omega),ZMod.natCast_self,Nat.cast_one,zero_sub] at h
  linear_combination -h

theorem half_mod {p : ℕ} [Fact p.Prime]  (m : ℕ) (hm : 2*m+1=p) : 2*(m:ZMod p) = -1 := by
  have h := congrArg (fun t:ℕ => (t:ZMod p)) hm
  push_cast at h
  rw [ZMod.natCast_self] at h
  linear_combination h

theorem central_half {p : ℕ} [Fact p.Prime]  (m : ℕ) (hm : 2*m+1=p) (k : ℕ) (hk : k ≤ m) :
    (Nat.centralBinom k : ZMod p) = (-4)^k*(m.choose k:ZMod p) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hz := cast_ne (p:=p) (k:=k+1) (by omega) (by omega)
    have hc := congrArg (fun t:ℕ => (t:ZMod p)) (Nat.succ_mul_centralBinom_succ k)
    have hb := congrArg (fun t:ℕ => (t:ZMod p)) (Nat.choose_succ_right_eq m k)
    have hh := half_mod m hm
    push_cast [Nat.cast_sub (by omega : k ≤ m)] at hc hb
    rw [ih (by omega)] at hc
    apply mul_left_cancel₀ hz
    simp only [Nat.cast_succ,pow_succ]
    calc
      _ = 2*(2*(k:ZMod p)+1)*((-4)^k*(m.choose k:ZMod p)) := hc
      _ = _ := by
        linear_combination 2*((-4:ZMod p)^k)*(m.choose k:ZMod p)*hh + 4*((-4:ZMod p)^k)*hb

theorem central_lower {p : ℕ} [Fact p.Prime]  (m : ℕ) (hm : 2*m+1=p) (k : ℕ) (hk : k < m) :
    ((2*k+1:ℕ):ZMod p)*(Nat.centralBinom k:ZMod p) = (-4)^k*((m-1).choose k:ZMod p) := by
  have hh := half_mod m hm
  have hb := congrArg (fun t:ℕ => (t:ZMod p)) (Nat.choose_mul_succ_eq (m-1) k)
  rw [show m-1+1=m by omega] at hb
  push_cast [Nat.cast_sub (by omega : k ≤ m)] at hb
  rw [central_half m hm k (by omega)]
  push_cast
  linear_combination ((-4:ZMod p)^k)*((m.choose k:ZMod p)-((m-1).choose k:ZMod p))*hh +
    2*((-4:ZMod p)^k)*hb

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem main : H1 → H2 → type_of% @OMA.S_mo_491655.main := by
  intro unweighted weighted p pp odd
  let _ : Fact p.Prime := ⟨pp⟩
  -- Constant-term extraction in one Laurent variable.
  let ct {R : Type} [CommRing R]  : LaurentPolynomial R →+ R := (Finsupp.applyAddHom (0:ℤ)).comp AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom
  have ct_apply {R : Type} [CommRing R]  (f : LaurentPolynomial R) : ct f = f.coeff 0 := rfl
  have ct_C_right {R : Type} [CommRing R]  (f : LaurentPolynomial R) (r : R) : ct (f * C r) = ct f * r := by
    rw [← single_eq_C]
    exact AddMonoidAlgebra.coeff_mul_single_zero _ _ _
  have ct_C_left {R : Type} [CommRing R]  (r : R) (f : LaurentPolynomial R) : ct (C r * f) = r * ct f := by
    rw [mul_comm,ct_C_right,mul_comm]
  have coeff_pos {R : Type} [CommRing R]  (n i : ℕ) :
      (((1+T 1 : LaurentPolynomial R)^n).coeff (i:ℤ)) = (n.choose i:R) := by
    let p : Polynomial R := (1+Polynomial.X)^n
    have h : (Polynomial.toLaurent p : LaurentPolynomial R) = (1+T 1)^n := by simp [p]
    rw [← h,coeff_toLaurent]
    change (Finsupp.mapDomain (Nat.castEmbedding : ℕ ↪ ℤ) p.toFinsupp.coeff) (Nat.castEmbedding i) = _
    rw [Finsupp.mapDomain_apply Nat.castEmbedding.injective]
    exact Polynomial.coeff_one_add_X_pow R n i
  have shift {R : Type} [CommRing R]  (f : LaurentPolynomial R) (r : R) (i : ℕ) :
      ct (f * (C r * T (-(i:ℤ)))) = f.coeff i * r := by
    rw [← single_eq_C_mul_T,ct_apply,AddMonoidAlgebra.coeff_mul_single_apply]
    simp
  let binBlock {R : Type} [CommRing R]  (u : R) : LaurentPolynomial R := (1+T 1)*(1+C u*T (-1))
  have block_ct {R : Type} [CommRing R]  (u : R) (n : ℕ) :
      ct ((binBlock u)^n) = ∑ i ∈ range (n+1), (n.choose i:R)^2*u^i := by
    classical
    dsimp only [binBlock]; rw [mul_pow,add_comm (1:LaurentPolynomial R) (C u*T (-1)),add_pow (C u*T (-1)) 1,Finset.mul_sum,map_sum]
    apply sum_congr rfl
    intro i _
    simp only [mul_pow,T_pow,mul_neg_one,one_pow,mul_one]
    have hc : ((n.choose i : ℕ) : LaurentPolynomial R) = C (n.choose i : R) := by simp
    rw [hc]
    rw [show C u ^ i * T (-(i:ℤ)) * C (n.choose i:R) =
        C (u^i*(n.choose i:R))*T (-(i:ℤ)) by rw [map_mul,map_pow]; ring,shift,coeff_pos]
    ring
  have mixed_ct {R : Type} [CommRing R]  (i j : ℕ) :
      ct ((1+T 1 : LaurentPolynomial R)^i * (1+T (-1))^j) = ((i+j).choose i : R) := by
    have hm : (1+T (-1) : LaurentPolynomial R) = (1+T 1)*T (-1) := by
      rw [add_mul,one_mul,← T_add]
      norm_num [T_zero,add_comm]
    rw [hm,mul_pow,T_pow,mul_neg_one,← mul_assoc,← pow_add]
    have hh := shift (R:=R) ((1+T 1)^ (i+j)) 1 j
    simp only [map_one,one_mul,mul_one] at hh
    rw [hh,coeff_pos]
    rw [Nat.choose_symm_add (a:=i) (b:=j)]
  let zp  : LaurentPolynomial ℤ := 2*(1+T 1)
  let zm  : LaurentPolynomial ℤ := 2*(1+T (-1))
  -- The coefficient of x⁰y⁰z⁰ in this Laurent polynomial to the n-th power is the original aₙ(2).
  let lambda  : LaurentPolynomial (LaurentPolynomial (LaurentPolynomial ℤ)) := binBlock (C zp) * C (binBlock zm)
  let period  : LaurentPolynomial (LaurentPolynomial (LaurentPolynomial ℤ)) →+ ℤ := ct.comp (ct.comp ct)
  have scalar_ct  {R : Type} [CommRing R] (c : ℕ) (u : LaurentPolynomial R) :
      ct ((c:LaurentPolynomial R)*u) = (c:R)*ct u := by
    rw [show (c:LaurentPolynomial R)=C (c:R) by simp,ct_C_left]
  have oneLayer  (n : ℕ) :
    ct (lambda^n) = ∑ i ∈ range (n+1),
      C ((n.choose i:LaurentPolynomial ℤ)^2*zp^i) * (binBlock zm)^n := by
    dsimp only [lambda]; rw [mul_pow (binBlock (C zp)) (C (binBlock zm)) n,← map_pow,ct_C_right,block_ct,Finset.sum_mul]
    apply sum_congr rfl
    intro i _
    simp
  have period_eq  (n : ℕ) : period (lambda^n) = OMA.S_mo_491655.a n := by
    change ct (ct (ct (lambda^n))) = _
    rw [oneLayer,map_sum,map_sum,OMA.S_mo_491655.a]
    apply sum_congr rfl
    intro i _
    rw [ct_C_left,block_ct,Finset.mul_sum,map_sum]
    apply sum_congr rfl
    intro j _
    let m := n.choose i^2 * n.choose j^2 * 2^(i+j)
    have hm : ((n.choose i:LaurentPolynomial ℤ)^2*zp^i)*((n.choose j:LaurentPolynomial ℤ)^2*zm^j) =
        (m:LaurentPolynomial ℤ)*((1+T 1)^i * (1+T (-1))^j) := by
      simp only [m,zp,zm,mul_pow,pow_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
      ring
    rw [hm,scalar_ct,mixed_ct]
    simp only [m,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    ring
  let moment  (k : ℕ) : ℤ := period ((lambda-1)^k)
  have sum_exact  (p : ℕ) :
      ∑ n ∈ range p, OMA.S_mo_491655.a n =
      ∑ k ∈ range p, (p.choose (k+1):ℤ)*moment k := by
    simp_rw [← period_eq]
    rw [← map_sum,geom_newton lambda p,map_sum]
    apply sum_congr rfl
    intro k _
    simpa only [moment,nsmul_eq_mul,Nat.cast_mul] using
      period.map_nsmul (p.choose (k+1)) ((lambda-1)^k)
  -- Swap two Laurent variables while preserving their joint constant coefficient.
  let swapL {R : Type} [CommRing R]  : LaurentPolynomial (LaurentPolynomial R) ≃+* LaurentPolynomial (LaurentPolynomial R) :=
    (AddMonoidAlgebra.curryRingEquiv (R:=R) (M:=ℤ) (N:=ℤ)).symm.trans
      ((AddMonoidAlgebra.domCongr R R (AddEquiv.prodComm : (ℤ×ℤ) ≃+ (ℤ×ℤ))).toRingEquiv.trans
        AddMonoidAlgebra.curryRingEquiv)
  have swap_single {R : Type} [CommRing R]  (i j : ℤ) (v : R) :
      swapL (single i (single j v)) = single j (single i v) := by
    simp [swapL,-single_eq_C_mul_T]
  have at_swap {R : Type} [CommRing R]  (f : LaurentPolynomial (LaurentPolynomial R)) (i j : ℤ) :
      (((swapL f).coeff i).coeff j) = (f.coeff j).coeff i := by
    induction f using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp [ha,hb]
    | single a u =>
      induction u using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add g h hg hh => simpa only [AddMonoidAlgebra.single_add,map_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply] using congrArg₂ (·+·) hg hh
      | single b r =>
        rw [swap_single]
        simp only [AddMonoidAlgebra.coeff_single,Finsupp.single_apply]
        by_cases bi : b=i <;> by_cases aj : a=j <;> simp [bi,aj,-single_eq_C_mul_T,AddMonoidAlgebra.coeff_single]
  have swap_T {R : Type} [CommRing R]  (i : ℤ) : swapL (T i : LaurentPolynomial (LaurentPolynomial R)) = C (T i) := by
    change swapL (single i (single 0 1)) = single 0 (single i 1)
    exact swap_single ..
  have swap_CT {R : Type} [CommRing R]  (i : ℤ) : swapL (C (T i) : LaurentPolynomial (LaurentPolynomial R)) = T i := by
    change swapL (single 0 (single i 1)) = single i (single 0 1)
    exact swap_single ..
  have swap_CC {R : Type} [CommRing R]  (r : R) : swapL (C (C r)) = C (C r) := swap_single 0 0 r
  let innerSwap  : LaurentPolynomial (LaurentPolynomial (LaurentPolynomial ℤ)) →+* LaurentPolynomial (LaurentPolynomial (LaurentPolynomial ℤ)) :=
    AddMonoidAlgebra.mapRingHom ℤ swapL.toRingHom
  have inner_C  (f : LaurentPolynomial (LaurentPolynomial ℤ)) : innerSwap (C f) = C (swapL f) := by
    exact AddMonoidAlgebra.mapRingHom_single ..
  have inner_T  (i : ℤ) : innerSwap (T i) = T i := by
    simp [innerSwap,T,-single_eq_C_mul_T]
  let rotateV  : LaurentPolynomial (LaurentPolynomial (LaurentPolynomial ℤ)) →+* LaurentPolynomial (LaurentPolynomial (LaurentPolynomial ℤ)) := swapL.toRingHom.comp innerSwap
  have rotate_period  (f) : period (rotateV f) = period f := by
    change ((((swapL (innerSwap f)).coeff 0).coeff 0).coeff 0) = _
    rw [at_swap]
    change (((AddMonoidAlgebra.mapRingHom ℤ swapL.toRingHom f).coeff 0).coeff 0).coeff 0 = _
    rw [AddMonoidAlgebra.coeff_mapRingHom]
    exact at_swap _ _ _
  -- In the outer variable z only the exponents −1, 0 and 1 occur.
  let tri {R : Type} [CommRing R]  (a b c : R) : LaurentPolynomial R := C a + (C b*T 1 + C c*T (-1))
  have ct_mono {R : Type} [CommRing R]  (r : R) (v : ℤ) :
      ct (C r*T v) = if v=0 then r else 0 := by
    rw [← single_eq_C_mul_T,ct_apply]
    exact Finsupp.single_apply
  have pairTerm {R : Type} [CommRing R]  (b c : R) (m i : ℕ) (hi : i ≤ m) :
      ct ((C b*T 1)^i * (C c*T (-1))^(m-i) * (m.choose i : LaurentPolynomial R)) =
      if 2*i=m then (m.choose i:R)*(b*c)^i else 0 := by
    have hc : ((m.choose i : ℕ) : LaurentPolynomial R) = C (m.choose i : R) := by simp
    have z : ((m-i : ℕ):ℤ) = (m:ℤ)-i := Nat.cast_sub hi
    rw [hc]
    have he : (C b*T 1)^i * (C c*T (-1))^(m-i)*C (m.choose i:R) =
        C ((m.choose i:R)*b^i*c^(m-i))*T ((i:ℤ)-(m-i:ℕ)) := by
      simp only [mul_pow,T_pow,mul_one,mul_neg_one,T_sub,map_mul,map_pow]
      ring
    rw [he,ct_mono]
    by_cases hm : 2*i=m
    · have hzero : (i:ℤ)-(m-i:ℕ)=0 := by omega
      rw [if_pos hzero,if_pos hm,show m-i=i by omega,mul_pow]
      ring
    · rw [if_neg (by omega),if_neg hm]
  have sided {R : Type} [CommRing R]  (b c : R) (m : ℕ) :
      ct ((C b*T 1+C c*T (-1))^m) =
        if 2*(m/2)=m then (m.choose (m/2):R)*(b*c)^(m/2) else 0 := by
    rw [add_pow,map_sum]
    rw [sum_eq_single (m/2)]
    · exact pairTerm _ _ _ _ (Nat.div_le_self _ _)
    · intro i hi hne
      rw [pairTerm _ _ _ _ (by simpa using hi),if_neg (by omega)]
    · simp [Nat.lt_succ_of_le (Nat.div_le_self m 2)]
  have tri_ct {R : Type} [CommRing R]  (a b c : R) (n : ℕ) :
      ct ((tri a b c)^n) =
        ∑ j ∈ range (n/2+1),
          (n.choose (2*j):R)*(Nat.centralBinom j:R)*(b*c)^j*a^(n-2*j) := by
    dsimp only [tri]; rw [add_comm,add_pow,map_sum]
    let f (m : ℕ) : R := (if 2*(m/2)=m then (m.choose (m/2):R)*(b*c)^(m/2) else 0)*a^(n-m)*(n.choose m:R)
    trans ∑ m ∈ range (n+1), f m
    · apply sum_congr rfl
      intro m _
      have hc : ((n.choose m:ℕ):LaurentPolynomial R)=C (n.choose m:R) := by simp
      rw [hc,ct_C_right,← map_pow,ct_C_right,sided]
    · symm
      apply Finset.sum_bij_ne_zero (fun j _ _ => 2*j)
      · intro j hj _; simp only [mem_range] at *; omega
      · intro i _ _ j _ _ e; omega
      · intro m hm hn
        have he : 2*(m/2)=m := by
          by_contra h
          simp [f,h] at hn
        exact ⟨m/2,by simp only [mem_range] at *; omega,by
          intro h
          apply hn
          simp only [f,if_pos he]
          rw [← he] at *
          simp only [Nat.mul_div_cancel_left _ (by decide : 0<2)] at *
          simpa [Nat.centralBinom,mul_assoc,mul_comm,mul_left_comm] using h,he⟩
      · intro j hj _
        dsimp [f]
        simp [Nat.centralBinom,mul_comm,mul_left_comm]
  -- Collect the z-coefficients of Λ−1 in the remaining variables x and y.
  let xU  : LaurentPolynomial (LaurentPolynomial ℤ) := (1+T 1)*(1+2*T (-1))
  let xV  : LaurentPolynomial (LaurentPolynomial ℤ) := (1+T 1)*2*T (-1)
  let yU  : LaurentPolynomial (LaurentPolynomial ℤ) := C ((1+T 1)*(1+2*T (-1)))
  let yV  : LaurentPolynomial (LaurentPolynomial ℤ) := C ((1+T 1)*2*T (-1))
  let mid  : LaurentPolynomial (LaurentPolynomial ℤ) := xU*yU+xV*yV-1
  let high  : LaurentPolynomial (LaurentPolynomial ℤ) := xV*yU
  let low  : LaurentPolynomial (LaurentPolynomial ℤ) := xU*yV
  have cross  {R : Type} [CommRing R] (A B D E : R) :
      (C A+C B*T 1)*(C D+C E*T (-1))-1 =
        tri (A*D+B*E-1) (B*D) (A*E) := by
    have h : (T 1:LaurentPolynomial R)*T (-1)=1 := by rw [← T_add]; norm_num [T_zero]
    have hb : C B*T 1*(C E*T (-1)) = C B*C E := by
      calc
        _ = C B*C E*(T 1*T (-1)) := by ring
        _ = _ := by rw [h,mul_one]
    rw [add_mul,mul_add,mul_add,hb]
    simp only [tri,map_sub,map_add,map_mul,map_one]
    ring
  have rotate_lambda  : rotateV (lambda-1) = tri mid high low := by
    have hrot : rotateV (lambda-1) =
        (C xU+C xV*T 1)*(C yU+C yV*T (-1))-1 := by
      simp only [rotateV,RingHom.comp_apply,lambda,map_sub,map_mul,map_one,binBlock,map_add,inner_C,inner_T,
         zp,zm,map_ofNat,RingEquiv.toRingHom_eq_coe,RingEquiv.coe_toRingHom,swap_T,swap_CT,swap_CC,
         xU,xV,yU,yV]
      ring
    rw [hrot,cross]
  let m2  (n : ℕ) : LaurentPolynomial (LaurentPolynomial ℤ) :=
    ∑ j ∈ Finset.range (n/2+1),
      (n.choose (2*j):LaurentPolynomial (LaurentPolynomial ℤ))*(Nat.centralBinom j:LaurentPolynomial (LaurentPolynomial ℤ))*(high*low)^j*mid^(n-2*j)
  have moment_plane  (n : ℕ) :
      period ((lambda-1)^n) = ct (ct (m2 n)) := by
    rw [← rotate_period, map_pow,rotate_lambda]
    change ct (ct (ct ((tri mid high low)^n))) = _
    rw [tri_ct]
  -- The moments at p−1 and p−2 collapse to powers of the trinomial discriminant.
  have disc_top  {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [Algebra (ZMod p) R]
      (m : ℕ) (hm : 2*m+1=p) (a b c : R) :
      ct ((tri a b c)^(p-1)) = (a^2-4*b*c)^m := by
    rw [tri_ct,show p-1=2*m by omega]
    simp only [Nat.mul_div_cancel_left _ (by decide : 0<2)]
    rw [show a^2-4*b*c=(-4*(b*c))+a^2 by ring,add_pow]
    apply sum_congr rfl
    intro j hj
    have hjm : j ≤ m := by simpa using hj
    have ht := congrArg (algebraMap (ZMod p) R) (choose_top (p:=p) (2*j) (by omega))
    have hc := congrArg (algebraMap (ZMod p) R) (central_half m hm j hjm)
    rw [show p-1=2*m by omega] at ht
    simp only [map_natCast,map_mul,map_pow,map_neg,map_one,map_ofNat,pow_mul,neg_one_sq,one_pow] at ht hc
    rw [ht,hc]
    rw [show 2*m-2*j=2*(m-j) by omega,pow_mul,mul_pow]
    ring
  have disc_second  {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [Algebra (ZMod p) R]
      (m : ℕ) (hm : 2*m+1=p) (a b c : R) :
      ct ((tri a b c)^(p-2)) = a*(a^2-4*b*c)^(m-1) := by
    have hp := (Fact.out : p.Prime).two_le
    have hh : (p-2)/2=m-1 := by omega
    rw [tri_ct,hh,show a^2-4*b*c=(-4*(b*c))+a^2 by ring,add_pow,mul_sum]
    apply sum_congr rfl
    intro j hj
    have hjm : j < m := by simp only [mem_range] at hj; omega
    have ht := congrArg (algebraMap (ZMod p) R) (choose_second (p:=p) (2*j) (by omega))
    have hc := congrArg (algebraMap (ZMod p) R) (central_lower m hm j hjm)
    simp only [map_natCast,map_pow,map_neg,map_one,map_ofNat,map_mul,map_add,Nat.cast_add,Nat.cast_one,
      Nat.cast_mul,Nat.cast_ofNat,pow_mul,neg_one_sq,one_pow,one_mul] at ht hc
    rw [ht,hc,show p-2-2*j=2*(m-1-j)+1 by omega,pow_succ,pow_mul,mul_pow]
    ring
  let Lmap  {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) :
      LaurentPolynomial R →+* LaurentPolynomial S := AddMonoidAlgebra.mapRingHom ℤ f
  have ct_map  {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (v : LaurentPolynomial R) :
      ct (Lmap f v) = f (ct v) := AddMonoidAlgebra.coeff_mapRingHom ..
  have map_tri  {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (a b c : R) :
      Lmap f (tri a b c) = tri (f a) (f b) (f c) := by
    have hc (v : R) : Lmap f (C v)=C (f v) := AddMonoidAlgebra.mapRingHom_single ..
    have ht (i : ℤ) : Lmap f (T i)=T i := by simp [Lmap,T,-single_eq_C_mul_T]
    simp [tri,map_add,map_mul,hc,ht]
  -- Reduce the integer coefficients modulo p before extracting the constant term.
  let red  (p : ℕ) : LaurentPolynomial (LaurentPolynomial ℤ) →+* LaurentPolynomial (LaurentPolynomial (ZMod p)) := Lmap (Lmap (Int.castRingHom _))
  have plane_ct_red  (p : ℕ) (v : LaurentPolynomial (LaurentPolynomial ℤ)) :
      ct (ct (red p v)) = ((ct (ct v):ℤ):ZMod p) := by
    dsimp only [red]; rw [ct_map,ct_map]; rfl
  have period_eval  (p : ℕ) (n : ℕ) :
      ((OMA.S_mo_491655.a n:ℤ):ZMod p) =
        ct (ct (ct ((tri (red p mid) (red p high) (red p low)+1)^n))) := by
    rw [← period_eq,← rotate_period,map_pow]
    have he : rotateV lambda = tri mid high low+1 := by
      have hh := rotate_lambda
      rw [map_sub,map_one] at hh
      linear_combination hh
    rw [he]
    let v := (tri mid high low+1)^n
    change ((ct (ct (ct v)):ℤ):ZMod p) = _
    rw [← plane_ct_red,← ct_map (red p) v]
    simp only [v,map_pow,map_add,map_one,map_tri]
  let delta  : LaurentPolynomial (LaurentPolynomial ℤ) := mid^2-4*high*low
  have weighted_exact  (p m : ℕ) [Fact p.Prime] (hm : 2*m+1=p) :
      (∑ n ∈ range p, (8*(n:ℤ)+5)*OMA.S_mo_491655.a n : ℤ) ≡
        -3*ct (ct (delta^m))-8*ct (ct (mid*delta^(m-1))) [ZMOD (p:ℤ)] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
    push_cast
    let R := LaurentPolynomial (LaurentPolynomial (LaurentPolynomial (ZMod p)))
    let U : R := tri (red p mid) (red p high) (red p low)
    let eval := Polynomial.eval₂RingHom (algebraMap (ZMod p) R) (U+1)
    let ctt : R →+ ZMod p := ct.comp (ct.comp ct)
    have ex : eval Polynomial.X = U+1 := Polynomial.eval₂_X ..
    have hu : U+1-1=U := by abel
    have eq := congrArg eval (geom_weighted p)
    change eval _ = eval _ at eq
    simp only [map_sum,map_mul,map_add,map_natCast,map_ofNat,map_sub,map_one,map_neg,map_pow,ex,hu] at eq
    have transfer (n : ℕ) :
        ctt ((8*(n:R)+5)*(U+1)^n) = (8*(n:ZMod p)+5) * (OMA.S_mo_491655.a n:ZMod p) := by
      have hct : (OMA.S_mo_491655.a n : ZMod p) = ctt ((U+1)^n) := period_eval p n
      rw [hct]
      have hs := ctt.map_nsmul (8*n+5) ((U+1)^n)
      simpa only [nsmul_eq_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using hs
    have hw := congrArg ctt eq
    simp only [map_sum,transfer,map_sub] at hw
    have sz (k : ℤ) (v : R) : ctt ((k:R)*v) = (k:ZMod p) * ctt v := by
      simpa only [zsmul_eq_mul] using ctt.map_zsmul k v
    have top : ctt (U^(p-1)) = ((ct (ct (delta^m)):ℤ):ZMod p) := by
      change ct (ct (ct ((tri _ _ _)^(p-1)))) = _
      rw [disc_top m hm,← plane_ct_red]
      simp [delta,map_ofNat]
    have lower : ctt (U^(p-2)) = ((ct (ct (mid*delta^(m-1))):ℤ):ZMod p) := by
      change ct (ct (ct ((tri _ _ _)^(p-2)))) = _
      rw [disc_second m hm,← plane_ct_red]
      simp [delta,map_ofNat]
    have s3 := sz (-3) (U^(p-1))
    have s8 := sz 8 (U^(p-2))
    norm_num only [Int.cast_neg,Int.cast_ofNat] at s3 s8
    rw [s3,s8,top,lower] at hw
    exact hw
  have unweighted_exact  (p : ℕ) :
      ∑ n ∈ range p, OMA.S_mo_491655.a n =
      ∑ k ∈ range p, (p.choose (k+1):ℤ) * ct (ct (m2 k)) := by
    rw [sum_exact]
    apply sum_congr rfl
    intro k _
    dsimp only [moment]; rw [moment_plane]
  obtain ⟨m,hm⟩ := odd
  have he : 2*m+1=p := by omega
  obtain ⟨hu, hv, hw⟩ := unweighted p pp ⟨m,hm⟩
  have s := unweighted_exact p
  have w := weighted_exact p m he
  refine ⟨?_,?_,?_,?_⟩
  · intro x y h r
    rw [s]
    exact hu x y h r
  · intro x y h r
    rw [s]
    exact hv x y h r
  · intro h
    rw [s]
    exact hw h
  · intro h
    exact w.trans (weighted p m pp he h)

end OMA.R_mo_491655_R1
