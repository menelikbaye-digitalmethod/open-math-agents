import OMAStatements.S_oeis_a318495

/-!
# Divisibility of the coefficients of A318495

We use Mark van Hoeij's hypergeometric expression in the OEIS entry. Its Gauss
factor has parameters 1/12 and 5/12. The symmetric square has coefficients
(6n)! / ((3n)! (n!)³). Lucas' theorem and the parity of central binomial
coefficients show that 20 divides each positive-degree coefficient. Extracting
the square root proves the corresponding divisibility by 10 for the Gauss
series. We verify the rational pullback by formal differentiation and compare
the resulting coefficient recurrence directly with the stated sequence.

Source: https://oeis.org/A318495
-/


namespace EllipticPeriod

/-- The multinomial coefficient (6n)! / ((3n)! (n!)^3). -/
def C (n : ℕ) : ℕ := (6*n).choose (3*n) * (3*n).choose n * (2*n).choose n

theorem lucas_zero {a b : ℕ} (h : a % 5 < b % 5) : 5 ∣ a.choose b := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hc := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=5) (n:=a) (k:=b)
  rw [Nat.choose_eq_zero_of_lt h,zero_mul] at hc
  exact Nat.dvd_of_mod_eq_zero hc

theorem five_dvd (n : ℕ) (hn : 0 < n) : 5 ∣ C n := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hm : n % 5 = 0
    · let k := n/5
      have hk : n = 5*k := by dsimp [k]; omega
      have hp : 0 < k := by omega
      have hl : k < n := by omega
      have c := (Choose.choose_mul_mul_modEq_choose_nat (p:=5) (a:=6*k) (b:=3*k)).mul
        (Choose.choose_mul_mul_modEq_choose_nat (p:=5) (a:=3*k) (b:=k))
      have cc := c.mul (Choose.choose_mul_mul_modEq_choose_nat (p:=5) (a:=2*k) (b:=k))
      have hcon : C n ≡ C k [MOD 5] := by
        rw [hk]; simpa [C,Nat.mul_left_comm,Nat.mul_comm,Nat.mul_assoc] using cc
      change C n % 5 = C k % 5 at hcon
      exact Nat.dvd_of_mod_eq_zero (hcon.trans (Nat.mod_eq_zero_of_dvd (ih k hl hp)))
    · unfold C
      by_cases h1 : n%5 = 1
      · have h := lucas_zero (a:=6*n) (b:=3*n) (by omega)
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _
      by_cases h2 : n%5 = 2
      · have h := lucas_zero (a:=3*n) (b:=n) (by omega)
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _
      have hr : n % 5 = 3 ∨ n % 5 = 4 := by omega
      have h := lucas_zero (a:=2*n) (b:=n) (by
        rw [Nat.mul_mod]; rcases hr with hr | hr <;> norm_num [hr])
      exact dvd_mul_of_dvd_right h _

theorem twenty_dvd (n : ℕ) (hn : 0 < n) : 20 ∣ C n := by
  have h₁ := Nat.two_dvd_centralBinom_of_one_le hn
  have h₂ := Nat.two_dvd_centralBinom_of_one_le (show 0 < 3*n by omega)
  rw [Nat.centralBinom_eq_two_mul_choose] at h₁ h₂
  rw [show 2*(3*n)=6*n by omega] at h₂
  obtain ⟨u,hu⟩ := h₁
  obtain ⟨v,hv⟩ := h₂
  have h4 : 4 ∣ C n := by
    refine ⟨v*(3*n).choose n*u, ?_⟩
    unfold C; rw [hu,hv]; ring
  exact (show Nat.Coprime 4 5 by decide).mul_dvd_of_dvd_of_dvd h4 (five_dvd n hn)


theorem factorial_form (n : ℕ) :
    C n * (3*n).factorial * n.factorial^3 = (6*n).factorial := by
  have a := Nat.choose_mul_factorial_mul_factorial (show 3*n ≤ 6*n by omega)
  have b := Nat.choose_mul_factorial_mul_factorial (show n ≤ 3*n by omega)
  have c := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2*n by omega)
  rw [show 6*n-3*n = 3*n by omega] at a
  rw [show 3*n-n = 2*n by omega] at b
  rw [show 2*n-n = n by omega] at c
  calc
    _ = (6*n).choose (3*n) * (3*n).factorial * ((3*n).choose n * n.factorial *
          ((2*n).choose n * n.factorial * n.factorial)) := by unfold C; ring
    _ = _ := by rw [c,b,a]

theorem multiRec (n : ℕ) :
    ((n:ℚ)+1)^3 * (C (n+1):ℚ) =
    24*(2*n+1)*(6*n+1)*(6*n+5)*(C n:ℚ) := by
  have a : (C n : ℚ) * (3*n).factorial * (n.factorial:ℚ)^3 = (6*n).factorial := by
    exact_mod_cast factorial_form n
  have b : (C (n+1) : ℚ) * (3*(n+1)).factorial * (((n+1).factorial:ℚ))^3 =
      (6*(n+1)).factorial := by exact_mod_cast factorial_form (n+1)
  rw [show 3*(n+1) = 3*n+3 by omega, show 6*(n+1) = 6*n+6 by omega] at b
  simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ] at b
  apply mul_right_cancel₀ (show ((3*n).factorial:ℚ) * (n.factorial:ℚ)^3 *
      (3*(n:ℚ)+1)*(3*n+2)*(3*n+3) ≠ 0 by positivity)
  linear_combination b - 24*(2*(n:ℚ)+1)*(6*n+1)*(6*n+5)*(3*n+1)*(3*n+2)*(3*n+3)*a

end EllipticPeriod



namespace EllipticPeriod
open PowerSeries
abbrev PS := PowerSeries ℚ
noncomputable def θ (f : PS) := X * derivative ℚ f

theorem theta_add (f g : PS) : θ (f+g) = θ f + θ g := by simp [θ,mul_add]
theorem theta_mul (f g : PS) : θ (f*g) = θ f*g + f*θ g := by
  simp [θ,Derivation.leibniz]; ring
theorem theta_nsmul (m : ℕ) (f : PS) : θ (m • f) = m • θ f := by simp [θ]; ring
theorem theta_X : θ X = X := by simp [θ]
theorem coeff_theta (f : PS) (n : ℕ) : coeff n (θ f) = n * coeff n f := by
  cases n with
  | zero => simp [θ]
  | succ n => simp [θ,coeff_succ_X_mul,coeff_derivative,mul_comm]

noncomputable def h : ℕ → ℚ
  | 0 => 1
  | n+1 => 12*(12*(n:ℚ)+1)*(12*n+5)*h n/(n+1)^2
noncomputable def H : PS := mk h

theorem hypEq : θ (θ H) = X*(1728 • θ (θ H) + 864 • θ H + 60 • H) := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp [coeff_theta]
  | succ n =>
    simp only [coeff_theta,coeff_succ_X_mul,map_add,map_nsmul,H,coeff_mk,Nat.cast_succ]
    rw [h]; simp only [nsmul_eq_mul]; push_cast; field_simp; ring

/-- The symmetric square of the Gauss equation for the parameters 1/12 and 5/12. -/
theorem squareEq : θ (θ (θ (H*H))) =
    X*(1728 • θ (θ (θ (H*H))) + 2592 • θ (θ (H*H)) + 1104 • θ (H*H) + 120 • (H*H)) := by
  have d := congrArg θ hypEq
  simp only [theta_mul,theta_X,theta_add,theta_nsmul] at d
  simp only [nsmul_eq_mul] at d
  have e := hypEq
  simp only [nsmul_eq_mul] at e
  simp only [theta_mul,theta_add,nsmul_eq_mul]
  linear_combination 2*H*d + 6*(θ H)*e

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
theorem squareRec (n : ℕ) :
    ((n:ℚ)+1)^3 * coeff (n+1) (H*H) =
    24*(2*n+1)*(6*n+1)*(6*n+5)*coeff n (H*H) := by
  have eq := congrArg (coeff (n+1)) squareEq
  simp only [coeff_succ_X_mul,map_add,map_nsmul,coeff_theta] at eq
  simp only [nsmul_eq_mul,Nat.cast_succ] at eq
  push_cast at eq
  linear_combination eq

end EllipticPeriod



namespace EllipticPeriod
open PowerSeries Finset
abbrev Series := PowerSeries ℚ

def Mult (m : ℤ) (f : Series) : Prop :=
  ∀ n : ℕ, 0 < n → ∃ z : ℤ, coeff n f = (m:ℚ)*z

theorem squareCoeff (f : Series) (h : coeff 0 f = 1) (n : ℕ) :
    coeff (n+1) (f*f) = 2*coeff (n+1) f +
      ∑ i ∈ range n, coeff (i+1) f * coeff (n-i) f := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => coeff a f * coeff b f)]
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  simp [h]; ring

theorem liftSquare (d : ℤ) (f : Series) (h : coeff 0 f = 1) (hs : Mult (4*d) (f*f)) :
    Mult (2*d) f := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    obtain ⟨v,hv⟩ := hs (n+1) hn
    classical
    let z (i : ℕ) := if hi : 0 < i ∧ i < n+1 then (ih i hi.2 hi.1).choose else 0
    have hz (i : ℕ) (hi : 0 < i) (hi' : i < n+1) :
        coeff i f = (2*(d:ℚ)) * (z i : ℚ) := by
      simpa [z,hi,hi',show i ≤ n by omega] using (ih i hi' hi).choose_spec
    let S : ℤ := ∑ i ∈ range n, z (i+1)*z (n-i)
    have he : ∑ i ∈ range n, coeff (i+1) f * coeff (n-i) f = 4*(d:ℚ)^2*(S:ℚ) := by
      dsimp [S]; push_cast; rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i hi
      have hi' := Finset.mem_range.mp hi
      rw [hz (i+1) (by omega) (by omega),hz (n-i) (by omega) (by omega)]
      ring
    refine ⟨v-d*S, ?_⟩
    rw [squareCoeff f h,he] at hv
    push_cast at hv ⊢
    linear_combination hv / 2

end EllipticPeriod


namespace EllipticPeriod
open PowerSeries

theorem squareValue (n : ℕ) : coeff n (H*H) = (C n : ℚ) := by
  induction n with
  | zero =>
    rw [coeff_zero_eq_constantCoeff_apply,map_mul,← coeff_zero_eq_constantCoeff_apply]
    simp [H,h,C,coeff_mk]
  | succ n ih =>
    have a := squareRec n
    rw [ih] at a
    have b := multiRec n
    exact mul_left_cancel₀ (show ((n:ℚ)+1)^3 ≠ 0 by positivity) (a.trans b.symm)

theorem hyperMult : Mult 10 H := by
  apply liftSquare 5 H (by simp [H,h])
  intro n hn
  obtain ⟨k,hk⟩ := twenty_dvd n hn
  refine ⟨k, ?_⟩
  rw [squareValue,hk]
  push_cast; ring

end EllipticPeriod

namespace EllipticPeriod
def qPoly {K : Type*} [CommRing K] (x : K) : K := 0 + 1 - 40*x + 520*x^2 - 2160*x^3
def qDPoly {K : Type*} [CommRing K] (x : K) : K := 0 - 40 + 1040*x - 6480*x^2
def qDDPoly {K : Type*} [CommRing K] (x : K) : K := 0 + 1040 - 12960*x
def pPoly {K : Type*} [CommRing K] (x : K) : K := 0 + 8*x^5 - 580*x^6 + 16790*x^7 - 242595*x^8 + 1749600*x^9 - 5038848*x^10
def pDPoly {K : Type*} [CommRing K] (x : K) : K := 0 + 40*x^4 - 3480*x^5 + 117530*x^6 - 1940760*x^7 + 15746400*x^8 - 50388480*x^9
def pDDPoly {K : Type*} [CommRing K] (x : K) : K := 0 + 160*x^3 - 17400*x^4 + 705180*x^5 - 13585320*x^6 + 125971200*x^7 - 453496320*x^8

/- Rational substitution in the Gauss differential equation, after factoring out the
prefactor Q to the power -1/4. -/
set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
theorem pullbackPolynomial {K : Type*} [Field K] [CharZero K] (x : K)
    (hq : qPoly x ≠ 0) (u v h : K)
    (w wp wpp l ll : K)
    (hw : w = pPoly x / qPoly x^3)
    (hwp : wp = pDPoly x / qPoly x^3 - 3*pPoly x*qDPoly x/qPoly x^4)
    (hwpp : wpp = pDDPoly x / qPoly x^3 - 6*pDPoly x*qDPoly x/qPoly x^4 -
        3*pPoly x*qDDPoly x/qPoly x^4 + 12*pPoly x*qDPoly x^2/qPoly x^5)
    (hl : l = -qDPoly x/(4*qPoly x))
    (hll : ll = 5*qDPoly x^2/(16*qPoly x^2) - qDDPoly x/(4*qPoly x))
    (hg : w*(1-1728*w)*v + (1-2592*w)*u - 60*h = 0) :
    x*(2-59*x+432*x^2) * (wp^2*v+(2*l*wp+wpp)*u+ll*h) +
      (2-118*x+1296*x^2)*(wp*u+l*h) + (-20+420*x)*h = 0 := by
  have hh : h = (w*(1-1728*w)*v+(1-2592*w)*u)/60 := by linear_combination -hg/60
  rw [hh,hw,hwp,hwpp,hl,hll]
  field_simp [hq]
  simp only [qPoly,qDPoly,qDDPoly,pPoly,pDPoly,pDDPoly]
  ring

end EllipticPeriod

namespace EllipticPeriod
open PowerSeries
abbrev ZPS := PowerSeries ℤ
noncomputable def liftZ : ZPS →+* PS := PowerSeries.map (Int.castRingHom ℚ)

def Near (m : ℤ) (f : PS) : Prop := ∃ z : ZPS, f = 1 + (m:PS)*liftZ z

theorem near_of_mult {m : ℤ} {f : PS} (hf : coeff 0 f = 1) (h : Mult m f) : Near m f := by
  classical
  let z (n : ℕ) : ℤ := if hn : 0 < n then (h n hn).choose else 0
  refine ⟨mk z, ?_⟩
  apply PowerSeries.ext; intro n
  have hm : (m:PS) = PowerSeries.C (m:ℚ) := by simp
  rw [hm,map_add,coeff_C_mul]
  simp only [liftZ,coeff_map,coeff_mk,Int.coe_castRingHom,coeff_one]
  by_cases hn : n = 0
  · subst n; simp [hf,z]
  · simpa [z,hn,Nat.pos_of_ne_zero hn] using (h n (Nat.pos_of_ne_zero hn)).choose_spec

theorem mult_of_near {m : ℤ} {f : PS} (h : Near m f) : Mult m f := by
  obtain ⟨z,rfl⟩ := h
  intro n hn; refine ⟨coeff n z,?_⟩
  rw [show (m:PS) = PowerSeries.C (m:ℚ) by simp,map_add,coeff_C_mul]
  simp [liftZ,coeff_one,hn.ne']

theorem near_mul {m : ℤ} {f g : PS} (hf : Near m f) (hg : Near m g) : Near m (f*g) := by
  obtain ⟨a,rfl⟩ := hf; obtain ⟨b,rfl⟩ := hg
  refine ⟨a+b+(m:ZPS)*a*b,?_⟩
  simp only [map_add,map_mul,map_intCast]; ring

theorem near_subst {m : ℤ} {f : PS} (hf : Near m f) {w : ZPS}
    (hw : HasSubst w) (hw' : HasSubst (liftZ w)) :
    Near m (f.subst (liftZ w)) := by
  obtain ⟨z,rfl⟩ := hf
  refine ⟨z.subst w,?_⟩
  have hm : liftZ (z.subst w) = (liftZ z).subst (liftZ w) := PowerSeries.map_subst hw z
  rw [hm]
  rw [← coe_substAlgHom hw',map_add,map_mul,map_one,map_intCast,coe_substAlgHom]

noncomputable def jZ : ZPS := invOfUnit (qPoly X) 1
noncomputable def wZ : ZPS := pPoly X * jZ^3
noncomputable def Q : PS := qPoly X
noncomputable def J : PS := liftZ jZ
noncomputable def W : PS := liftZ wZ

theorem lift_q : liftZ (qPoly X) = Q := by simp [Q,qPoly,liftZ,map_ofNat]
theorem QJ : Q*J = 1 := by
  have h := mul_invOfUnit (qPoly (X:ZPS)) 1 (by simp [qPoly])
  simpa only [← lift_q,J,jZ,← map_mul,h,map_one] using (congrArg liftZ h)

theorem jNear : Near 40 J := by
  refine ⟨(X - 13*X^2 + 54*X^3)*jZ, ?_⟩
  have e := QJ
  change qPoly X * J = 1 at e
  simp only [qPoly] at e
  simp [liftZ,map_sub,map_add,J,map_ofNat] at *
  linear_combination e

theorem wz0 : constantCoeff wZ = 0 := by simp [wZ,pPoly]
theorem w0 : constantCoeff W = 0 := by
  have e := wz0
  rw [← coeff_zero_eq_constantCoeff_apply] at e ⊢
  simp [W,liftZ,coeff_map,e]

theorem q0 : constantCoeff Q = 1 := by simp [Q,qPoly]
theorem wd : W = pPoly X * J^3 := by simp [W,wZ,liftZ,J,pPoly,map_ofNat]

noncomputable def B (r : ℚ) : PS := (PowerSeries.binomialSeries ℚ r).subst (Q-1)

theorem Badd (u v : ℚ) : B (u+v) = B u * B v := by
  have hq : HasSubst (Q-1) := .of_constantCoeff_zero (by change constantCoeff (Q-1) = 0; simp [q0])
  simp only [B,binomialSeries_add,subst_mul hq]

theorem B_zero : B 0 = 1 := by
  have hq : HasSubst (Q-1) := .of_constantCoeff_zero (by change constantCoeff (Q-1) = 0; simp [q0])
  simp only [B,binomialSeries_zero,← coe_substAlgHom hq,map_one]

theorem B_one : B 1 = Q := by
  have hq : HasSubst (Q-1) := .of_constantCoeff_zero (by change constantCoeff (Q-1) = 0; simp [q0])
  rw [B,show (1:ℚ) = (1:ℕ) by norm_num,binomialSeries_nat,pow_one,← coe_substAlgHom hq,
    map_add,map_one,substAlgHom_X]; ring

noncomputable def R : PS := B (-1/4)

theorem Rpow : R^4 * Q = 1 := by
  change B (-1/4)^4*Q=1
  rw [pow_succ,pow_succ,pow_succ,pow_one,← B_one,← Badd,← Badd,← Badd,← Badd]
  norm_num [B_zero]

theorem constantComp (f w : PS) (hw : constantCoeff w = 0) :
    constantCoeff (f.subst w) = constantCoeff f := by
  have hw' : MvPowerSeries.constantCoeff w = 0 := hw
  change MvPowerSeries.constantCoeff (f.subst w) = _
  rw [constantCoeff_subst (HasSubst.of_constantCoeff_zero hw') f]
  rw [finsum_eq_single _ 0]
  · simp [coeff_zero_eq_constantCoeff_apply]
  · intro i hi; simp [map_pow,hw',hi]

theorem Rconstant : coeff 0 R = 1 := by
  rw [coeff_zero_eq_constantCoeff_apply,R,B,constantComp _ _ (by simp [q0])]
  exact PowerSeries.binomialSeries_constantCoeff _

theorem Rnear : Near 10 R := by
  have h4 : (R*R)*(R*R) = J := by
    calc
      _ = (R^4*Q)*J := by rw [mul_assoc (R^4) Q J,QJ,mul_one]; ring
      _ = _ := by rw [Rpow,one_mul]
  have h0 : coeff 0 (R*R) = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply,map_mul,← coeff_zero_eq_constantCoeff_apply,Rconstant]; norm_num
  have h2 := liftSquare 10 (R*R) h0 (by rw [h4]; exact mult_of_near jNear)
  exact near_of_mult Rconstant (liftSquare 5 R Rconstant h2)

noncomputable def periodSeries : PS := R * H.subst W

theorem periodMult : Mult 10 periodSeries := by
  apply mult_of_near
  apply near_mul Rnear
  exact near_subst (near_of_mult (by simp [H,h]) hyperMult)
    (HasSubst.of_constantCoeff_zero wz0) (HasSubst.of_constantCoeff_zero w0)

end EllipticPeriod

namespace EllipticPeriod

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
theorem differentialCertificate {K : Type*} [Field K] [CharZero K]
    (x r r1 r2 w w1 w2 h u v : K)
    (hq : qPoly x ≠ 0) (hw : (qPoly x)^3*w = pPoly x)
    (hw1 : qPoly x^3*w1 + 3*qPoly x^2*qDPoly x*w = pDPoly x)
    (hw2 : qPoly x^3*w2 + 6*qPoly x^2*qDPoly x*w1 +
       (6*qPoly x*qDPoly x^2+3*qPoly x^2*qDDPoly x)*w = pDDPoly x)
    (hr1 : 4*qPoly x*r1 + qDPoly x*r = 0)
    (hr2 : 4*qPoly x*r2 + 5*qDPoly x*r1 + qDDPoly x*r = 0)
    (hg : w*(1-1728*w)*v+(1-2592*w)*u-60*h=0) :
    x*(2-59*x+432*x^2)*(r2*h + 2*r1*u*w1 + r*v*w1^2+r*u*w2) +
      (2-118*x+1296*x^2)*(r1*h+r*u*w1) + (-20+420*x)*r*h = 0 := by
  have we : w = pPoly x / qPoly x ^ 3 := by field_simp [hq]; linear_combination hw
  have we1 : w1 = pDPoly x/qPoly x^3 - 3*pPoly x*qDPoly x/qPoly x^4 := by
    rw [we] at hw1
    field_simp [hq] at hw1 ⊢
    linear_combination hw1
  have we2 : w2 = pDDPoly x/qPoly x^3 - 6*pDPoly x*qDPoly x/qPoly x^4 -
      3*pPoly x*qDDPoly x/qPoly x^4 + 12*pPoly x*qDPoly x^2/qPoly x^5 := by
    rw [we,we1] at hw2
    field_simp [hq] at hw2 ⊢
    linear_combination hw2
  let l := -qDPoly x/(4*qPoly x)
  let ll := 5*qDPoly x^2/(16*qPoly x^2) - qDDPoly x/(4*qPoly x)
  have re1 : r1 = r*l := by dsimp [l]; field_simp [hq]; linear_combination hr1
  have re2 : r2 = r*ll := by
    rw [re1] at hr2
    dsimp [l] at hr2; dsimp [ll]
    field_simp [hq] at hr2 ⊢
    linear_combination 4*hr2
  have e := pullbackPolynomial x hq u v h w w1 w2 l ll we we1 we2 rfl rfl hg
  rw [re1,re2]; linear_combination r*e
end EllipticPeriod

namespace EllipticPeriod
open PowerSeries

noncomputable abbrev D := derivative ℚ
noncomputable abbrev x : PS := X

theorem dNumeral (n : ℕ) [n.AtLeastTwo] : D (OfNat.ofNat n : PS) = 0 := Derivation.map_natCast (derivative ℚ) n

theorem dQ : D Q = qDPoly x := by
  simp [Q,qPoly,qDPoly,dNumeral 40,dNumeral 520,dNumeral 2160,Derivation.leibniz,smul_eq_mul]; ring
theorem ddQ : D (qDPoly x) = qDDPoly x := by
  simp [qDPoly,qDDPoly,dNumeral 40,dNumeral 1040,dNumeral 6480,Derivation.leibniz,smul_eq_mul]; ring
theorem dP : D (pPoly x) = pDPoly x := by
  simp [pPoly,pDPoly,dNumeral 8,dNumeral 580,dNumeral 16790,dNumeral 242595,dNumeral 1749600,dNumeral 5038848,Derivation.leibniz,smul_eq_mul]; ring
theorem ddP : D (pDPoly x) = pDDPoly x := by
  simp [pDPoly,pDDPoly,dNumeral 40,dNumeral 3480,dNumeral 117530,dNumeral 1940760,dNumeral 15746400,dNumeral 50388480,Derivation.leibniz,smul_eq_mul]; ring

theorem gaussODE : x*(1-1728*x)*D (D H) + (1-2592*x)*D H - 60*H = 0 := by
  have e := hypEq
  simp only [θ,Derivation.leibniz,derivative_X,smul_eq_mul,nsmul_eq_mul] at e
  apply mul_left_cancel₀ (show x ≠ 0 by exact X_ne_zero)
  linear_combination e

theorem wEq : Q^3 * W = pPoly x := by
  rw [wd]
  calc
    _ = pPoly x * (Q*J)^3 := by ring
    _ = _ := by rw [QJ]; ring
theorem wDer : Q^3 * D W + 3*Q^2*qDPoly x*W = pDPoly x := by
  have e := congrArg D wEq
  simp only [Derivation.leibniz,derivative_pow,dQ,dP,smul_eq_mul] at e
  linear_combination e
theorem wDer2 : Q^3 * D (D W) + 6*Q^2*qDPoly x*D W +
    (6*Q*(qDPoly x)^2+3*Q^2*qDDPoly x)*W = pDDPoly x := by
  have e := congrArg D wDer
  simp [dNumeral 3,Derivation.leibniz,dQ,ddQ,ddP,smul_eq_mul] at e
  linear_combination e

theorem rDer : 4*Q*D R + qDPoly x*R = 0 := by
  have rne : R ≠ 0 := by intro h; simpa [h] using Rconstant
  have e := congrArg D Rpow
  simp [Derivation.leibniz,dQ,smul_eq_mul] at e
  apply mul_left_cancel₀ (pow_ne_zero 3 rne)
  linear_combination e
theorem rDer2 : 4*Q*D (D R) + 5*qDPoly x*D R + qDDPoly x*R = 0 := by
  have e := congrArg D rDer
  simp [dNumeral 4,Derivation.leibniz,dQ,ddQ,smul_eq_mul] at e
  linear_combination e

theorem pulledGauss :
    W*(1-1728*W)*((D (D H)).subst W) + (1-2592*W)*((D H).subst W) - 60*(H.subst W)=0 := by
  have hw : HasSubst W := .of_constantCoeff_zero w0
  have e := congrArg (substAlgHom (R:=ℚ) hw) gaussODE
  simpa only [map_mul,map_sub,map_add,map_one,map_zero,map_ofNat,substAlgHom_X,coe_substAlgHom] using e


noncomputable abbrev ι := algebraMap PS (FractionRing PS)
theorem map_q (y : PS) : ι (qPoly y) = qPoly (ι y) := by simp [qPoly,map_ofNat]
theorem map_qD (y : PS) : ι (qDPoly y) = qDPoly (ι y) := by simp [qDPoly,map_ofNat]
theorem map_qDD (y : PS) : ι (qDDPoly y) = qDDPoly (ι y) := by simp [qDDPoly,map_ofNat]
theorem map_p (y : PS) : ι (pPoly y) = pPoly (ι y) := by simp [pPoly,map_ofNat]
theorem map_pD (y : PS) : ι (pDPoly y) = pDPoly (ι y) := by simp [pDPoly,map_ofNat]
theorem map_pDD (y : PS) : ι (pDDPoly y) = pDDPoly (ι y) := by simp [pDDPoly,map_ofNat]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
theorem periodODE : x*(2-59*x+432*x^2)*D (D periodSeries) +
    (2-118*x+1296*x^2)*D periodSeries + (-20+420*x)*periodSeries = 0 := by
  have hw : HasSubst W := .of_constantCoeff_zero w0
  have : CharZero PS := algebraRat.charZero PS
  have : CharZero (FractionRing PS) := IsFractionRing.charZero_of_isFractionRing PS
  have inj := IsFractionRing.injective PS (FractionRing PS)
  apply inj
  let u := (D H).subst W
  let v := (D (D H)).subst W
  let h := H.subst W
  have hq : qPoly (ι x) ≠ 0 := by
    rw [← map_q]
    intro he
    have hh : Q = 0 := inj (he.trans (map_zero ι).symm)
    simpa [hh] using q0
  have key := differentialCertificate (ι x) (ι R) (ι (D R)) (ι (D (D R))) (ι W) (ι (D W))
    (ι (D (D W))) (ι h) (ι u) (ι v) hq
    (by simpa only [Q,map_mul,map_add,map_sub,map_pow,map_one,map_zero,map_ofNat,map_q,map_qD,map_qDD,map_p,map_pD,map_pDD] using congrArg ι wEq)
    (by simpa only [Q,map_mul,map_add,map_sub,map_pow,map_one,map_zero,map_ofNat,map_q,map_qD,map_qDD,map_p,map_pD,map_pDD] using congrArg ι wDer)
    (by simpa only [Q,map_mul,map_add,map_sub,map_pow,map_one,map_zero,map_ofNat,map_q,map_qD,map_qDD,map_p,map_pD,map_pDD] using congrArg ι wDer2)
    (by simpa only [Q,map_mul,map_add,map_sub,map_pow,map_one,map_zero,map_ofNat,map_q,map_qD,map_qDD,map_p,map_pD,map_pDD] using congrArg ι rDer)
    (by simpa only [Q,map_mul,map_add,map_sub,map_pow,map_one,map_zero,map_ofNat,map_q,map_qD,map_qDD,map_p,map_pD,map_pDD] using congrArg ι rDer2)
    (by simpa only [Q,map_mul,map_add,map_sub,map_pow,map_one,map_zero,map_ofNat,map_q,map_qD,map_qDD,map_p,map_pD,map_pDD] using congrArg ι pulledGauss)

  dsimp [h,u,v] at key
  simp only [periodSeries,Derivation.leibniz,map_add,derivative_subst hw,smul_eq_mul,
    map_zero,map_mul,map_pow,map_sub,map_neg,map_ofNat]
  linear_combination key

end EllipticPeriod

namespace EllipticPeriod
open PowerSeries

theorem periodZero : coeff 0 periodSeries = 1 := by
  have hr := Rconstant
  rw [coeff_zero_eq_constantCoeff_apply] at hr
  rw [periodSeries,coeff_zero_eq_constantCoeff_apply,map_mul,hr,one_mul,constantComp _ _ w0]
  simp [H,h,← coeff_zero_eq_constantCoeff_apply]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
theorem periodEuler : 2 • θ (θ periodSeries) =
    X*(59 • θ (θ periodSeries) + 59 • θ periodSeries + 20 • periodSeries) -
    X^2*(432 • θ (θ periodSeries) + 864 • θ periodSeries + 420 • periodSeries) := by
  simp [θ,Derivation.leibniz]
  linear_combination (X : PS)*periodODE

theorem periodOne : coeff 1 periodSeries = 10 := by
  have e := congrArg (coeff 1) periodEuler
  have he (f : PS) : coeff 1 (X^2*f) = 0 := by
    rw [show (X:PS)^2*f = X*(X*f) by ring,show (1:ℕ)=0+1 by rfl,coeff_succ_X_mul,coeff_zero_X_mul]
  simp only [map_sub,map_add,map_nsmul,coeff_theta,he,coeff_succ_X_mul,
    Nat.cast_zero,Nat.cast_one,zero_mul,one_mul,periodZero] at e
  norm_num at e
  linarith

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
theorem periodRec (n : ℕ) :
    2*((n:ℚ)+2)^2 * coeff (n+2) periodSeries =
    (59*((n:ℚ)+2)^2-59*(n+2)+20)*coeff (n+1) periodSeries -
    12*(6*(n+2)-7)*(6*(n+2)-5)*coeff n periodSeries := by
  have e := congrArg (coeff (n+2)) periodEuler
  simp only [map_sub,map_add,map_nsmul,coeff_theta,coeff_succ_X_mul,coeff_X_pow_mul] at e
  push_cast at e
  simp only [nsmul_eq_mul] at e
  linear_combination e

theorem periodMatches : ∀ n : ℕ, coeff n periodSeries = OMA.S_oeis_a318495.a n
  | 0 => periodZero
  | 1 => periodOne
  | n+2 => by
    rw [OMA.S_oeis_a318495.a,← periodMatches n,← periodMatches (n+1)]
    apply (eq_div_iff (by positivity)).mpr
    simpa [mul_comm] using periodRec n

end EllipticPeriod

theorem OMA.solution : type_of% @OMA.S_oeis_a318495.main := by
  intro n hn
  rw [← EllipticPeriod.periodMatches]
  exact EllipticPeriod.periodMult n hn
