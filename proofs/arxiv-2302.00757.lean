import OMAStatements.S_arxiv_2302_00757

/-! Cooper’s level-11 Lucas congruence. Beukers, Tsai and Ye proved the result
by modular forms. Campbell’s constant-term representation (Lemma 1) uses Fei’s
Laurent polynomial. Here an integer divergence certificate verifies the recurrence,
and Frobenius on the exponent cube gives the Lucas congruence. -/

namespace CooperCertificate
variable {R : Type*} [CommRing R]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
def b0 (x y z n : R) : R :=
  (((((((((n+2)*n+1)*z+((2*n+4)*n+2))*z+((n+2)*n+1))*y+((((2*n+4)*n+2)*z+((4*n+8)*n+4))*z+((2*n+4)*n+2)))*y+((((n+2)*n+1)*z+((2*n+4)*n+2))*z+((n+2)*n+1)))*x+((((((3*n+7)*n+5)*z+((3*n+7)*n+5))*z*y+(((((3*n+7)*n+5)*z+(((-2)*n+12)*n+14))*z+(((-2)*n+12)*n+12))*z+((3*n+7)*n+4)))*y+(((((3*n+7)*n+5)*z+(((-2)*n+12)*n+12))*z+((n+19)*n+15))*z+((6*n+14)*n+11)))*y+((((3*n+7)*n+4)*z+((6*n+7)*n+7))*z+(((-4)*n+1)*n+5))))*x+((((((3*n+7)*n+4)*z*z*y+((((10*n+30)*n+38)*z+(((-7)*n+18)*n+36))*z+((10*n+30)*n+38))*z)*y+((((((3*n+7)*n+4)*z+(((-7)*n+18)*n+68))*z+(((-30)*n+(-40))*n+54))*z+(((-1)*n+36)*n+52))*z+((2*n+5)*n+3)))*y+(((((10*n+30)*n+6)*z+(((-1)*n+29)*n+16))*z+(((-46)*n+12)*n+20))*z+((4*n+10)*n+9)))*y+((((2*n+5)*n+3)*z+((4*n+3)*n+5))*z+(((-5)*n+(-1))*n+4))))*x+((((((12*n+40)*n+27)*z+(((-2)*n+(-4))*n+(-2)))*z*z*y+(((((12*n+56)*n+39)*z+(((-18)*n+16)*n+114))*z+((15*n+(-35))*n+6))*z+((7*n+23)*n+33))*z)*y+(((((-18)*n*n+18)*z+(((-9)*n+(-71))*n+98))*z+(((-22)*n+(-61))*n+43))*z+((3*n+26)*n+38))*z)*y+((((7*n+23)*n+1)*z+((3*n+19)*n+2))*z+(((-43)*n+13)*n+3))*z)*y)*x+((((((35*n+64)*n+29)*z+((-1)*n+(-19)))*z+(((-5)*n+(-11))*n+(-6)))*z*z*y+(((((-24)*n+(-5))*n+65)*z+((4*n+(-104))*n+16))*z+((26*n+(-29))*n+(-7)))*z*z)*y+(((((-21)*n+(-7))*n+14)*z+((10*n+(-25))*n+13))*z+(((-1)*n+(-2))*n+(-1)))*z*z)*y*y
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
def eb0 (x y z n : R) : R :=
  (((((((((4*n+8)*n+4)*z+((8*n+16)*n+8))*z+((4*n+8)*n+4))*y+((((8*n+16)*n+8)*z+((16*n+32)*n+16))*z+((8*n+16)*n+8)))*y+((((4*n+8)*n+4)*z+((8*n+16)*n+8))*z+((4*n+8)*n+4)))*x+((((((9*n+21)*n+15)*z+((9*n+21)*n+15))*z*y+(((((9*n+21)*n+15)*z+(((-6)*n+36)*n+42))*z+(((-6)*n+36)*n+36))*z+((9*n+21)*n+12)))*y+(((((9*n+21)*n+15)*z+(((-6)*n+36)*n+36))*z+((3*n+57)*n+45))*z+((18*n+42)*n+33)))*y+((((9*n+21)*n+12)*z+((18*n+21)*n+21))*z+(((-12)*n+3)*n+15))))*x+((((((6*n+14)*n+8)*z*z*y+((((20*n+60)*n+76)*z+(((-14)*n+36)*n+72))*z+((20*n+60)*n+76))*z)*y+((((((6*n+14)*n+8)*z+(((-14)*n+36)*n+136))*z+(((-60)*n+(-80))*n+108))*z+(((-2)*n+72)*n+104))*z+((4*n+10)*n+6)))*y+(((((20*n+60)*n+12)*z+(((-2)*n+58)*n+32))*z+(((-92)*n+24)*n+40))*z+((8*n+20)*n+18)))*y+((((4*n+10)*n+6)*z+((8*n+6)*n+10))*z+(((-10)*n+(-2))*n+8))))*x+((((((12*n+40)*n+27)*z+(((-2)*n+(-4))*n+(-2)))*z*z*y+(((((12*n+56)*n+39)*z+(((-18)*n+16)*n+114))*z+((15*n+(-35))*n+6))*z+((7*n+23)*n+33))*z)*y+(((((-18)*n*n+18)*z+(((-9)*n+(-71))*n+98))*z+(((-22)*n+(-61))*n+43))*z+((3*n+26)*n+38))*z)*y+((((7*n+23)*n+1)*z+((3*n+19)*n+2))*z+(((-43)*n+13)*n+3))*z)*y)*x
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
def b1 (x y z n : R) : R :=
  (((((z+1)*z*y*y+(((-2)*z+(-5))*z+(-3)))*y+(((-1)*z+(-4))*z+(-3)))*x+((((((n+2)*n+1)*z*z*y+((32*z+24)*z+32)*z)*y+(-16)*z*z)*y+((((-32)*z+(((-7)*n+8)*n+(-41)))*z+((6*n+18)*n+(-36)))*z+((7*n+6)*n+(-1))))*y+(((((-1)*n+(-2))*n+(-1))*z+((6*n+4)*n+(-2)))*z+((7*n+6)*n+(-1)))))*x+((((((5*n+17)*n+26)*z+((5*n+3)*n+(-4)))*z*z*y+((((((-16)*n+20)*n+31)*z+((13*n+(-3))*n+46))*z+((21*n+9)*n+(-20)))*z+(((-8)*n+(-10))*n+31))*z)*y+((((((-30)*n+(-10))*n+(-31))*z+(((-35)*n+(-91))*n+(-46)))*z+((30*n+20)*n+(-68)))*z+((21*n+(-25))*n+1))*z)*y+(((((-13)*n+(-49))*n+(-16))*z+((14*n+(-50))*n+(-20)))*z+((29*n+(-15))*n+(-30)))*z)*y)*x+((((((10*n+35)*n+25)*z+((20*n+12)*n+(-22)))*z+(((-4)*n+(-9))*n+(-5)))*z*z*y+(((((-32)*n+(-22))*n+10)*z+((4*n+(-24))*n+(-32)))*z+((24*n+(-2))*n+(-26)))*z*z)*y+(((((-42)*n+(-57))*n+(-15))*z+(((-16)*n+(-36))*n+(-10)))*z+((28*n+7)*n+(-21)))*z*z)*y*y
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
def eb1 (x y z n : R) : R :=
  ((((3*z+3)*z*y*y+(((-2)*z+(-5))*z+(-3)))*y*x+(((((4*n+8)*n+4)*z*z*y+((96*z+72)*z+96)*z)*y+(-32)*z*z)*y+((((-32)*z+(((-7)*n+8)*n+(-41)))*z+((6*n+18)*n+(-36)))*z+((7*n+6)*n+(-1))))*y)*x+((((((20*n+68)*n+104)*z+((20*n+12)*n+(-16)))*z*z*y+((((((-48)*n+60)*n+93)*z+((39*n+(-9))*n+138))*z+((63*n+27)*n+(-60)))*z+(((-24)*n+(-30))*n+93))*z)*y+((((((-60)*n+(-20))*n+(-62))*z+(((-70)*n+(-182))*n+(-92)))*z+((60*n+40)*n+(-136)))*z+((42*n+(-50))*n+2))*z)*y+(((((-13)*n+(-49))*n+(-16))*z+((14*n+(-50))*n+(-20)))*z+((29*n+(-15))*n+(-30)))*z)*y)*x+((((((40*n+140)*n+100)*z+((80*n+48)*n+(-88)))*z+(((-16)*n+(-36))*n+(-20)))*z*z*y+(((((-96)*n+(-66))*n+30)*z+((12*n+(-72))*n+(-96)))*z+((72*n+(-6))*n+(-78)))*z*z)*y+(((((-84)*n+(-114))*n+(-30))*z+(((-32)*n+(-72))*n+(-20)))*z+((56*n+14)*n+(-42)))*z*z)*y*y
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
def b2 (x y z n : R) : R :=
  ((((((z*z+(-2))*z+(-1))*y+(z*z*z+1))*y+((((-7)*n+1)*n+2)*z+(((-7)*n+1)*n+2)))*x+((((((((n+2)*n+1)*z+24)*z+(-16))*z+(-40))*z+(((-1)*n+(-2))*n+(-1)))*y+(((((-40)*n+33)*n+9)*z+(((-42)*n+22)*n+8))*z+(((-2)*n+(-11))*n+(-1))))*y+((((-8)*n+(-8))*n*z+((-16)*n+(-16))*n)*z+((-8)*n+(-8))*n)))*x+(((((-1)*z+(((-14)*n+(-30))*n+1))*z*z*y+(((((5*n+33)*n+6)*z+((37*n+25)*n+18))*z+((29*n+(-103))*n+(-146)))*z+(((-5)*n+(-25))*n+(-36)))*z)*y+(((((5*n+(-13))*n+16)*z+((5*n+(-35))*n+72))*z+((5*n+13)*n+(-51)))*z+((5*n+(-29))*n+(-75)))*z)*y+(((((-32)*n+2)*n+(-1))*z+(((-59)*n+49)*n+6))*z+(((-27)*n+47)*n+7))*z)*y)*x+((((((26*n+31)*n+5)*z+((8*n+(-22))*n+(-30)))*z+(((-18)*n+(-53))*n+(-35)))*z*z*y+((((20*n+4)*n+42)*z+((44*n+(-88))*n+(-40)))*z+((24*n+(-92))*n+(-82)))*z*z)*y+(((((-20)*n+(-5))*n+15)*z+(((-8)*n+6)*n+14))*z+((12*n+11)*n+(-1)))*z*z)*y*y
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
def eb2 (x y z n : R) : R :=
  (((((3*z*z+(-2))*z*y+3*z*z*z)*y+(((-7)*n+1)*n+2)*z)*x+(((((((4*n+8)*n+4)*z+72)*z+(-32))*z+(-40))*z*y+((((-80)*n+66)*n+18)*z+(((-42)*n+22)*n+8))*z)*y+(((-16)*n+(-16))*n*z+((-16)*n+(-16))*n)*z))*x+(((((-3)*z+(((-28)*n+(-60))*n+2))*z*z*y+(((((20*n+132)*n+24)*z+((111*n+75)*n+54))*z+((58*n+(-206))*n+(-292)))*z+(((-5)*n+(-25))*n+(-36)))*z)*y+(((((20*n+(-52))*n+64)*z+((15*n+(-105))*n+216))*z+((10*n+26)*n+(-102)))*z+((5*n+(-29))*n+(-75)))*z)*y+(((((-96)*n+6)*n+(-3))*z+(((-118)*n+98)*n+12))*z+(((-27)*n+47)*n+7))*z)*y)*x+((((((104*n+124)*n+20)*z+((24*n+(-66))*n+(-90)))*z+(((-36)*n+(-106))*n+(-70)))*z*z*y+((((80*n+16)*n+168)*z+((132*n+(-264))*n+(-120)))*z+((48*n+(-184))*n+(-164)))*z*z)*y+(((((-80)*n+(-20))*n+60)*z+(((-24)*n+18)*n+42))*z+((24*n+22)*n+(-2)))*z*z)*y*y
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
def P (x y z : R) : R :=
  (((z+1)*y+(z+1))*x+((z*y+((z+4)*z+1))*y+(z+1)))*x+((z+1)*z*y+(z+1)*z)*y
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
def ep0 (x y z : R) : R :=
  (((2*z+2)*y+(2*z+2))*x+((z*y+((z+4)*z+1))*y+(z+1)))*x
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
def ep1 (x y z : R) : R :=
  ((z+1)*y*x+(2*z*y+((z+4)*z+1))*y)*x+((2*z+2)*z*y+(z+1)*z)*y
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
def ep2 (x y z : R) : R :=
  ((z*y+z)*x+((z*y+(2*z+4)*z)*y+z))*x+((2*z+1)*z*y+(2*z+1)*z)*y
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem identity (x y z n : R) :
  (n+1)^3*(P x y z)^3 - 2*(2*n+1)*(5*n^2+5*n+2)*(x*y*z)*(P x y z)^2 + 8*n*(7*n^2+1)*(x*y*z)^2*(P x y z) - 22*n*(2*n-1)*(n-1)*(x*y*z)^3 =
  ((n-1)*b0 x y z n * ep0 x y z + P x y z * eb0 x y z n - (n+1)*P x y z*b0 x y z n) +
  ((n-1)*b1 x y z n * ep1 x y z + P x y z * eb1 x y z n - (n+1)*P x y z*b1 x y z n) +
  ((n-1)*b2 x y z n * ep2 x y z + P x y z * eb2 x y z n - (n+1)*P x y z*b2 x y z n) := by
  unfold P b0 b1 b2 eb0 eb1 eb2 ep0 ep1 ep2
  ring
end CooperCertificate

namespace CooperCertificate
open MvPolynomial
abbrev Index := Fin 3
noncomputable def diag (n : ℕ) : Index →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ => n)
@[simp] theorem diag_apply (n : ℕ) (i : Index) : diag n i = n := rfl
theorem diag_split (p q r : ℕ) : diag r + p • diag q = diag (r+p*q) := by
  ext i
  simp [nsmul_eq_mul]
theorem digit_unique {p q r a b : ℕ} (hr : r < p) (ha : a ≤ 2*r)
    (hs : a+b=r+p*q) (hb : p ∣ b) : a=r ∧ b=p*q := by
  obtain ⟨l,rfl⟩ := hb
  rcases lt_trichotomy l q with h | rfl | h
  · have := Nat.mul_le_mul_left p (show l+1 ≤ q by omega)
    nlinarith
  · omega
  · have := Nat.mul_le_mul_left p (show q+1 ≤ l by omega)
    nlinarith

theorem diagonal_lucas {p : ℕ} (hp : p.Prime)
    (f : MvPolynomial Index (ZMod p)) (hdeg : ∀ i, degreeOf i f ≤ 2)
    (q r : ℕ) (hr : r < p) :
    coeff (diag (r+p*q)) (f^(r+p*q)) =
      coeff (diag r) (f^r) * coeff (diag q) (f^q) := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  have hfr : frobenius (ZMod p) p = RingHom.id _ := by
    ext a
    exact ZMod.pow_card a
  have he : (f^q)^p = expand p (f^q) := by
    rw [← map_frobenius_expand, hfr, MvPolynomial.map_id]
  rw [pow_add, show f^(p*q) = (f^q)^p by rw [← pow_mul, Nat.mul_comm], he, coeff_mul]
  let pick := (diag r, p • diag q)
  trans coeff pick.1 (f^r) * coeff pick.2 (expand p (f^q))
  · apply Finset.sum_eq_single pick
    · intro t ht hne
      by_contra hn
      have ha : coeff t.1 (f^r) ≠ 0 := fun h => hn (by rw [h]; exact zero_mul _)
      have hb : coeff t.2 (expand p (f^q)) ≠ 0 := fun h => hn (by rw [h]; exact mul_zero _)
      have ht' := Finset.HasAntidiagonal.mem_antidiagonal.mp ht
      have huv (i : Index) : t.1 i = r ∧ t.2 i = p*q := by
        apply digit_unique hr
        · have h1 := monomial_le_degreeOf i (mem_support_iff.mpr ha)
          have h2 := degreeOf_pow_le i f r
          have h3 := hdeg i
          nlinarith
        · simpa using DFunLike.congr_fun ht' i
        · by_contra hd
          exact hb (coeff_expand_of_not_dvd (f^q) hd)
      apply hne
      apply Prod.ext
      · ext i
        exact (huv i).1
      · ext i
        simpa [pick, nsmul_eq_mul] using (huv i).2
    · intro h
      exact (h (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by simpa [pick, Nat.mul_comm] using diag_split p q r))).elim
  · exact congrArg (coeff (diag r) (f^r) * ·) (coeff_expand_smul p hp.ne_zero _ _)
theorem diagonal_digits {p : ℕ} (hp : p.Prime)
    (f : MvPolynomial Index (ZMod p)) (hdeg : ∀ i, degreeOf i f ≤ 2) (n : ℕ) :
    coeff (diag n) (f^n) =
      ((p.digits n).map (fun d => coeff (diag d) (f^d))).prod := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      have hd : diag 0 = 0 := by ext; simp
      simp [hd]
    · rw [Nat.digits_eq_cons_digits_div hp.one_lt hn, List.map_cons, List.prod_cons, ← ih _ (Nat.div_lt_self (Nat.pos_of_ne_zero hn) hp.one_lt)]
      simpa only [Nat.mod_add_div] using diagonal_lucas hp f hdeg (n/p) (n%p) (Nat.mod_lt _ hp.pos)
end CooperCertificate

namespace CooperCertificate
open MvPolynomial
private theorem finNe01 : (0:Fin 3) ≠ 1 := by decide
private theorem finNe02 : (0:Fin 3) ≠ 2 := by decide
private theorem finNe10 : (1:Fin 3) ≠ 0 := by decide
private theorem finNe12 : (1:Fin 3) ≠ 2 := by decide
private theorem finNe20 : (2:Fin 3) ≠ 0 := by decide
private theorem finNe21 : (2:Fin 3) ≠ 1 := by decide
abbrev IP := MvPolynomial Index ℤ
noncomputable def mon : IP := X 0 * X 1 * X 2
theorem diag_add (a b : ℕ) : diag (a+b) = diag a + diag b := by ext; simp
theorem mon_pow (n : ℕ) : mon^n = monomial (diag n) (1:ℤ) := by
  have hu : diag 1 = Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1 := by
    ext i
    fin_cases i <;> simp [finNe01, finNe02, finNe10, finNe12, finNe20, finNe21, Finsupp.single_apply]
  have hm : mon = monomial (diag 1) (1:ℤ) := by simp [mon, X, monomial_mul,hu]
  rw [hm, monomial_pow]
  simp only [one_pow]
  have h : n • diag 1 = diag n := by ext i; simp [nsmul_eq_mul]
  rw [h]
theorem shift (f : IP) (a b : ℕ) :
    coeff (diag (a+b)) (mon^b * f) = coeff (diag a) f := by
  rw [mon_pow, Nat.add_comm a b, diag_add, coeff_monomial_mul, one_mul]
theorem euler (i : Index) (f : IP) (m : Index →₀ ℕ) :
    coeff m (X i * pderiv i f) = (m i : ℤ) * coeff m f := by
  classical
  induction f using MvPolynomial.induction_on' with
  | add f g hf hg => simp [map_add, mul_add, hf, hg]
  | monomial e a =>
    rw [X_mul_pderiv_monomial, coeff_smul, nsmul_eq_mul]
    by_cases h : e=m
    · simp [h]
    · simp [coeff_monomial,h,Ne.symm h]
theorem flux (k : ℕ) (i : Index) (f b : IP) :
    coeff (diag (k+3))
      (f^k * (((k:IP)+1)*b*(X i*pderiv i f) + f*(X i*pderiv i b)
        - ((k:IP)+3)*f*b)) = 0 := by
  have he := euler i (f^(k+1)*b) (diag (k+3))
  have hid : f^k * (((k:IP)+1)*b*(X i*pderiv i f) + f*(X i*pderiv i b) - ((k:IP)+3)*f*b) =
    X i*pderiv i (f^(k+1)*b) - C ((k:ℤ)+3)*(f^(k+1)*b) := by
    rw [pderiv_mul, pderiv_pow]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, map_add, map_natCast, map_ofNat, pow_succ f]
    ring
  rw [hid, coeff_sub, coeff_C_mul, he]
  simp
end CooperCertificate

namespace CooperCertificate
open MvPolynomial
abbrev Poly := MvPolynomial (Fin 3) ℤ
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
private theorem pdNum (i : Fin 3) (n : ℕ) [n.AtLeastTwo] :
    pderiv i (OfNat.ofNat n : Poly) = 0 := (pderiv i).map_natCast n
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem der_ep0 : (X 0 : Poly) * pderiv 0 (P (X 0) (X 1) (X 2)) = ep0 (X 0) (X 1) (X 2) := by
  simp only [finNe01, finNe02, finNe10, finNe12, finNe20, finNe21, if_true, if_false, zero_add, add_zero, mul_zero, zero_mul, one_mul, mul_one, P, ep0, MvPolynomial.pderiv_mul, map_add, map_neg, MvPolynomial.pderiv_C, MvPolynomial.pderiv_one, pdNum 0 4, MvPolynomial.pderiv_X, Pi.single_apply]
  ring
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem der_ep1 : (X 1 : Poly) * pderiv 1 (P (X 0) (X 1) (X 2)) = ep1 (X 0) (X 1) (X 2) := by
  simp only [finNe01, finNe02, finNe10, finNe12, finNe20, finNe21, if_true, if_false, zero_add, add_zero, mul_zero, zero_mul, one_mul, mul_one, P, ep1, MvPolynomial.pderiv_mul, map_add, map_neg, MvPolynomial.pderiv_C, MvPolynomial.pderiv_one, pdNum 1 4, MvPolynomial.pderiv_X, Pi.single_apply]
  ring
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem der_ep2 : (X 2 : Poly) * pderiv 2 (P (X 0) (X 1) (X 2)) = ep2 (X 0) (X 1) (X 2) := by
  simp only [finNe01, finNe02, finNe10, finNe12, finNe20, finNe21, if_true, if_false, zero_add, add_zero, mul_zero, zero_mul, one_mul, mul_one, P, ep2, MvPolynomial.pderiv_mul, map_add, map_neg, MvPolynomial.pderiv_C, MvPolynomial.pderiv_one, pdNum 2 4, MvPolynomial.pderiv_X, Pi.single_apply]
  ring
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem der_eb0 (n : ℤ) : (X 0 : Poly) * pderiv 0 (b0 (X 0) (X 1) (X 2) (C n)) = eb0 (X 0) (X 1) (X 2) (C n) := by
  simp only [finNe01, finNe02, finNe10, finNe12, finNe20, finNe21, if_true, if_false, zero_add, add_zero, mul_zero, zero_mul, one_mul, mul_one, b0, eb0, MvPolynomial.pderiv_mul, map_add, map_neg, MvPolynomial.pderiv_C, MvPolynomial.pderiv_one, pdNum 0 2, pdNum 0 3, pdNum 0 4, pdNum 0 5, pdNum 0 6, pdNum 0 7, pdNum 0 8, pdNum 0 9, pdNum 0 10, pdNum 0 11, pdNum 0 12, pdNum 0 13, pdNum 0 14, pdNum 0 15, pdNum 0 16, pdNum 0 18, pdNum 0 19, pdNum 0 20, pdNum 0 21, pdNum 0 22, pdNum 0 23, pdNum 0 24, pdNum 0 25, pdNum 0 26, pdNum 0 27, pdNum 0 29, pdNum 0 30, pdNum 0 33, pdNum 0 35, pdNum 0 36, pdNum 0 38, pdNum 0 39, pdNum 0 40, pdNum 0 43, pdNum 0 46, pdNum 0 52, pdNum 0 54, pdNum 0 56, pdNum 0 61, pdNum 0 64, pdNum 0 65, pdNum 0 68, pdNum 0 71, pdNum 0 98, pdNum 0 104, pdNum 0 114, MvPolynomial.pderiv_X, Pi.single_apply]
  ring
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem der_eb1 (n : ℤ) : (X 1 : Poly) * pderiv 1 (b1 (X 0) (X 1) (X 2) (C n)) = eb1 (X 0) (X 1) (X 2) (C n) := by
  simp only [finNe01, finNe02, finNe10, finNe12, finNe20, finNe21, if_true, if_false, zero_add, add_zero, mul_zero, zero_mul, one_mul, mul_one, b1, eb1, MvPolynomial.pderiv_mul, map_add, map_neg, MvPolynomial.pderiv_C, MvPolynomial.pderiv_one, pdNum 1 2, pdNum 1 3, pdNum 1 4, pdNum 1 5, pdNum 1 6, pdNum 1 7, pdNum 1 8, pdNum 1 9, pdNum 1 10, pdNum 1 12, pdNum 1 13, pdNum 1 14, pdNum 1 15, pdNum 1 16, pdNum 1 17, pdNum 1 18, pdNum 1 20, pdNum 1 21, pdNum 1 22, pdNum 1 24, pdNum 1 25, pdNum 1 26, pdNum 1 28, pdNum 1 29, pdNum 1 30, pdNum 1 31, pdNum 1 32, pdNum 1 35, pdNum 1 36, pdNum 1 41, pdNum 1 42, pdNum 1 46, pdNum 1 49, pdNum 1 50, pdNum 1 57, pdNum 1 68, pdNum 1 91, MvPolynomial.pderiv_X, Pi.single_apply]
  ring
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem der_eb2 (n : ℤ) : (X 2 : Poly) * pderiv 2 (b2 (X 0) (X 1) (X 2) (C n)) = eb2 (X 0) (X 1) (X 2) (C n) := by
  simp only [finNe01, finNe02, finNe10, finNe12, finNe20, finNe21, if_true, if_false, zero_add, add_zero, mul_zero, zero_mul, one_mul, mul_one, b2, eb2, MvPolynomial.pderiv_mul, map_add, map_neg, MvPolynomial.pderiv_C, MvPolynomial.pderiv_one, pdNum 2 2, pdNum 2 4, pdNum 2 5, pdNum 2 6, pdNum 2 7, pdNum 2 8, pdNum 2 9, pdNum 2 11, pdNum 2 12, pdNum 2 13, pdNum 2 14, pdNum 2 15, pdNum 2 16, pdNum 2 18, pdNum 2 20, pdNum 2 22, pdNum 2 24, pdNum 2 25, pdNum 2 26, pdNum 2 27, pdNum 2 29, pdNum 2 30, pdNum 2 31, pdNum 2 32, pdNum 2 33, pdNum 2 35, pdNum 2 36, pdNum 2 37, pdNum 2 40, pdNum 2 42, pdNum 2 44, pdNum 2 47, pdNum 2 49, pdNum 2 51, pdNum 2 53, pdNum 2 59, pdNum 2 72, pdNum 2 75, pdNum 2 82, pdNum 2 88, pdNum 2 92, pdNum 2 103, pdNum 2 146, MvPolynomial.pderiv_X, Pi.single_apply]
  ring
end CooperCertificate

namespace CooperCertificate
open MvPolynomial
noncomputable abbrev F : IP := P (X 0) (X 1) (X 2)
noncomputable def seq (n : ℕ) : ℤ := coeff (diag n) (F^n)
theorem recurrence_aux (k : ℕ)
    (hi : let x : IP := X 0; let y : IP := X 1; let z : IP := X 2
          let n : IP := (k:IP)+2
          (n+1)^3*F^3 - 2*(2*n+1)*(5*n^2+5*n+2)*mon*F^2 + 8*n*(7*n^2+1)*mon^2*F - 22*n*(2*n-1)*(n-1)*mon^3 =
          ((n-1)*b0 x y z n*ep0 x y z+F*eb0 x y z n-(n+1)*F*b0 x y z n) +
          ((n-1)*b1 x y z n*ep1 x y z+F*eb1 x y z n-(n+1)*F*b1 x y z n) +
          ((n-1)*b2 x y z n*ep2 x y z+F*eb2 x y z n-(n+1)*F*b2 x y z n)) :
    let n : ℤ := (k:ℤ)+2
    (n+1)^3 * seq (k+3) - 2*(2*n+1)*(5*n^2+5*n+2)*seq (k+2)
    + 8*n*(7*n^2+1)*seq (k+1) - 22*n*(2*n-1)*(n-1)*seq k = 0 := by
  let n : ℤ := (k:ℤ)+2
  let a := (n+1)^3
  let b := 2*(2*n+1)*(5*n^2+5*n+2)
  let c := 8*n*(7*n^2+1)
  let d := 22*n*(2*n-1)*(n-1)
  let B0 := b0 (X 0) (X 1) (X 2) (C n : IP)
  let B1 := b1 (X 0) (X 1) (X 2) (C n : IP)
  let B2 := b2 (X 0) (X 1) (X 2) (C n : IP)
  let G (i : Index) (B : IP) := F^k * (((k:IP)+1)*B*(X i*pderiv i F) + F*(X i*pderiv i B) - ((k:IP)+3)*F*B)
  have con : C a*F^(k+3) - C b*(mon^1*F^(k+2)) + C c*(mon^2*F^(k+1)) - C d*(mon^3*F^k) =
      G 0 B0 + G 1 B1 + G 2 B2 := by
    dsimp only at hi
    dsimp only [G,B0,B1,B2]
    rw [der_ep0, der_ep1, der_ep2, der_eb0, der_eb1, der_eb2]
    dsimp only [a,b,c,d,n]
    push_cast
    simp only [map_add, map_mul, map_pow, map_sub, map_natCast, map_ofNat, map_one]
    simp only [pow_add F]
    linear_combination F^k * hi
  have h := congrArg (coeff (diag (k+3))) con
  have s1 := shift (F^(k+2)) (k+2) 1
  have s2 := shift (F^(k+1)) (k+1) 2
  have s3 := shift (F^k) k 3
  change a * seq (k+3) - b * seq (k+2) + c * seq (k+1) - d * seq k = 0
  simpa only [coeff_add, coeff_sub, coeff_C_mul, s1, s2, s3, G, flux, add_zero, seq] using h
end CooperCertificate

namespace CooperCertificate
open MvPolynomial
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem index_eq (a b c n : ℕ) :
  Finsupp.single (0:Index) a + Finsupp.single 1 b + Finsupp.single 2 c = diag n ↔
    a=n ∧ b=n ∧ c=n := by
  constructor
  · intro h
    have h0 := DFunLike.congr_fun h 0
    have h1 := DFunLike.congr_fun h 1
    have h2 := DFunLike.congr_fun h 2
    simp [finNe01, finNe02, finNe10, finNe12, finNe20, finNe21, Finsupp.single_apply] at *
    exact ⟨h0,h1,h2⟩
  · rintro ⟨rfl,rfl,rfl⟩
    ext i
    fin_cases i <;> simp [finNe01, finNe02, finNe10, finNe12, finNe20, finNe21, Finsupp.single_apply]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem coeff_term (a b c n : ℕ) (v : ℤ) :
    coeff (diag n) (C v * ((X 0 : IP)^a * (X 1)^b * (X 2)^c)) =
    if a=n ∧ b=n ∧ c=n then v else 0 := by
  rw [coeff_C_mul]
  simp only [X_pow_eq_monomial, monomial_mul, mul_one, coeff_monomial, index_eq]
  split <;> simp
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem base0 : coeff (diag 0) ((P (X 0) (X 1) (X 2) : IP)^0) = 1 := by
  have h : (P (X 0) (X 1) (X 2) : IP)^0 = C (1:ℤ) * ((X 0 : IP)^0 * (X 1)^0 * (X 2)^0) := by
    unfold P
    push_cast
    simp only [map_ofNat, map_one]
    ring
  rw [h]
  simp only [coeff_add, coeff_term]
  decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem base1 : coeff (diag 1) ((P (X 0) (X 1) (X 2) : IP)^1) = 4 := by
  have h : (P (X 0) (X 1) (X 2) : IP)^1 = C (1:ℤ) * ((X 0 : IP)^2 * (X 1)^0 * (X 2)^0) +
     C (1:ℤ) * ((X 0 : IP)^1 * (X 1)^0 * (X 2)^1) +
     C (1:ℤ) * ((X 0 : IP)^2 * (X 1)^0 * (X 2)^1) +
     C (4:ℤ) * ((X 0 : IP)^1 * (X 1)^1 * (X 2)^1) +
     C (1:ℤ) * ((X 0 : IP)^1 * (X 1)^1 * (X 2)^0) +
     C (1:ℤ) * ((X 0 : IP)^0 * (X 1)^1 * (X 2)^1) +
     C (1:ℤ) * ((X 0 : IP)^0 * (X 1)^2 * (X 2)^1) +
     C (1:ℤ) * ((X 0 : IP)^2 * (X 1)^1 * (X 2)^0) +
     C (1:ℤ) * ((X 0 : IP)^2 * (X 1)^1 * (X 2)^1) +
     C (1:ℤ) * ((X 0 : IP)^1 * (X 1)^2 * (X 2)^1) +
     C (1:ℤ) * ((X 0 : IP)^0 * (X 1)^1 * (X 2)^2) +
     C (1:ℤ) * ((X 0 : IP)^1 * (X 1)^1 * (X 2)^2) +
     C (1:ℤ) * ((X 0 : IP)^0 * (X 1)^2 * (X 2)^2) +
     C (1:ℤ) * ((X 0 : IP)^1 * (X 1)^0 * (X 2)^0) := by
    unfold P
    push_cast
    simp only [map_ofNat, map_one]
    ring
  rw [h]
  simp only [coeff_add, coeff_term]
  decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem base2 : coeff (diag 2) ((P (X 0) (X 1) (X 2) : IP)^2) = 28 := by
  have h : (P (X 0) (X 1) (X 2) : IP)^2 = C (1:ℤ) * ((X 0 : IP)^4 * (X 1)^0 * (X 2)^0) +
     C (4:ℤ) * ((X 0 : IP)^3 * (X 1)^0 * (X 2)^1) +
     C (2:ℤ) * ((X 0 : IP)^4 * (X 1)^0 * (X 2)^1) +
     C (14:ℤ) * ((X 0 : IP)^3 * (X 1)^1 * (X 2)^1) +
     C (4:ℤ) * ((X 0 : IP)^3 * (X 1)^1 * (X 2)^0) +
     C (12:ℤ) * ((X 0 : IP)^2 * (X 1)^1 * (X 2)^1) +
     C (14:ℤ) * ((X 0 : IP)^2 * (X 1)^2 * (X 2)^1) +
     C (2:ℤ) * ((X 0 : IP)^4 * (X 1)^1 * (X 2)^0) +
     C (4:ℤ) * ((X 0 : IP)^4 * (X 1)^1 * (X 2)^1) +
     C (12:ℤ) * ((X 0 : IP)^3 * (X 1)^2 * (X 2)^1) +
     C (14:ℤ) * ((X 0 : IP)^2 * (X 1)^1 * (X 2)^2) +
     C (12:ℤ) * ((X 0 : IP)^3 * (X 1)^1 * (X 2)^2) +
     C (28:ℤ) * ((X 0 : IP)^2 * (X 1)^2 * (X 2)^2) +
     C (2:ℤ) * ((X 0 : IP)^3 * (X 1)^0 * (X 2)^0) +
     C (1:ℤ) * ((X 0 : IP)^2 * (X 1)^0 * (X 2)^2) +
     C (2:ℤ) * ((X 0 : IP)^3 * (X 1)^0 * (X 2)^2) +
     C (4:ℤ) * ((X 0 : IP)^1 * (X 1)^1 * (X 2)^2) +
     C (14:ℤ) * ((X 0 : IP)^1 * (X 1)^2 * (X 2)^2) +
     C (2:ℤ) * ((X 0 : IP)^1 * (X 1)^1 * (X 2)^3) +
     C (4:ℤ) * ((X 0 : IP)^2 * (X 1)^1 * (X 2)^3) +
     C (12:ℤ) * ((X 0 : IP)^1 * (X 1)^2 * (X 2)^3) +
     C (2:ℤ) * ((X 0 : IP)^2 * (X 1)^0 * (X 2)^1) +
     C (1:ℤ) * ((X 0 : IP)^4 * (X 1)^0 * (X 2)^2) +
     C (2:ℤ) * ((X 0 : IP)^4 * (X 1)^1 * (X 2)^2) +
     C (12:ℤ) * ((X 0 : IP)^3 * (X 1)^2 * (X 2)^2) +
     C (2:ℤ) * ((X 0 : IP)^3 * (X 1)^1 * (X 2)^3) +
     C (12:ℤ) * ((X 0 : IP)^2 * (X 1)^2 * (X 2)^3) +
     C (12:ℤ) * ((X 0 : IP)^1 * (X 1)^3 * (X 2)^2) +
     C (12:ℤ) * ((X 0 : IP)^2 * (X 1)^3 * (X 2)^2) +
     C (12:ℤ) * ((X 0 : IP)^1 * (X 1)^3 * (X 2)^3) +
     C (1:ℤ) * ((X 0 : IP)^2 * (X 1)^2 * (X 2)^0) +
     C (4:ℤ) * ((X 0 : IP)^1 * (X 1)^2 * (X 2)^1) +
     C (2:ℤ) * ((X 0 : IP)^1 * (X 1)^3 * (X 2)^1) +
     C (2:ℤ) * ((X 0 : IP)^3 * (X 1)^2 * (X 2)^0) +
     C (4:ℤ) * ((X 0 : IP)^2 * (X 1)^3 * (X 2)^1) +
     C (2:ℤ) * ((X 0 : IP)^2 * (X 1)^1 * (X 2)^0) +
     C (1:ℤ) * ((X 0 : IP)^0 * (X 1)^2 * (X 2)^2) +
     C (2:ℤ) * ((X 0 : IP)^0 * (X 1)^3 * (X 2)^2) +
     C (2:ℤ) * ((X 0 : IP)^0 * (X 1)^2 * (X 2)^3) +
     C (4:ℤ) * ((X 0 : IP)^0 * (X 1)^3 * (X 2)^3) +
     C (2:ℤ) * ((X 0 : IP)^1 * (X 1)^1 * (X 2)^1) +
     C (1:ℤ) * ((X 0 : IP)^0 * (X 1)^4 * (X 2)^2) +
     C (2:ℤ) * ((X 0 : IP)^1 * (X 1)^4 * (X 2)^2) +
     C (2:ℤ) * ((X 0 : IP)^0 * (X 1)^4 * (X 2)^3) +
     C (1:ℤ) * ((X 0 : IP)^4 * (X 1)^2 * (X 2)^0) +
     C (2:ℤ) * ((X 0 : IP)^4 * (X 1)^2 * (X 2)^1) +
     C (2:ℤ) * ((X 0 : IP)^3 * (X 1)^3 * (X 2)^1) +
     C (1:ℤ) * ((X 0 : IP)^4 * (X 1)^2 * (X 2)^2) +
     C (2:ℤ) * ((X 0 : IP)^3 * (X 1)^3 * (X 2)^2) +
     C (2:ℤ) * ((X 0 : IP)^3 * (X 1)^2 * (X 2)^3) +
     C (4:ℤ) * ((X 0 : IP)^2 * (X 1)^3 * (X 2)^3) +
     C (1:ℤ) * ((X 0 : IP)^2 * (X 1)^4 * (X 2)^2) +
     C (2:ℤ) * ((X 0 : IP)^1 * (X 1)^4 * (X 2)^3) +
     C (1:ℤ) * ((X 0 : IP)^0 * (X 1)^2 * (X 2)^4) +
     C (2:ℤ) * ((X 0 : IP)^1 * (X 1)^2 * (X 2)^4) +
     C (2:ℤ) * ((X 0 : IP)^0 * (X 1)^3 * (X 2)^4) +
     C (1:ℤ) * ((X 0 : IP)^2 * (X 1)^2 * (X 2)^4) +
     C (2:ℤ) * ((X 0 : IP)^1 * (X 1)^3 * (X 2)^4) +
     C (1:ℤ) * ((X 0 : IP)^0 * (X 1)^4 * (X 2)^4) +
     C (1:ℤ) * ((X 0 : IP)^2 * (X 1)^0 * (X 2)^0) := by
    unfold P
    push_cast
    simp only [map_ofNat, map_one]
    ring
  rw [h]
  simp only [coeff_add, coeff_term]
  decide
end CooperCertificate

namespace CooperCertificate
open MvPolynomial OMA.S_arxiv_2302_00757
private theorem pform {R : Type*} [CommRing R] (x y z : R) :
    P x y z = (x+y+x*y+y*z)*(x+z+x*z+y*z)+x := by unfold P; ring
theorem pdeg {R : Type*} [CommRing R] [Nontrivial R] (i : Index) :
    degreeOf i (P (X 0) (X 1) (X 2) : MvPolynomial Index R) ≤ 2 := by
  let V := MvPolynomial Index R
  have hx (j : Index) : degreeOf i (X j : V) ≤ 1 := by simp [degreeOf_X]; split <;> omega
  have hxy (j l : Index) (hne : j ≠ l) : degreeOf i ((X j : V)*X l) ≤ 1 := by
    apply (degreeOf_mul_le ..).trans
    simp only [degreeOf_X]
    split <;> split <;> grind
  have hadd (g h : V) (a : ℕ) (hg : degreeOf i g ≤ a) (hh : degreeOf i h ≤ a) :
      degreeOf i (g+h) ≤ a := (degreeOf_add_le ..).trans (max_le hg hh)
  rw [pform]
  apply hadd
  · apply (degreeOf_mul_le ..).trans
    apply Nat.add_le_add (b:=1) (d:=1)
    · exact hadd _ _ 1 (hadd _ _ 1 (hadd _ _ 1 (hx 0) (hx 1)) (hxy 0 1 (by decide))) (hxy 1 2 (by decide))
    · exact hadd _ _ 1 (hadd _ _ 1 (hadd _ _ 1 (hx 0) (hx 2)) (hxy 0 2 (by decide))) (hxy 1 2 (by decide))
  · exact (hx 0).trans (by decide)

theorem modular (p : ℕ) (hp : p.Prime) (n : ℕ) :
    let a (k : ℕ) := coeff (diag k) ((P (X 0) (X 1) (X 2) : IP)^k)
    ((a n : ℤ) : ZMod p) = (((p.digits n).map a).prod : ℤ) := by
  let f : IP := P (X 0) (X 1) (X 2)
  let g := MvPolynomial.map (Int.castRingHom (ZMod p)) f
  haveI : Fact p.Prime := ⟨hp⟩
  have hdeg (i : Index) : degreeOf i g ≤ 2 := by
    simpa only [g,f,pform,map_add,map_mul,map_X] using
      (show degreeOf i (P (X 0) (X 1) (X 2) : MvPolynomial Index (ZMod p)) ≤ 2 from pdeg i)
  have hcast (k : ℕ) : coeff (diag k) (g^k) = ((coeff (diag k) (f^k) : ℤ) : ZMod p) := by
    change coeff (diag k) ((MvPolynomial.map _ f)^k) = _
    rw [← map_pow, coeff_map]; rfl
  have h := diagonal_digits hp g hdeg n
  simp_rw [hcast] at h
  simpa [f, Int.cast_list_prod, List.map_map, Function.comp_def] using h

theorem agree (a : ℕ → ℤ) (h0 : a 0=1) (h1 : a 1=4) (h2 : a 2=28)
    (hr : ∀ k : ℕ, let n : ℤ := (k:ℤ)+2
        (n+1)^3*a (k+3) - 2*(2*n+1)*(5*n^2+5*n+2)*a (k+2) +
        8*n*(7*n^2+1)*a (k+1) - 22*n*(2*n-1)*(n-1)*a k = 0) :
    ∀ n, T n = (a n : ℚ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [h0, T]; norm_num
    | succ n =>
      rcases n with _|n
      · rw [h1]; norm_num [T]
      rcases n with _|k
      · rw [h2]; norm_num [T]
      change T ((k+2)+1) = _
      rw [T]
      rw [show k+2-1=k+1 by omega, show k+2-2=k by omega]
      rw [ih (k+2) (by omega), ih (k+1) (by omega), ih k (by omega)]
      apply (div_eq_iff (by positivity)).2
      have hh : (((k:ℚ)+2)+1)^3*(a (k+3):ℚ) -
          2*(2*((k:ℚ)+2)+1)*(5*((k:ℚ)+2)^2+5*((k:ℚ)+2)+2)*(a (k+2):ℚ) +
          8*((k:ℚ)+2)*(7*((k:ℚ)+2)^2+1)*(a (k+1):ℚ) -
          22*((k:ℚ)+2)*(2*((k:ℚ)+2)-1)*(((k:ℚ)+2)-1)*(a k:ℚ)=0 := by exact_mod_cast hr k
      push_cast
      linarith only [hh]
end CooperCertificate

namespace CooperCertificate
open MvPolynomial OMA.S_arxiv_2302_00757
theorem equalsSeq (n : ℕ) : T n = (seq n : ℚ) := by
  apply agree seq base0 base1 base2 _ n
  intro k
  apply recurrence_aux k
  exact identity (X 0) (X 1) (X 2) ((k:IP)+2)

theorem result : type_of% @OMA.S_arxiv_2302_00757.main := by
  intro p hp n _
  have h : (seq n : ZMod p) = (((p.digits n).map seq).prod : ℤ) := modular p hp n
  have hd : (p:ℤ) ∣ seq n - ((p.digits n).map seq).prod :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h.symm
  obtain ⟨z,hz⟩ := hd
  use z
  have hT : T = fun j => (seq j : ℚ) := funext equalsSeq
  rw [hT]
  simpa only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_list_prod,
    List.map_map, Function.comp_def] using congrArg (fun t : ℤ => (t:ℚ)) hz
end CooperCertificate

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_00757.main := CooperCertificate.result
