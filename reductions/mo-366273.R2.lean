import OMAStatements.S_mo_366273

/-!
# Two factors of a cubic and the exceptional elliptic curve

The total sum x+y+z=t+1 gives three factors with sum 6t and product
D=9t³−3t−2−9n. Testing a divisor a and its cofactor b is enough:
the other two factors have sum 6t−a, product b and square discriminant.
For fixed t, D≡1 mod 3, so this is a finite signed divisor test.

The exceptional curve comes from H. Uppal, Integral points on symmetric
affine cubic surfaces, https://arxiv.org/abs/2204.13472, §5. For the
depressed cubic with parameter m=27n+6, its second auxiliary cubic has an
integer root precisely when m is the ordinate of an integral point on
216.a1. The integral-point list in LMFDB gives H1. H2 is open.
-/

-- Credit: @Katsurado
namespace OMA.R_mo_366273_R2

open OMA.S_mo_366273

/-- Integral points of 216.a1 in the sole residue class relevant to even n. -/
def H1 : Prop := ∀ x y : ℤ, y^2 = x^3 - 12*x + 20 → y % 54 = 6 →
  y = 6 ∨ y = -102

/-- On the other fibers, search over total sums and the signed divisors of D. -/
def H2 : Prop := ∀ n : ℤ, Even n →
  19 ≤ |27*n+6| →
  (∀ r : ℤ, r^3-3*r ≠ 27*n+6) →
  (∀ v : ℤ, v^2 ≠ (27*n+6)^2-36) →
  (∀ x : ℤ, (27*n+6)^2 ≠ x^3-12*x+20) →
  ∃ t a b v : ℤ, a*b = 9*t^3-3*t-2-9*n ∧ v^2 = (6*t-a)^2-4*b

theorem no_centered_root (n r : ℤ) : r^3-3*r ≠ 27*n+6 := by
  intro h
  have hz := congrArg (fun x : ℤ => (x : ZMod 9)) h
  push_cast at hz
  have test : ∀ x : ZMod 9, x^3-3*x ≠ 6 := by decide
  apply test r
  simpa only [show (27 : ZMod 9) = 0 by decide, zero_mul, zero_add] using hz

theorem square_gap (m : ℤ) (hm : 19 ≤ |m|) (v : ℤ) : v^2 ≠ m^2-36 := by
  intro eqn
  have hs := sq_abs m
  have hv := sq_abs v
  have hp := abs_nonneg v
  by_cases lt : |v| < |m|
  · have bound := mul_nonneg (show 0 ≤ |m|-1-|v| by omega)
        (show 0 ≤ |m|-1+|v| by omega)
    nlinarith only [bound,hm,hs,hv,eqn]
  · have bound := mul_nonneg (show 0 ≤ |v|-|m| by omega)
        (show 0 ≤ |v|+|m| by omega)
    nlinarith only [bound,hs,hv,eqn]

theorem auxiliary_root (m : ℤ) :
    (∃ X : ℤ, X^3+36*X^2+324*X+27*m^2-108=0) ↔
      ∃ u : ℤ, m^2 = u^3-12*u+20 := by
  constructor
  · rintro ⟨X,h⟩
    have hz := congrArg (fun v : ℤ => (v : ZMod 3)) h
    push_cast at hz
    have : (X : ZMod 3)^3 = 0 := by
      simpa only [show (36 : ZMod 3) = 0 by decide, show (324 : ZMod 3) = 0 by decide,
        show (27 : ZMod 3) = 0 by decide, show (108 : ZMod 3) = 0 by decide,
        zero_mul, add_zero, sub_zero] using hz
    have h0 : (X : ZMod 3) = 0 := eq_zero_of_pow_eq_zero this
    have hr := (ZMod.intCast_eq_intCast_iff' X 0 3).mp (by simpa using h0)
    let t := X / 3
    have hX : X = 3*t := by dsimp [t]; omega
    refine ⟨-t-4,?_⟩
    rw [hX] at h
    nlinarith only [h]
  · rintro ⟨u,hu⟩
    refine ⟨-3*u-12,?_⟩
    nlinarith only [hu]

theorem recover {n t A B C : ℤ} (hs : A+B+C=6*t)
    (hp : A*B*C=9*t^3-3*t-2-9*n) :
    ∃ x y z : ℤ, n=g x+g y+g z := by
  have modsum := congrArg (fun v : ℤ => (v : ZMod 3)) hs
  have modprod := congrArg (fun v : ℤ => (v : ZMod 3)) hp
  push_cast at modsum modprod
  have test : ∀ a b c : ZMod 3, a+b+c=0 → a*b*c=1 → a=1 ∧ b=1 := by decide
  have res := test A B C
    (by simpa only [show (6 : ZMod 3)=0 by decide, zero_mul] using modsum)
    (by simpa only [show (9 : ZMod 3)=0 by decide, show (3 : ZMod 3)=0 by decide,
      zero_mul, sub_zero, zero_sub, show -(2 : ZMod 3)=1 by decide] using modprod)
  have ha := (ZMod.intCast_eq_intCast_iff' A 1 3).mp (by simpa using res.1)
  have hb := (ZMod.intCast_eq_intCast_iff' B 1 3).mp (by simpa using res.2)
  let p := A/3
  let q := B/3
  have hA : A=3*p+1 := by dsimp [p]; omega
  have hB : B=3*q+1 := by dsimp [q]; omega
  have hC : C=6*t-(3*p+1)-(3*q+1) := by omega
  refine ⟨t-p,t-q,1-t+p+q,?_⟩
  rw [hA,hB,hC] at hp
  unfold g
  nlinarith only [hp]

theorem factor_test (n : ℤ) :
    (∃ x y z : ℤ, n=g x+g y+g z) ↔
      ∃ t a b v : ℤ, a*b=9*t^3-3*t-2-9*n ∧ v^2=(6*t-a)^2-4*b := by
  constructor
  · rintro ⟨x,y,z,rfl⟩
    let t := x+y+z-1
    let A := 3*t+1-3*x
    let B := 3*t+1-3*y
    let C := 3*t+1-3*z
    refine ⟨t,A,B*C,B-C,?_,?_⟩ <;> dsimp [A,B,C,t,g] <;> ring
  · rintro ⟨t,a,b,v,hab,hd⟩
    let u := 6*t-a
    change v^2=u^2-4*b at hd
    have hz := congrArg (fun j : ℤ => (j : ZMod 2)) hd
    push_cast at hz
    have test : ∀ i j k : ZMod 2, i^2=j^2-4*k → i=j := by decide
    have hvu := (ZMod.intCast_eq_intCast_iff' v u 2).mp (test v u b hz)
    let B := (u+v)/2
    have hv : v=2*B-u := by dsimp [B]; omega
    rw [hv] at hd
    have hbc : B*(u-B)=b := by nlinarith only [hd]
    apply recover (t := t) (A := a) (B := B) (C := u-B)
    · dsimp [u]; ring
    · rw [mul_assoc,hbc,hab]

theorem main : H1 → H2 → type_of% @OMA.S_mo_366273.main := by
  intro table generic n hn
  by_cases exceptional : ∃ u : ℤ, (27*n+6)^2=u^3-12*u+20
  · obtain ⟨u,hu⟩ := exceptional
    obtain ⟨k,hk⟩ := hn
    rcases table u (27*n+6) hu (by omega) with h | h
    · have : n=0 := by omega
      rw [this]
      exact ⟨0,0,0,by decide⟩
    · have : n= -4 := by omega
      rw [this]
      exact ⟨-1,-1,0,by decide⟩
  · have hn0 : n ≠ 0 := by
      rintro rfl
      exact exceptional ⟨4, by norm_num⟩
    have big : 19 ≤ |27*n+6| := by
      obtain ⟨k,hk⟩ := hn
      by_cases h : 0 ≤ 27*n+6
      · rw [abs_of_nonneg h]; omega
      · rw [abs_of_neg (by omega : 27*n+6 < 0)]; omega
    exact (factor_test n).mpr (generic n hn big (no_centered_root n)
      (square_gap _ big) (fun x hx => exceptional ⟨x,hx⟩))

end OMA.R_mo_366273_R2
