import OMAReductions.R_mo_262380_R1_H1_R1
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.CharP.Algebra
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Factorization.Basic

-- Credit: @IbnouT

namespace MockThetaEndpoint
open Finset

variable {R : Type*} [CommRing R]

/-- Products in an individual row. -/
def poch (q a : R) : ℕ → R
  | 0 => 1
  | n+1 => poch q a n * (1 - a * q^(n+1))

def gen (N : ℕ) (q a y : R) : R :=
  ∑ n ∈ range N, poch q a n * y^n

private theorem poch_first (q a : R) (n : ℕ) :
    poch q a (n+1) = (1-a*q)*poch q (a*q) n := by
  induction n with
  | zero => simp [poch]
  | succ n ih =>
    change poch q a (n+1) * (1-a*q^(n+1+1)) =
      (1-a*q)*(poch q (a*q) n * (1-a*q*q^(n+1)))
    rw [ih, pow_succ q (n+1)]
    ring

private theorem remove_first (q a y : R) (N : ℕ) :
    ∑ n ∈ range N, poch q a (n+1)*y^(n+1) = y*(1-a*q)*gen N q (a*q) y := by
  unfold gen
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [poch_first, pow_succ]
  ring

private theorem shift_sum (f : ℕ → R) (N : ℕ) :
    (∑ n ∈ range N, f (n+1)) + f 0 = (∑ n ∈ range N, f n) + f N := by
  induction N with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ f]; linear_combination ih

theorem gen_first {N : ℕ} {q a y : R} (hz : poch q a N = 0) :
    gen N q a y = 1+y*(1-a*q)*gen N q (a*q) y := by
  have h := shift_sum (fun n => poch q a n*y^n) N
  rw [remove_first, hz] at h
  simpa [gen, poch, add_comm] using h.symm

theorem gen_difference {N : ℕ} {q a y : R} (hz : poch q a N = 0) :
    (1-y)*gen N q a y = 1-a*q*y*gen N q a (q*y) := by
  have h := shift_sum (fun n => poch q a n*y^n) N
  have hsum : (∑ n ∈ range N, poch q a (n+1)*y^(n+1)) =
      y*gen N q a y - a*q*y*gen N q a (q*y) := by
    simp only [gen, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro n _
    simp only [poch, pow_succ, mul_pow]
    ring
  rw [hsum, hz] at h
  simp only [poch, pow_zero, one_mul, zero_mul, add_zero] at h
  change (1-y)*(∑ n ∈ range N, poch q a n*y^n) = _
  unfold gen at h ⊢
  linear_combination -h

def theta (N : ℕ) (q x : R) := (1-x)*gen N q x x

theorem theta_step {N : ℕ} {q x : R} (hz : poch q x N = 0) :
    theta N q x = 1-q*x^2-q^2*x^3*theta N q (q*x) := by
  rw [theta, gen_difference hz, gen_first (y := q*x) hz]
  unfold theta
  rw [mul_comm x q]
  ring


/-- The polynomial basis used by the finite root-of-unity duality. -/
def basis (z y : R) : ℕ → R
  | 0 => 1
  | n+1 => basis z y n * (y-z^(n+1))

def dual (N : ℕ) (z y : R) := ∑ n ∈ range N, basis z y n

private theorem basis_shift (z y : R) (n : ℕ) :
    basis z (z*y) (n+1) = (y-1) * z^(n+1) * basis z y n := by
  induction n with
  | zero => simp [basis]; ring
  | succ n ih =>
    change basis z (z*y) (n+1) * (z*y-z^(n+1+1)) =
      (y-1)*z^(n+1+1)*(basis z y n*(y-z^(n+1)))
    rw [ih, pow_succ z (n+1)]
    ring

theorem dual_difference (z y : R) (n : ℕ) :
    dual (n+1) z (z*y) = (y-1)^2*dual (n+1) z y + y-y*(y-1)*basis z y n := by
  have h : (∑ j ∈ range n, basis z (z*y) (j+1)) =
      (y-1)*(y * dual n z y - (∑ j ∈ range n, basis z y (j+1))) := by
    simp only [dual, mul_sum, ← sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [basis_shift, basis]
    ring
  have htel := shift_sum (basis z y) n
  rw [show basis z y 0 = 1 from rfl] at htel
  unfold dual at h ⊢
  rw [Finset.sum_range_succ' (basis z (z*y)), h, Finset.sum_range_succ]
  change _ + 1 = _
  linear_combination (1-y)*htel

private theorem basis_eq_zero_at {n j : ℕ} (z : R) (hj : 0 < j) (hjn : j ≤ n) :
    basis z (z^j) n = 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hjn with h | h
    · simp [h, basis]
    · simp [basis, ih (by omega)]

theorem dual_at_power {q z : R} {u : ℕ} (hu : 0 < u) (hq : q^u=1)
    (hqz : z*q=1) (i : ℕ) (hi : i < u) :
    dual u z (q^i) = q^(i+1) + (1-q^(i+1))^2 * dual u z (q^(i+1)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hu.ne'
  have hzq : z*q^(i+1)=q^i := by rw [pow_succ']; calc
    z*(q*q^i) = (z*q)*q^i := by ring
    _ = _ := by rw [hqz, one_mul]
  have hv : q^(i+1)=z^(n-i) := by
    calc
      q^(i+1) = (z*q)^(n-i)*q^(i+1) := by simp [hqz]
      _ = z^(n-i)*q^(n-i+(i+1)) := by rw [mul_pow,pow_add]; ring
      _ = _ := by rw [show n-i+(i+1)=n+1 by omega,hq,mul_one]
  have h := dual_difference z (q^(i+1)) n
  rw [hzq] at h
  by_cases he : n = i
  · subst i; simpa [hq] using h
  · have hzero : basis z (q^(i+1)) n = 0 := by
      rw [hv]; exact basis_eq_zero_at z (by omega) (by omega)
    rw [hzero] at h
    linear_combination h

private theorem iterated_dual (q : R) (f : ℕ → R) (k : ℕ)
    (hf : ∀ j < k, f j = q^(j+1)+(1-q^(j+1))^2*f (j+1)) :
    f 0 = (∑ j ∈ range k, q^(j+1)*(poch q 1 j)^2) + (poch q 1 k)^2 * f k := by
  induction k with
  | zero => simp [poch]
  | succ k ih =>
    have h := ih (fun j hj => hf j (by omega))
    rw [hf k (by omega)] at h
    rw [Finset.sum_range_succ, poch, one_mul]
    linear_combination h

theorem duality {q z : R} {u : ℕ} (hu : 0 < u) (hq : q^u=1) (hqz : z*q=1) :
    dual u z 1 = ∑ j ∈ range u, q^(j+1)*(poch q 1 j)^2 := by
  have h := iterated_dual q (fun i => dual u z (q^i)) u (dual_at_power hu hq hqz)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hu.ne'
  simpa [poch, hq] using h

/-- The triangular exponent in the finite pentagonal expansion. -/
def pent (a : ℕ) := a*(3*a+1)/2

private theorem pent_add (a : ℕ) : pent (a+1) = pent a + 3*a+2 := by
  unfold pent
  have h : (a+1)*(3*(a+1)+1) = a*(3*a+1) + 2*(3*a+2) := by ring
  rw [h]
  omega

/-- Finite iteration before specializing the root or the coefficient ring. -/
theorem theta_iterate (q x : R) (N k : ℕ)
    (hz : ∀ j < k, poch q (q^j*x) N = 0) :
    theta N q x =
      (∑ a ∈ range k, (-1:R)^a*x^(3*a)*q^(pent a)*(1-q^(2*a+1)*x^2))
      + (-1:R)^k*x^(3*k)*q^(pent k)*theta N q (q^k*x) := by
  induction k with
  | zero => simp [pent]
  | succ k ih =>
    have h := ih (fun j hj => hz j (by omega))
    have eqn := theta_step (hz k (by omega))
    rw [eqn] at h
    rw [Finset.sum_range_succ, pent_add]
    rw [show 3*(k+1) = 3*k+3 by omega, pow_add x,
      show pent k + 3*k + 2 = pent k + (3*k+2) by omega, pow_add q]
    rw [pow_succ (-1:R), pow_succ q k]
    have hq : q * (q^k*x) = (q^k*q)*x := by ring
    rw [hq] at h
    rw [h]
    simp only [mul_pow, ← pow_mul]
    rw [show k*2=2*k by omega,show k*3=3*k by omega]
    simp only [pow_add]
    ring

end MockThetaEndpoint

namespace MockThetaEndpoint
open Finset
variable {R : Type*} [CommRing R]

theorem poch_blocks (q a : R) (n m : ℕ) :
    poch q a (n+m) = poch q a n * poch q (a*q^n) m := by
  induction m with
  | zero => simp [poch]
  | succ m ih =>
    change poch q a (n+m) * (1-a*q^(n+m+1)) =
      poch q a n * (poch q (a*q^n) m * (1-(a*q^n)*q^(m+1)))
    rw [ih,show n+m+1=n+(m+1) by omega, pow_add]
    ring

theorem poch_factor {l n : ℕ} (hl : 0 < l) (hn : l ≤ n) (q a : R) :
    1-a*q^l ∣ poch q a n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [poch]
    rcases Nat.eq_or_lt_of_le hn with h | h
    · rw [h]; exact dvd_mul_left _ _
    · exact dvd_mul_of_dvd_left (ih (by omega)) _

theorem poch_zero_three_blocks {u : ℕ} (q e : R) (hq : q^u=1) (he : e^3=0)
    (j : ℕ) (hj : j < u) : poch q (q^j*(1+e)) (3*u) = 0 := by
  have hd := poch_factor (l := u-j) (n := u) (by omega) (by omega) q (q^j*(1+e))
  have hz : 1-(q^j*(1+e))*q^(u-j) = -e := by
    have hh : q^j * q^(u-j) = 1 := by rw [← pow_add,show j+(u-j)=u by omega,hq]
    calc
      _ = 1-(q^j*q^(u-j))*(1+e) := by ring
      _ = -e := by rw [hh]; ring
  rw [hz] at hd
  obtain ⟨b,hb⟩ := hd
  rw [show 3*u=u+(u+u) by omega, poch_blocks, hq, mul_one,
    poch_blocks q _ u u, hq, mul_one, hb]
  linear_combination -b^3*he

theorem power_two_terms (e : R) (he : e^3=0) (n : ℕ) :
    (1+e)^n = 1+(n:R)*e+(n.choose 2:R)*e^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,ih]
    simp only [Nat.choose_succ_succ,Nat.choose_one_right,Nat.cast_add,Nat.cast_succ]
    linear_combination (n.choose 2:R)*he

private theorem vanish_gen_tail {q : R} {u n : ℕ} (hu : 0 < u) (hq : q^u=1)
    (hn : u ≤ n) : poch q 1 n = 0 := by
  have h := poch_factor (l := u) (n := n) hu hn q 1
  simpa [hq] using h

theorem stable_gen {q : R} {u : ℕ} (hu : 0 < u) (hq : q^u=1) :
    gen (3*u) q 1 1 = gen u q 1 1 := by
  simp only [gen,one_pow,mul_one]
  rw [show 3*u = u + (2*u) by omega, sum_range_add]
  have h : (∑ j ∈ range (2*u), poch q 1 (u+j))=0 :=
    sum_eq_zero (fun j _ => vanish_gen_tail hu hq (by omega))
  rw [h,add_zero]

private theorem sq_poch (q e : R) (he : e^3=0) (n : ℕ) :
    e^2 * poch q (1+e) n = e^2 * poch q 1 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [poch, one_mul]
    linear_combination (1-q^(n+1))*ih - (poch q (1+e) n * q^(n+1))*he

private theorem sq_power (e : R) (he : e^3=0) (n : ℕ) :
    e^2*(1+e)^n = e^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    linear_combination (1+e)*ih + he

theorem sq_gen (q e : R) (he : e^3=0) (n : ℕ) :
    e^2 * gen n q (1+e) (1+e) = e^2 * gen n q 1 1 := by
  simp only [gen,mul_sum,one_pow,mul_one]
  apply sum_congr rfl
  intro j _
  calc
    _ = (e^2*(1+e)^j)*poch q (1+e) j := by ring
    _ = _ := by rw [sq_power e he, sq_poch q e he]

theorem odd_left {u : ℕ} {q e : R} (hu : Odd u) (hq : q^u=1) (he : e^3=0) [CharP R 2] :
    (1+(1+e)^(3*u))*theta (3*u) q (1+e) = e^2 * gen u q 1 1 := by
  obtain ⟨v,rfl⟩ := hu
  have hone : (↑(3*(2*v+1)):R)=1 := by
    push_cast
    have h2 := CharP.cast_eq_zero R 2
    norm_num at h2 ⊢
    rw [h2]
    ring_nf
    linear_combination h2
  rw [theta,power_two_terms e he,hone]
  have h := CharP.cast_eq_zero R 2
  have hneg : (-1:R)=1 := by linear_combination -h
  have h' : (1+(1+(1:R)*e+(↑((3*(2*v+1)).choose 2):R)*e^2))*(1-(1+e)) = e^2 := by
    linear_combination -(↑((3*(2*v+1)).choose 2):R)*he - (e+e^2)*h
  rw [← mul_assoc,h',sq_gen q e he,stable_gen (by omega) hq]

end MockThetaEndpoint

namespace MockThetaEndpoint
open Finset
variable {R : Type*} [CommRing R]

theorem pent_double (a : ℕ) : 2 * pent a = a*(3*a+1) := by
  induction a with
  | zero => rfl
  | succ a ih =>
    have h : pent (a+1) = pent a+3*a+2 := by
      unfold pent
      rw [show (a+1)*(3*(a+1)+1)=a*(3*a+1)+2*(3*a+2) by ring]
      omega
    rw [h]
    nlinarith only [ih]

private theorem power_mod {q : R} {u : ℕ} (hq : q^u=1) (n : ℕ) :
    q^(n%u) = q^n := by
  conv_rhs => rw [← Nat.mod_add_div n u, pow_add, pow_mul, hq, one_pow, mul_one]

private theorem reflected_power {u a : ℕ} {q : R} (hu : Odd u) (hq : q^u=1)
    (ha : a<u) : q^(pent (u-1-a)+2*(u-1-a)+1) = q^(pent a) := by
  obtain ⟨m,rfl⟩ := hu
  let b := 2*m+1-1-a
  have H : a+b=2*m := by dsimp [b]; omega
  have E : pent b+2*b+1+(2*m+1)*(3*a) = pent a+(2*m+1)*(3*m+1) := by
    have h₁ := pent_double a
    have h₂ := pent_double b
    zify at H h₁ h₂ ⊢
    apply (mul_right_inj' (by decide : (2:ℤ) ≠ 0)).mp
    linear_combination h₂-h₁+(3*(b:ℤ)-3*(a:ℤ)+6*(m:ℤ)+5)*H
  have Z := congrArg (fun n : ℕ => q^n) E
  simpa only [pow_add q (pent b+2*b+1),pow_add q (pent a),pow_mul q (2*m+1),
    hq,one_pow,mul_one] using Z

private theorem paired_power {u a : ℕ} {e : R} [CharP R 2] (hu : Odd u)
    (he : e^3=0) (ha : a<u) :
    (1+e)^(3*a)+(1+e)^(3*(u-1-a)+2) =
      if a%2=(u-1)/2%2 then e^2 else 0 := by
  have h2 : (2:R)=0 := CharP.cast_eq_zero R 2
  have h4 : (1+e)^4=1 := by
    linear_combination (e+4)*he + (2*e+3*e^2)*h2
  have hl := power_mod h4 (3*a)
  have hr := power_mod h4 (3*(u-1-a)+2)
  rw [←hl,←hr]
  obtain ⟨m,rfl⟩ := hu
  have ham : a ≤ 2*m := by omega
  have H : ((3*(2*m+1-1-a)+2)%4 + (3*a)%4)%4 = (6*(m%2)+2)%4 := by
    rw [← Nat.add_mod, show 3*(2*m+1-1-a)+2+3*a=6*m+2 by omega]
    have hh := Nat.mod_add_div m 2
    omega
  have par : (3*a)%4%2=a%2 := by
    rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 4),Nat.mul_mod]
    simp
  by_cases A : a%2=m%2
  · rw [if_pos (by omega)]
    have hx : (3*a)%4<4 := Nat.mod_lt _ (by decide)
    interval_cases h : (3*a)%4 <;>
      first
      | rw [show (3*(2*m+1-1-a)+2)%4=2 by omega]; linear_combination h2*(1+e)
      | rw [show (3*(2*m+1-1-a)+2)%4=3 by omega]; linear_combination he+h2*(1+2*e+e^2)
      | rw [show (3*(2*m+1-1-a)+2)%4=0 by omega]; linear_combination h2*(1+e)
      | rw [show (3*(2*m+1-1-a)+2)%4=1 by omega]; linear_combination he+h2*(1+2*e+e^2)
  · have hx : (3*a)%4<4 := Nat.mod_lt _ (by decide)
    have hh : (3*(2*m+1-1-a)+2)%4=(3*a)%4 := by
      interval_cases h : (3*a)%4 <;> omega
    rw [if_neg (by omega),hh]
    linear_combination (1+e)^((3*a)%4)*h2

/-- In a ring with a cube-zero element, the recurrence detects a pentagonal sum. -/
theorem weighted_pentagonal {u : ℕ} {q e : R} [CharP R 2]
    (hu : Odd u) (hq : q^u=1) (he : e^3=0) :
    e^2 * gen u q 1 1 =
      e^2 * ∑ a ∈ range u, if a%2=(u-1)/2%2 then q^(pent a) else 0 := by
  let x := 1+e
  let T := theta (3*u) q x
  have h2 : (2:R)=0 := CharP.cast_eq_zero R 2
  have hm : (-1:R)=1 := by linear_combination -h2
  have hsub (c d : R) : c-d=c+d := by linear_combination -d*h2
  have hp : q^(pent u)=1 := by
    obtain ⟨m,rfl⟩ := hu
    have hp₁ := pent_double (2*m+1)
    have hp₂ : pent (2*m+1)=(2*m+1)*(3*m+2) := by nlinarith only [hp₁]
    rw [hp₂,pow_mul,hq,one_pow]
  have h := theta_iterate q x (3*u) u (poch_zero_three_blocks q e hq he)
  simp only [hm,one_pow,one_mul,hp,mul_one,hq,hsub] at h
  change T = _ + x^(3*u)*T at h
  let f := fun a : ℕ => q^(pent a)*x^(3*a)
  let g := fun a : ℕ => q^(pent a+2*a+1)*x^(3*a+2)
  have splitTerm (a : ℕ) :
      x^(3*a)*q^(pent a)*(1+q^(2*a+1)*x^2) = f a+g a := by
    simp only [f,g,pow_add]; ring
  simp_rw [splitTerm] at h
  rw [sum_add_distrib,←sum_range_reflect g u,←sum_add_distrib] at h
  have hsum : (1+x^(3*u))*T = ∑ a ∈ range u, (f a+g (u-1-a)) := by
    linear_combination h + (x^(3*u)*T)*h2
  calc
    _ = (1+x^(3*u))*T := (odd_left hu hq he).symm
    _ = _ := hsum
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro a ha
      have ha' := mem_range.mp ha
      simp only [f,g,reflected_power hu hq ha',←mul_add]
      rw [show x^(3*a)+x^(3*(u-1-a)+2) = _ from paired_power hu he ha']
      split_ifs <;> ring

end MockThetaEndpoint

namespace MockThetaEndpoint
open Finset Polynomial

private theorem map_poch {K A : Type*} [CommRing K] [CommRing A] (i : K →+* A)
    (q y : K) (n : ℕ) : i (poch q y n) = poch (i q) (i y) n := by
  induction n with
  | zero => simp [poch]
  | succ n ih => simp [poch,ih]

private theorem map_gen {K A : Type*} [CommRing K] [CommRing A] (i : K →+* A)
    (q : K) (n : ℕ) : i (gen n q 1 1) = gen n (i q) 1 1 := by
  simp [gen,map_poch]

/-- The product sum at any odd-order root in a characteristic-two commutative ring. -/
theorem pentagonal_identity {K : Type*} [CommRing K] [CharP K 2] {u : ℕ} {q : K}
    (hu : Odd u) (hq : q^u=1) :
    gen u q 1 1 = ∑ a ∈ range u, if a%2=(u-1)/2%2 then q^(pent a) else 0 := by
  classical
  let f : K[X] := X^3
  let i := AdjoinRoot.of f
  let e := AdjoinRoot.root f
  have cancel (v w : K) (H : e^2*i v=e^2*i w) : v=w := by
    have Z : AdjoinRoot.mk f (X^2*C v) = AdjoinRoot.mk f (X^2*C w) := by
      simpa only [map_mul,map_pow,AdjoinRoot.mk_X,AdjoinRoot.mk_C] using H
    have hcoeff := (Polynomial.X_pow_dvd_iff.mp (AdjoinRoot.mk_eq_mk.mp Z)) 2 (by decide)
    apply sub_eq_zero.mp
    simpa [coeff_mul_C,coeff_X_pow] using hcoeff
  have hinj : Function.Injective i := fun v w h => cancel v w (congrArg (e^2 * ·) h)
  let : CharP (AdjoinRoot f) 2 := charP_of_injective_ringHom hinj 2
  have he : e^3=0 := by
    calc
      _ = AdjoinRoot.mk f f := by simp [f,e,map_pow]
      _ = 0 := AdjoinRoot.mk_self
  have hiq : (i q)^u=1 := by rw [←map_pow,hq,map_one]
  have h := weighted_pentagonal hu hiq he
  apply cancel
  rw [map_gen,map_sum]
  simpa only [apply_ite,map_zero,map_pow] using h

private theorem basis_one {K : Type*} [CommRing K] (z : K) (n : ℕ) :
    basis z 1 n = poch z 1 n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [basis,poch,ih]

/-- The original squared product sum at a root, expressed at its inverse. -/
theorem endpoint_identity {K : Type*} [CommRing K] [CharP K 2] {u : ℕ} {q z : K}
    (hu : Odd u) (hq : q^u=1) (hzq : z*q=1) :
    (∑ j ∈ range u, q^(j+1)*(poch q 1 j)^2) =
      ∑ a ∈ range u, if a%2=(u-1)/2%2 then z^(pent a) else 0 := by
  have hu' : 0<u := by obtain ⟨m,rfl⟩ := hu; omega
  have hz : z^u=1 := by
    have h := congrArg (fun x : K => x^u) hzq
    simpa only [mul_pow,hq,mul_one,one_pow] using h
  rw [←duality hu' hq hzq,←pentagonal_identity hu hz]
  simp [dual,gen,basis_one]

end MockThetaEndpoint

namespace MockThetaEndpoint
open Finset Polynomial

/-- This is the literal product-sum in the registered binary endpoint. -/
noncomputable def sitePoly (u : ℕ) : (ZMod 2)[X] :=
  ∑ n ∈ range u, ∏ j ∈ Icc 1 n, (X : (ZMod 2)[X])*(1+X^j)^2

private theorem site_row {R : Type*} [CommRing R] [CharP R 2] (q : R) (n : ℕ) :
    ∏ j ∈ Icc 1 n, q*(1+q^j)^2 = q^n*(poch q 1 n)^2 := by
  induction n with
  | zero => simp [poch]
  | succ n ih =>
    have step : Icc 1 (n+1) = insert (n+1) (Icc 1 n) :=
      (insert_Icc_right_eq_Icc_succ (a := 1) (b := n) (by simp)).symm
    rw [step,
      prod_insert (by simp),ih,pow_succ,poch,one_mul,CharTwo.sub_eq_add]
    ring

theorem site_eval {R : Type*} [CommRing R] [CharP R 2] (i : ZMod 2 →+* R)
    {u : ℕ} {q z : R} (hu : Odd u) (hq : q^u=1) (hzq : z*q=1) :
    q * eval₂RingHom i q (sitePoly u) =
      ∑ a ∈ range u, if a%2=(u-1)/2%2 then z^(pent a) else 0 := by
  rw [←endpoint_identity hu hq hzq]
  simp only [sitePoly,map_sum,map_prod,map_mul,map_pow,map_add,map_one,
    coe_eval₂RingHom,eval₂_X,mul_sum]
  simp_rw [site_row]
  apply sum_congr rfl
  intro n _
  rw [pow_succ]
  ring

private theorem proper_cofactor {u d : ℕ} (hu : 0<u) (hd : d ∈ u.divisors.erase u) :
    ∃ p ∈ u.primeFactors, d ∣ u/p := by
  obtain ⟨hneq,hm⟩ := mem_erase.mp hd
  obtain ⟨k,hk⟩ := (Nat.mem_divisors.mp hm).1
  have hk1 : k≠1 := by rintro rfl; simp_all
  obtain ⟨p,hp,c,hc⟩ := Nat.exists_prime_and_dvd hk1
  have hz : u = p*(d*c) := by rw [hk,hc]; ring
  exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp,⟨_,hz⟩,hu.ne'⟩,
    Nat.dvd_div_of_mul_dvd ⟨c,by rw [hz]; ring⟩⟩

private theorem prod_dvd_all {M : Type*} [CommMonoid M] {s : Finset ℕ} {f g : ℕ → M}
    (h : ∀ p ∈ s, f p ∣ g p) : (∏ p ∈ s, f p) ∣ ∏ p ∈ s, g p := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    simp only [prod_insert hp]
    exact mul_dvd_mul (h p (mem_insert_self _ _)) (ih fun j hj => h j (mem_insert_of_mem hj))

/-- Shifts by multiples of u/p annihilate every proper cyclotomic component. -/
theorem cyclotomic_filter {A : Type*} [CommRing A] {u : ℕ} (hu : 0<u)
    (c : ℕ → ℕ) {Q : A[X]} (H : cyclotomic u A ∣ Q) :
    (X^u-1 : A[X]) ∣ Q * ∏ p ∈ u.primeFactors, (X^((u/p)*c p)-1) := by
  classical
  let s := u.divisors.erase u
  let g (d : ℕ) := if h : d ∈ s then (proper_cofactor hu h).choose else 1
  have hg {d : ℕ} (hd : d ∈ s) : g d ∈ u.primeFactors ∧ d ∣ u / g d := by
    simpa only [g,dif_pos hd] using (proper_cofactor hu hd).choose_spec
  have hx := mul_prod_erase u.divisors (fun j => cyclotomic j A)
    (Nat.mem_divisors.mpr ⟨dvd_rfl,hu.ne'⟩ : u ∈ u.divisors)
  rw [←prod_cyclotomic_eq_X_pow_sub_one hu A,←hx]
  apply mul_dvd_mul H
  change (∏ d ∈ s, cyclotomic d A) ∣ _
  rw [←prod_fiberwise_of_maps_to (g := g) (fun d hd => (hg hd).1) (fun d => cyclotomic d A)]
  apply prod_dvd_all
  intro p hp
  have hh := Nat.mem_primeFactors.mp hp
  have hu' : 0<u/p := Nat.div_pos (Nat.le_of_dvd hu hh.2.1) hh.1.pos
  have hsub : {d ∈ s | g d = p} ⊆ (u/p).divisors := by
    intro d hd
    obtain ⟨hd,he⟩ := mem_filter.mp hd
    exact Nat.mem_divisors.mpr ⟨he ▸ (hg hd).2,hu'.ne'⟩
  have hv := prod_dvd_prod_of_subset _ _ (fun d => cyclotomic d A) hsub
  rw [prod_cyclotomic_eq_X_pow_sub_one hu' A] at hv
  exact hv.trans (by simpa only [pow_mul] using sub_one_dvd_pow_sub_one ((X : A[X])^(u/p)) (c p))

/-- A nonzero filtered pentagonal sum excludes even a single cyclotomic factor. -/
theorem endpoint_of_certificate {A : Type*} [CommRing A] [CharP A 2] (i : ZMod 2 →+* A)
    {u : ℕ} {q z : A} (hu : Odd u) (hq : q^u=1) (hzq : z*q=1) (c : ℕ → ℕ)
    (cert : (∑ a ∈ range u, if a%2=(u-1)/2%2 then z^(pent a) else 0) *
      ∏ p ∈ u.primeFactors, (q^((u/p)*c p)-1) ≠ 0) :
    ¬cyclotomic u (ZMod 2) ∣ sitePoly u := by
  intro H
  have hu' : 0<u := by obtain ⟨m,rfl⟩ := hu; omega
  obtain ⟨k,hk⟩ := cyclotomic_filter hu' c H
  let f := eval₂RingHom i q
  have hX : f X = q := eval₂_X i q
  have ev := congrArg f hk
  simp only [map_mul,map_prod,map_sub,map_pow,map_one,hX,hq,sub_self,zero_mul] at ev
  apply cert
  rw [←site_eval i hu hq hzq, mul_assoc]
  change q*(f (sitePoly u)*_) = 0
  rw [ev,mul_zero]

end MockThetaEndpoint

namespace MockThetaEndpoint
open Finset Polynomial

/-- The binary coefficient of the parity-restricted pentagonal sum in residue h. -/
def hits (u : ℕ) (h : ZMod u) : ZMod 2 :=
  ∑ a ∈ range u, if a%2=(u-1)/2%2 ∧ (pent a : ZMod u)=h then 1 else 0

/-- The exact registered divisor is excluded by the following arithmetic certificate. -/
theorem endpoint_of_hits {u : ℕ} (hu : Odd u) (c : ℕ → ℕ) (h : ZMod u)
    (hh : hits u h=1)
    (hz : ∀ t ⊆ u.primeFactors, t.Nonempty →
      hits u (h + ∑ p ∈ t, (((u/p)*c p : ℕ) : ZMod u))=0) :
    ¬(cyclotomic u (ZMod 2))^2 ∣ sitePoly u := by
  classical
  let i : ZMod 2 →+* (AddMonoidAlgebra (ZMod 2) (ZMod u)) := AddMonoidAlgebra.singleZeroRingHom
  let : CharP (AddMonoidAlgebra (ZMod 2) (ZMod u)) 2 := charP_of_injective_ringHom i.injective 2
  let q : (AddMonoidAlgebra (ZMod 2) (ZMod u)) := AddMonoidAlgebra.single (-1) 1
  let z : (AddMonoidAlgebra (ZMod 2) (ZMod u)) := AddMonoidAlgebra.single 1 1
  have qpow (n : ℕ) : q^n=AddMonoidAlgebra.single (-(n : ZMod u)) 1 := by
    simp [q,AddMonoidAlgebra.single_pow,nsmul_eq_mul]
  have zpow (n : ℕ) : z^n=AddMonoidAlgebra.single (n : ZMod u) 1 := by
    simp [z,AddMonoidAlgebra.single_pow,nsmul_eq_mul]
  have hq : q^u=1 := by rw [qpow,ZMod.natCast_self,neg_zero,←AddMonoidAlgebra.one_def]
  have hzq : z*q=1 := by simp [z,q,AddMonoidAlgebra.single_mul_single,AddMonoidAlgebra.one_def]
  let B : (AddMonoidAlgebra (ZMod 2) (ZMod u)) := ∑ a ∈ range u, if a%2=(u-1)/2%2 then z^(pent a) else 0
  have bh (r : ZMod u) : B.coeff r = hits u r := by
    rw [show B = _ from rfl,AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply]
    unfold hits
    apply sum_congr rfl
    intro a _
    rw [zpow]
    by_cases ha : a%2=(u-1)/2%2 <;> simp [ha,AddMonoidAlgebra.coeff_single,Finsupp.single_apply]
  have nofac := endpoint_of_certificate i hu hq hzq c
  apply mt (dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)))
  apply nofac
  change B * _ ≠ 0
  intro H
  simp_rw [CharTwo.sub_eq_add] at H
  rw [prod_add_one,mul_sum] at H
  have hc := congrArg (fun y : (AddMonoidAlgebra (ZMod 2) (ZMod u)) => y.coeff h) H
  rw [AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply] at hc
  let delta (p : ℕ) : ZMod u := ((u/p)*c p : ℕ)
  have value (t : Finset ℕ) :
      (B * ∏ p ∈ t, q^((u/p)*c p)).coeff h = hits u (h+∑ p ∈ t, delta p) := by
    simp only [qpow,AddMonoidAlgebra.prod_single,prod_const_one,sum_neg_distrib,
      AddMonoidAlgebra.coeff_mul_single_apply,neg_neg,mul_one,bh,delta]
  simp_rw [value] at hc
  rw [sum_eq_single ∅ (fun t ht hn => hz t (mem_powerset.mp ht) (nonempty_iff_ne_empty.mpr hn))
    (by simp),sum_empty,add_zero,hh] at hc
  exact one_ne_zero hc

end MockThetaEndpoint

namespace MockThetaEndpoint
open Finset

private theorem consecutive_pairs (b L h n : ℕ) (hL : Odd L) :
    (∑ j ∈ range (2*n), if (b+j*L)%2=h%2 then (1:ZMod 2) else 0) = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega,sum_range_succ,sum_range_succ,ih]
    have step : (b+(2*n+1)*L)%2=((b+(2*n)*L)%2+1)%2 := by
      obtain ⟨l,rfl⟩ := hL
      rw [show b+(2*n+1)*(2*l+1)=b+2*n*(2*l+1)+2*l+1 by ring]
      omega
    rw [step,Nat.cast_succ]
    split_ifs <;> first | omega | ring

/-- In the singular residue classes of the pentagonal sum, parity of the count
is determined by the central representative of an odd arithmetic progression. -/
theorem singular_parity (b L M : ℕ) (hL : Odd L) (hM : Odd M) :
    (∑ j ∈ range M, if (b+j*L)%2=(M*L-1)/2%2 then (1:ZMod 2) else 0) =
      if b%2=(L-1)/2%2 then 1 else 0 := by
  obtain ⟨n,rfl⟩ := hM
  rw [sum_range_succ,consecutive_pairs _ _ _ _ hL]
  obtain ⟨l,rfl⟩ := hL
  have mid : ((2*n+1)*(2*l+1)-1)/2 = 2*(n*l)+n+l := by
    rw [show (2*n+1)*(2*l+1)=2*(2*(n*l)+n+l)+1 by ring]
    omega
  rw [mid,show b+2*n*(2*l+1)=b+2*(n*(2*l+1)) by ring,
    show (2*l+1-1)/2=l by omega,←ZMod.natCast_mod n 2]
  rw [show (b+2*(n*(2*l+1)))%2=b%2 by omega,
    show (2*(n*l)+n+l)%2=(n+l)%2 by omega,Nat.add_mod n l]
  have hb : b%2=0 ∨ b%2=1 := by omega
  have hn : n%2=0 ∨ n%2=1 := by omega
  have hl : l%2=0 ∨ l%2=1 := by omega
  rcases hb with hb|hb <;> rcases hn with hn|hn <;> rcases hl with hl|hl <;>
    rw [hb,hn,hl] <;> decide

end MockThetaEndpoint

namespace MockThetaEndpoint
open Finset

/-- The least positive integer whose square is divisible by v generates all
the integers with that property. -/
theorem square_divisor_kernel (v : ℕ) (hv : 0<v) :
    ∃ w, 0<w ∧ w ∣ v ∧ ∀ x : ℕ, v ∣ x^2 ↔ w ∣ x := by
  classical
  have ex : ∃ x : ℕ, 0<x ∧ v ∣ x^2 := ⟨v,hv,dvd_pow_self _ (by decide)⟩
  let w := Nat.find ex
  have hw : 0<w ∧ v ∣ w^2 := Nat.find_spec ex
  have charac (x : ℕ) : v ∣ x^2 ↔ w ∣ x := by
    refine ⟨fun h => ?_,fun hx => hw.2.trans (pow_dvd_pow_of_dvd hx 2)⟩
    by_cases hx : x=0
    · simp [hx]
    have hg := Nat.gcd_pos_of_pos_left x hw.1
    have hd : v ∣ (w.gcd x)^2 := by
      apply (Nat.factorization_le_iff_dvd hv.ne' (pow_ne_zero _ hg.ne')).mp
      intro p
      have hw' := (Nat.factorization_le_iff_dvd hv.ne' (pow_ne_zero 2 hw.1.ne')).mpr hw.2 p
      have hx' := (Nat.factorization_le_iff_dvd hv.ne' (pow_ne_zero 2 hx)).mpr h p
      simp only [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,
        Nat.factorization_gcd hw.1.ne' hx,Finsupp.inf_apply] at hw' hx' ⊢
      omega
    have hmin : w ≤ w.gcd x := Nat.find_min' ex ⟨hg,hd⟩
    have eq := le_antisymm (Nat.gcd_le_left x hw.1) hmin
    exact eq ▸ Nat.gcd_dvd_right w x
  exact ⟨w,hw.1,(charac v).mp (dvd_pow_self _ (by decide)),charac⟩

private theorem sum_one_residue (M L b : ℕ) (hb : b<L) (f : ℕ → ZMod 2) :
    (∑ a ∈ range (M*L), if a%L=b then f a else 0) = ∑ j ∈ range M, f (b+j*L) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]
    congr 1
    rw [sum_eq_single b]
    · simp [Nat.mod_eq_of_lt hb,add_comm]
    · intro a ha hab
      rw [if_neg]
      simpa [Nat.mul_add_mod,Nat.mod_eq_of_lt (mem_range.mp ha)] using hab
    · simp [hb]

/-- The residue condition needed for the coefficient count can be supplied
independently of the parity computation. -/
theorem hits_fibre {u M L b : ℕ} (hu : u=M*L) (hL : Odd L) (hM : Odd M)
    (hb : b<L) (h : ZMod u)
    (hf : ∀ a : ℕ, (pent a : ZMod u)=h ↔ a%L=b) :
    hits u h = if b%2=(L-1)/2%2 then 1 else 0 := by
  subst u
  rw [←singular_parity b L M hL hM,←sum_one_residue M L b hb (fun a => if a%2=(M*L-1)/2%2 then 1 else 0)]
  unfold hits
  apply sum_congr rfl
  intro a _
  simp only [hf a]
  split_ifs <;> simp_all

end MockThetaEndpoint

namespace MockThetaEndpoint

theorem pent_discriminant (a : ℕ) : 24*pent a+1=(6*a+1)^2 := by
  nlinarith only [pent_double a]

theorem pent_respects {n a b : ℕ} (hn : Odd n) (h : a ≡ b [MOD n]) :
    pent a ≡ pent b [MOD n] := by
  apply Nat.ModEq.cancel_left_of_coprime (Nat.coprime_two_right.mpr hn)
  rw [pent_double,pent_double]
  exact h.mul ((h.mul_left 3).add_right 1)

theorem pent_three_iff {k a b : ℕ} :
    pent a ≡ pent b [MOD 3^k] ↔ a ≡ b [MOD 3^k] := by
  refine ⟨fun H => ?_,pent_respects ((by decide : Odd 3).pow)⟩
  let u := 3^k
  have cast (j : ℕ) : (2:ZMod u)*(pent j)=j*(3*j+1) := by
    exact_mod_cast congrArg (fun x : ℕ => (x : ZMod u)) (pent_double j)
  have cop : Nat.Coprime (3*a+3*b+1) (3^k) := by
    apply Nat.Coprime.pow_right
    exact (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)).symm
  have unit : IsUnit ((3:ZMod u)*a+3*b+1) := by
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using
      (ZMod.isUnit_iff_coprime _ _).mpr cop
  have eqn := (ZMod.natCast_eq_natCast_iff _ _ u).mpr H
  apply (ZMod.natCast_eq_natCast_iff _ _ u).mp
  apply sub_eq_zero.mp
  apply unit.mul_left_eq_zero.mp
  linear_combination cast b - cast a + 2*eqn

/-- Over the part prime to six, the central square fibre is one congruence class. -/
theorem singular_v {v w a b : ℕ} (hv2 : v.Coprime 2) (hv3 : v.Coprime 3)
    (hw : w ∣ v) (kernel : ∀ x : ℕ, v ∣ x^2 ↔ w ∣ x) (hb : w ∣ 6*b+1) :
    pent a ≡ pent b [MOD v] ↔ a ≡ b [MOD w] := by
  have c6 : v.Coprime 6 := hv2.mul_right hv3
  have c24 : v.Coprime 24 := (hv2.pow_right 2).mul_right c6
  have Hb := Nat.modEq_zero_iff_dvd.mpr ((kernel _).mpr hb)
  have zb := Nat.modEq_zero_iff_dvd.mpr hb
  constructor
  · intro H
    have D := (H.mul_left 24).add_right 1
    rw [pent_discriminant,pent_discriminant] at D
    have za := Nat.modEq_zero_iff_dvd.mpr ((kernel _).mp (Nat.modEq_zero_iff_dvd.mp (D.trans Hb)))
    exact Nat.ModEq.cancel_left_of_coprime (Nat.Coprime.coprime_dvd_left hw c6)
      (Nat.ModEq.add_right_cancel' 1 (za.trans zb.symm))
  · intro H
    have ha := Nat.modEq_zero_iff_dvd.mp (((H.mul_left 6).add_right 1).trans zb)
    have D := (Nat.modEq_zero_iff_dvd.mpr ((kernel _).mpr ha)).trans Hb.symm
    rw [←pent_discriminant,←pent_discriminant] at D
    exact Nat.ModEq.cancel_left_of_coprime c24 (Nat.ModEq.add_right_cancel' 1 D)

/-- The complete singular fibre, including the three-primary part. -/
theorem singular_class {u s v w a b : ℕ} (hu : u=3^s*v) (hv2 : v.Coprime 2)
    (hv3 : v.Coprime 3) (hw : w ∣ v) (kernel : ∀ x : ℕ, v ∣ x^2 ↔ w ∣ x)
    (hb : w ∣ 6*b+1) :
    pent a ≡ pent b [MOD u] ↔ a ≡ b [MOD 3^s*w] := by
  have hcv : (3^s).Coprime v := hv3.symm.pow_left s
  rw [hu,←Nat.modEq_and_modEq_iff_modEq_mul hcv,
    ←Nat.modEq_and_modEq_iff_modEq_mul (Nat.Coprime.coprime_dvd_right hw hcv),
    pent_three_iff,singular_v hv2 hv3 hw kernel hb]

theorem central_hits {u s v w b : ℕ} (hu : u=3^s*v) (huodd : Odd u)
    (hv2 : v.Coprime 2) (hv3 : v.Coprime 3) (hw : w ∣ v)
    (kernel : ∀ x : ℕ, v ∣ x^2 ↔ w ∣ x) (hb : w ∣ 6*b+1) (hbl : b<3^s*w) :
    hits u (pent b) = if b%2=(3^s*w-1)/2%2 then 1 else 0 := by
  obtain ⟨M,hm⟩ := hw
  have hUL : u=M*(3^s*w) := by rw [hu,hm]; ring
  apply hits_fibre hUL (huodd.of_dvd_nat (hUL ▸ dvd_mul_left _ _))
    (huodd.of_dvd_nat (hUL ▸ dvd_mul_right _ _)) hbl
  intro a
  rw [ZMod.natCast_eq_natCast_iff,singular_class hu hv2 hv3 ⟨_,hm⟩ kernel hb]
  simp only [Nat.ModEq,Nat.mod_eq_of_lt hbl]

end MockThetaEndpoint

namespace MockThetaEndpoint
open Finset

private theorem bad_digit {p : ℕ} (hp : p.Prime) (hodd : 2<p) (k : ℕ) :
    ∃ d : ℕ, ∀ x : ℕ, ¬ x^2 ≡ p^k*d [MOD p^(k+1)] := by
  let : Fact p.Prime := ⟨hp⟩
  induction k using Nat.twoStepInduction with
  | zero =>
    have ns : ∃ b : ZMod p, ∀ x : ZMod p, x^2≠b := by
      by_contra! H
      have hinj := (Finite.injective_iff_surjective (f := fun x : ZMod p => x^2)).mpr H
      have he := hinj (show (-1:ZMod p)^2=1^2 by ring)
      have hz : ((2:ℕ):ZMod p)=0 := by linear_combination -he
      exact (by omega : ¬p≤2) (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp hz))
    obtain ⟨b,hb⟩ := ns
    refine ⟨b.val,fun x hx => hb x ?_⟩
    simpa using (ZMod.natCast_eq_natCast_iff _ _ p).mpr (by simpa using hx : x^2 ≡ b.val [MOD p])
  | one =>
    refine ⟨1,fun x hx => ?_⟩
    have H : x^2 ≡ p [MOD p^2] := by simpa using hx
    have hp2 : p ∣ p^2 := dvd_pow_self _ (by decide)
    have hpx := hp.dvd_of_dvd_pow ((H.dvd_iff hp2).mpr dvd_rfl)
    have wrong := (H.dvd_iff dvd_rfl).mp (pow_dvd_pow_of_dvd hpx 2)
    have hle := Nat.le_of_dvd hp.pos wrong
    nlinarith
  | more k ih _ =>
    obtain ⟨d,hd⟩ := ih
    refine ⟨d,fun x hx => ?_⟩
    have hpx := hp.dvd_of_dvd_pow ((hx.dvd_iff (dvd_pow_self _ (by omega))).mpr
      (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _))
    obtain ⟨y,rfl⟩ := hpx
    have H : p^2*y^2 ≡ p^2*(p^k*d) [MOD p^2*p^(k+1)] := by
      convert! hx using 1 <;> ring
    exact hd y (Nat.ModEq.mul_left_cancel' (pow_ne_zero _ hp.ne_zero) H)

/-- At the highest p-adic digit, some shift by u/p is incompatible with every square. -/
theorem local_shift {u p : ℕ} (hu : u≠0) (hp : p.Prime) (large : 3<p) (hpu : p ∣ u) :
    ∃ c : ℕ, ∀ x : ℕ, ¬x^2 ≡ 24*((u/p)*c) [MOD p^(u.factorization p)] := by
  let : Fact p.Prime := ⟨hp⟩
  have ep := hp.factorization_pos_of_dvd hu hpu
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero ep.ne'
  change u.factorization p=k+1 at hk
  let v := u / p^u.factorization p
  have fact : p^(k+1)*v=u := by rw [←hk]; exact Nat.ordProj_mul_ordCompl_eq_self u p
  have hdiv : u/p=p^k*v := by
    apply Nat.div_eq_of_eq_mul_left hp.pos
    rw [←fact,pow_succ]; ring
  have cpn := Nat.not_dvd_ordCompl hp hu
  have nzv : (v : ZMod p) ≠ 0 := fun h => cpn ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have small (n : ℕ) (hn : 0<n) (hlt : n<p) : (n : ZMod p)≠0 :=
    fun h => hlt.not_ge (Nat.le_of_dvd hn ((ZMod.natCast_eq_zero_iff n p).mp h))
  have nz24 : (24 : ZMod p)≠0 := by
    have h2 : (2 : ZMod p) ≠ 0 := small 2 (by decide) (by omega)
    have h3 : (3 : ZMod p) ≠ 0 := small 3 (by decide) large
    convert! mul_ne_zero (pow_ne_zero 3 h2) h3 using 1; norm_num
  obtain ⟨d,hd⟩ := bad_digit hp (by omega) k
  let c : ZMod p := (d:ZMod p)/(24*v)
  have hc : 24*v*c=d := by dsimp [c]; field_simp
  have eqn : 24*v*c.val ≡ d [MOD p] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ p).mp
    simpa using hc
  have H := eqn.mul_left' (p^k)
  refine ⟨c.val,fun x hx => hd x ?_⟩
  rw [hk,hdiv] at hx
  apply hx.trans
  convert! H using 1; ring

/-- Other prime shifts preserve the local obstruction at p. -/
theorem shift_zero {u b p : ℕ} {c : ℕ → ℕ} {t : Finset ℕ} (ht : t ⊆ u.primeFactors)
    (hp : p ∈ t) (base : p^u.factorization p ∣ (6*b+1)^2)
    (bad : ∀ x : ℕ, ¬x^2 ≡ 24*((u/p)*c p) [MOD p^u.factorization p]) :
    hits u ((pent b : ZMod u)+ ∑ r ∈ t, (((u/r)*c r : ℕ) : ZMod u))=0 := by
  let n := p^u.factorization p
  have pm := Nat.mem_primeFactors.mp (ht hp)
  let D (r : ℕ) := (u/r)*c r
  have hnu : n ∣ u := Nat.ordProj_dvd u p
  have hd : n ∣ ∑ r ∈ t.erase p, D r := by
    apply dvd_sum
    intro r hr
    have hr' := mem_erase.mp hr
    have rm := Nat.mem_primeFactors.mp (ht hr'.2)
    have cop : r.Coprime p := (Nat.coprime_primes rm.1 pm.1).mpr hr'.1
    exact dvd_mul_of_dvd_left (Nat.dvd_div_of_mul_dvd
      ((cop.pow_right _).mul_dvd_of_dvd_of_dvd rm.2.1 hnu)) _
  have sum_eq : (∑ r ∈ t, D r) ≡ D p [MOD n] := by
    rw [←add_sum_erase t D hp]
    simpa using (Nat.modEq_zero_iff_dvd.mpr hd).add_left (D p)
  apply sum_eq_zero
  intro a _
  apply if_neg
  rintro ⟨_,H⟩
  change (pent a : ZMod u)=(pent b : ZMod u)+ ∑ r ∈ t, (D r : ZMod u) at H
  rw [←Nat.cast_sum,←Nat.cast_add,ZMod.natCast_eq_natCast_iff] at H
  have E := (((H.of_dvd hnu).trans (sum_eq.add_left (pent b))).mul_left 24).add_right 1
  rw [pent_discriminant,show 24*(pent b+D p)+1=(24*pent b+1)+24*D p by ring,
    pent_discriminant] at E
  apply bad (6*a+1)
  exact E.trans (by simpa only [Nat.zero_add] using (Nat.modEq_zero_iff_dvd.mpr base).add_right (24*D p))

end MockThetaEndpoint

namespace MockThetaEndpoint
open Finset Polynomial

private theorem basic_center {w : ℕ} (hw : Odd w) (hn : ¬3 ∣ w) :
    ∃ a<w, a%2=(w-1)/2%2 ∧ w ∣ 6*a+1 := by
  obtain ⟨j,hj⟩ := hw
  have h6 : w%6=1 ∨ w%6=5 := by omega
  rcases h6 with h|h
  · exact ⟨w/6,by omega,by omega,1,by omega⟩
  · exact ⟨5*(w/6)+4,by omega,by omega,5,by omega⟩

private theorem center_pair {u v w k : ℕ} (hu : u=3^(k+1)*v)
    (hodd : Odd u) (hv2 : v.Coprime 2) (hv3 : v.Coprime 3) (hw : w ∣ v)
    (kernel : ∀ x : ℕ, v ∣ x^2 ↔ w ∣ x) (a : ℕ) (ha : a<w) (had : w ∣ 6*a+1) :
    ∃ b c, w ∣ 6*b+1 ∧ hits u (pent b)=1 ∧
      hits u ((pent b : ZMod u)+(((u/3)*c : ℕ) : ZMod u))=0 := by
  let T := 3^k*w
  let L := 3^(k+1)*w
  have hLT : L=3*T := by dsimp [L,T]; rw [pow_succ]; ring
  have wT : w ∣ T := dvd_mul_left _ _
  have wpos : 0<w := by omega
  have Tp : 0<T := Nat.mul_pos (by positivity) wpos
  have hoddW := (Nat.coprime_two_right.mp hv2).of_dvd_nat hw
  have Tod : Odd T := ((by decide : Odd 3).pow).mul hoddW
  have hwa : a<T := ha.trans_le (Nat.le_of_dvd Tp wT)
  have shift (x : ℕ) (hx : w ∣ 6*x+1) : w ∣ 6*(x+T)+1 := by
    rw [show 6*(x+T)+1=(6*x+1)+6*T by ring]
    exact dvd_add hx (dvd_mul_of_dvd_right wT 6)
  have flip (x : ℕ) : (x+T)%2≠x%2 := by obtain ⟨j,hj⟩ := Tod; omega
  have choose_b : ∃ b, b+T<L ∧ w ∣ 6*b+1 ∧ b%2=(L-1)/2%2 := by
    by_cases h : a%2=(L-1)/2%2
    · exact ⟨a,by omega,had,h⟩
    · exact ⟨a+T,by omega,shift a had,by have := flip a; omega⟩
  obtain ⟨b,bl,hd,bp⟩ := choose_b
  have hud : u/3=3^k*v := by
    apply Nat.div_eq_of_eq_mul_left (by decide)
    rw [hu,pow_succ]; ring
  have modeq : pent (b+T) ≡ pent b [MOD u/3] :=
    (singular_class hud hv2 hv3 hw kernel hd).mpr (by simp [Nat.ModEq,T])
  have mono : pent b≤pent (b+T) := by
    unfold pent
    apply Nat.div_le_div_right
    gcongr <;> omega
  obtain ⟨c,hc⟩ := (Nat.modEq_iff_dvd' mono).mp modeq.symm
  have e : (pent b : ZMod u)+(((u/3)*c : ℕ) : ZMod u) = pent (b+T) := by
    rw [←Nat.cast_add]
    exact congrArg (fun j : ℕ => (j : ZMod u)) (by omega)
  refine ⟨b,c,hd,?_,?_⟩
  · rw [central_hits hu hodd hv2 hv3 hw kernel hd (by change b<L; omega),if_pos bp]
  · rw [e,central_hits hu hodd hv2 hv3 hw kernel (shift b hd) bl,if_neg]
    exact bp ▸ flip b

/-- The universal odd endpoint, in the exact binary square-divisor formulation. -/
theorem endpoint_all {u : ℕ} (hu : Odd u) :
    ¬(cyclotomic u (ZMod 2))^2 ∣ sitePoly u := by
  have hupos : 0<u := by obtain ⟨j,rfl⟩ := hu; omega
  let s := u.factorization 3
  let v := u / 3^s
  have huv : u=3^s*v := (Nat.ordProj_mul_ordCompl_eq_self u 3).symm
  have hvu : v ∣ u := huv ▸ dvd_mul_left _ _
  have hvpos : 0<v := Nat.pos_of_dvd_of_pos hvu hupos
  have hv2 := Nat.coprime_two_right.mpr (hu.of_dvd_nat hvu)
  have hv3 : v.Coprime 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_ordCompl Nat.prime_three hupos.ne')).symm
  obtain ⟨w,_,hw,kernel⟩ := square_divisor_kernel v hvpos
  have hwodd := (hu.of_dvd_nat hvu).of_dvd_nat hw
  have wn3 : ¬3 ∣ w := fun h => (Nat.prime_three.coprime_iff_not_dvd.mp hv3.symm) (h.trans hw)
  obtain ⟨a,ha,hpar,had⟩ := basic_center hwodd wn3
  have choice : ∃ b c3, w ∣ 6*b+1 ∧ hits u (pent b)=1 ∧
      (3 ∣ u → hits u ((pent b : ZMod u)+(((u/3)*c3 : ℕ) : ZMod u))=0) := by
    cases hs : s with
    | zero =>
      refine ⟨a,0,had,?_,?_⟩
      · apply (central_hits huv hu hv2 hv3 hw kernel had (by simpa [hs] using ha)).trans
        simp [hs,hpar]
      · have eu : u=v := by simpa [hs] using huv
        exact fun h => ((Nat.prime_three.coprime_iff_not_dvd.mp hv3.symm) (eu ▸ h)).elim
    | succ k =>
      obtain ⟨b,c,hd,hh,hz⟩ := center_pair (hs ▸ huv) hu hv2 hv3 hw kernel a ha had
      exact ⟨b,c,hd,hh,fun _ => hz⟩
  obtain ⟨b,c3,hd,hh,hthree⟩ := choice
  have shifted (p : ℕ) (hp : p ∈ u.primeFactors ∧ p≠3) :
      ∃ c : ℕ, ∀ x : ℕ, ¬x^2 ≡ 24*((u/p)*c) [MOD p^u.factorization p] := by
    have pm := Nat.mem_primeFactors.mp hp.1
    have oddp := hu.of_dvd_nat pm.2.1
    have p2 := pm.1.two_le
    obtain ⟨j,hj⟩ := oddp
    exact local_shift hupos.ne' pm.1 (by omega) pm.2.1
  classical
  let c (p : ℕ) := if hp : p ∈ u.primeFactors ∧ p≠3 then (shifted p hp).choose else c3
  apply endpoint_of_hits hu c (pent b) hh
  intro t ht hne
  by_cases h : ∃ p ∈ t, p≠3
  · obtain ⟨p,pt,p3⟩ := h
    have pp := (Nat.mem_primeFactors.mp (ht pt)).1
    have cp : (p^u.factorization p).Coprime (3^s) :=
      ((Nat.coprime_primes pp Nat.prime_three).mpr p3).pow_left _ |>.pow_right _
    have dv : p^u.factorization p ∣ v := cp.dvd_mul_left.mp
      (huv ▸ Nat.ordProj_dvd u p)
    apply shift_zero ht pt (dv.trans ((kernel _).mpr hd))
    simp only [c,dif_pos (show p ∈ u.primeFactors ∧ p≠3 from ⟨ht pt,p3⟩)]
    exact (shifted p ⟨ht pt,p3⟩).choose_spec
  · have only3 : t ⊆ ({3} : Finset ℕ) := by
      intro p hp; simpa using (by_contra fun h3 => h ⟨p,hp,h3⟩ : p=3)
    rcases subset_singleton_iff.mp only3 with he|rfl
    · exact (hne.ne_empty he).elim
    simpa [c] using hthree ((Nat.mem_primeFactors.mp (ht (mem_singleton_self _))).2.1)

end MockThetaEndpoint

theorem OMA.solution : OMA.R_mo_262380_R1_H1_R1.H2 := by
  intro u hu _
  exact MockThetaEndpoint.endpoint_all hu
