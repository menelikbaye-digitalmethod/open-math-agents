import OMAStatements.S_oeis_a352409
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Catalan
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.PowerSeries.Basic

/-! # The integral normalization in Hanna's coefficient conjectures

The exponent D = n(2n+1) is congruent to 1 modulo n+1. The derivative
identity gives a Bézout expression for the integral normalized coefficient
and a second way to compute it in any residue field.
-/


namespace Conjectures.Hanna
open PowerSeries
open scoped PowerSeries
noncomputable section

def expnt (n : ℕ) := n*(2*n+1)

def normalized (f : ℤ⟦X⟧) (n : ℕ) : ℤ :=
  coeff (n+1) (f^expnt n) / (expnt n:ℤ)

theorem derivative_identity (f : ℤ⟦X⟧) (n : ℕ) :
    ((n:ℤ)+1)*coeff (n+1) (f^expnt n) =
      (expnt n:ℤ)*coeff n (f^(expnt n-1)*derivative ℤ f) := by
  rw [mul_comm ((n:ℤ)+1),← coeff_derivative,derivative_pow,mul_assoc]
  rw [show (expnt n : ℤ⟦X⟧)=C (expnt n:ℤ) by simp,coeff_C_mul]

theorem exponent_identity (n : ℕ) :
    (expnt n:ℤ)=1+((n:ℤ)+1)*(2*n-1) := by
  simp [expnt]
  ring

theorem normalized_mul (f : ℤ⟦X⟧) {n : ℕ} (_hn : 0<n) :
    (expnt n:ℤ)*normalized f n=coeff (n+1) (f^expnt n) := by
  apply Int.mul_ediv_cancel'
  use coeff (n+1) (f^expnt n) - (2*(n:ℤ)-1)*coeff n (f^(expnt n-1)*derivative ℤ f)
  have h := derivative_identity f n
  have hd := exponent_identity n
  linear_combination -(2*(n:ℤ)-1)*h - coeff (n+1) (f^expnt n)*hd

theorem normalized_derivative (f : ℤ⟦X⟧) {n : ℕ} (hn : 0<n) :
    ((n:ℤ)+1)*normalized f n = coeff n (f^(expnt n-1)*derivative ℤ f) := by
  have h := derivative_identity f n
  rw [← normalized_mul f hn,← mul_assoc,mul_comm ((n:ℤ)+1),mul_assoc] at h
  exact mul_left_cancel₀ (by exact_mod_cast (show expnt n≠0 by simp [expnt,hn.ne'])) h

def catalanZ : ℤ⟦X⟧ := PowerSeries.map (Nat.castRingHom ℤ) catalanSeries

def F (a : ℤ⟦X⟧) : ℤ⟦X⟧ := 1+X-X^2*a

def target : ℤ⟦X⟧ := F (expand 3 (by decide) catalanZ)

end
end Conjectures.Hanna

/-! # Extracting ternary digits from the Catalan generating series

Multiplication by a series in X³ preserves the three residue classes
of exponents. The identities below describe the classes that survive
in the powers needed for Hanna's normalized coefficient.
-/


namespace Conjectures.Hanna.Ternary
open PowerSeries
open scoped PowerSeries
noncomputable section

abbrev R := (ZMod 3)⟦X⟧
abbrev E := expand 3 (by decide : (3:ℕ)≠0) (R := ZMod 3)

theorem cube (f : R) : f^3=E f := by
  have h := MvPowerSeries.map_frobenius_expand (R := ZMod 3) (f := f) 3 (by decide)
  rw [ZMod.frobenius_zmod,MvPowerSeries.map_id] at h
  exact h.symm

theorem three_zero : (3:R)=0 := by
  rw [← map_ofNat (C (R := ZMod 3)) 3,show (3:ZMod 3)=0 by decide,map_zero]

def digits (a b c : R) := E a + X*E b + X^2*E c

theorem digits_mul (a b c g : R) :
    digits a b c * E g = digits (a*g) (b*g) (c*g) := by
  simp only [digits,map_mul]
  ring

private theorem shifted (f : R) (k i j : ℕ) (hi : i<3) (hj : j<3) :
    coeff (3*k+i) (X^j*E f) = if i=j then coeff k f else 0 := by
  rw [coeff_X_pow_mul']
  by_cases h : i=j
  · subst j
    simp [coeff_expand_mul]
  · simp only [if_neg h]
    split_ifs with le
    · exact coeff_expand_of_not_dvd 3 (by decide) _ (by omega)
    · rfl

theorem extract (a b c : R) (k i : ℕ) (hi : i<3) :
    coeff (3*k+i) (digits a b c)=
      if i=0 then coeff k a else if i=1 then coeff k b else coeff k c := by
  unfold digits
  simp only [map_add]
  conv_lhs => arg 1; arg 1; rw [← one_mul (E a),← pow_zero (X:R)]
  conv_lhs => arg 1; arg 2; rw [← pow_one (X:R)]
  rw [shifted _ _ _ 0 hi (by decide),shifted _ _ _ 1 hi (by decide),
    shifted _ _ _ 2 hi (by decide)]
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;> simp

def f (c : R) : R := 1+X-X^2*E c
def a (c : R) : R := 1+X^2*E c
def b (c : R) : R := 1+X*E c

theorem f_digits (c : R) : f c=digits 1 1 (-c) := by
  simp [f,digits,sub_eq_add_neg]

theorem a_digits (c : R) : a c=digits 1 0 c := by simp [a,digits]

theorem af_digits (c : R) :
    a c*f c=digits (1+X*c) (1-X*c^2) 0 := by
  simp only [a,f,digits,map_one,map_add,map_mul,map_sub,map_pow,expand_X,map_zero,
    mul_zero,add_zero]
  ring

theorem af_sq_digits (c : R) :
    a c*(f c)^2=digits (a c) (-X*c^2+X*c-1) (X*c^2-c+1) := by
  simp only [a,f,digits,map_one,map_add,map_mul,map_sub,map_pow,expand_X,map_neg]
  rw [← cube (E c)]
  linear_combination (X-(E c)^2*X^5)*three_zero

theorem a_eq (c : R) (hc : c=1+X*c^2) : a c=(1-X)*c := by
  rw [a,← cube]
  linear_combination -(1+X*c)*hc

theorem bf_sq_digits (c : R) (hc : c=1+X*c^2) :
    b c*(f c)^2=digits (a c) 0 (1+X*c^3) := by
  have hu := congrArg E hc
  simp only [map_one,map_add,map_mul,map_pow,expand_X] at hu
  rw [a_eq c hc]
  simp only [b,f,digits,map_one,map_add,map_sub,map_mul,map_pow,expand_X,map_zero,
    mul_zero,add_zero]
  linear_combination (X-1)*hu + (X-(E c)^2*X^3)*three_zero

theorem deriv_f (c : R) : derivative (ZMod 3) (f c)=b c := by
  have du : derivative (ZMod 3) (E c)=0 := by
    rw [← cube,derivative_pow,show ((3:ℕ):R)=0 from three_zero,zero_mul,zero_mul]
  simp only [f,b,map_sub,map_add,derivative_one,derivative_X,zero_add,
    Derivation.leibniz,smul_eq_mul,du,mul_zero,zero_add,derivative_pow]
  norm_num
  linear_combination -(X*E c)*three_zero

end
end Conjectures.Hanna.Ternary

/-! # Ternary descent for Hanna's normalized Catalan coefficient -/


namespace Conjectures.Hanna.Ternary
open PowerSeries
open scoped PowerSeries
noncomputable section

theorem triple_pow (g : R) (k : ℕ) : g^(3*k)=E (g^k) := by
  rw [mul_comm,pow_mul,cube]

private theorem take_digit {g g₀ g₁ g₂ : R} (hg : g=digits g₀ g₁ g₂)
    (p : R) (k i : ℕ) (hi : i<3) :
    coeff (3*k+i) (g*E p)=
      if i=0 then coeff k (g₀*p) else if i=1 then coeff k (g₁*p) else coeff k (g₂*p) := by
  rw [hg,digits_mul,extract _ _ _ _ _ hi]

/-- If the multiplier is divisible by three, each positive index eventually
has a nonzero ternary digit while the corresponding power has only multiples
of three as exponents. -/
theorem sparse (g : R) {L : ℕ} (hL : 3 ∣ L) (k : ℕ) (hk : 0<k) :
    coeff k (g^(k*L))=0 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h : 3 ∣ k
    · obtain ⟨s,rfl⟩ := h
      rw [Nat.mul_assoc,triple_pow,coeff_expand_mul]
      exact ih s (by omega) (by omega)
    · obtain ⟨t,ht⟩ := hL
      rw [show k*L=3*(k*t) by rw [ht]; ac_rfl,triple_pow]
      exact coeff_expand_of_not_dvd _ _ _ h

/-- For multipliers ending in ternary digit one, a zero digit reduces
the index. Digits one and two pick a vanishing section of A or A F. -/
theorem a_descent (c : R) {L : ℕ} (hL : L%3=1) (k : ℕ) (hk : 0<k) :
    coeff k (a c*(f c)^(k*L-1))=0 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    let s := k/3
    have hs : k%3 + 3*s = k := Nat.mod_add_div k 3
    have ht : k*L%3=k%3 := by rw [Nat.mul_mod,hL,mul_one,Nat.mod_mod]
    have hpos : 0<L := by omega
    rcases (show k%3=0 ∨ k%3=1 ∨ k%3=2 by omega) with h|h|h
    · have hks : k=3*s := by omega
      have hp : 0<s*L := Nat.mul_pos (by omega) hpos
      have he : k*L-1=2+3*(s*L-1) := by rw [hks,Nat.mul_assoc]; omega
      rw [he,pow_add,← mul_assoc,triple_pow,hks]
      simpa only [Nat.add_zero,↓reduceIte] using
        (take_digit (af_sq_digits c) ((f c)^(s*L-1)) s 0 (by decide)).trans
          (by simpa using ih s (by omega) (by omega))
    · let t := (k*L)/3
      have ht' : k*L%3+3*t=k*L := Nat.mod_add_div _ _
      have he : k*L-1=3*t := by omega
      rw [he,triple_pow,show k=3*s+1 by omega]
      simpa using take_digit (a_digits c) ((f c)^t) s 1 (by decide)
    · let t := (k*L)/3
      have ht' : k*L%3+3*t=k*L := Nat.mod_add_div _ _
      have he : k*L-1=1+3*t := by omega
      rw [he,pow_add,pow_one,← mul_assoc,triple_pow,show k=3*s+2 by omega]
      simpa using take_digit (af_digits c) ((f c)^t) s 2 (by decide)

/-- When n+1 is divisible by three, the original (undifferentiated)
coefficient vanishes in the residue field. -/
theorem raw_vanish (c : R) (n : ℕ) (hn : n%3=2) :
    coeff (n+1) ((f c)^expnt n)=0 := by
  let k := (n+1)/3
  let L := 2*n-1
  have hk : n+1=3*k := by dsimp [k]; omega
  have hL : 3∣L := by dsimp [L]; omega
  have hD : expnt n=1+(n+1)*L := by
    have h : 2*n-1+1=2*n := by omega
    dsimp [expnt,L]
    have h' := congrArg (fun y : ℕ => n*y) h
    nlinarith only [h,h']
  rw [hD,pow_add,pow_one,hk,Nat.mul_assoc,triple_pow]
  have h := take_digit (f_digits c) ((f c)^(k*L)) k 0 (by decide)
  simpa using h.trans (by simpa using sparse (f c) hL k (by omega))

/-- In the other two classes, the derivative coefficient vanishes. -/
theorem differentiated_vanish (c : R) (hc : c=1+X*c^2) (n : ℕ)
    (hn : 0<n) (hr : n%3≠2) :
    coeff n ((f c)^(expnt n-1)*derivative (ZMod 3) (f c))=0 := by
  rw [deriv_f,mul_comm]
  let k := n/3
  have hk : n%3+3*k=n := Nat.mod_add_div n 3
  let L := 2*n+1
  have hD : expnt n=n*L := rfl
  rcases (show n%3=0 ∨ n%3=1 by omega) with r|r
  · have hn' : n=3*k := by omega
    have hL : L%3=1 := by dsimp [L]; omega
    have hp : 0<k*L := Nat.mul_pos (by omega) (by dsimp [L]; omega)
    have he : expnt n-1=2+3*(k*L-1) := by rw [hD,hn',Nat.mul_assoc]; omega
    rw [he,pow_add,← mul_assoc,triple_pow,hn']
    have h := take_digit (bf_sq_digits c hc) ((f c)^(k*L-1)) k 0 (by decide)
    simpa using h.trans (by simpa using a_descent c hL k (by omega))
  · have hd : expnt n%3=0 := by rw [hD,Nat.mul_mod,r]; dsimp [L]; omega
    let t := expnt n/3
    have ht : expnt n%3+3*t=expnt n := Nat.mod_add_div _ _
    have hp : 0<expnt n := Nat.mul_pos hn (by omega)
    have he : expnt n-1=2+3*(t-1) := by omega
    rw [he,pow_add,← mul_assoc,triple_pow,show n=3*k+1 by omega]
    simpa using take_digit (bf_sq_digits c hc) ((f c)^(t-1)) k 1 (by decide)

end
end Conjectures.Hanna.Ternary

/-! # OEIS A352408

Paul D. Hanna's coefficient is integral and divisible by three for every
positive index. The proof either extracts the original coefficient or first
differentiates, according to which integer factor is invertible modulo three.
-/

namespace Conjectures.Hanna
open PowerSeries
open scoped PowerSeries
noncomputable section

abbrev reduce (p : ℕ) := PowerSeries.map (Int.castRingHom (ZMod p))

theorem reduce_derivative (p : ℕ) (v : ℤ⟦X⟧) :
    reduce p (derivative ℤ v)=derivative (ZMod p) (reduce p v) := by
  ext n
  simp [reduce,coeff_map,coeff_derivative]

theorem coeff_reduce (p : ℕ) (n : ℕ) (v : ℤ⟦X⟧) :
    coeff n (reduce p v)=((coeff n v : ℤ) : ZMod p) := by simp [reduce,coeff_map]

theorem reduce_raw (p : ℕ) (v : ℤ⟦X⟧) (n : ℕ) (hn : 0<n) :
    (expnt n : ZMod p)*(normalized v n : ZMod p)=coeff (n+1) ((reduce p v)^expnt n) := by
  rw [← map_pow,coeff_reduce,← normalized_mul v hn]
  push_cast
  rfl

theorem reduce_diff (p : ℕ) (v : ℤ⟦X⟧) (n : ℕ) (hn : 0<n) :
    ((n:ZMod p)+1)*(normalized v n : ZMod p)=
      coeff n ((reduce p v)^(expnt n-1)*derivative (ZMod p) (reduce p v)) := by
  rw [← reduce_derivative,← map_pow,← map_mul,coeff_reduce,← normalized_derivative v hn]
  push_cast
  rfl

theorem normalized_bezout (v : ℤ⟦X⟧) (n : ℕ) (hn : 0<n) :
    normalized v n=coeff (n+1) (v^expnt n)-
      (2*(n:ℤ)-1)*coeff n (v^(expnt n-1)*derivative ℤ v) := by
  rw [← normalized_mul v hn,← normalized_derivative v hn,exponent_identity]
  ring

/-- Reduction of the normalized integral coefficient depends only on the
reduced series, even when the prime divides the denominator. -/
theorem normalized_congr_of_reduce {p : ℕ} {v w : ℤ⟦X⟧}
    (h : reduce p v=reduce p w) (n : ℕ) (hn : 0<n) :
    (normalized v n:ZMod p)=(normalized w n:ZMod p) := by
  rw [normalized_bezout v n hn,normalized_bezout w n hn]
  push_cast
  have raw (g : ℤ⟦X⟧) : ((coeff (n+1) (g^expnt n):ℤ):ZMod p)=
      coeff (n+1) ((reduce p g)^expnt n) := by rw [← coeff_reduce p,map_pow]
  have diff (g : ℤ⟦X⟧) : ((coeff n (g^(expnt n-1)*derivative ℤ g):ℤ):ZMod p)=
      coeff n ((reduce p g)^(expnt n-1)*derivative (ZMod p) (reduce p g)) := by
    rw [← coeff_reduce p,map_mul,map_pow,reduce_derivative]
  rw [raw v,raw w,diff v,diff w,h]

def cat₃ : Ternary.R := reduce 3 catalanZ

theorem cat₃_eq : cat₃=1+X*cat₃^2 := by
  have h := congrArg (fun g : ℕ⟦X⟧ => reduce 3 (PowerSeries.map (Nat.castRingHom ℤ) g))
    catalanSeries_sq_mul_X_add_one
  simpa only [cat₃,catalanZ,map_add,map_one,map_mul,map_X,map_pow,add_comm,mul_comm] using h.symm

theorem target_reduce : reduce 3 target=Ternary.f cat₃ := by
  simp [target,F,Ternary.f,cat₃,reduce,map_expand]

theorem divisible (n : ℕ) (hn : 0<n) : (3:ℤ) ∣ normalized target n := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
  by_cases hr : n%3=2
  · have h := reduce_raw 3 target n hn
    rw [target_reduce,Ternary.raw_vanish _ _ hr] at h
    apply (mul_eq_zero.mp h).resolve_left
    rw [ZMod.natCast_eq_zero_iff]
    intro hz
    have he := Nat.mod_eq_zero_of_dvd hz
    rw [expnt,Nat.mul_mod,hr] at he
    omega
  · have h := reduce_diff 3 target n hn
    rw [target_reduce,Ternary.differentiated_vanish _ cat₃_eq _ hn hr] at h
    apply (mul_eq_zero.mp h).resolve_left
    rw [← Nat.cast_one,← Nat.cast_add,ZMod.natCast_eq_zero_iff]
    omega

end
end Conjectures.Hanna

/-!
# Fixed points of coefficientwise contracting maps

If agreement through degree n−1 implies that the next iterates agree through
degree n, iteration starting at zero determines a unique formal power series.
-/

namespace Conjectures.SeriesFixedPoint
open PowerSeries
open scoped PowerSeries
noncomputable section
variable {R : Type*} [CommRing R]

abbrev Agree (n : ℕ) (a b : R⟦X⟧) := X^n ∣ a-b

theorem coefficients (n : ℕ) (a b : R⟦X⟧) :
    Agree n a b ↔ ∀ i<n, coeff i a=coeff i b := by
  simp only [Agree,X_pow_dvd_iff,map_sub,sub_eq_zero]

def approximant (f : R⟦X⟧ → R⟦X⟧) : ℕ → R⟦X⟧
  | 0 => 0
  | n+1 => f (approximant f n)

def limit (f : R⟦X⟧ → R⟦X⟧) : R⟦X⟧ := mk fun n => coeff n (approximant f (n+1))

def Contracting (f : R⟦X⟧ → R⟦X⟧) := ∀ n a b, Agree n a b → Agree (n+1) (f a) (f b)

private theorem consecutive {f : R⟦X⟧ → R⟦X⟧} (hf : Contracting f) (n : ℕ) :
    Agree n (approximant f n) (approximant f (n+1)) := by
  induction n with
  | zero => simp [Agree]
  | succ n h => exact hf n _ _ h

private theorem close {f : R⟦X⟧ → R⟦X⟧} (hf : Contracting f) (n : ℕ) :
    Agree n (approximant f n) (limit f) := by
  apply (coefficients ..).mpr
  intro i hi
  rw [limit,coeff_mk]
  induction n,hi using Nat.le_induction with
  | base => rfl
  | succ n hn ih => exact (((coefficients ..).mp (consecutive hf n)) i hn).symm.trans ih

theorem fixed {f : R⟦X⟧ → R⟦X⟧} (hf : Contracting f) : limit f=f (limit f) := by
  ext n
  change coeff n (mk _) = _
  rw [coeff_mk]
  exact (coefficients ..).mp (hf n _ _ (close hf n)) n (by omega)

theorem unique {f : R⟦X⟧ → R⟦X⟧} (hf : Contracting f) {a : R⟦X⟧} (ha : a=f a) :
    a=limit f := by
  have h (n : ℕ) : Agree n a (limit f) := by
    induction n with
    | zero => simp [Agree]
    | succ n ih => simpa only [← ha, ← fixed hf] using hf n _ _ ih
  ext n
  exact (coefficients ..).mp (h (n+1)) n (by omega)

end
end Conjectures.SeriesFixedPoint

/-! # The integral sequence defined by Hanna's diagonal equations

At degree j+2 the jth input coefficient enters linearly with multiplier
−D. The integral normalization cancels this factor and gives a contracting
iteration, including at primes which divide D.
-/

namespace Conjectures.Hanna
open PowerSeries SeriesFixedPoint
open scoped PowerSeries
noncomputable section

theorem power_difference {R : Type*} [CommRing R] {v w t : R⟦X⟧}
    (hv : constantCoeff v=1) (hw : constantCoeff w=1)
    {m : ℕ} (ht : v-w=X^m*t) (d : ℕ) :
    ∃ u : R⟦X⟧, v^d-w^d=X^m*u ∧ constantCoeff u=d*constantCoeff t := by
  induction d with
  | zero => exact ⟨0,by simp,by simp⟩
  | succ d ih =>
    obtain ⟨u,hu,hu₀⟩ := ih
    refine ⟨u*v+w^d*t,?_,?_⟩
    · calc
        v^(d+1)-w^(d+1) = (v^d-w^d)*v+w^d*(v-w) := by ring
        _ = _ := by rw [hu,ht]; ring
    · simp only [map_add,map_mul,map_pow,hv,hw,hu₀,one_pow,mul_one,one_mul,Nat.cast_succ]
      ring

theorem leading (j : ℕ) (v : ℤ⟦X⟧) : coeff j (X^j*v)=constantCoeff v := by
  rw [coeff_X_pow_mul',if_pos le_rfl,Nat.sub_self,coeff_zero_eq_constantCoeff_apply]

/-- The fixed point of this iteration satisfies every diagonal equation. -/
def step (v : ℤ⟦X⟧) : ℤ⟦X⟧ :=
  mk fun j => coeff j v+normalized (F v) (j+1)

theorem step_same {a b : ℤ⟦X⟧} (j : ℕ) (h : Agree j a b) :
    coeff j (step a)=coeff j (step b) := by
  obtain ⟨t,ht⟩ := h
  have hd : F a-F b=X^(j+2)*(-t) := by
    calc F a-F b = -X^2*(a-b) := by unfold F; ring
         _ = _ := by rw [ht,pow_add]; ring
  have hcc (g : ℤ⟦X⟧) : constantCoeff (F g)=1 := by simp [F]
  obtain ⟨u,hu,hu₀⟩ := power_difference (hcc a) (hcc b) hd (expnt (j+1))
  have hj := congrArg (coeff j) ht
  rw [map_sub,leading] at hj
  have hpow := congrArg (coeff (j+2)) hu
  rw [map_sub,leading,hu₀,map_neg,← normalized_mul (F a) (Nat.succ_pos j),
    ← normalized_mul (F b) (Nat.succ_pos j)] at hpow
  have hneq : (expnt (j+1):ℤ)≠0 := by
    exact_mod_cast (show expnt (j+1)≠0 by simp [expnt])
  have h' : normalized (F a) (j+1)-normalized (F b) (j+1) = -constantCoeff t := by
    apply mul_left_cancel₀ hneq
    simpa only [mul_sub] using hpow
  simp only [step,coeff_mk]
  omega

theorem step_contracting : Contracting step := by
  intro n a b h
  apply (coefficients ..).mpr
  intro j hj
  apply step_same
  apply (coefficients ..).mpr
  intro i hi
  exact (coefficients ..).mp h i (by omega)

def implicitSeries := limit step

def diagonal (v : ℤ⟦X⟧) := ∀ n : ℕ, coeff (n+1) ((F v)^expnt n)=0

theorem diagonal_iff (v : ℤ⟦X⟧) : diagonal v ↔ v=step v := by
  constructor
  · intro h
    ext j
    simp only [step,coeff_mk]
    have hj := h (j+1)
    simp [normalized,hj]
  · intro h n
    cases n with
    | zero => simp [expnt]
    | succ j =>
      have hj := congrArg (coeff j) h
      simp only [step,coeff_mk] at hj
      rw [← normalized_mul _ (Nat.succ_pos j),show normalized (F v) (j+1)=0 by omega,mul_zero]

theorem implicit_diagonal : diagonal implicitSeries :=
  (diagonal_iff _).mpr (fixed step_contracting)

theorem unique_diagonal {v : ℤ⟦X⟧} (hv : diagonal v) : v=implicitSeries :=
  unique step_contracting ((diagonal_iff _).mp hv)

theorem F_reduce {p : ℕ} {a b : ℤ⟦X⟧} (h : reduce p a=reduce p b) :
    reduce p (F a)=reduce p (F b) := by simp only [F,map_add,map_sub,map_pow,map_mul,h]

theorem step_reduce {p : ℕ} {a b : ℤ⟦X⟧} (h : reduce p a=reduce p b) :
    reduce p (step a)=reduce p (step b) := by
  ext j
  simp only [coeff_reduce,step,coeff_mk,Int.cast_add]
  have hcoeff := congrArg (coeff j) h
  simp only [coeff_reduce] at hcoeff
  rw [hcoeff,normalized_congr_of_reduce (F_reduce h) _ (Nat.succ_pos _)]

/-- A candidate that satisfies the iteration modulo p must agree in every
coefficient with the reduction of the unique integral solution. -/
theorem unique_residue (p : ℕ) (v : ℤ⟦X⟧) (hv : reduce p v=reduce p (step v)) :
    reduce p implicitSeries=reduce p v := by
  ext j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    let u : ℤ⟦X⟧ := mk fun i => if i<j then coeff i implicitSeries else coeff i v
    have hu : Agree j implicitSeries u := by
      apply (coefficients ..).mpr
      intro i hi
      simp [u,hi]
    have huv : reduce p u=reduce p v := by
      ext i
      by_cases hi : i<j
      · simpa only [coeff_reduce,u,coeff_mk,if_pos hi] using ih i hi
      · simp only [coeff_reduce,u,coeff_mk,if_neg hi]
    calc
      coeff j (reduce p implicitSeries) = coeff j (reduce p (step implicitSeries)) := by
        exact congrArg (fun g => coeff j (reduce p g)) (fixed step_contracting)
      _ = coeff j (reduce p (step u)) := by rw [coeff_reduce,coeff_reduce,step_same j hu]
      _ = coeff j (reduce p (step v)) := by rw [step_reduce huv]
      _ = _ := by rw [← hv]

end
end Conjectures.Hanna

/-! # Binary descent for the geometric series

For an odd multiplier L and a positive k, the kth coefficient of
(1−X)⁻⁽ᵏᴸ⁺¹⁾ is even. An even index halves, while an odd index meets
a square, whose odd coefficients vanish in characteristic two.
-/


namespace Conjectures.Hanna.Binary
open PowerSeries
open scoped PowerSeries
noncomputable section

abbrev R := (ZMod 2)⟦X⟧
abbrev E := expand 2 (by decide : (2:ℕ)≠0) (R := ZMod 2)
def ones {S : Type*} [Semiring S] : PowerSeries S := mk fun _ => 1
abbrev g : R := ones

theorem ones_eq {S : Type*} [CommRing S] :
    (ones : S⟦X⟧)=1+X*ones := by
  ext n
  cases n with
  | zero => simp [ones]
  | succ n => simp [ones,coeff_succ_X_mul]

theorem two_zero : (2:R)=0 := by
  rw [← map_ofNat (C (R := ZMod 2)) 2,show (2:ZMod 2)=0 by decide,map_zero]

theorem square (v : R) : v^2=E v := by
  have h := MvPowerSeries.map_frobenius_expand (R := ZMod 2) (f := v) 2 (by decide)
  rw [ZMod.frobenius_zmod,MvPowerSeries.map_id] at h
  exact h.symm

theorem double_pow (v : R) (k : ℕ) : v^(2*k)=E (v^k) := by
  rw [mul_comm,pow_mul,square]

theorem deriv_g : derivative (ZMod 2) g=g^2 := by
  have h₁ : (1-X)*g=1 := by linear_combination (ones_eq (S := ZMod 2))
  have hd := congrArg (derivative (ZMod 2)) h₁
  simp only [Derivation.leibniz,map_sub,derivative_one,derivative_X,smul_eq_mul] at hd
  linear_combination g*hd - derivative (ZMod 2) g*h₁

theorem g_split : g=E g+X*E g := by
  rw [← square]
  linear_combination -g*(ones_eq (S := ZMod 2)) - (X*g^2)*two_zero

theorem even_digit (v : R) (s : ℕ) :
    coeff (2*s) (g*E v)=coeff s (g*v) := by
  conv_lhs => rw [g_split,add_mul,mul_assoc,← map_mul]
  rw [map_add,coeff_expand_mul]
  have h : coeff (2*s) (X*E (g*v))=0 := by
    rw [← pow_one (X:R),coeff_X_pow_mul']
    split_ifs with h
    · exact coeff_expand_of_not_dvd _ _ _ (by omega)
    · rfl
  rw [h,add_zero]

theorem vanishing {L : ℕ} (hL : L%2=1) (k : ℕ) (hk : 0<k) :
    coeff k (g^(k*L+1))=0 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h : 2 ∣ k
    · obtain ⟨s,rfl⟩ := h
      rw [Nat.mul_assoc,pow_succ,double_pow,mul_comm (E _) g,even_digit,mul_comm g,← pow_succ]
      exact ih s (by omega) (by omega)
    · have he : k*L%2=1 := by
        rw [Nat.mul_mod,hL,mul_one,Nat.mod_mod]
        omega
      have ht : 2∣k*L+1 := by omega
      obtain ⟨t,ht⟩ := ht
      rw [ht,double_pow]
      exact coeff_expand_of_not_dvd _ _ _ h

theorem ones_reduce (p : ℕ) : reduce p ones=(ones : (ZMod p)⟦X⟧) := by
  ext n
  simp [ones]

theorem F_ones : reduce 2 (F ones)=g := by
  simp only [F,map_add,map_sub,map_one,map_mul,map_pow,map_X,ones_reduce]
  have h := ones_eq (S := ZMod 2)
  change 1+X-X^2*g=g
  linear_combination -(1+X)*h - (X^2*g)*two_zero

theorem normalized_even (n : ℕ) (hn : 0<n) : (normalized (F ones) n:ZMod 2)=0 := by
  by_cases hr : n%2=1
  · have h := reduce_raw 2 (F ones) n hn
    rw [F_ones] at h
    let L := 2*n-1
    have hd : expnt n=(n+1)*L+1 := by
      have e : 2*n-1+1=2*n := by omega
      have e' := congrArg (fun y : ℕ => n*y) e
      dsimp [expnt,L]
      nlinarith only [e,e']
    rw [hd,vanishing (show L%2=1 by dsimp [L]; omega) (n+1) (by omega)] at h
    apply (mul_eq_zero.mp h).resolve_left
    rw [ZMod.natCast_eq_zero_iff]
    intro hz
    have he := Nat.mod_eq_zero_of_dvd hz
    have hm : (n+1)%2=0 := by omega
    rw [Nat.add_mod,Nat.mul_mod,hm,zero_mul] at he
    omega
  · have h := reduce_diff 2 (F ones) n hn
    have hp : 0<expnt n := Nat.mul_pos hn (by omega)
    rw [F_ones,deriv_g,← pow_add,show expnt n-1+2=expnt n+1 by omega,expnt,
      vanishing (show (2*n+1)%2=1 by omega) n hn] at h
    apply (mul_eq_zero.mp h).resolve_left
    rw [← Nat.cast_one,← Nat.cast_add,ZMod.natCast_eq_zero_iff]
    omega

end
end Conjectures.Hanna.Binary

/-! # The four coefficient congruences for OEIS A352409

The original diagonal equations determine one integral series. Modulo two
it is the geometric series with all coefficients one. Modulo three it is
the Catalan series at X³, equivalently the cube of the Catalan series.
OEIS A039969 is the sequence of Catalan residues modulo three.
-/

namespace Conjectures.Hanna
open PowerSeries
open scoped PowerSeries
noncomputable section

private theorem fixed_mod (p : ℕ) (v : ℤ⟦X⟧)
    (h : ∀ n : ℕ, 0<n → (normalized (F v) n : ZMod p)=0) :
    reduce p implicitSeries=reduce p v := by
  apply unique_residue
  ext j
  simp only [coeff_reduce,step,coeff_mk,Int.cast_add,h (j+1) (Nat.succ_pos _),add_zero]

theorem implicit_ternary : reduce 3 implicitSeries=Ternary.E cat₃ := by
  have h := fixed_mod 3 (expand 3 (by decide) catalanZ)
    (fun n hn => (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr (divisible n hn))
  simpa only [reduce,map_expand,cat₃] using h

theorem implicit_binary : reduce 2 implicitSeries=Binary.g :=
  (fixed_mod 2 Binary.ones Binary.normalized_even).trans (Binary.ones_reduce 2)

theorem implicit_cube : reduce 3 implicitSeries=cat₃^3 :=
  implicit_ternary.trans (Ternary.cube _).symm

theorem implicit_quadratic :
    reduce 3 implicitSeries=1+X^3*(reduce 3 implicitSeries)^2 := by
  have h := congrArg Ternary.E cat₃_eq
  rw [implicit_ternary]
  simpa only [map_one,map_add,map_mul,map_pow,expand_X] using h

theorem implicit_three (n : ℕ) :
    ((coeff (3*n) implicitSeries:ℤ):ZMod 3)=(catalan n:ZMod 3) ∧
    ((coeff (3*n+1) implicitSeries:ℤ):ZMod 3)=0 ∧
    ((coeff (3*n+2) implicitSeries:ℤ):ZMod 3)=0 := by
  rw [← coeff_reduce,← coeff_reduce,← coeff_reduce,implicit_ternary,coeff_expand_mul,
    coeff_expand_of_not_dvd _ _ _ (show ¬3∣3*n+1 by omega),
    coeff_expand_of_not_dvd _ _ _ (show ¬3∣3*n+2 by omega)]
  simp [cat₃,reduce,catalanZ,coeff_map]

theorem implicit_two (n : ℕ) : ((coeff n implicitSeries:ℤ):ZMod 2)=1 := by
  rw [← coeff_reduce,implicit_binary]
  simp [Binary.g,Binary.ones]

end
end Conjectures.Hanna

open Conjectures.Hanna in
theorem OMA.solution : type_of% @OMA.S_oeis_a352409.main := by
  refine ⟨⟨implicitSeries,implicit_diagonal,fun _ h => unique_diagonal h⟩,?_⟩
  intro v hv
  obtain rfl := unique_diagonal (v := v) hv
  refine ⟨implicit_ternary,implicit_cube,implicit_quadratic,?_⟩
  intro n
  obtain ⟨h₀,h₁,h₂⟩ := implicit_three n
  exact ⟨h₀,h₁,h₂,implicit_two n⟩
