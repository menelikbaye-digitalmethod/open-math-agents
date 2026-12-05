import OMAStatements.S_oeis_a352408
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Catalan
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.FieldTheory.Finite.Basic
-- oeis-a352408: shorter proof (unused auxiliary lemmas removed)
-- Credit: @yongukpark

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

theorem OMA.solution : type_of% @OMA.S_oeis_a352408.main := by
  intro n hn
  obtain ⟨k,hk⟩ := Conjectures.Hanna.divisible n hn
  refine ⟨k,?_⟩
  exact (Conjectures.Hanna.normalized_mul Conjectures.Hanna.target hn).symm.trans
    (congrArg (fun z : ℤ => (Conjectures.Hanna.expnt n:ℤ)*z) hk)
