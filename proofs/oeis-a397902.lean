import OMAStatements.S_oeis_a397902
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.MvPowerSeries.Expand
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic
import Mathlib.RingTheory.PowerSeries.Catalan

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

/-! # Squaring a formal series over the field of two elements -/

namespace Conjectures.Hanna.Binary
open PowerSeries
open scoped PowerSeries
noncomputable section

abbrev R := (ZMod 2)⟦X⟧
abbrev E := expand 2 (by decide : (2:ℕ)≠0) (R := ZMod 2)
theorem two_zero : (2:R)=0 := by
  rw [← map_ofNat (C (R := ZMod 2)) 2,show (2:ZMod 2)=0 by decide,map_zero]

theorem square (v : R) : v^2=E v := by
  have h := MvPowerSeries.map_frobenius_expand (R := ZMod 2) (f := v) 2 (by decide)
  rw [ZMod.frobenius_zmod,MvPowerSeries.map_id] at h
  exact h.symm

theorem double_pow (v : R) (k : ℕ) : v^(2*k)=E (v^k) := by
  rw [mul_comm,pow_mul,square]

end
end Conjectures.Hanna.Binary

/-! # Normalizing the diagonal with exponent (m+1)²

The degree m coefficient of the large power is divisible by (m+1)²
over the integers. Bézout's identity expresses the quotient using
only ring operations and a formal derivative, so the same expression
also makes sense after reduction modulo two.
-/

namespace Conjectures.SquareDiagonal
open PowerSeries SeriesFixedPoint
open scoped PowerSeries
noncomputable section
variable {R S : Type*} [CommRing R] [CommRing S]

def degree (j : ℕ) := (j+2)^2
def geom (d : R) : PowerSeries R := mk (d^·)

theorem geom_expand (d : R) : geom d=1+C d*(X*geom d) := by
  ext n
  cases n with
  | zero => simp [geom,coeff_zero_eq_constantCoeff_apply]
  | succ n => simp [geom,coeff_C_mul,coeff_succ_X_mul,pow_succ,mul_comm]

theorem geom_inverse (d : R) : (1-C d*X)*geom d=1 := by
  linear_combination geom_expand d

def quotient (f : PowerSeries R) (j : ℕ) : R :=
  coeff (j+1) (f^degree j)-(j+3)*coeff j (f^(degree j-1)*derivative R f)

def diagonal (f : PowerSeries R) (j : ℕ) : R :=
  quotient f j+coeff j (f^degree j*geom (degree j:R))

theorem degree_eq (j : ℕ) : (degree j : R)=1+((j: R)+1)*(j+3) := by
  simp [degree]; ring

theorem derivative_identity (f : PowerSeries R) (j : ℕ) :
    ((j:R)+1)*coeff (j+1) (f^degree j)=
      (degree j:R)*coeff j (f^(degree j-1)*derivative R f) := by
  rw [mul_comm ((j:R)+1),← coeff_derivative,derivative_pow,mul_assoc,
    show (degree j:PowerSeries R)=C (degree j:R) by simp,coeff_C_mul]

theorem quotient_mul (f : PowerSeries R) (j : ℕ) :
    (degree j:R)*quotient f j=coeff (j+1) (f^degree j) := by
  unfold quotient
  linear_combination coeff (j+1) (f^degree j)*degree_eq (R:=R) j +
    ((j:R)+3)*derivative_identity f j

theorem quotient_index (f : PowerSeries R) (j : ℕ) :
    ((j:R)+1)*quotient f j=coeff j (f^(degree j-1)*derivative R f) := by
  unfold quotient
  linear_combination derivative_identity f j+
    coeff j (f^(degree j-1)*derivative R f)*degree_eq (R:=R) j

theorem coeff_geom (f : PowerSeries R) (j : ℕ) (d : R) :
    coeff (j+1) (f*geom d)=coeff (j+1) f+d*coeff j (f*geom d) := by
  have eq : f*geom d=f+C d*(X*(f*geom d)) := by linear_combination f*geom_expand d
  conv_lhs => rw [eq,map_add,coeff_C_mul,coeff_succ_X_mul]

theorem diagonal_mul (f : PowerSeries R) (j : ℕ) :
    (degree j:R)*diagonal f j=coeff (j+1) (f^degree j*geom (degree j:R)) := by
  rw [diagonal,mul_add,quotient_mul,coeff_geom]

theorem geom_map (φ : R →+* S) (d : R) :
    map φ (geom d)=geom (φ d) := by ext n; simp [geom]

theorem deriv_map (φ : R →+* S) (f : PowerSeries R) :
    map φ (derivative R f)=derivative S (map φ f) := by
  ext n
  simp only [coeff_map,coeff_derivative,map_mul,map_add,map_one,map_natCast]

theorem diagonal_map (φ : R →+* S) (f : PowerSeries R) (j : ℕ) :
    diagonal (map φ f) j=φ (diagonal f j) := by
  simp only [diagonal,quotient,map_add,map_sub,map_mul,map_natCast,map_ofNat,
    ← coeff_map,map_pow,geom_map,deriv_map]

end
end Conjectures.SquareDiagonal

/-! # Unique solution of the square-exponent diagonal equations

Changing one coefficient of F changes the normalized equation in that
degree by precisely the same amount. The associated iteration gains
one known coefficient at each step and commutes with maps of rings.
-/

namespace Conjectures.SquareDiagonal
open PowerSeries SeriesFixedPoint
open scoped PowerSeries
noncomputable section
variable {R S : Type*} [CommRing R] [CommRing S]

def unitSeries (v : PowerSeries R) : PowerSeries R := 1+X*v

theorem unitSeries_const (v : PowerSeries R) : constantCoeff (unitSeries v)=1 := by simp [unitSeries]

theorem leading_coeff (n : ℕ) (v : PowerSeries R) : coeff n (X^n*v)=constantCoeff v := by
  rw [coeff_X_pow_mul',if_pos le_rfl,Nat.sub_self,coeff_zero_eq_constantCoeff_apply]

theorem lower_coeff (j : ℕ) (v : PowerSeries R) : coeff j (X^(j+1)*v)=0 := by
  rw [coeff_X_pow_mul',if_neg (by omega)]

private theorem leading_power_difference {R : Type*} [CommRing R] {v w t : R⟦X⟧}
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

theorem diagonal_difference {a b t : PowerSeries R} (ha : constantCoeff a=1) (hb : constantCoeff b=1)
    (j : ℕ) (h : a-b=X^(j+1)*t) :
    diagonal a j-diagonal b j=constantCoeff t := by
  obtain ⟨u,hu,hu₀⟩ := leading_power_difference ha hb h (degree j)
  obtain ⟨v,hv,_⟩ := leading_power_difference ha hb h (degree j-1)
  have raw := congrArg (coeff (j+1)) hu
  rw [map_sub,leading_coeff,hu₀] at raw
  have low : a^degree j*geom (degree j:R)-b^degree j*geom (degree j:R)=
      X^(j+1)*(u*geom (degree j:R)) := by rw [← sub_mul,hu,mul_assoc]
  have last := congrArg (coeff j) low
  rw [map_sub,lower_coeff] at last
  have hd := congrArg (derivative R) h
  simp only [map_sub,Derivation.leibniz,derivative_pow,derivative_X,mul_one,smul_eq_mul] at hd
  have lead : a^(degree j-1)*derivative R a-b^(degree j-1)*derivative R b=
      X^j*(((j+1:ℕ):PowerSeries R)*b^(degree j-1)*t)+
      X^(j+1)*(v*derivative R a+b^(degree j-1)*derivative R t) := by
    calc _ = (a^(degree j-1)-b^(degree j-1))*derivative R a+
          b^(degree j-1)*(derivative R a-derivative R b) := by ring
         _ = _ := by rw [hv,hd]; simp only [Nat.add_sub_cancel]; ring
  have curr := congrArg (coeff j) lead
  rw [map_sub,map_add,leading_coeff,lower_coeff,add_zero] at curr
  simp only [map_mul,map_add,map_one,map_natCast,map_pow,hb,one_pow,mul_one,Nat.cast_succ] at curr
  unfold diagonal quotient
  linear_combination raw+last-((j:R)+3)*curr+constantCoeff t*degree_eq (R:=R) j

def step (v : PowerSeries R) : PowerSeries R :=
  mk fun j => coeff j v-diagonal (unitSeries v) j

theorem step_same (j : ℕ) {a b : PowerSeries R} (h : Agree j a b) :
    coeff j (step a)=coeff j (step b) := by
  obtain ⟨t,ht⟩ := h
  have d : unitSeries a-unitSeries b=X^(j+1)*t := by
    calc _ = X*(a-b) := by unfold unitSeries; ring
         _ = _ := by rw [ht,pow_succ']; ring
  have f:=diagonal_difference (unitSeries_const a) (unitSeries_const b) j d
  have e:=congrArg (coeff j) ht
  rw [map_sub,leading_coeff] at e
  simp only [step,coeff_mk]
  linear_combination e-f

theorem contracting : Contracting (step (R:=R)) := by
  intro n a b h
  apply (coefficients ..).mpr
  intro j hj
  apply step_same
  exact (coefficients ..).mpr (fun i hi => (coefficients ..).mp h i (by omega))

def canonical (R : Type*) [CommRing R] : PowerSeries R := limit step

theorem fixed_diagonal (v : PowerSeries R) :
    v=step v ↔ ∀ j, diagonal (unitSeries v) j=0 := by
  constructor
  · intro h j
    have e:=congrArg (coeff j) h
    simp only [step,coeff_mk] at e
    linear_combination e
  · intro h
    ext j
    simp only [step,coeff_mk,h,sub_zero]

theorem canonical_diagonal (j : ℕ) : diagonal (unitSeries (canonical R)) j=0 :=
  (fixed_diagonal _).mp (fixed contracting) j

theorem canonical_unique {v : PowerSeries R} (h : ∀ j,diagonal (unitSeries v) j=0) :
    v=canonical R := unique contracting ((fixed_diagonal _).mpr h)

theorem unitSeries_map (φ : R →+* S) (v : PowerSeries R) :
    map φ (unitSeries v)=unitSeries (map φ v) := by simp [unitSeries]

theorem canonical_map (φ : R →+* S) : map φ (canonical R)=canonical S := by
  apply canonical_unique
  intro j
  rw [← unitSeries_map,diagonal_map,canonical_diagonal,map_zero]

end
end Conjectures.SquareDiagonal

/-! # The binary solution expressed in terms of the Catalan series

In characteristic two, C = 1 + xC². The proposed unit series is
(1+x)²C³. For an odd diagonal exponent its geometric factor reduces
to 1+(C+1)³. For an even exponent the derivative reduces to F′ = FC.
In both cases only prohibited parity classes remain.
-/

namespace Conjectures.SquareDiagonal
open PowerSeries
open scoped PowerSeries
noncomputable section
abbrev B := (ZMod 2)⟦X⟧
abbrev E := Hanna.Binary.E
abbrev square := Hanna.Binary.square
abbrev two_zero := Hanna.Binary.two_zero

def cat : B := PowerSeries.map (Nat.castRingHom (ZMod 2)) catalanSeries
def target : B := (1+X)^2*cat^3

theorem cat_eq : cat=1+X*cat^2 := by
  have h:=congrArg (PowerSeries.map (Nat.castRingHom (ZMod 2))) catalanSeries_sq_mul_X_add_one
  simpa only [map_add,map_one,map_mul,map_X,map_pow,add_comm,mul_comm,cat] using h.symm

theorem cat_shift : cat+1=X*cat^2 := by linear_combination cat_eq+two_zero

theorem cat_derivative : derivative (ZMod 2) cat=cat^2 := by
  have h:=congrArg (derivative (ZMod 2)) cat_eq
  simpa only [map_add,derivative_one,zero_add,Derivation.leibniz,derivative_pow,
    derivative_X,smul_eq_mul,Nat.cast_ofNat,two_zero,zero_mul,mul_zero,mul_one,add_zero,zero_add] using h

theorem target_derivative : derivative (ZMod 2) target=target*cat := by
  have three : (3:B)=1 := by linear_combination two_zero
  simp only [target,Derivation.leibniz,smul_eq_mul,derivative_pow,Nat.cast_ofNat,two_zero,zero_mul,mul_zero,
    zero_add,add_zero,Nat.reduceSubDiff,cat_derivative,three,one_mul]
  ring

theorem target_const : constantCoeff target=1 := by
  have cc:=congrArg constantCoeff cat_eq
  simp only [map_add,map_mul,map_one,constantCoeff_X,zero_mul,add_zero] at cc
  simp [target,cc]

theorem target_geom : target*geom (1:ZMod 2)=1+(cat+1)^3 := by
  have g : (1+X)*geom (1:ZMod 2)=1 := by
    have h:=geom_inverse (1:ZMod 2)
    simp only [map_one,one_mul] at h
    linear_combination h+(X*geom 1)*two_zero
  have c : (1+X)*cat^3=1+(cat+1)^3 := by
    linear_combination -cat*cat_eq-(cat^2+2*cat+1)*two_zero
  unfold target
  linear_combination ((1+X)*cat^3)*g+c

theorem sparse_power (f : B) {L : ℕ} (hL : 2 ∣ L) (m : ℕ) (hm : 0<m) :
    coeff m (f^(m*L))=0 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h : 2 ∣ m
    · obtain ⟨s,rfl⟩ := h
      rw [Nat.mul_assoc,Hanna.Binary.double_pow,coeff_expand_mul]
      exact ih s (by omega) (by omega)
    · obtain ⟨t,ht⟩ := hL
      rw [show m*L=2*(m*t) by rw [ht]; ac_rfl,Hanna.Binary.double_pow]
      exact coeff_expand_of_not_dvd _ _ _ h

theorem odd_shift (f : B) (s m : ℕ) (hs : s%2=1) (hm : m%2=0) :
    coeff m (X^s*E f)=0 := by
  rw [coeff_X_pow_mul']
  split_ifs with h
  · exact coeff_expand_of_not_dvd _ _ _ (by omega)
  · rfl

theorem degree_nat (j : ℕ) : degree j=(j+1)*(j+3)+1 := by unfold degree; ring

theorem target_diagonal (j : ℕ) : diagonal target j=0 := by
  by_cases h : j%2=0
  · have hd : 2 ∣ degree j := by
      have e : 2 ∣ j+2 := by omega
      exact e.trans (by unfold degree; exact dvd_pow_self _ (by decide))
    have dz : (degree j:ZMod 2)=0 := (ZMod.natCast_eq_zero_iff ..).mpr hd
    have ji : (j:ZMod 2)=0 := (ZMod.natCast_eq_zero_iff ..).mpr (by omega)
    have e:=quotient_index target j
    simp only [ji,zero_add,one_mul,target_derivative] at e
    have dpos : 0<degree j := by unfold degree; positivity
    rw [← mul_assoc,← pow_succ,show degree j-1+1=degree j by omega] at e
    have gz : geom (0:ZMod 2)=1 := by simpa only [map_zero,zero_mul,add_zero] using geom_expand (0:ZMod 2)
    rw [diagonal,e,dz,gz,mul_one,← map_add,← mul_one (target^degree j)] 
    have p : target^degree j*cat+target^degree j=target^degree j*(cat+1) := by ring
    first | rw [mul_one,p] | rw [p]
    obtain ⟨t,ht⟩ := hd
    rw [ht,Hanna.Binary.double_pow,cat_shift,square]
    have q : E (target^t)*(X*E cat)=X^1*E (target^t*cat) := by rw [map_mul]; ring
    rw [q,odd_shift _ _ _ (by decide) h]
  · have odd : j%2=1 := by omega
    have m : (j+1)%2=0 := by omega
    have l : 2 ∣ j+3 := by omega
    have dm : degree j%2=1 := by rw [degree_nat,Nat.add_mod,Nat.mul_mod,m]; omega
    have one : (degree j:ZMod 2)=1 := by
      rw [← ZMod.natCast_mod (degree j) 2,dm]; rfl
    have e:=diagonal_mul target j
    rw [one,one_mul,degree_nat,pow_succ,mul_assoc,target_geom,mul_add,mul_one,map_add,
      sparse_power target l _ (by omega),zero_add] at e
    have div : 2 ∣ (j+1)*(j+3) := dvd_mul_of_dvd_right l _
    obtain ⟨t,ht⟩ := div
    rw [ht,Hanna.Binary.double_pow,cat_shift,square,mul_pow,← map_pow] at e
    have q : E (target^t)*(X^3*E (cat^3))=X^3*E (target^t*cat^3) := by rw [map_mul]; ring
    rw [q,odd_shift _ _ _ (by decide) m] at e
    exact e

theorem target_eq : unitSeries (canonical (ZMod 2))=target := by
  obtain ⟨v,hv⟩ := X_dvd_iff.mpr (show constantCoeff (target-1)=0 by simp [target_const])
  have e : unitSeries v=target := by unfold unitSeries; linear_combination -hv
  rw [← canonical_unique (v:=v) (by intro j; rw [e]; exact target_diagonal j),e]

end
end Conjectures.SquareDiagonal

/-! # Four consecutive exponents ending at a power of two

The binary Catalan coefficients are one at degrees 2^k−1. Multiplying
the proposed series by x changes it into (1+x²)(C+C²), so its coefficient
of degree n is the sum of four consecutive Catalan coefficients. For
n > 2 at most one of the corresponding four integers is a power of two.
-/

namespace Conjectures.SquareDiagonal
open PowerSeries
open scoped PowerSeries Classical
noncomputable section

def PowerTwo (n : ℕ) := ∃ k : ℕ,n=2^k
def Block (n : ℕ) := ∃ k : ℕ,1<k ∧ (n=2^k ∨ n+1=2^k ∨ n+2=2^k ∨ n+3=2^k)

theorem power_double (m : ℕ) : PowerTwo (2*m) ↔ PowerTwo m := by
  constructor
  · rintro ⟨j,e⟩
    cases j with
    | zero => simp at e
    | succ j => rw [pow_succ] at e; exact ⟨j,by omega⟩
  · rintro ⟨j,rfl⟩
    exact ⟨j+1,by rw [pow_succ,mul_comm]⟩

theorem cat_bits (n : ℕ) : coeff n cat=if PowerTwo (n+1) then 1 else 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      rw [if_pos (show PowerTwo (0+1) from ⟨0,rfl⟩)]
      have h:=congrArg constantCoeff cat_eq
      simpa [coeff_zero_eq_constantCoeff_apply] using h
    | succ m =>
      have h:=congrArg (coeff (m+1)) cat_eq
      simp only [map_add,coeff_one,if_neg (by omega : m+1≠0),zero_add,coeff_succ_X_mul,square] at h
      rw [h,coeff_expand]
      by_cases div : 2∣m
      · obtain ⟨r,rfl⟩:=div
        rw [if_pos (dvd_mul_right _ _),Nat.mul_div_right _ (by decide : 0<2),
          ih _ (by omega),show 2*r+1+1=2*(r+1) by omega,power_double]
      · rw [if_neg div,if_neg]
        rintro ⟨j,e⟩
        cases j with
        | zero => simp at e
        | succ j => rw [pow_succ] at e; omega

theorem far_powers {a b : ℕ} (ha : 2<a) (ab : a<b) (gap : b≤a+3)
    (pa : PowerTwo a) (pb : PowerTwo b) : False := by
  obtain ⟨k,rfl⟩:=pa
  obtain ⟨j,rfl⟩:=pb
  have kj : k<j := by
    by_contra! hi
    have := Nat.pow_le_pow_right (by decide : 0<2) hi
    omega
  have lk : 2≤k := by
    by_contra! h
    interval_cases k <;> norm_num at ha
  have low:=Nat.pow_le_pow_right (by decide : 0<2) lk
  have hi:=Nat.pow_le_pow_right (by decide : 0<2) (show k+1≤j by omega)
  rw [pow_succ] at hi
  change 4≤2^k at low
  omega

theorem block_iff {n : ℕ} (hn : 2<n) : Block n ↔
    PowerTwo n ∨ PowerTwo (n+1) ∨ PowerTwo (n+2) ∨ PowerTwo (n+3) := by
  constructor
  · rintro ⟨k,_,h|h|h|h⟩
    · exact Or.inl ⟨k,h⟩
    · exact Or.inr (Or.inl ⟨k,h⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨k,h⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨k,h⟩))
  · have large (k : ℕ) (h : n≤2^k) : 1<k := by
      by_contra! e; interval_cases k <;> norm_num at h <;> omega
    rintro (⟨k,h⟩|⟨k,h⟩|⟨k,h⟩|⟨k,h⟩)
    · exact ⟨k,large _ (by omega),Or.inl h⟩
    · exact ⟨k,large _ (by omega),Or.inr (Or.inl h)⟩
    · exact ⟨k,large _ (by omega),Or.inr (Or.inr (Or.inl h))⟩
    · exact ⟨k,large _ (by omega),Or.inr (Or.inr (Or.inr h))⟩

theorem target_shift : X*target=(1+X^2)*(cat+cat^2) := by
  unfold target
  linear_combination -(1+X^2)*cat*cat_eq +
    (X^2*cat^3-(1+X^2)*cat)*two_zero

theorem cat_square_coeff (n : ℕ) : coeff n (cat^2)=coeff (n+1) cat := by
  have h:=congrArg (coeff (n+1)) cat_eq
  simpa only [map_add,coeff_one,if_neg (by omega : n+1≠0),zero_add,coeff_succ_X_mul] using h.symm

theorem target_four {n : ℕ} (hn : 2<n) : coeff n target=
    coeff (n-1) cat+coeff n cat+coeff (n+1) cat+coeff (n+2) cat := by
  have h:=congrArg (coeff (n+1)) target_shift
  simp only [coeff_succ_X_mul,add_mul,one_mul,map_add,coeff_X_pow_mul',if_pos (by omega : 2≤n+1),
    show n+1-2=n-1 by omega,cat_square_coeff,show n-1+1=n by omega] at h
  linear_combination h

theorem target_parity (n : ℕ) (hn : 2<n) : coeff n target=1 ↔ Block n := by
  rw [target_four hn,block_iff hn]
  simp only [cat_bits,show n-1+1=n by omega]
  have h₀₁:=far_powers (a:=n) (b:=n+1) hn (by omega) (by omega)
  have h₀₂:=far_powers (a:=n) (b:=n+2) hn (by omega) (by omega)
  have h₀₃:=far_powers (a:=n) (b:=n+3) hn (by omega) (by omega)
  have h₁₂:=far_powers (a:=n+1) (b:=n+2) (by omega) (by omega) (by omega)
  have h₁₃:=far_powers (a:=n+1) (b:=n+3) (by omega) (by omega) (by omega)
  have h₂₃:=far_powers (a:=n+2) (b:=n+3) (by omega) (by omega) (by omega)
  by_cases a : PowerTwo n <;> by_cases b : PowerTwo (n+1) <;>
    by_cases c : PowerTwo (n+2) <;> by_cases d : PowerTwo (n+3) <;> simp_all

end
end Conjectures.SquareDiagonal

/-! # Hanna's four-block parity conjecture for the square-exponent diagonal

The defining rational generating function exists uniquely and has
integer coefficients. For n > 2 its nth coefficient is odd exactly
when one of n, n+1, n+2 and n+3 is a power of two.
-/

namespace Conjectures.SquareDiagonal
open PowerSeries
open scoped PowerSeries
noncomputable section

def Defines (a : ℚ⟦X⟧) : Prop := constantCoeff a=0 ∧ ∀ n : ℕ,1<n →
  coeff (n-1) ((1-a)^(n^2)*geom ((n^2:ℕ):ℚ))=0

def series (R : Type*) [CommRing R] : PowerSeries R := 1-unitSeries (canonical R)

theorem one_sub_series {R : Type*} [CommRing R] :
    1-series R=unitSeries (canonical R) := by unfold series; ring

theorem defines_series : Defines (series ℚ) := by
  constructor
  · simp [series,unitSeries_const]
  · intro n hn
    obtain ⟨j,rfl⟩ : ∃ j,n=j+2 := ⟨n-2,by omega⟩
    rw [one_sub_series,show j+2-1=j+1 by omega]
    change coeff (j+1) (unitSeries (canonical ℚ)^degree j*geom (degree j:ℚ))=0
    rw [← diagonal_mul,canonical_diagonal,mul_zero]

theorem original_unique {a : ℚ⟦X⟧} (h : Defines a) : a=series ℚ := by
  obtain ⟨az,raw⟩:=h
  obtain ⟨v,hv⟩:=X_dvd_iff.mpr (show constantCoeff (-a)=0 by simp [az])
  have eq : 1-a=unitSeries v := by unfold unitSeries; linear_combination hv
  have sol (j : ℕ) : diagonal (unitSeries v) j=0 := by
    have z:=raw (j+2) (by omega)
    rw [show j+2-1=j+1 by omega,eq] at z
    have e:=diagonal_mul (unitSeries v) j
    change coeff (j+1) (unitSeries v^degree j*geom (degree j:ℚ))=0 at z
    rw [z] at e
    exact (mul_eq_zero.mp e).resolve_left (by exact_mod_cast (show degree j≠0 by unfold degree; positivity))
  rw [canonical_unique sol] at eq
  unfold series
  linear_combination -eq

theorem series_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    map φ (series R)=series S := by rw [series,map_sub,map_one,unitSeries_map,canonical_map,series]

theorem odd_iff (n : ℕ) (hn : 2<n) :
    ((coeff n (series ℤ):ℤ):ZMod 2)=1 ↔ Block n := by
  have h:=congrArg (coeff n) (series_map (Int.castRingHom (ZMod 2)))
  rw [coeff_map,show series (ZMod 2)=1-target by unfold series; rw [target_eq],map_sub,coeff_one,if_neg (by omega : n≠0),zero_sub] at h
  change ((coeff n (series ℤ):ℤ):ZMod 2)= -coeff n target at h
  rw [h,← neg_one_mul,show (-1:ZMod 2)=1 by decide,one_mul]
  exact target_parity n hn

theorem hanna397902 : (∃! a : ℚ⟦X⟧, Defines a) ∧
    ∀ a : ℚ⟦X⟧, Defines a → ∃ f : ℤ⟦X⟧, a=map (Int.castRingHom ℚ) f ∧
    ∀ n : ℕ, 2<n → (((coeff n f:ℤ):ZMod 2)=1 ↔ Block n) := by
  refine ⟨⟨series ℚ,defines_series,fun _ => original_unique⟩,?_⟩
  intro a h
  exact ⟨series ℤ,(original_unique h).trans (series_map _).symm,odd_iff⟩

end
end Conjectures.SquareDiagonal

theorem OMA.solution : type_of% @OMA.S_oeis_a397902.main :=
  Conjectures.SquareDiagonal.hanna397902
