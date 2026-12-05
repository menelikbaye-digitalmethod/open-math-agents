import OMAStatements.S_oeis_a212425
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic

/-!
 Fixed points of coefficientwise contracting maps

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

/-!  Coefficientwise continuity of normalized substitution

Agreement in degrees below n is divisibility of the difference by xⁿ.
Composition preserves this agreement when the inner series have
constant term zero. Multiplying two such series improves the agreement
by one degree when both factors vary.
-/

namespace Conjectures.Reversion
open PowerSeries Finset
open scoped PowerSeries
noncomputable section
variable {R : Type*} [CommRing R]
abbrev PS (R : Type*) [CommRing R] := PowerSeries R
abbrev Vanish (a : PS R) := constantCoeff a=0
abbrev Close (n : ℕ) (a b : PS R) := X^n ∣ a-b

theorem close_iff (n : ℕ) (a b : PS R) :
    Close n a b ↔ ∀ i<n,coeff i a=coeff i b := by simp only [Close,X_pow_dvd_iff,map_sub,sub_eq_zero]

theorem close_refl (n : ℕ) (a : PS R) : Close n a a := by simp [Close]
theorem close_add {n : ℕ} {a b f g : PS R} (h : Close n a b) (k : Close n f g) :
    Close n (a+f) (b+g) := by
  convert dvd_add h k using 1 <;> ring
theorem close_sub {n : ℕ} {a b f g : PS R} (h : Close n a b) (k : Close n f g) :
    Close n (a-f) (b-g) := by
  change X^n ∣ (a-f)-(b-g)
  rw [show (a-f)-(b-g)=(a-b)-(f-g) by ring]
  exact dvd_sub h k
theorem close_const_mul {n : ℕ} (c : PS R) {a b : PS R} (h : Close n a b) :
    Close n (c*a) (c*b) := by simpa only [Close,← mul_sub] using dvd_mul_of_dvd_right h c

theorem close_prod {n : ℕ} {a b f g : PS R} (h : Close n a b) (k : Close n f g)
    (ha : Vanish a) (hg : Vanish g) : Close (n+1) (a*f) (b*g) := by
  have p := mul_dvd_mul (X_dvd_iff.mpr ha) k
  have q := mul_dvd_mul h (X_dvd_iff.mpr hg)
  rw [← pow_succ'] at p
  rw [← pow_succ] at q
  convert dvd_add p q using 1 <;> ring

theorem close_pow {n : ℕ} {a b : PS R} (h : Close n a b) (k : ℕ) : Close n (a^k) (b^k) :=
  h.trans (sub_dvd_pow_sub_pow a b k)

theorem vanish_pow {a : PS R} (h : Vanish a) {k : ℕ} (hk : 0<k) : Vanish (a^k) := by
  simp only [Vanish,map_pow,h,zero_pow hk.ne']

theorem close_pow_succ {n : ℕ} {a b : PS R} (h : Close n a b) (ha : Vanish a) (hb : Vanish b)
    (j : ℕ) (hj : 0<j) : Close (n+1) (a^(j+1)) (b^(j+1)) := by
  rw [pow_succ,pow_succ]
  exact close_prod (close_pow h j) h (vanish_pow ha hj) hb

theorem coeff_comp (a f : PS R) (ha : Vanish a) (n : ℕ) :
    coeff n (subst a f)=∑ j∈range (n+1),coeff j f*coeff n (a^j) := by
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' ha)]
  have hb : Function.support (fun j => coeff j f • coeff n (a^j)) ⊆ (range (n+1) : Set ℕ) := by
    intro j hj
    by_contra h
    have lt : n<j := by change j∉range (n+1) at h; simp only [mem_range] at h; omega
    apply hj
    obtain ⟨p,ep⟩ := X_dvd_iff.mpr ha
    change coeff j f • coeff n (a^j)=0
    rw [ep,mul_pow,coeff_X_pow_mul',if_neg (by omega)]
    exact smul_zero _
  rw [finsum_eq_sum_of_support_subset _ hb]
  simp only [smul_eq_mul]

theorem comp_constant {a : PS R} (ha : Vanish a) (f : PS R) :
    constantCoeff (subst a f)=constantCoeff f := by
  rw [← coeff_zero_eq_constantCoeff_apply,coeff_comp _ _ ha]
  simp [coeff_zero_eq_constantCoeff_apply]

theorem close_comp {n : ℕ} {a b f g : PS R} (ha : Vanish a) (hb : Vanish b)
    (ab : Close n a b) (fg : Close n f g) : Close n (subst a f) (subst b g) := by
  apply (close_iff ..).mpr
  intro k hk
  rw [coeff_comp _ _ ha,coeff_comp _ _ hb]
  apply sum_congr rfl
  intro j hj
  rw [(close_iff ..).mp fg j (by simp only [mem_range] at hj; omega),
    (close_iff ..).mp (close_pow ab j) k hk]

end
end Conjectures.Reversion

/-!  Integral fixed point for the coupled reversion equations

Integrating the inverse relation replaces a division by each coefficient
index with a polynomial identity. The two resulting equations contract
simultaneously over any commutative coefficient ring.
-/

namespace Conjectures.Reversion
open PowerSeries
open scoped PowerSeries
noncomputable section
variable {R S : Type*} [CommRing R] [CommRing S]
abbrev Pair (R : Type*) [CommRing R] := PS R × PS R
def Normal (p : Pair R) := Vanish p.1 ∧ Vanish p.2
def Near (n : ℕ) (p q : Pair R) := Close n p.1 q.1 ∧ Close n p.2 q.2

def step (k : ℕ) (p : Pair R) : Pair R :=
  let aa := subst p.1 p.1
  let ba := subst p.1 p.2
  (X+C ((k+1:ℕ):R)*(aa*ba^k), X^2-(p.1-X)^2+ba^(k+1))

theorem step_normal {p : Pair R} (h : Normal p) (k : ℕ) : Normal (step k p) := by
  obtain ⟨ha,hb⟩ := h
  simp [Normal,Vanish,step,comp_constant ha,ha,hb]

theorem step_near {p q : Pair R} (hp : Normal p) (hq : Normal q) {n : ℕ}
    (a : Near n p q) {k : ℕ} (hk : 0<k) : Near (n+1) (step k p) (step k q) := by
  obtain ⟨pa,pb⟩ := hp
  obtain ⟨qa,qb⟩ := hq
  obtain ⟨h₁,h₂⟩ := a
  have aa:=close_comp pa qa h₁ h₁
  have ba:=close_comp pa qa h₁ h₂
  have ca : Vanish (subst p.1 p.1) := (comp_constant pa _).trans pa
  have cb : Vanish (subst p.1 p.2) := (comp_constant pa _).trans pb
  have db : Vanish (subst q.1 q.2) := (comp_constant qa _).trans qb
  constructor
  · exact close_add (close_refl _ _) (close_const_mul _ (close_prod aa (close_pow ba k) ca (vanish_pow db hk)))
  · have sp : Vanish (p.1-X) := by simp [Vanish,pa]
    have sq : Vanish (q.1-X) := by simp [Vanish,qa]
    exact close_add (close_sub (close_refl _ _) (close_pow_succ (close_sub h₁ (close_refl _ _)) sp sq 1 (by decide)))
      (close_pow_succ ba cb db k hk)

def approximant (R : Type*) [CommRing R] (k : ℕ) : ℕ → Pair R
  | 0 => (0,0)
  | n+1 => step k (approximant R k n)

theorem approx_normal (k n : ℕ) : Normal (approximant R k n) := by
  induction n with
  | zero => simp [approximant,Normal,Vanish]
  | succ n ih => exact step_normal ih k

theorem consecutive {k : ℕ} (hk : 0<k) (n : ℕ) : Near n (approximant R k n) (approximant R k (n+1)) := by
  induction n with
  | zero => simp [Near,Close]
  | succ n ih => exact step_near (approx_normal ..) (approx_normal ..) ih hk

def canonical (R : Type*) [CommRing R] (k : ℕ) : Pair R :=
  (mk fun n => coeff n (approximant R k (n+1)).1,mk fun n => coeff n (approximant R k (n+1)).2)

theorem canonical_normal (k : ℕ) : Normal (canonical R k) := by
  have h:=approx_normal (R:=R) k 1
  simpa only [Normal,Vanish,canonical,← coeff_zero_eq_constantCoeff_apply,coeff_mk] using h

theorem approx_close {k : ℕ} (hk : 0<k) (n : ℕ) : Near n (approximant R k n) (canonical R k) := by
  constructor <;> apply (close_iff ..).mpr <;> intro i hi
  · simp only [canonical,coeff_mk]
    induction n,hi using Nat.le_induction with
    | base => rfl
    | succ n hn ih => exact (((close_iff ..).mp (consecutive hk n).1) i (by omega)).symm.trans ih
  · simp only [canonical,coeff_mk]
    induction n,hi using Nat.le_induction with
    | base => rfl
    | succ n hn ih => exact (((close_iff ..).mp (consecutive hk n).2) i (by omega)).symm.trans ih

theorem canonical_fixed {k : ℕ} (hk : 0<k) : canonical R k=step k (canonical R k) := by
  apply Prod.ext <;> ext n
  · simp only [canonical,coeff_mk]
    exact (close_iff ..).mp (step_near (approx_normal k n) (canonical_normal k) (approx_close hk n) hk).1 n (by omega)
  · simp only [canonical,coeff_mk]
    exact (close_iff ..).mp (step_near (approx_normal k n) (canonical_normal k) (approx_close hk n) hk).2 n (by omega)

end
end Conjectures.Reversion

/-!  Sparse exponents of the defining generating series -/

namespace Conjectures.Reversion
open PowerSeries Finset
open scoped PowerSeries
noncomputable section
variable {R : Type*} [CommRing R]

def Supported (m : ℕ) (c : ZMod m) (f : PS R) : Prop :=
  ∀ n : ℕ,(n:ZMod m)≠c → coeff n f=0

theorem supported_zero (m : ℕ) (c : ZMod m) : Supported m c (0:PS R) := by intro n _; simp
theorem supported_X (m : ℕ) : Supported m 1 (X:PS R) := by
  intro n h; rw [coeff_X,if_neg (by rintro rfl; exact h (by simp))]
theorem supported_one (m : ℕ) : Supported m 0 (1:PS R) := by
  intro n h; rw [coeff_one,if_neg (by rintro rfl; exact h (by simp))]
theorem supported_add {m : ℕ} {c : ZMod m} {a b : PS R} (ha : Supported m c a) (hb : Supported m c b) :
    Supported m c (a+b) := by intro n h; simp [ha n h,hb n h]
theorem supported_mul {m : ℕ} {c d : ZMod m} {a b : PS R} (h : Supported m c a) (g : Supported m d b) :
    Supported m (c+d) (a*b) := by
  intro n hn
  rw [coeff_mul]
  apply sum_eq_zero
  rintro ⟨i,j⟩ hij
  have e : i+j=n := mem_antidiagonal.mp hij
  by_cases h₀ : (i:ZMod m)=c
  · have h₁ : (j:ZMod m)≠d := fun k => hn (by rw [← e,Nat.cast_add,h₀,k])
    simp [g j h₁]
  · simp [h i h₀]

theorem supported_pow {m : ℕ} {c : ZMod m} {a : PS R} (h : Supported m c a) (k : ℕ) :
    Supported m (c*k) (a^k) := by
  induction k with
  | zero => simpa using (supported_one (R:=R) m)
  | succ k ih => simpa only [pow_succ,Nat.cast_succ,mul_add,mul_one] using supported_mul ih h

end
end Conjectures.Reversion

/-!  Recovering the derivative and both substitution inverses

The integrated equation is the formal identity
B = 2xA − A² + B(A)ᵖ. Differentiation forces B′ = 2A, since the error
is its own substitution times a factor of positive order. Conversely,
over the rationals equal derivatives and constant terms recover this
identity from the original equations.
-/

namespace Conjectures.Reversion
open PowerSeries
open scoped PowerSeries
noncomputable section
variable {R : Type*} [CommRing R]

def argument (k : ℕ) (a b : PS R) : PS R := X-C ((k+1:ℕ):R)*(a*b^k)

def Defines (k : ℕ) (p : Pair R) : Prop :=
  Normal p ∧ derivative R p.2=2*p.1 ∧
    subst p.1 (argument k p.1 p.2)=X ∧ subst (argument k p.1 p.2) p.1=X

theorem first_eq_iff {k : ℕ} {a b : PS R} (ha : Vanish a) :
    subst a (argument k a b)=X ↔ a=(step k (a,b)).1 := by
  have h := HasSubst.of_constantCoeff_zero' ha
  simp only [argument,step,subst_sub h,subst_mul h,subst_X h,subst_pow h,subst_C]
  change a-C ((k+1:ℕ):R)*(subst a a*subst a b^k)=X ↔ _
  constructor <;> intro e <;> linear_combination e

theorem reverse_inverse {a u : PS R} (ha : Vanish a) (h₁ : coeff 1 a=1) (e : subst a u=X) :
    subst u a=X := by
  have unit : IsUnit (coeff 1 a) := h₁ ▸ isUnit_one
  let v := a.substInvOfIsUnit unit
  have hvs : HasSubst v := HasSubst.substInvOfIsUnit ..
  have hl : subst v a=X := subst_substInvOfIsUnit_right _ ha _
  have eq := congrArg (subst v) e
  rw [subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' ha) hvs,hl,X_subst,subst_X hvs] at eq
  rw [eq,hl]

theorem linear_coeff {k : ℕ} (hk : 0<k) {p : Pair R} (hn : Normal p) (f : p=step k p) :
    coeff 1 p.1=1 := by
  have e:=congrArg Prod.fst f
  change p.1=X+C ((k+1:ℕ):R)*(subst p.1 p.1*(subst p.1 p.2)^k) at e
  have ha := (comp_constant hn.1 p.1).trans hn.1
  have hb := vanish_pow ((comp_constant hn.1 p.2).trans hn.2) hk
  rw [e,map_add,coeff_C_mul,coeff_one_mul,ha,hb]
  simp

theorem error_zero {a w e : PS R} (ha : Vanish a) (hw : Vanish w)
    (eq : e=w*subst a e) : e=0 := by
  have small (n : ℕ) : Close n e 0 := by
    induction n with
    | zero => simp [Close]
    | succ n ih =>
      have sub := close_comp ha ha (close_refl n a) ih
      have zs : subst a (0:PS R)=0 := by
        rw [← coe_substAlgHom (R:=R) (HasSubst.of_constantCoeff_zero' ha)]
        exact map_zero _
      rw [zs] at sub
      have p := close_prod (close_refl n w) sub hw (by simp [Vanish] : Vanish (0:PS R))
      simpa only [mul_zero,← eq] using p
  ext n
  exact (close_iff ..).mp (small (n+1)) n (by omega)

private theorem subst_two {a : PS R} (h : HasSubst a) : subst a (2:PS R)=2 :=
  by
    rw [← coe_substAlgHom (R:=R) h]
    exact map_ofNat _ 2

theorem derivative_fixed {k : ℕ} (hk : 0<k) {p : Pair R} (hn : Normal p) (f : p=step k p) :
    derivative R p.2=2*p.1 := by
  obtain ⟨a,b⟩ := p
  obtain ⟨ha,hb⟩ := hn
  have fa:=congrArg Prod.fst f
  have fb:=congrArg Prod.snd f
  change a=X+C ((k+1:ℕ):R)*(subst a a*(subst a b)^k) at fa
  change b=X^2-(a-X)^2+(subst a b)^(k+1) at fb
  have h := HasSubst.of_constantCoeff_zero' ha
  have der := congrArg (derivative R) fb
  simp only [map_add,map_sub,derivative_pow,derivative_X,derivative_subst h,Nat.add_sub_cancel,
    Nat.reduceSubDiff,Nat.cast_ofNat,pow_one,mul_one] at der
  rw [show (C ((k+1:ℕ):R):PS R)=((k+1:ℕ):PS R) by simp] at fa
  apply sub_eq_zero.mp
  apply error_zero ha (w:=((k+1:ℕ):PS R)*(subst a b)^k*derivative R a)
  · simp only [Vanish,map_mul,map_pow,comp_constant ha,hb,zero_pow hk.ne',mul_zero,zero_mul]
  · rw [subst_sub h,subst_mul h,subst_two h]
    linear_combination der - 2*(derivative R a)*fa

theorem canonical_defines {k : ℕ} (hk : 0<k) : Defines k (canonical R k) := by
  let p := canonical R k
  have hn : Normal p := canonical_normal _
  have f : p=step k p := canonical_fixed hk
  have harg := (first_eq_iff hn.1).mpr (congrArg Prod.fst f)
  exact ⟨hn,derivative_fixed hk hn f,harg,reverse_inverse hn.1 (linear_coeff hk hn f) harg⟩

end
end Conjectures.Reversion

/-!  The self-composition equation A = (X + A(A))^b

For b≥2 taking the b-th power gains one order of coefficient
agreement, giving a unique fixed point with zero constant term.
-/

namespace Conjectures.SelfComposition
open PowerSeries Reversion
open scoped PowerSeries
noncomputable section
variable {R S : Type*} [CommRing R] [CommRing S]

def strip (f : PS R) := f-C (constantCoeff f)
theorem strip_zero (f : PS R) : Vanish (strip f) := by simp [strip,Vanish]
theorem strip_eq {f : PS R} (h : Vanish f) : strip f=f := by simp [strip,h]

theorem strip_close {n : ℕ} {f g : PS R} (h : Close n f g) : Close n (strip f) (strip g) := by
  apply (close_iff ..).mpr
  intro j hj
  have a:=(close_iff ..).mp h j hj
  have b:=(close_iff ..).mp h 0 (by omega)
  rw [coeff_zero_eq_constantCoeff_apply,coeff_zero_eq_constantCoeff_apply] at b
  simp [strip,a,b]

def inner (f : PS R) := X+subst f f
def step (b : ℕ) (f : PS R) := (inner (strip f))^b
def Defines (b : ℕ) (f : PS R) := Vanish f ∧ f=(inner f)^b

theorem inner_zero {f : PS R} (hf : Vanish f) : Vanish (inner f) := by
  simp [inner,Vanish,comp_constant hf,hf]

theorem contraction {b : ℕ} (hb : 2≤b) : SeriesFixedPoint.Contracting (step (R:=R) b) := by
  intro n f g h
  have eq:=strip_close h
  have a:=close_comp (strip_zero f) (strip_zero g) eq eq
  have c:=close_add (close_refl n (X:PS R)) a
  obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : b≠0)
  exact close_pow_succ c (inner_zero (strip_zero f)) (inner_zero (strip_zero g)) j (by omega)

def canonical (R : Type*) [CommRing R] (b : ℕ) : PS R := SeriesFixedPoint.limit (step b)

theorem canonical_defines {b : ℕ} (hb : 2≤b) : Defines b (canonical R b) := by
  have e:=SeriesFixedPoint.fixed (contraction (R:=R) hb)
  change canonical R b=step b (canonical R b) at e
  have h : Vanish (canonical R b) := e ▸ vanish_pow (inner_zero (strip_zero _)) (by omega : 0<b)
  exact ⟨h,by simpa [step,strip_eq h] using e⟩

theorem canonical_unique {b : ℕ} (hb : 2≤b) {f : PS R} (hf : Defines b f) : f=canonical R b := by
  apply SeriesFixedPoint.unique (contraction hb)
  simpa [step,strip_eq hf.1] using hf.2

theorem map_defines (φ : R →+* S) {b : ℕ} {f : PS R} (hf : Defines b f) : Defines b (map φ f) := by
  refine ⟨by rw [Vanish,← coeff_zero_eq_constantCoeff_apply,coeff_map,coeff_zero_eq_constantCoeff_apply,hf.1,map_zero],?_⟩
  have eq:=congrArg (map φ) hf.2
  have comp : map φ (subst f f)=subst (map φ f) (map φ f) := map_subst (h:=φ) (HasSubst.of_constantCoeff_zero' hf.1) f
  simpa only [inner,map_pow,map_add,map_X,comp] using eq

theorem dilation_support {m : ℕ} {c d : ZMod m} {a f : PS R} (ha : Vanish a)
    (sa : Supported m c a) (sf : Supported m d f) : Supported m (c*d) (subst a f) := by
  intro n hn
  rw [coeff_comp _ _ ha]
  apply Finset.sum_eq_zero
  intro j _
  by_cases e : (j:ZMod m)=d
  · rw [(supported_pow sa j) n (by simpa [e] using hn),mul_zero]
  · rw [sf j e,zero_mul]

theorem support_canonical {b : ℕ} (hb : 2≤b) :
    Supported (b*b-1) (b:ZMod (b*b-1)) (canonical R b) := by
  let m:=b*b-1
  have mod : (b:ZMod m)*b=1 := by
    have z:=ZMod.natCast_self m
    have h : b*b=m+1 := by dsimp [m]; have := Nat.mul_self_le_mul_self hb; omega
    simpa only [← Nat.cast_mul,h,Nat.cast_add,z,Nat.cast_one,zero_add]
  have hstep (f : PS R) (hf : Supported m (b:ZMod m) f) (vz : Vanish f) :
      Supported m (b:ZMod m) (step b f) := by
    have s:=dilation_support vz hf hf
    rw [mod] at s
    simpa [step,strip_eq vz,inner] using supported_pow (supported_add (supported_X m) s) b
  have h (n : ℕ) : Supported m (b:ZMod m) (SeriesFixedPoint.approximant (step b) n : PS R) ∧
      Vanish (SeriesFixedPoint.approximant (step b) n : PS R) := by
    induction n with
    | zero => exact ⟨supported_zero m (b:ZMod m),by simp [SeriesFixedPoint.approximant,Vanish]⟩
    | succ n ih => exact ⟨hstep _ ih.1 ih.2,vanish_pow (inner_zero (strip_zero _)) (by omega : 0<b)⟩
  intro n hn
  simpa only [canonical,SeriesFixedPoint.limit,coeff_mk] using (h (n+1)).1 n hn

end
end Conjectures.SelfComposition

/-!  An integral primitive of the self-composition fixed point

Put B = X + A(A), so A = B^b. Integration by parts gives
H = B^(b+1) − (b+1) A A(A) + H(A), with H' = (b+1) A.
The first identity constructs H without coefficient denominators. The
formal chain rule then proves the derivative identity over the integers.
-/

namespace Conjectures.SelfComposition
open PowerSeries Reversion
open scoped PowerSeries
noncomputable section
variable {R : Type*} [CommRing R]

def force (b : ℕ) (a : PS R) : PS R := (inner a)^(b+1)-C ((b+1:ℕ):R)*a*subst a a

def primStep (b : ℕ) (a f : PS R) : PS R := force b a + subst a (strip f)

theorem prim_close {b : ℕ} (hb : 2≤b) {a : PS R} (ha : Defines b a) :
    SeriesFixedPoint.Contracting (primStep b a) := by
  have hs:=HasSubst.of_constantCoeff_zero' ha.1
  have ax : X^2∣a := by
    obtain ⟨p,ep⟩:=X_dvd_iff.mpr (inner_zero ha.1)
    rw [ha.2,ep,mul_pow]
    exact (pow_dvd_pow X hb).trans (dvd_mul_right ..)
  intro n f g hg
  apply close_add (close_refl _ _)
  cases n with
  | zero =>
    apply (close_iff ..).mpr
    intro i hi
    have hz : i=0:=by omega
    simp only [hz,coeff_zero_eq_constantCoeff_apply,comp_constant ha.1,strip_zero]
  | succ n =>
    obtain ⟨v,hv⟩:=strip_close hg
    change X^(n+1+1)∣subst a (strip f)-subst a (strip g)
    rw [← subst_sub hs,hv,subst_mul hs,subst_pow hs,subst_X hs]
    have hd : (X^2)^(n+1)∣a^(n+1) := pow_dvd_pow_of_dvd ax _
    rw [← pow_mul] at hd
    exact (pow_dvd_pow X (by omega : n+1+1≤2*(n+1))).trans (hd.trans (dvd_mul_right ..))

theorem force_zero {b : ℕ} {a : PS R} (ha : Vanish a) : Vanish (force b a) := by
  simp [force,Vanish,inner_zero ha,ha]

theorem primitive_exists {b : ℕ} (hb : 2≤b) {a : PS R} (ha : Defines b a) :
    ∃ h : PS R, Vanish h ∧ h=force b a+subst a h := by
  let h:=SeriesFixedPoint.limit (primStep b a)
  have e : h=primStep b a h := SeriesFixedPoint.fixed (prim_close hb ha)
  have vh : Vanish h := by
    have hc:=congrArg constantCoeff e
    simpa only [primStep,map_add,force_zero ha.1,comp_constant ha.1,strip_zero,add_zero] using hc
  exact ⟨h,vh,by simpa only [primStep,strip_eq vh] using e⟩

theorem derivative_primitive {b : ℕ} (hb : 2≤b) {a h : PS R} (ha : Defines b a)
    (eq : h=force b a+subst a h) : derivative R h=C ((b+1:ℕ):R)*a := by
  have hs:=HasSubst.of_constantCoeff_zero' ha.1
  have innerD : derivative R (inner a)=1+subst a (derivative R a)*derivative R a := by
    rw [inner,map_add,derivative_X,derivative_subst hs]
  have d:=congrArg (derivative R) eq
  simp only [force,map_add,map_sub,derivative_pow,derivative_subst hs,Derivation.leibniz,smul_eq_mul,
    derivative_C,mul_zero,add_zero,Nat.add_sub_cancel,innerD] at d
  rw [← ha.2] at d
  have c : C ((b+1:ℕ):R)=((b+1:ℕ):PS R) := by simp
  rw [c] at d ⊢
  apply sub_eq_zero.mp
  apply error_zero ha.1 (w:=derivative R a)
  · rw [ha.2,derivative_pow]
    simp only [Vanish,map_mul,map_pow,inner_zero ha.1,zero_pow (by omega : b-1≠0),mul_zero,zero_mul]
  · rw [subst_sub hs,subst_mul hs,← c,subst_C,c]
    simp only [show (MvPowerSeries.C ((b+1:ℕ):R) : PS R)=((b+1:ℕ):PS R) from c]
    linear_combination d

theorem coeff_ratio {b : ℕ} (hb : 2≤b) {a : PS ℤ} (ha : Defines b a) (j : ℕ) :
    (((b-1)*j+1:ℕ):ℤ) ∣ coeff ((b*b-1)*j+b) a := by
  obtain ⟨h,_,eq⟩:=primitive_exists hb ha
  let n:=(b*b-1)*j+b
  have d:=congrArg (coeff n) (derivative_primitive hb ha eq)
  rw [coeff_derivative,coeff_C_mul] at d
  have e : n+1=(b+1)*((b-1)*j+1) := by
    obtain ⟨s,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : b≠0)
    dsimp [n]
    rw [show (s+1)*(s+1)=s*s+2*s+1 by ring,Nat.add_sub_cancel]
    ring
  have val : (n:ℤ)+1=((b+1:ℕ):ℤ)*(((b-1)*j+1:ℕ):ℤ) := by exact_mod_cast e
  refine ⟨coeff (n+1) h,?_⟩
  change coeff n a=_
  apply mul_left_cancel₀ (show ((b+1:ℕ):ℤ)≠0 by positivity)
  rw [← d,val];ring

end
end Conjectures.SelfComposition

/-!  Integral solutions and quotients of Hanna's self-composition equation

The exponent b + (b²−1)j has successor (b+1)((b−1)j+1).
The integral primitive therefore supplies the proposed quotient at
every index.
-/

namespace Conjectures.SelfComposition
open PowerSeries Reversion
open scoped PowerSeries

def degree (b j : ℕ) := (b*b-1)*j+b
def divisor (b j : ℕ) := (b-1)*j+1

def Conclusion (b : ℕ) : Prop :=
  (∃! a : PS ℚ,Defines b a) ∧
  ∀ a : PS ℚ,Defines b a → ∃ z : PS ℤ,map (Int.castRingHom ℚ) z=a ∧
    (∀ n : ℕ,(n:ZMod (b*b-1))≠b → coeff n z=0) ∧
    ∀ j : ℕ,(divisor b j:ℤ)∣coeff (degree b j) z

theorem all_powers {b : ℕ} (hb : 2≤b) : Conclusion b := by
  refine ⟨⟨canonical ℚ b,canonical_defines hb,fun _ h => canonical_unique hb h⟩,?_⟩
  intro a ha
  let z:=canonical ℤ b
  have hz : Defines b z:=canonical_defines hb
  exact ⟨z,(canonical_unique hb (map_defines (Int.castRingHom ℚ) hz)).trans (canonical_unique hb ha).symm,
    support_canonical hb,fun j => coeff_ratio hb hz j⟩

end Conjectures.SelfComposition

/-!  The (2n−1)-divisibility of A212425 -/

namespace Conjectures.SelfComposition
open PowerSeries Reversion

theorem cubic : (∃! a : PS ℚ,Defines 3 a) ∧
    ∀ a : PS ℚ,Defines 3 a → ∀ j : ℕ,∃ z : ℤ, coeff (8*j+3) a=((2*j+1:ℕ):ℚ)*z := by
  refine ⟨(all_powers (by decide : 2≤3)).1,?_⟩
  intro a ha j
  obtain ⟨s,hs,_,h⟩:=(all_powers (by decide : 2≤3)).2 a ha
  obtain ⟨z,hz⟩:=h j
  refine ⟨z,?_⟩
  rw [← hs,coeff_map]
  norm_num [degree,divisor] at hz
  simp only [Int.coe_castRingHom]
  exact_mod_cast hz

end Conjectures.SelfComposition

open Conjectures.SelfComposition in
theorem OMA.solution : type_of% @OMA.S_oeis_a212425.main := ⟨cubic,fun _ hb => all_powers hb⟩
