import OMAStatements.S_oeis_a259268
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic

/-! # Coefficientwise continuity of normalized substitution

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

/-! # Integral fixed point for the coupled reversion equations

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

theorem fixed_unique {k : ℕ} (hk : 0<k) {p q : Pair R} (hp : Normal p) (hq : Normal q)
    (fp : p=step k p) (fq : q=step k q) : p=q := by
  have h (n : ℕ) : Near n p q := by
    induction n with
    | zero => simp [Near,Close]
    | succ n ih => simpa only [← fp,← fq] using step_near hp hq ih hk
  apply Prod.ext <;> ext n
  · exact (close_iff ..).mp (h (n+1)).1 n (by omega)
  · exact (close_iff ..).mp (h (n+1)).2 n (by omega)

def transfer (φ : R →+* S) (p : Pair R) : Pair S := (map φ p.1,map φ p.2)

theorem transfer_normal (φ : R →+* S) {p : Pair R} (hp : Normal p) : Normal (transfer φ p) := by
  obtain ⟨h₁,h₂⟩ := hp
  simp only [transfer,Normal,Vanish,← coeff_zero_eq_constantCoeff_apply,coeff_map]
  simp only [coeff_zero_eq_constantCoeff_apply,h₁,h₂,map_zero,and_self]

theorem transfer_step (φ : R →+* S) {p : Pair R} (hp : Normal p) (k : ℕ) :
    transfer φ (step k p)=step k (transfer φ p) := by
  have h:=HasSubst.of_constantCoeff_zero' hp.1
  have comp (f : PS R) : map φ (subst p.1 f)=subst (map φ p.1) (map φ f) := map_subst (h:=φ) h f
  apply Prod.ext <;> simp [transfer,step,comp]

theorem transfer_canonical (φ : R →+* S) {k : ℕ} (hk : 0<k) :
    transfer φ (canonical R k)=canonical S k := by
  apply fixed_unique hk (transfer_normal _ (canonical_normal k)) (canonical_normal k) _ (canonical_fixed hk)
  exact (congrArg (transfer φ) (canonical_fixed hk)).trans (transfer_step φ (canonical_normal k) k)

end
end Conjectures.Reversion

/-! # Recovering the derivative and both substitution inverses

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

theorem eq_of_deriv {a b : PS ℚ} (hc : constantCoeff a=constantCoeff b)
    (hd : derivative ℚ a=derivative ℚ b) : a=b := by
  ext n
  cases n with
  | zero => simpa only [coeff_zero_eq_constantCoeff_apply] using hc
  | succ n =>
    have h:=congrArg (coeff n) hd
    simp only [coeff_derivative] at h
    exact mul_right_cancel₀ (by positivity : (n:ℚ)+1≠0) h

theorem original_fixed {k : ℕ} {p : Pair ℚ} (h : Defines k p) : p=step k p := by
  obtain ⟨a,b⟩ := p
  obtain ⟨⟨ha,hb⟩,hd,hinv,_⟩ := h
  have fa := (first_eq_iff ha).mp hinv
  change a=X+C ((k+1:ℕ):ℚ)*(subst a a*(subst a b)^k) at fa
  apply Prod.ext fa
  apply eq_of_deriv
  · simp [step,comp_constant ha,ha,hb]
  · have hs:=HasSubst.of_constantCoeff_zero' ha
    change derivative ℚ b=derivative ℚ (X^2-(a-X)^2+(subst a b)^(k+1))
    change derivative ℚ b=2*a at hd
    simp only [map_add,map_sub,derivative_pow,derivative_X,derivative_subst hs,hd,subst_mul hs,subst_two hs,
      Nat.add_sub_cancel,Nat.reduceSubDiff,Nat.cast_ofNat,pow_one,mul_one]
    rw [show (C ((k+1:ℕ):ℚ):PS ℚ)=((k+1:ℕ):PS ℚ) by simp] at fa
    linear_combination 2*(derivative ℚ a)*fa

theorem integer_origin {k : ℕ} (hk : 0<k) {p : Pair ℚ} (h : Defines k p) :
    p=transfer (Int.castRingHom ℚ) (canonical ℤ k) := by
  rw [transfer_canonical _ hk]
  exact fixed_unique hk h.1 (canonical_normal _) (original_fixed h) (canonical_fixed hk)

end
end Conjectures.Reversion

/-! # Sparse exponents of the defining generating series -/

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
theorem supported_sub {m : ℕ} {c : ZMod m} {a b : PS R} (ha : Supported m c a) (hb : Supported m c b) :
    Supported m c (a-b) := by intro n h; simp [ha n h,hb n h]
theorem supported_scale {m : ℕ} {c : ZMod m} {a : PS R} (r : R) (h : Supported m c a) :
    Supported m c (C r*a) := by intro n hn; rw [coeff_C_mul,h _ hn,mul_zero]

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

theorem supported_comp {m : ℕ} {c : ZMod m} {a f : PS R} (ha : Vanish a)
    (h : Supported m 1 a) (g : Supported m c f) : Supported m c (subst a f) := by
  intro n hn
  rw [coeff_comp _ _ ha]
  apply sum_eq_zero
  intro j _
  by_cases hc : (j:ZMod m)=c
  · have hp : (n:ZMod m)≠1*j := by simpa [hc] using hn
    rw [supported_pow h j n hp,mul_zero]
  · rw [g j hc,zero_mul]

theorem canonical_support (k : ℕ) :
    Supported (2*k) 1 (canonical R k).1 ∧ Supported (2*k) 2 (canonical R k).2 := by
  let m:=2*k
  have factor : (2:ZMod m)*(k:ZMod m)=0 := by
    change (2:ZMod (2*k))*(k:ZMod (2*k))=0
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using ZMod.natCast_self (2*k)
  have h (n : ℕ) : Supported m 1 (approximant R k n).1 ∧ Supported m 2 (approximant R k n).2 := by
    induction n with
    | zero => exact ⟨supported_zero _ _,supported_zero _ _⟩
    | succ n h =>
      obtain ⟨ha,hb⟩ := h
      have hz:=(approx_normal (R:=R) k n).1
      have ca:=supported_comp hz ha ha
      have cb:=supported_comp hz ha hb
      constructor
      · apply supported_add (supported_X _)
        apply supported_scale
        simpa only [factor,add_zero] using supported_mul ca (supported_pow cb k)
      · apply supported_add
        · apply supported_sub
          · simpa using supported_pow (supported_X (R:=R) m) 2
          · simpa using supported_pow (supported_sub ha (supported_X m)) 2
        · simpa only [Nat.cast_add,Nat.cast_one,mul_add,mul_one,factor,zero_add] using supported_pow cb (k+1)
  constructor
  · intro n hn; simp only [canonical,coeff_mk]; exact (h (n+1)).1 n hn
  · intro n hn; simp only [canonical,coeff_mk]; exact (h (n+1)).2 n hn

end
end Conjectures.Reversion

/-! # Divisibility in the binary and ternary reversion equations

The defining pair over the rationals comes from the canonical integral
pair. Differentiating its second component relates each coefficient of
the first series to the corresponding integer coefficient of the second.
-/

namespace Conjectures.Reversion
open PowerSeries
open scoped PowerSeries
noncomputable section

theorem unique_rational (k : ℕ) (hk : 0<k) : ∃! p : Pair ℚ, Defines k p := by
  exact ⟨canonical ℚ k,canonical_defines hk,fun p h => (integer_origin hk h).trans (transfer_canonical _ hk)⟩

theorem even_derivative (k : ℕ) (hk : 0<k) (j : ℕ) :
    coeff (2*j+1) (canonical ℤ k).1=((j:ℤ)+1)*coeff (2*j+2) (canonical ℤ k).2 := by
  have e:=congrArg (coeff (2*j+1)) (derivative_fixed hk (canonical_normal (R:=ℤ) k) (canonical_fixed hk))
  change coeff (2*j+1) (derivative ℤ (canonical ℤ k).2)=coeff (2*j+1) (2*(canonical ℤ k).1) at e
  rw [coeff_derivative,show (2:PS ℤ)=C (2:ℤ) by simp,coeff_C_mul] at e
  push_cast at e
  linarith

theorem divisibility_binary (n : ℕ) (hn : 0<n) :
    coeff (2*n-1) (canonical ℤ 1).1=(n:ℤ)*coeff (2*n) (canonical ℤ 1).2 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simpa only [Nat.mul_succ,Nat.add_sub_cancel,Nat.cast_succ,show 2*j+2-1=2*j+1 by omega] using
    even_derivative 1 (by decide) j

theorem divisibility_ternary (n : ℕ) (hn : 0<n) :
    coeff (4*n-3) (canonical ℤ 2).1=((2:ℤ)*n-1)*coeff (4*n-2) (canonical ℤ 2).2 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have e:=even_derivative 2 (by decide) (2*j)
  rw [show 4*(j+1)-3=2*(2*j)+1 by omega,show 4*(j+1)-2=2*(2*j)+2 by omega]
  push_cast at e ⊢
  linear_combination e

end
end Conjectures.Reversion

/-! # Divisibility by 2n−1 in Hanna’s ternary reversion series

Proves integrality of the rational coefficients and Hanna's exact divisibility
at every positive index.
-/

namespace Conjectures.Reversion
open PowerSeries
open scoped PowerSeries Classical
noncomputable section

theorem hanna259268 : (∃! p : Pair ℚ, Defines 2 p) ∧
    ∀ p : Pair ℚ, Defines 2 p → ∃ a b : ℤ⟦X⟧,
      p.1=map (Int.castRingHom ℚ) a ∧ p.2=map (Int.castRingHom ℚ) b ∧
      (∀ n : ℕ,(n:ZMod 4)≠1 → coeff n a=0) ∧
      (∀ n : ℕ,(n:ZMod 4)≠2 → coeff n b=0) ∧
      ∀ n : ℕ, 0<n → coeff (4*n-3) a=((2:ℤ)*n-1)*coeff (4*n-2) b := by
  refine ⟨unique_rational 2 (by decide),?_⟩
  intro p hp
  have h:=integer_origin (by decide : 0<2) hp
  let g := canonical ℤ 2
  refine ⟨g.1,g.2,congrArg Prod.fst h,congrArg Prod.snd h,(canonical_support 2).1,(canonical_support 2).2,?_⟩
  exact divisibility_ternary

end
end Conjectures.Reversion

theorem OMA.solution : type_of% @OMA.S_oeis_a259268.main := Conjectures.Reversion.hanna259268
