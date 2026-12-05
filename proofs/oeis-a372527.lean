import OMAStatements.S_oeis_a372527
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Tactic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Expand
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

/-! # Fixed points of Hanna's squared-substitution equation

After A=xU, the normalized equation becomes
U(x) U(x²U(x)²)(1−2xU(x)) = 1. Updating U by its residual improves
agreement by one power of x. The outer substitution samples the old
coefficients only in degrees at least twice their index.
-/

namespace Conjectures.SquaredSubstitution
open PowerSeries Finset Reversion
open scoped PowerSeries
noncomputable section
variable {R : Type*} [CommRing R]
abbrev S (R : Type*) [CommRing R] := R⟦X⟧
def normal (u : S R) := 1+u-C (constantCoeff u)
def inner (u : S R) := (X:S R)^2*u^2
def factor (u : S R) := subst (inner u) u*(1-2*X*u)
def update (u : S R) := normal u+1-normal u*factor (normal u)

theorem norm_one (u : S R) : constantCoeff (normal u)=1 := by simp [normal]
theorem norm_of_one {u : S R} (h : constantCoeff u=1) : normal u=u := by simp [normal,h]
theorem inner_zero (u : S R) : Vanish (inner u) := by simp [Vanish,inner]
theorem factor_one {u : S R} (h : constantCoeff u=1) : constantCoeff (factor u)=1 := by
  simp [factor,comp_constant (inner_zero u),h]
theorem update_one (u : S R) : constantCoeff (update u)=1 := by
  simp [update,factor_one (norm_one u),norm_one]

theorem normal_close {n : ℕ} (hn : 0<n) {u v : S R} (h : Close n u v) :
    Close n (normal u) (normal v) := by
  have eq:= (close_iff ..).mp h 0 hn
  rw [coeff_zero_eq_constantCoeff_apply,coeff_zero_eq_constantCoeff_apply] at eq
  simpa only [normal,eq,Close,sub_sub_sub_cancel_right,add_sub_add_left_eq_sub] using h

theorem sub_improves {n : ℕ} (hn : 0<n) {u v : S R} (h : Close n u v) :
    Close (n+1) (subst (inner u) u) (subst (inner v) v) := by
  have iu:=inner_zero u
  have iv:=inner_zero v
  have inside : Close (n+1) (inner u) (inner v) := by
    have p := mul_dvd_mul (dvd_refl (X:S R)) (close_pow h 2)
    rw [← pow_succ'] at p
    exact p.trans ⟨X,by unfold inner;ring⟩
  have first:=close_comp iu iv inside (close_refl (n+1) u)
  have second : Close (n+1) (subst (inner v) u) (subst (inner v) v) := by
    let hs:=HasSubst.of_constantCoeff_zero' iv
    change X^(n+1)∣subst (inner v) u-subst (inner v) v
    rw [← subst_sub hs]
    obtain ⟨w,hw⟩:=h
    rw [hw,subst_mul hs,subst_pow hs,subst_X hs,inner,mul_pow,← pow_mul]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega : n+1≤2*n)) _) _
  change X^(n+1)∣_
  convert dvd_add first second using 1 <;> ring

theorem factor_close {n : ℕ} (hn : 0<n) {u v : S R} (h : Close n u v) :
    Close (n+1) (factor u) (factor v) := by
  have p:=mul_dvd_mul (dvd_refl (X:S R)) h
  rw [← pow_succ'] at p
  have other : Close (n+1) (1-2*X*u) (1-2*X*v) := by
    convert dvd_mul_of_dvd_right p (-2) using 1 <;> ring
  have a:=dvd_mul_of_dvd_left (sub_improves hn h) (1-2*X*u)
  have b:=dvd_mul_of_dvd_right other (subst (inner v) v)
  convert dvd_add a b using 1 <;> unfold factor <;> ring

theorem contracting : SeriesFixedPoint.Contracting (update (R:=R)) := by
  intro n u v h
  by_cases hn : n=0
  · subst n;apply (close_iff ..).mpr;intro i hi
    rw [show i=0 by omega,coeff_zero_eq_constantCoeff_apply,coeff_zero_eq_constantCoeff_apply,update_one,update_one]
  · have npos : 0<n := by omega
    have uv:=normal_close npos h
    have vanish : X∣1-factor (normal u) := X_dvd_iff.mpr (by simp [factor_one (norm_one u)])
    have a:=mul_dvd_mul uv vanish
    rw [← pow_succ] at a
    have b:=dvd_mul_of_dvd_right (factor_close npos uv) (-normal v)
    convert dvd_add a b using 1 <;> unfold update <;> ring

def solution (R : Type*) [CommRing R] : S R := SeriesFixedPoint.limit update
theorem solution_one : constantCoeff (solution R)=1 := by
  have h:=SeriesFixedPoint.fixed (R:=R) contracting
  exact (congrArg constantCoeff h).trans (update_one _)

theorem solution_eq : solution R*factor (solution R)=1 := by
  have h:=SeriesFixedPoint.fixed (R:=R) contracting
  change solution R=update (solution R) at h
  rw [update,norm_of_one solution_one] at h
  linear_combination h

theorem solution_unique {u : S R} (h : constantCoeff u=1) (e : u*factor u=1) : u=solution R := by
  apply SeriesFixedPoint.unique contracting
  simp [update,norm_of_one h,e]

end
end Conjectures.SquaredSubstitution

/-! # Normalizing the original composition equation and changing coefficients -/

namespace Conjectures.SquaredSubstitution
open PowerSeries Reversion
open scoped PowerSeries
noncomputable section
variable {R : Type*} [CommRing R]

def defines (A : PS R) := constantCoeff A=0 ∧ coeff 1 A=1 ∧
  subst (A^2) A*(1-2*A)=X*A

theorem unit_to_series {u : PS R} (h : constantCoeff u=1) (e : u*factor u=1) :
    defines (X*u) := by
  refine ⟨by simp,by rw [show 1=0+1 by decide,coeff_succ_X_mul,coeff_zero_eq_constantCoeff_apply,h],?_⟩
  have hx : Vanish ((X*u)^2) := by simp [Vanish]
  let hs:=HasSubst.of_constantCoeff_zero' hx
  rw [subst_mul hs,subst_X hs]
  have q : (X*u)^2=inner u := by simp [inner,mul_pow]
  rw [q]
  calc
    inner u*subst (inner u) u*(1-2*(X*u))=X^2*u*(u*factor u) := by simp only [factor,inner];ring
    _ = X*(X*u) := by rw [e];ring

theorem series_to_unit {A : PS ℤ} (h : defines A) : ∃ u : PS ℤ,
    A=X*u ∧ constantCoeff u=1 ∧ u*factor u=1 := by
  obtain ⟨zero,one,e⟩:=h
  obtain ⟨u,hu⟩:=X_dvd_iff.mpr zero
  have init : constantCoeff u=1 := by
    rw [hu,show 1=0+1 by decide,coeff_succ_X_mul,coeff_zero_eq_constantCoeff_apply] at one
    exact one
  refine ⟨u,hu,init,?_⟩
  have x : (X:PS ℤ)≠0 := X_ne_zero
  have un : u≠0 := by intro he;rw [he,map_zero] at init;norm_num at init
  rw [hu] at e
  have hx : Vanish ((X*u)^2) := by simp [Vanish]
  let hs:=HasSubst.of_constantCoeff_zero' hx
  rw [subst_mul hs,subst_X hs,show (X*u)^2=inner u by simp [inner,mul_pow]] at e
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 x) un : X^2*u≠0)
  calc
    X^2*u*(u*factor u)=inner u*subst (inner u) u*(1-2*(X*u)) := by simp only [factor,inner];ring
    _ = X*(X*u) := e
    _ = X^2*u*1 := by ring

theorem exactly_one : ∃! A : PS ℤ,defines A := by
  refine ⟨X*solution ℤ,unit_to_series solution_one solution_eq,?_⟩
  intro A h;obtain ⟨u,e,c,v⟩:=series_to_unit h
  rw [e,solution_unique c v]

theorem map_solution {S : Type*} [CommRing S] (φ : R →+* S) :
    map φ (solution R)=solution S := by
  let u:=solution R
  have init : constantCoeff (map φ u)=1 := by
    rw [← coeff_zero_eq_constantCoeff_apply,coeff_map,coeff_zero_eq_constantCoeff_apply,solution_one,map_one]
  apply solution_unique init
  have e:=congrArg (map φ) (solution_eq (R:=R))
  have vs:=HasSubst.of_constantCoeff_zero' (inner_zero u)
  change map φ (u*factor u)=map φ 1 at e
  simp only [factor,map_mul,map_sub,map_one,map_ofNat,map_X] at e ⊢
  have comp : map φ (subst (inner u) u)=subst (map φ (inner u)) (map φ u) := map_subst vs u
  rw [comp] at e
  simpa only [inner,map_mul,map_pow,map_X] using e

end
end Conjectures.SquaredSubstitution

/-! # The coefficients of Hanna's squared-substitution series modulo four

The normalized solution over ℤ/4ℤ is 1 + 2 times the indicator series
of powers of two. The constant and linear terms of the original series
are treated separately.
-/

namespace Conjectures.SquaredSubstitution
open PowerSeries Reversion
open scoped PowerSeries
noncomputable section
open Classical

abbrev ModFour := S (ZMod 4)
def dyadic (n : ℕ) := ∃ k : ℕ, n=2^k
def indicator : ModFour := mk fun n => if dyadic n then 1 else 0
abbrev doubleArg := expand (R:=ZMod 4) 2 (by decide)

theorem dyadic_double (m : ℕ) : dyadic (2*m) ↔ dyadic m := by
  constructor
  · rintro ⟨k,h⟩;cases k with
    | zero => simp at h
    | succ k => use k;rw [pow_succ] at h;omega
  · rintro ⟨k,rfl⟩;exact ⟨k+1,by ring⟩

theorem dyadic_odd {n : ℕ} (h : ¬2∣n) : dyadic n ↔ n=1 := by
  constructor
  · rintro ⟨k,rfl⟩
    cases k with
    | zero => simp
    | succ k => rw [pow_succ] at h;exact (h (dvd_mul_left _ _)).elim
  · rintro rfl;exact ⟨0,rfl⟩

theorem indicator_eq : indicator=X+doubleArg indicator := by
  ext n
  rw [map_add,coeff_X]
  by_cases h : 2∣n
  · obtain ⟨m,rfl⟩:=h
    rw [coeff_expand_mul]
    simp only [indicator,coeff_mk,dyadic_double,show 2*m≠1 by omega,if_false,zero_add]
  · rw [coeff_expand_of_not_dvd _ _ _ h]
    simp only [indicator,coeff_mk,dyadic_odd h,add_zero]

def candidate : ModFour := 1+2*indicator

theorem four_zero : (4:ModFour)=0 := by
  simpa only [map_ofNat,map_zero] using congrArg (C (R:=ZMod 4)) (show (4:ZMod 4)=0 by decide)

theorem candidate_square : candidate^2=1 := by
  unfold candidate
  linear_combination (indicator+indicator^2)*four_zero

theorem candidate_one : constantCoeff candidate=1 := by
  have nz : ¬dyadic 0 := by rintro ⟨k,h⟩;have := Nat.two_pow_pos k;omega
  have z : constantCoeff indicator=0 := by rw [← coeff_zero_eq_constantCoeff_apply,indicator,coeff_mk,if_neg nz]
  simp [candidate,z]

theorem candidate_solves : candidate*factor candidate=1 := by
  have xi : inner candidate=X^2 := by rw [inner,candidate_square,mul_one]
  have hs : HasSubst ((X:ModFour)^2) := HasSubst.of_constantCoeff_zero' (by simp)
  have comp : subst ((X:ModFour)^2) candidate=1+2*doubleArg indicator := by
    rw [← expand_apply 2 (by decide)]
    simp only [candidate,map_add,map_one,map_mul,map_ofNat]
  rw [factor,xi,comp]
  unfold candidate
  let d:=doubleArg indicator
  have h : indicator=X+d := indicator_eq
  change (1+2*indicator)*((1+2*d)*(1-2*X*(1+2*indicator)))=1
  rw [h]
  ring_nf
  all_goals simp [show (4:ModFour)=0 from four_zero,
    show (8:ModFour)=0 by linear_combination 2*four_zero,
    show (16:ModFour)=0 by linear_combination 4*four_zero,
    show (24:ModFour)=0 by linear_combination 6*four_zero,
    show (32:ModFour)=0 by linear_combination 8*four_zero]

theorem residue {A : PS ℤ} (ha : defines A) (n : ℕ) (hn : 2≤n) :
    ((coeff n A : ℤ) : ZMod 4)=if ∃k : ℕ,n=2^k+1 then 2 else 0 := by
  obtain ⟨u,rfl,hu,he⟩:=series_to_unit ha
  rw [solution_unique hu he]
  obtain ⟨m,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
  have pos : m≠0 := by omega
  rw [coeff_succ_X_mul]
  let φ : ℤ →+* ZMod 4 := Int.castRingHom _
  change φ (coeff m (solution ℤ))=_
  rw [← coeff_map,map_solution,←solution_unique candidate_one candidate_solves]
  have twice : (2:ModFour)*indicator=indicator+indicator := by ring
  rw [candidate,twice]
  simp only [map_add,coeff_one,if_neg pos,zero_add,indicator,coeff_mk]
  by_cases h : dyadic m
  · obtain ⟨k,hk⟩:=h
    have a : dyadic m := ⟨k,hk⟩
    have b : ∃ k : ℕ,m.succ=2^k+1 := ⟨k,by omega⟩
    simp only [if_pos a,if_pos b]
    norm_num
  · rw [if_neg h,if_neg (by rintro ⟨k,hk⟩;exact h ⟨k,by omega⟩),add_zero]

/-- The unqualified positive-index version in the OEIS comment fails at n = 1. -/
theorem degree_one_exception : ∃ A : PS ℤ, defines A ∧
    (¬∃ k : ℕ, 1=2^k+1) ∧ ((coeff 1 A : ℤ) : ZMod 4)≠0 := by
  obtain ⟨A,h,_⟩:=exactly_one
  refine ⟨A,h,?_,?_⟩
  · rintro ⟨k,e⟩;have := Nat.two_pow_pos k;omega
  · rw [h.2.1];decide

end
end Conjectures.SquaredSubstitution

theorem OMA.solution : type_of% @OMA.S_oeis_a372527.main := by
  intro A hzero hone heq n hn
  have hz : Conjectures.Reversion.Vanish (A^2) := by simp [Conjectures.Reversion.Vanish,hzero]
  have eq : OMA.S_oeis_a372527.compPS A (A^2)=PowerSeries.subst (A^2) A := by
    ext i
    rw [OMA.S_oeis_a372527.compPS,PowerSeries.coeff_mk,Conjectures.Reversion.coeff_comp _ _ hz]
  rw [eq] at heq
  exact Conjectures.SquaredSubstitution.residue ⟨hzero,hone,heq⟩ n hn
