import OMAStatements.S_oeis_a052870
import Mathlib.Combinatorics.Colex
import Mathlib.Data.Nat.Pairing
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Inverse

/-! # The INRIA finite-set grammar in A052829 and A052870

An object S is a finite set of *distinct* branches. A branch B consists
of a positive unary string and another object S. Encode each pair by
the natural pairing function and each finite child set by its binary
indicator. This gives canonical codes, with no arbitrary child order.
-/

namespace Conjectures.SetGrammar
open Finset PowerSeries
open scoped PowerSeries
noncomputable section

abbrev children := Finset.equivBitIndices

theorem smaller {t b : ℕ} (hb : b∈children t) : (Nat.unpair b).2<t := by
  have h : b∈t.bitIndices := by simpa [children] using hb
  exact (Nat.unpair_right_le b).trans_lt ((Nat.lt_two_pow_self).trans_le (Nat.two_pow_le_of_mem_bitIndices h))

def mass (t : ℕ) : ℕ :=
  (children t).attach.sum (fun b => (Nat.unpair b.val).1+1+mass (Nat.unpair b.val).2)
termination_by t
decreasing_by exact smaller b.property

def weight (b : ℕ) := (Nat.unpair b).1+1+mass (Nat.unpair b).2
theorem mass_eq (t : ℕ) : mass t=∑ b∈children t,weight b := by
  rw [mass,← sum_attach (children t) weight]
  rfl

theorem weight_pos (b : ℕ) : 0<weight b := by unfold weight;omega
theorem weight_pair (j s : ℕ) : weight (Nat.pair j s)=j+1+mass s := by simp [weight]

theorem whole_small {t b : ℕ} (hb : b∈children t) : weight b≤mass t := by
  rw [mass_eq]
  exact single_le_sum (f:=weight) (fun _ _ => Nat.zero_le _) hb

def bound : ℕ → Finset ℕ
  | 0 => {0}
  | n+1 => (((range (n+1) ×ˢ bound n).image (fun p => Nat.pair p.1 p.2)).powerset).image children.symm

theorem contains (n t : ℕ) (ht : mass t≤n) : t∈bound n := by
  induction n generalizing t with
  | zero =>
    have eq : children t=∅ := eq_empty_iff_forall_notMem.mpr (fun b hb => by
      have a:=whole_small hb;have h:=weight_pos b;omega)
    have zero : children 0=∅ := by decide
    have := children.injective (eq.trans zero.symm)
    simp [bound,this]
  | succ n ih =>
    apply mem_image.mpr ⟨children t,mem_powerset.mpr _,children.symm_apply_apply t⟩
    intro b hb
    have small:=le_trans (whole_small hb) ht
    unfold weight at small
    apply mem_image.mpr ⟨Nat.unpair b,mem_product.mpr ⟨mem_range.mpr (by omega),ih _ (by omega)⟩,Nat.pair_unpair b⟩

def objects (k : ℕ) := (bound k).filter fun t => mass t=k
@[simp] theorem mem_objects {k t : ℕ} : t∈objects k ↔ mass t=k := by
  simp only [objects,mem_filter,and_iff_right_iff_imp]; exact fun h => contains _ _ h.le

def branchPool (n : ℕ) := ((range n ×ˢ bound n).image (fun p => Nat.pair p.1 p.2)).filter
  fun b => weight b≤n
@[simp] theorem mem_pool {n b : ℕ} : b∈branchPool n ↔ weight b≤n := by
  rw [branchPool,mem_filter,and_iff_right_iff_imp]
  intro h
  unfold weight at h
  exact mem_image.mpr ⟨Nat.unpair b,mem_product.mpr ⟨mem_range.mpr (by omega),contains _ _ (by omega)⟩,Nat.pair_unpair b⟩

def objectCount (n : ℕ) := (objects n).card
def branchCount (n : ℕ) := ((branchPool n).filter (fun b => weight b=n)).card

/-- Branches of total mass n+1 are uniquely determined by a child of mass at most n:
the remaining positive amount specifies the unary string. -/
theorem branch_cumulative (n : ℕ) : branchCount (n+1)=∑ k∈range (n+1),objectCount k := by
  unfold branchCount objectCount
  rw [← card_biUnion (s:=range (n+1)) (t:=objects) (by
    intro i _ j _ ne;apply disjoint_left.mpr;intro t h₁ h₂;exact ne ((mem_objects.mp h₁).symm.trans (mem_objects.mp h₂)))]
  apply card_bij (fun b _ => (Nat.unpair b).2)
  · intro b hb
    have e:=(mem_filter.mp hb).2
    unfold weight at e
    exact mem_biUnion.mpr ⟨_,mem_range.mpr (by omega),mem_objects.mpr rfl⟩
  · intro a ha b hb eq
    have ea:=(mem_filter.mp ha).2;have eb:=(mem_filter.mp hb).2
    unfold weight at ea eb
    rw [eq] at ea
    have e : Nat.unpair a=Nat.unpair b := Prod.ext (by omega) eq
    simpa only [Nat.pair_unpair] using congrArg (fun x : ℕ×ℕ => Nat.pair x.1 x.2) e
  · intro t ht
    obtain ⟨k,hk,ht⟩:=mem_biUnion.mp ht
    have le:=mem_range.mp hk
    have e:=mem_objects.mp ht
    let b:=Nat.pair (n-k) t
    have w : weight b=n+1 := by rw [weight_pair,e];omega
    exact ⟨b,mem_filter.mpr ⟨mem_pool.mpr w.le,w⟩,by simp [b]⟩

theorem first_difference (n : ℕ) : branchCount (n+1)-branchCount n=objectCount n := by
  rw [branch_cumulative,sum_range_succ]
  cases n with
  | zero => simp [branchCount,branchPool]
  | succ n => rw [branch_cumulative];omega

end
end Conjectures.SetGrammar

/-! # The finite product for distinct grammar branches

Expanding the product over eligible branches chooses a subset. The
coding equivalence identifies each choice of mass k with exactly one
grammar object. Grouping equal weights gives the diagonal truncations
of Manyama's double product.
-/

namespace Conjectures.SetGrammar
open Finset PowerSeries
open scoped PowerSeries
noncomputable section
abbrev Series := ℚ⟦X⟧

def A : Series := mk fun n => ((branchCount (n+1)-branchCount n:ℕ):ℚ)
def B : Series := mk fun n => (branchCount n:ℚ)
def objectProduct (N : ℕ) : Series := ∏ b∈branchPool N,(1+X^(weight b))
def doubleProduct (N : ℕ) : Series := ∏ d∈range N,∏ k∈range (d+1),
  (1+X^(d+1))^(objectCount k)

@[simp] theorem coeff_A (n : ℕ) : coeff n A=(objectCount n:ℚ) := by simp [A,first_difference]
@[simp] theorem coeff_B (n : ℕ) : coeff n B=(branchCount n:ℚ) := by simp [B]

theorem subset_card {n N : ℕ} (h : n≤N) :
    (((branchPool N).powerset).filter (fun s => ∑ b∈s,weight b=n)).card=objectCount n := by
  unfold objectCount
  apply card_bij (fun s _ => children.symm s)
  · intro s hs
    rw [mem_objects,mass_eq,children.apply_symm_apply]
    exact (mem_filter.mp hs).2
  · intro _ _ _ _ e;exact children.symm.injective e
  · intro t ht
    have eq:=mem_objects.mp ht
    refine ⟨children t,mem_filter.mpr ⟨mem_powerset.mpr ?_,(mass_eq t).symm.trans eq⟩,
      children.symm_apply_apply t⟩
    intro b hb
    exact mem_pool.mpr ((whole_small hb).trans (eq ▸ h))

theorem coeff_objectProduct {n N : ℕ} (h : n≤N) : coeff n (objectProduct N)=coeff n A := by
  rw [objectProduct,prod_one_add,map_sum]
  simp_rw [prod_pow_eq_pow_sum,coeff_X_pow]
  rw [sum_boole,coeff_A]
  exact_mod_cast (by
    simpa only [eq_comm] using subset_card h :
    (((branchPool N).powerset).filter (fun s => n=∑ b∈s,weight b)).card=objectCount n)

theorem pool_same (N w : ℕ) (hw : w≤N) :
    ((branchPool N).filter fun b => weight b=w)=((branchPool w).filter fun b => weight b=w) := by
  ext b
  simp only [mem_filter,mem_pool]
  omega

theorem weight_product (N : ℕ) : objectProduct N=∏ w∈range (N+1),(1+(X:Series)^w)^branchCount w := by
  rw [objectProduct,← prod_fiberwise_of_maps_to (s:=branchPool N) (t:=range (N+1)) (g:=weight)
    (fun b hb => mem_range.mpr (by have := mem_pool.mp hb;omega)) (fun b => (1+(X:Series)^weight b))]
  apply prod_congr rfl
  intro w hw
  rw [prod_congr rfl (g:=fun _ => 1+(X:Series)^w) (fun b hb => by rw [(mem_filter.mp hb).2]),
    prod_const,pool_same _ _ (by simpa using mem_range.mp hw)]
  rfl

theorem product_stable {n N : ℕ} (h : n≤N) : coeff n (doubleProduct N)=coeff n A := by
  rw [← coeff_objectProduct h,weight_product,prod_range_succ',doubleProduct]
  have z : branchCount 0=0 := by simp [branchCount,branchPool]
  rw [z,pow_zero,mul_one]
  apply congrArg (coeff n)
  apply prod_congr rfl
  intro d _
  rw [prod_pow_eq_pow_sum,branch_cumulative]

end
end Conjectures.SetGrammar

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

/-! # Exponentiating finite sums of logarithms formally over the rationals -/

namespace Conjectures.GrammarLog
open PowerSeries Finset Reversion
open scoped PowerSeries
noncomputable section
abbrev S := ℚ⟦X⟧

def formalExp (f : S) := subst f (PowerSeries.exp ℚ)
def logOne : S := mk fun n => if n=0 then 0 else (-1:ℚ)^(n+1)/(n:ℚ)
def atom (w : ℕ) : S := subst (X^w) logOne

theorem log_zero : Vanish logOne := by rw [Vanish,← coeff_zero_eq_constantCoeff_apply]; simp [logOne]
theorem atom_zero {w : ℕ} (hw : 0<w) : Vanish (atom w) :=
  (comp_constant (vanish_pow (by simp [Vanish] : Vanish (X:S)) hw) _).trans log_zero

theorem ode_unique {f g z : S} (init : constantCoeff f=constantCoeff g)
    (d₁ : derivative ℚ f=f*z) (d₂ : derivative ℚ g=g*z) : f=g := by
  ext n
  induction n using Nat.strong_induction_on with | _ n ih
  cases n with
  | zero => simpa [coeff_zero_eq_constantCoeff_apply] using init
  | succ n =>
    apply mul_right_cancel₀ (show (n:ℚ)+1≠0 by positivity)
    rw [← coeff_derivative,← coeff_derivative,d₁,d₂,coeff_mul,coeff_mul]
    apply sum_congr rfl
    rintro ⟨i,j⟩ hij
    have e:=mem_antidiagonal.mp hij
    change i+j=n at e
    rw [ih i (by omega)]

theorem exp_init {f : S} (hf : Vanish f) : constantCoeff (formalExp f)=1 :=
  (comp_constant hf _).trans constantCoeff_exp

theorem exp_deriv {f : S} (hf : Vanish f) : derivative ℚ (formalExp f)=formalExp f*derivative ℚ f := by
  rw [formalExp,derivative_subst (HasSubst.of_constantCoeff_zero' hf),derivative_exp]

theorem exp_add {f g : S} (hf : Vanish f) (hg : Vanish g) :
    formalExp (f+g)=formalExp f*formalExp g := by
  have vs : Vanish (f+g) := by simp [Vanish,hf,hg]
  apply ode_unique (z:=derivative ℚ (f+g))
  · rw [exp_init vs,map_mul,exp_init hf,exp_init hg,one_mul]
  · exact exp_deriv vs
  · rw [Derivation.leibniz,exp_deriv hf,exp_deriv hg,map_add];simp only [smul_eq_mul];ring

theorem exp_zero : formalExp 0=1 := by
  have vz : Vanish (0:S) := by simp [Vanish]
  apply ode_unique (z:=0)
  · simp [exp_init vz]
  · simpa using exp_deriv vz
  · simp

theorem log_derivative (n : ℕ) : coeff n (derivative ℚ logOne)=(-1:ℚ)^n := by
  rw [coeff_derivative,logOne,coeff_mk,if_neg (Nat.succ_ne_zero _),pow_succ _ (n+1),pow_succ _ n]
  push_cast;field_simp

theorem base_exp : formalExp logOne=1+X := by
  apply ode_unique (z:=derivative ℚ logOne)
  · rw [exp_init log_zero];simp
  · exact exp_deriv log_zero
  · rw [map_add,derivative_one,derivative_X,zero_add,add_mul,one_mul]
    ext n
    cases n with
    | zero => rw [map_add,coeff_zero_X_mul,log_derivative];norm_num
    | succ n =>
      rw [map_add,coeff_succ_X_mul,log_derivative,log_derivative,pow_succ,coeff_one,if_neg (by omega)]
      ring

theorem subst_unit {a : S} (h : HasSubst a) : subst a (1:S)=1 := by
  rw [← coe_substAlgHom (R:=ℚ) h,map_one]

theorem exp_atom {w : ℕ} (hw : 0<w) : formalExp (atom w)=1+X^w := by
  have hx:=(HasSubst.of_constantCoeff_zero' (vanish_pow (by simp [Vanish] : Vanish (X:S)) hw))
  have h:=congrArg (subst ((X:S)^w) : S → S) base_exp
  rw [formalExp,subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' log_zero) hx,
    subst_add hx,subst_unit hx,subst_X hx] at h
  exact h

theorem exp_pool {ι : Type*} (s : Finset ι) (w : ι → ℕ) (h : ∀ i∈s,0<w i) :
    formalExp (∑ i∈s,atom (w i))=∏ i∈s,(1+X^(w i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [exp_zero]
  | insert i s hi ih =>
    have rest : ∀ j∈s,0<w j := fun j hj => h j (mem_insert_of_mem hj)
    have v : Vanish (∑ j∈s,atom (w j)) := by
      rw [Vanish,map_sum];exact sum_eq_zero fun j hj => atom_zero (rest j hj)
    rw [sum_insert hi,prod_insert hi,exp_add (atom_zero (h i (mem_insert_self ..))) v,exp_atom (h i (mem_insert_self ..)),ih rest]

end
end Conjectures.GrammarLog

/-! # Summing the logarithms across branch weights

The branch series B is xA/(1−x), because the unary string attached to
an object has arbitrary positive length. The jth contribution to the
formal logarithm is therefore (−1)^(j+1) B(x^j)/j.
-/

namespace Conjectures.SetGrammar
open PowerSeries Finset Reversion GrammarLog
open scoped PowerSeries
noncomputable section

def signedWeight (k : ℕ) : ℚ := (-1:ℚ)^(k+1)/(k:ℚ)
def logTerm (k : ℕ) : Series := C (signedWeight k)*subst (X^k) A*X^k*(1-X^k)⁻¹
def argument : Series := mk fun n => coeff n (∑ j∈range n,logTerm (j+1))

theorem B_eq : B*(1-X)=X*A := by
  ext n
  rw [mul_sub,mul_one,map_sub]
  cases n with
  | zero => simp [branchCount,branchPool]
  | succ n =>
    rw [coeff_succ_mul_X,coeff_succ_X_mul,coeff_A,coeff_B,coeff_B]
    have h := branch_cumulative n
    rw [sum_range_succ] at h
    have old : (∑ k∈range n,objectCount k)=branchCount n := by
      cases n with
      | zero => simp [branchCount,branchPool]
      | succ n => exact (branch_cumulative n).symm
    rw [old] at h
    exact (Nat.cast_sub (R:=ℚ) (show branchCount n≤branchCount (n+1) by omega)).symm.trans (by rw [first_difference])

theorem xvan {w : ℕ} (h : 0<w) : Vanish ((X:Series)^w) :=
  vanish_pow (by simp [Vanish]) h

theorem logTerm_eq {k : ℕ} (hk : 0<k) : logTerm k=C (signedWeight k)*subst (X^k) B := by
  have hx:=HasSubst.of_constantCoeff_zero' (xvan hk)
  have h:=congrArg (subst ((X:Series)^k) : Series → Series) B_eq
  rw [subst_mul hx,subst_sub hx,subst_unit hx,subst_X hx,subst_mul hx,subst_X hx] at h
  have u : constantCoeff (1-(X:Series)^k)≠0 := by simp [zero_pow hk.ne']
  have e : subst (X^k) B=(X:Series)^k*subst (X^k) A*(1-(X:Series)^k)⁻¹ := by
    rw [← h,mul_assoc,PowerSeries.mul_inv_cancel _ u,mul_one]
  rw [logTerm,e];ring

def poolSeries (N : ℕ) : Series := ∑ b∈branchPool N,X^(weight b)

theorem coeff_pool {n N : ℕ} (hn : n≤N) : coeff n (poolSeries N)=coeff n B := by
  rw [poolSeries,map_sum,coeff_B]
  simp_rw [coeff_X_pow]
  rw [sum_boole]
  have eq : ((branchPool N).filter (fun b => n=weight b))=((branchPool n).filter (fun b => weight b=n)) := by
    rw [← pool_same N n hn]
    ext b;simp only [mem_filter,eq_comm]
  rw [eq];rfl

theorem sub_pool {k : ℕ} (hk : 0<k) (N : ℕ) : subst ((X:Series)^k) (poolSeries N)=
    ∑ b∈branchPool N,(X:Series)^(weight b*k) := by
  let hx:=HasSubst.of_constantCoeff_zero' (xvan hk)
  unfold poolSeries
  rw [← coe_substAlgHom (R:=ℚ) hx,map_sum]
  apply sum_congr rfl
  intro b _
  rw [map_pow,coe_substAlgHom,subst_X hx,← pow_mul,Nat.mul_comm]

theorem atom_coeff {w : ℕ} (hw : 0<w) (n : ℕ) : coeff n (atom w)=
    ∑ j∈range n,signedWeight (j+1)*coeff n ((X:Series)^(w*(j+1))) := by
  rw [atom,coeff_comp _ _ (xvan hw),sum_range_succ']
  simp only [logOne,coeff_mk,if_neg (Nat.succ_ne_zero _),← pow_mul,signedWeight]
  simp

theorem argument_coeff {n N : ℕ} (hn : n≤N) :
    coeff n argument=coeff n (∑ b∈branchPool N,atom (weight b)) := by
  rw [argument,coeff_mk,map_sum,map_sum]
  simp_rw [atom_coeff (weight_pos _) n]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  rw [logTerm_eq (Nat.succ_pos _),coeff_C_mul,← mul_sum,← map_sum,← sub_pool (Nat.succ_pos _)]
  apply congrArg (fun v : ℚ => signedWeight (j+1)*v)
  have cp : Close (n+1) B (poolSeries N) := (close_iff ..).mpr (fun i hi => (coeff_pool (by omega : i≤N)).symm)
  exact (close_iff ..).mp (close_comp (xvan (Nat.succ_pos j)) (xvan (Nat.succ_pos j)) (close_refl _ _) cp) n (by omega)

/-- Every finite logarithmic sum past the requested degree gives that coefficient. -/
theorem sum_stable {n N : ℕ} (hn : n≤N) :
    coeff n (∑ j∈range N,logTerm (j+1))=coeff n argument := by
  rw [argument,coeff_mk,map_sum,map_sum]
  symm
  apply sum_subset (range_mono hn)
  intro j _ hj
  have lt : n<j+1 := by simp only [mem_range] at hj; omega
  apply (X_pow_dvd_iff.mp (show (X:Series)^(j+1)∣logTerm (j+1) from
    ⟨C (signedWeight (j+1))*subst (X^(j+1)) A*(1-X^(j+1))⁻¹,by unfold logTerm; ring⟩)) n lt

theorem argument_zero : Vanish argument := by rw [Vanish,← coeff_zero_eq_constantCoeff_apply,argument,coeff_mk];simp

theorem manyama_exp : A=formalExp argument := by
  ext n
  let s:=∑ b∈branchPool n,atom (weight b)
  have vs : Vanish s := by
    rw [Vanish,map_sum];exact sum_eq_zero fun b _ => atom_zero (weight_pos b)
  have h : Close (n+1) argument s := (close_iff ..).mpr (fun i hi => argument_coeff (by omega : i≤n))
  have he : coeff n (formalExp argument)=coeff n (formalExp s) :=
    (close_iff ..).mp (close_comp argument_zero vs h (close_refl _ (PowerSeries.exp ℚ))) n (by omega)
  rw [he,show formalExp s=objectProduct n from exp_pool _ _ (fun b _ => weight_pos b),coeff_objectProduct (le_refl n)]

end
end Conjectures.SetGrammar

/-! # Manyama's two generating functions for the INRIA set grammar

An object is a finite set of branches, and a branch consists of a
nonempty unary string and an object. The coefficient sequence is the
first difference of the number of branches of successive weights.
Both infinite expressions are interpreted by coefficient stabilization.
-/

namespace Conjectures.SetGrammar
open PowerSeries Finset
open scoped PowerSeries
noncomputable section

/-- The binary digits of t specify its distinct branches. Unpairing a
branch recovers the length of the unary string minus one and the code
of its child object. -/
def grammar (m : ℕ → ℕ) : Prop := ∀ t, m t =
  ∑ b ∈ Finset.equivBitIndices t, ((Nat.unpair b).1+1+m (Nat.unpair b).2)
def branches (m : ℕ → ℕ) (n : ℕ) := Nat.card {b : ℕ //
  (Nat.unpair b).1+1+m (Nat.unpair b).2=n}
def differences (m : ℕ → ℕ) (n : ℕ) := branches m (n+1)-branches m n
def series (m : ℕ → ℕ) : ℚ⟦X⟧ := mk fun n => (differences m n:ℚ)
def partialProduct (m : ℕ → ℕ) (N : ℕ) : ℚ⟦X⟧ :=
  ∏ d∈range N,∏ k∈range (d+1),(1+X^(d+1))^differences m k
def partialLog (m : ℕ → ℕ) (N : ℕ) : ℚ⟦X⟧ := ∑ j∈range N,
  C ((-1:ℚ)^((j+1)+1)/((j+1:ℕ):ℚ)) * subst (X^(j+1)) (series m) *
    X^(j+1) * (1-X^(j+1))⁻¹
def logArgument (m : ℕ → ℕ) : ℚ⟦X⟧ := mk fun n => coeff n (partialLog m n)

theorem grammar_unique : ∃! m,grammar m := by
  refine ⟨mass,mass_eq,?_⟩
  intro m hm
  funext t
  induction t using Nat.strong_induction_on with | _ t ih
  rw [hm t,mass_eq]
  exact sum_congr rfl fun b hb => by rw [ih _ (smaller hb)];rfl

theorem branches_eq (n : ℕ) : branches mass n=branchCount n := by
  let s:=(branchPool n).filter fun b => weight b=n
  have eq : ∀ b : ℕ, weight b=n ↔ b∈s := by
    intro b
    simp only [s,mem_filter,mem_pool]
    exact ⟨fun h => ⟨h.le,h⟩,And.right⟩
  change Nat.card {b : ℕ // weight b=n}=s.card
  calc
    _ = Nat.card s := Nat.card_congr (Equiv.subtypeEquivRight eq)
    _ = s.card := by simp [Nat.card_eq_fintype_card]

theorem diff_eq (n : ℕ) : differences mass n=objectCount n := by
  simp only [differences,branches_eq,first_difference]

theorem gram_series : series mass=A := by ext n;simp [series,diff_eq]
theorem gram_product (N : ℕ) : partialProduct mass N=doubleProduct N := by
  simp only [partialProduct,doubleProduct,diff_eq]
theorem gram_log (N : ℕ) : partialLog mass N=∑ j∈range N,logTerm (j+1) := by
  simp only [partialLog,logTerm,signedWeight,gram_series]
theorem gram_argument : logArgument mass=argument := by
  ext n; simp only [logArgument,argument,coeff_mk,gram_log]

theorem manyama : (∃! m,grammar m) ∧ ∀ m,grammar m →
    series m=subst (logArgument m) (PowerSeries.exp ℚ) ∧
    ∀ n N : ℕ,n≤N →
      coeff n (partialProduct m N)=coeff n (series m) ∧
      coeff n (partialLog m N)=coeff n (logArgument m) := by
  refine ⟨grammar_unique,?_⟩
  intro m hm
  have h := grammar_unique.unique hm (show grammar mass from mass_eq)
  subst m
  rw [gram_series,gram_argument]
  exact ⟨manyama_exp,fun n N hn => ⟨by rw [gram_product];exact product_stable hn,
    by rw [gram_log];exact sum_stable hn⟩⟩

end
end Conjectures.SetGrammar

theorem OMA.solution : type_of% @OMA.S_oeis_a052870.main := Conjectures.SetGrammar.manyama
