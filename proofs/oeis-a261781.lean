import OMAStatements.S_oeis_a261781
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators

/-! # The poles of weakly increasing marked compositions

For j letters the poles in the variable 1−x are the j roots of 1/2.
Their moduli distinguish the alphabet sizes. Within an alphabet the
positive real root is uniquely closest to 1.
-/
namespace Conjectures.MarkedComposition
open Finset Complex
noncomputable section

export OMA.S_oeis_a261781 (radius)
def unity (j : ℕ) : ℂ := Complex.exp (2*Real.pi*Complex.I/j)
def root (j r : ℕ) : ℂ := (radius j:ℂ)*unity j^r
def mode (j r : ℕ) : ℂ := (1-root j r)⁻¹

theorem radius_pos (j : ℕ) : 0 < radius j := Real.rpow_pos_of_pos (by norm_num) _

theorem radius_lt {j : ℕ} (hj : 0 < j) : radius j < 1 :=
  Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)

theorem radius_strict {j k : ℕ} (hj : 0 < j) (h : j < k) : radius j < radius k :=
  Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num)
    (one_div_lt_one_div_of_lt (by exact_mod_cast hj) (by exact_mod_cast h))

theorem radius_power {j : ℕ} (hj : 0 < j) : radius j^j=1/2 := by
  rw [radius,←Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 1/2)]
  have h : (j:ℝ)≠0 := by positivity
  simp [h]

theorem primitive {j : ℕ} (hj : 0 < j) : IsPrimitiveRoot (unity j) j :=
  Complex.isPrimitiveRoot_exp j hj.ne'

theorem norm_root {j : ℕ} (hj : 0 < j) (r : ℕ) : ‖root j r‖=radius j := by
  simp [root,norm_mul,norm_pow,(primitive hj).norm'_eq_one hj.ne',abs_of_pos (radius_pos j)]

theorem root_power {j : ℕ} (hj : 0 < j) (r : ℕ) : root j r^j=(1/2:ℂ) := by
  have h : (radius j:ℂ)^j=(1/2:ℂ) := by rw [←Complex.ofReal_pow,radius_power hj];norm_num
  rw [root,mul_pow,←pow_mul,Nat.mul_comm,pow_mul,(primitive hj).pow_eq_one,h]
  simp

theorem root_ne_one {j : ℕ} (hj : 0 < j) (r : ℕ) : root j r≠1 := by
  intro h
  have e := norm_root hj r
  rw [h,norm_one] at e
  linarith [radius_lt hj]

theorem root_ne_zero {j : ℕ} (hj : 0 < j) (r : ℕ) : root j r≠0 := by
  intro h
  have e := norm_root hj r
  rw [h,norm_zero] at e
  linarith [radius_pos j]

theorem mode_ne_zero {j : ℕ} (hj : 0 < j) (r : ℕ) : mode j r≠0 := by
  simp [mode,sub_ne_zero.mpr (root_ne_one hj r).symm]

theorem root_inj {j k r s : ℕ} (hj : 0 < j) (hk : 0 < k) (hr : r < j) (hs : s < k)
    (e : root j r=root k s) : j=k ∧ r=s := by
  have er : radius j=radius k := by simpa only [norm_root hj,norm_root hk] using congrArg norm e
  have h : j=k := by
    rcases lt_trichotomy j k with a|a|a
    · exact False.elim ((radius_strict hj a).ne er)
    · exact a
    · exact False.elim ((radius_strict hk a).ne er.symm)
  subst k
  refine ⟨rfl,(primitive hj).pow_inj hr hs ?_⟩
  apply mul_left_cancel₀ (a:=(radius j:ℂ)) (by exact_mod_cast (radius_pos j).ne')
  exact e

theorem sum_root_power {j m : ℕ} (hj : 0 < j) (hm : 0 < m) (hle : m ≤ j) :
    (∑ r∈range j, root j r^m) = if m=j then (j:ℂ)/2 else 0 := by
  by_cases h : m=j
  · subst m;simp [root_power hj];ring
  · have hz : unity j^m≠1 := by
      intro hur
      exact h (le_antisymm hle (Nat.le_of_dvd hm (((primitive hj).pow_eq_one_iff_dvd m).mp hur)))
    have eq : (unity j^m)^j=1 := by
      rw [←pow_mul,Nat.mul_comm,pow_mul,(primitive hj).pow_eq_one,one_pow]
    have g := geom_sum_mul (unity j^m) j
    rw [eq,sub_self,mul_eq_zero] at g
    have gs := g.resolve_right (sub_ne_zero.mpr hz)
    have er (r : ℕ) : root j r^m=(radius j:ℂ)^m*(unity j^m)^r := by
      rw [root,mul_pow,←pow_mul,←pow_mul,Nat.mul_comm]
    simp_rw [er]
    rw [←mul_sum,gs,mul_zero,if_neg h]

end
end Conjectures.MarkedComposition

/-! # Distinct modes and the positive dominant root -/
namespace Conjectures.MarkedComposition
open Finset Complex
noncomputable section

abbrev Index (k : ℕ) := Σ j : Fin k, Fin (j.val+1)

def freq {k : ℕ} (i : Index k) := mode (i.1.val+1) i.2.val

theorem freq_inj (k : ℕ) : Function.Injective (@freq k) := by
  rintro ⟨j,r⟩ ⟨l,s⟩ h
  have e : root (j.val+1) r.val=root (l.val+1) s.val := by
    simpa [freq,mode] using h
  obtain ⟨ej,er⟩ := root_inj (by omega) (by omega) r.isLt s.isLt e
  obtain rfl : j=l := Fin.ext (by omega)
  obtain rfl : r=s := Fin.ext er
  rfl

theorem count_modes (k : ℕ) : Fintype.card (Index k)=k*(k+1)/2 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun j => j+1)]
  have h := Finset.sum_range_id_mul_two k
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_one]
  cases k with
  | zero => simp
  | succ k =>
    simp only [Nat.add_one_sub_one] at h
    apply Nat.eq_div_of_mul_eq_right (by decide)
    nlinarith

export OMA.S_oeis_a261781 (growth)

theorem growth_pos {j : ℕ} (hj : 0 < j) : 0 < growth j := inv_pos.mpr (sub_pos.mpr (radius_lt hj))

theorem mode_real (j : ℕ) : mode j 0=(growth j:ℂ) := by simp [mode,root,growth]

theorem mode_bound {j : ℕ} (hj : 0 < j) (r : ℕ) : ‖mode j r‖ ≤ growth j := by
  have h := norm_sub_norm_le (1:ℂ) (root j r)
  rw [norm_one,norm_root hj] at h
  simp only [mode,growth,norm_inv]
  exact inv_anti₀ (sub_pos.mpr (radius_lt hj)) h

private theorem root_dist_strict {z : ℂ} (hz : ‖z‖ < 1) (hn : z≠(‖z‖:ℂ)) :
    1-‖z‖ < ‖1-z‖ := by
  have h := norm_sub_norm_le (1:ℂ) z
  rw [norm_one] at h
  apply lt_of_le_of_ne h
  intro eq
  have e := Complex.sq_norm_sub_sq_re z
  have d := Complex.sq_norm_sub_sq_re (1-z)
  simp only [sub_re,one_re,sub_im,one_im,zero_sub,neg_sq] at d
  rw [←eq] at d
  have hre : z.re=‖z‖ := by nlinarith
  have him : z.im=0 := by nlinarith [sq_nonneg z.im]
  apply hn
  exact Complex.ext (by simpa using hre) (by simpa using him)

theorem mode_strict {j r : ℕ} (hj : 0 < j) (hr : r < j) (hne : r≠0) :
    ‖mode j r‖ < growth j := by
  have hn : root j r≠(‖root j r‖:ℂ) := by
    rw [norm_root hj]
    intro h
    have e : root j r=root j 0 := by simpa [root] using h
    exact hne (root_inj hj hj hr hj e).2
  have h := root_dist_strict (by rw [norm_root hj];exact radius_lt hj) hn
  rw [norm_root hj] at h
  exact (show ‖(1-root j r)⁻¹‖ < (1-radius j)⁻¹ by
    rw [norm_inv];exact inv_strictAnti₀ (sub_pos.mpr (radius_lt hj)) h)

theorem growth_strict {j k : ℕ} (hj : 0 < j) (h : j < k) : growth j < growth k := by
  apply inv_strictAnti₀ (sub_pos.mpr (radius_lt (by omega : 0 < k)))
  linarith [radius_strict hj h]

end
end Conjectures.MarkedComposition

/-! # The generating series for marked compositions

A weakly increasing word of length d on j>0 letters is a multiset.
There are choose(d+j−1,j−1) possibilities. Removing the first part
gives the recursion used in OEIS A261781. Binomial inclusion-exclusion
requires every letter of the specified alphabet to occur.
-/
namespace Conjectures.MarkedComposition
open Finset PowerSeries
open scoped PowerSeries
noncomputable section

export OMA.S_oeis_a261781 (marks unrestricted column)

def words (j : ℕ) : ℂ⟦X⟧ := (invOneSubPow ℂ j).val

theorem words_coeff (j d : ℕ) : coeff d (words j)=(marks j d:ℂ) := by
  cases j with
  | zero =>
    simp [words,marks,invOneSubPow_zero,coeff_one]
  | succ j =>
    simp [words,marks,invOneSubPow_val_succ_eq_mk_add_choose]

theorem words_const (j : ℕ) : constantCoeff (words j)=1 := by
  rw [←coeff_zero_eq_constantCoeff_apply,words_coeff]
  cases j <;> simp [marks]

def allSeries (j : ℕ) : ℂ⟦X⟧ := (2-words j)⁻¹

theorem renewal (j : ℕ) : (2-words j)*allSeries j=1 :=
  PowerSeries.mul_inv_cancel _ (by rw [map_sub,words_const,map_ofNat];norm_num)

theorem series_const (j : ℕ) : constantCoeff (allSeries j)=1 := by
  have h := congrArg constantCoeff (renewal j)
  simpa [show (2:ℂ⟦X⟧)=1+1 by norm_num,words_const] using h

theorem all_coeff (j n : ℕ) : coeff n (allSeries j)=(unrestricted j n:ℂ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa [unrestricted] using series_const j
    | succ n =>
      have e : allSeries j=1+(words j-1)*allSeries j := by linear_combination renewal j
      have h := congrArg (coeff (n+1)) e
      simp only [map_add,coeff_one,show n+1≠0 by omega,if_false,zero_add,
        coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
      rw [sum_range_succ'] at h
      simp only [map_sub,words_coeff,coeff_one,if_pos rfl,show marks j 0=1 by
        cases j <;> simp [marks],Nat.cast_one,ite_true,sub_self,zero_mul,add_zero] at h
      rw [h,unrestricted,Nat.cast_sum,←Fin.sum_univ_eq_sum_range]
      apply sum_congr rfl
      intro i _
      have he := ih (n-i.val) (by omega)
      simp [show n+1-(i.val+1)=n-i.val by omega,he,coeff_one]

def Y : ℂ⟦X⟧ := 1-X

theorem rational_form (j : ℕ) : (2*Y^j-1)*allSeries j=Y^j := by
  have w : words j*Y^j=1 := by
    rw [words,Y,←invOneSubPow_inv_eq_one_sub_pow]
    exact (invOneSubPow ℂ j).val_inv
  linear_combination Y^j*(renewal j)+allSeries j*w

end
end Conjectures.MarkedComposition

/-! # Partial fractions from finite geometric sums -/
namespace Conjectures.MarkedComposition
open Finset PowerSeries
open scoped PowerSeries
noncomputable section

def geometric (z : ℂ) : ℂ⟦X⟧ := PowerSeries.mk (fun n => z^n)

private theorem simple_pole {j : ℕ} (hj : 0 < j) (r : ℕ) :
    (Y-C (root j r))*geometric (mode j r)=C (1-root j r) := by
  have hn := sub_ne_zero.mpr (root_ne_one hj r).symm
  have h : (Y-C (root j r))*geometric (mode j r) =
      C (1-root j r)*geometric (mode j r)-X*geometric (mode j r) := by
    simp only [Y,map_sub,map_one];ring
  rw [h]
  ext n
  cases n with
  | zero => simp [geometric,coeff_zero_eq_constantCoeff_apply]
  | succ n =>
    rw [map_sub,coeff_C_mul,coeff_succ_X_mul]
    simp only [geometric,coeff_mk,coeff_C,
      Nat.succ_ne_zero,if_false]
    rw [pow_succ,mode]
    field_simp
    <;> ring

def term (j r : ℕ) : ℂ⟦X⟧ := C (root j r*mode j r)*geometric (mode j r)

private theorem pole_term {j : ℕ} (hj : 0 < j) (r : ℕ) :
    (Y^j-C (1/2:ℂ))*term j r=∑ l∈range j,Y^l*C (root j r^(j-l)) := by
  let u := root j r
  let B : ℂ⟦X⟧ := ∑ l∈range j,Y^l*(C u)^(j-1-l)
  have e : Y^j-C (1/2:ℂ)=B*(Y-C u) := by
    rw [←root_power hj r,map_pow]
    exact ((Commute.all Y (C u)).geom_sum₂_mul j).symm
  have h : C (1-u)*C (u*mode j r)=C u := by
    rw [←map_mul]
    congr 1
    have hn : 1-u≠0 := sub_ne_zero.mpr (root_ne_one hj r).symm
    change (1-u)*(u*(1-u)⁻¹)=u
    field_simp
  rw [e]
  calc
    _ = B*((Y-C u)*geometric (mode j r)) * C (u*mode j r) := by dsimp [term,u];ring
    _ = B*C u := by rw [simple_pole hj r,mul_assoc,h]
    _ = _ := by
      unfold B
      rw [sum_mul]
      apply sum_congr rfl
      intro l hl
      rw [show j-l=(j-1-l)+1 by have := mem_range.mp hl;omega,pow_succ,map_mul,map_pow]
      ring

theorem sum_poles {j : ℕ} (hj : 0 < j) :
    (Y^j-C (1/2:ℂ))*(∑ r∈range j,term j r)=C ((j:ℂ)/2) := by
  rw [mul_sum]
  simp_rw [pole_term hj]
  rw [sum_comm]
  simp_rw [←mul_sum,←map_sum]
  rw [sum_eq_single 0]
  · simp [sum_root_power hj hj (le_refl j)]
  · intro l hl hn
    have b := mem_range.mp hl
    rw [sum_root_power hj (by omega : 0 < j-l) (Nat.sub_le j l),if_neg (by omega)]
    simp
  · simp [hj]

theorem partial_fractions {j : ℕ} (hj : 0 < j) :
    allSeries j=C (1/2:ℂ)+C (1/(2*(j:ℂ)))*(∑ r∈range j,term j r) := by
  have hn : (2*Y^j-1:ℂ⟦X⟧)≠0 := by
    intro h
    have cc := congrArg constantCoeff h
    norm_num [Y,map_ofNat] at cc
  apply mul_left_cancel₀ hn
  rw [rational_form]
  have hj' : (j:ℂ)≠0 := by exact_mod_cast hj.ne'
  have half : (2:ℂ⟦X⟧)*C (1/2:ℂ)=1 := by
    rw [show (2:ℂ⟦X⟧)=C (2:ℂ) by exact (map_ofNat _ 2).symm,←map_mul];norm_num
  have const : (2:ℂ⟦X⟧)*C (1/(2*(j:ℂ)))*C ((j:ℂ)/2)=C (1/2:ℂ) := by
    rw [show (2:ℂ⟦X⟧)=C (2:ℂ) by exact (map_ofNat _ 2).symm,←map_mul,←map_mul]
    congr 1
    field_simp <;> ring
  linear_combination -2*C (1/(2*(j:ℂ)))*(sum_poles hj) -
    (Y^j+C (1/(2*(j:ℂ)))*(∑ r∈range j,term j r))*half - const

theorem modes_coeff {j n : ℕ} (hj : 0 < j) (hn : 0 < n) :
    (unrestricted j n:ℂ)=∑ r∈range j,
      (root j r*mode j r/(2*(j:ℂ)))*mode j r^n := by
  rw [←all_coeff,partial_fractions hj,map_add,coeff_C,if_neg hn.ne',zero_add,coeff_C_mul,
    map_sum,mul_sum]
  apply sum_congr rfl
  intro r _
  simp only [term,coeff_C_mul,geometric,coeff_mk]
  ring

end
end Conjectures.MarkedComposition

/-! # Minimal recurrence order from nonzero distinct exponential modes

A polynomial annihilates an integer sequence when its coefficients give
an eventual homogeneous linear recurrence. Each mode of an exponential
sum must be a root, even if the recurrence is only assumed eventually.
-/
namespace Conjectures.ExponentialRecurrence
open Finset Polynomial
noncomputable section

variable {F : Type*} [Field F] {ι : Type*} [DecidableEq ι]

theorem independent (s : Finset ι) (x : ι → F) (hinj : Function.Injective x)
    (c : ι → F) (h : ∀ n : ℕ,∑ i∈s,c i*x i^n=0) :
    ∀ i∈s,c i=0 := by
  induction s using Finset.induction_on generalizing c with
  | empty => simp
  | @insert b s hb ih =>
    have he (n : ℕ) : ∑ i∈s,(c i*(x i-x b))*x i^n=0 := by
      have h0 := h n
      have h1 := h (n+1)
      rw [sum_insert hb] at h0 h1
      have tr : (∑ i∈s,(c i*(x i-x b))*x i^n) =
          (∑ i∈s,c i*x i^(n+1))-x b*∑ i∈s,c i*x i^n := by
        rw [mul_sum,←sum_sub_distrib]
        apply sum_congr rfl
        intro i _
        rw [pow_succ];ring
      rw [tr,pow_succ] at *
      linear_combination h1-x b*h0
    have hs (i : ι) (hi : i∈s) : c i=0 := by
      have hz := ih (fun j => c j*(x j-x b)) he i hi
      refine (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr ?_)
      exact fun e => hb (hinj e ▸ hi)
    intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · have hh := h 0
      rw [sum_insert hb] at hh
      simpa [sum_eq_zero (fun j hj => hs j hj)] using hh
    · exact hs i hi

export OMA.S_oeis_a261781 (annihilates)

variable [Fintype ι] (x w : ι → F) (a : ℕ → ℤ)

theorem combine (p : Polynomial F) (hm : ∀ n,0 < n → (a n:F)=∑ i,w i*x i^n)
    (n : ℕ) (hn : 0 < n) :
    (∑ r∈range (p.natDegree+1),p.coeff r*(a (n+r):F)) =
      ∑ i, (w i*x i^n)*p.eval (x i) := by
  have e (r : ℕ) := hm (n+r) (by omega)
  simp_rw [e,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [eval_eq_sum_range,mul_sum]
  apply sum_congr rfl
  intro r _
  rw [pow_add];ring

theorem annihilates_iff (p : Polynomial F) (hinj : Function.Injective x)
    (hx : ∀ i,x i≠0) (hw : ∀ i,w i≠0) (hm : ∀ n,0 < n → (a n:F)=∑ i,w i*x i^n) :
    annihilates a p ↔ ∀ i,p.eval (x i)=0 := by
  constructor
  · rintro ⟨N,h⟩
    have he (m : ℕ) : ∑ i,((w i*x i^(N+1))*p.eval (x i))*x i^m=0 := by
      have hp := h (N+1+m) (by omega)
      rw [combine x w a p hm _ (by omega)] at hp
      convert hp using 1
      apply sum_congr rfl
      intro i _
      rw [pow_add];ring
    have hh := independent univ x hinj _ he
    intro i
    exact (mul_eq_zero.mp (hh i (mem_univ i))).resolve_left
      (mul_ne_zero (hw i) (pow_ne_zero _ (hx i)))
  · intro h
    refine ⟨1,fun n hn => ?_⟩
    rw [combine x w a p hm n hn]
    simp [h]

theorem lower_bound (p : Polynomial F) (hp : p≠0) (hinj : Function.Injective x)
    (h : ∀ i,p.eval (x i)=0) : Fintype.card ι ≤ p.natDegree := by
  classical
  have hi : (univ.image x).val ⊆ p.roots := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact (mem_roots hp).mpr (h i)
  simpa [card_image_of_injective _ hinj] using card_le_degree_of_subset_roots hi

end
end Conjectures.ExponentialRecurrence

/-! # The exact minimum recurrence order of each column -/
namespace Conjectures.MarkedComposition
open Finset Polynomial
open Conjectures.ExponentialRecurrence
noncomputable section

def amplitude {k : ℕ} (i : Index k) : ℂ :=
  let j := i.1.val+1
  (-1:ℂ)^(k-j)*(k.choose j:ℂ)*(root j i.2.val*mode j i.2.val/(2*(j:ℂ)))

theorem amplitude_ne {k : ℕ} (i : Index k) : amplitude i≠0 := by
  have hj : i.1.val+1 ≤ k := i.1.isLt
  have hc : (k.choose (i.1.val+1):ℂ)≠0 := by exact_mod_cast (Nat.choose_pos hj).ne'
  unfold amplitude
  dsimp only
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) hc)
    (div_ne_zero (mul_ne_zero (root_ne_zero (by omega) _) (mode_ne_zero (by omega) _))
      (mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))))

private theorem no_letters {n : ℕ} (hn : 0 < n) : unrestricted 0 n=0 := by
  cases n with
  | zero => omega
  | succ n => simp [unrestricted,marks]

theorem column_modes (k n : ℕ) (hn : 0 < n) :
    (column k n:ℂ)=∑ i : Index k,amplitude i*freq i^n := by
  unfold column
  push_cast
  rw [sum_range_succ']
  simp only [no_letters hn,Nat.cast_zero,mul_zero,add_zero]
  rw [Fintype.sum_sigma]
  rw [←Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro j _
  rw [modes_coeff (by omega) hn,mul_sum,←Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro r _
  dsimp [amplitude,freq]
  ring

def factor (j : ℕ) : ℤ[X] := C 2*(X-C 1)^j-X^j

private theorem factor_degree (j : ℕ) : (factor j).Monic ∧ (factor j).natDegree=j := by
  have h : ((X-C (1:ℤ))^j).natDegree=j := by rw [natDegree_pow,natDegree_X_sub_C];simp
  have hm : ((X-C (1:ℤ))^j).Monic := (monic_X_sub_C 1).pow j
  have ec : ((X-C (1:ℤ))^j).coeff j=1 := by simpa only [h] using hm.coeff_natDegree
  have coeff : (factor j).coeff j=1 := by rw [factor,coeff_sub,coeff_C_mul,ec,coeff_X_pow_self];norm_num
  have bound : (factor j).natDegree ≤ j := by
    apply (natDegree_sub_le ..).trans
    apply max_le
    · exact (natDegree_C_mul_le ..).trans h.le
    · exact (natDegree_X_pow j).le
  have deg := natDegree_eq_of_le_of_coeff_ne_zero bound (by rw [coeff];norm_num)
  exact ⟨by change (factor j).coeff (factor j).natDegree=1;simpa [deg] using coeff,deg⟩

def characteristicPolynomial (k : ℕ) : ℤ[X] := ∏ j : Fin k,factor (j.val+1)

theorem polynomial_spec (k : ℕ) : (characteristicPolynomial k).Monic ∧
    (characteristicPolynomial k).natDegree=k*(k+1)/2 := by
  constructor
  · exact monic_prod_of_monic _ _ (fun j _ => (factor_degree (j.val+1)).1)
  · rw [characteristicPolynomial,natDegree_prod_of_monic _ _ (fun j _ => (factor_degree (j.val+1)).1),
      ←count_modes,Fintype.card_sigma]
    simp [factor_degree]

private theorem at_root {j : ℕ} (hj : 0 < j) (r : ℕ) :
    ((factor j).map (Int.castRingHom ℂ)).eval (mode j r)=0 := by
  have hn := sub_ne_zero.mpr (root_ne_one hj r).symm
  have h : mode j r-1=root j r*mode j r := by unfold mode;field_simp;ring
  simp [factor,Polynomial.eval_map] 
  <;> change 2*(mode j r-1)^j-mode j r^j=0
  rw [h,mul_pow,root_power hj];ring

theorem order_exact (k : ℕ) : (∃ p : ℤ[X],p.Monic ∧ p.natDegree=k*(k+1)/2 ∧
     annihilates (column k) (p.map (Int.castRingHom ℂ))) ∧
    ∀ p : ℂ[X],p≠0 → annihilates (column k) p → k*(k+1)/2 ≤ p.natDegree := by
  have e := annihilates_iff (@freq k) (@amplitude k) (column k)
  have eqn (p : ℂ[X]) := e p (freq_inj k) (fun i => mode_ne_zero (by omega) _)
    amplitude_ne (column_modes k)
  constructor
  · obtain ⟨hm,hd⟩ := polynomial_spec k
    refine ⟨_,hm,hd,(eqn _).mpr ?_⟩
    intro i
    simp only [characteristicPolynomial,Polynomial.map_prod,Polynomial.eval_prod]
    exact prod_eq_zero (mem_univ i.1) (at_root (by omega) i.2.val)
  · intro p hp ha
    rw [←count_modes]
    exact lower_bound (@freq k) p hp (freq_inj k) ((eqn p).mp ha)

end
end Conjectures.MarkedComposition

/-! # Kotěšovec's marked-composition conjecture

The kth column of OEIS A261781 has minimum recurrence order k(k+1)/2.
For k>0 put s=2^(−1/k). The growth constant is 1/(1−s) and the
leading coefficient is s/(2k(1−s)).
-/
namespace Conjectures.MarkedComposition
open Finset Filter Topology
noncomputable section

export OMA.S_oeis_a261781 (leading)

private def dominant (k : ℕ) : Index (k+1) := ⟨Fin.last k,0⟩

private theorem top_freq (k : ℕ) : freq (dominant k)=(growth (k+1):ℂ) := mode_real _

private theorem top_weight (k : ℕ) : amplitude (dominant k)=(leading (k+1):ℂ) := by
  simp [amplitude,dominant,leading,root,mode_real]

private theorem below_top {k : ℕ} (i : Index (k+1)) (hi : i≠dominant k) :
    ‖freq i‖ < growth (k+1) := by
  rcases i with ⟨j,r⟩
  by_cases e : j.val=k
  · have he : j=Fin.last k := Fin.ext e
    subst j
    have h : r.val≠0 := by
      intro h
      obtain rfl : r=0 := Fin.ext h
      exact hi rfl
    exact mode_strict (by omega) r.isLt h
  · exact (mode_bound (by omega : 0 < j.val+1) r.val).trans_lt
      (growth_strict (by omega) (by have := j.isLt;omega))

theorem column_limit (k : ℕ) (hk : 0 < k) :
    Tendsto (fun n => (column k n:ℝ)/(leading k*growth k^n)) atTop (𝓝 1) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hg := growth_pos (j:=k+1) (by omega)
  have hgc : (growth (k+1):ℂ)≠0 := by exact_mod_cast hg.ne'
  have hc : 0 < leading (k+1) := by
    unfold leading;exact div_pos (mul_pos (radius_pos _) hg) (by positivity)
  have single (i : Index (k+1)) : Tendsto
      (fun n : ℕ => amplitude i*(freq i/(growth (k+1):ℂ))^n)
      atTop (𝓝 (if i=dominant k then amplitude i else 0)) := by
    by_cases h : i=dominant k
    · subst i
      simp [top_freq,hgc]
    · have hnorm : ‖freq i/(growth (k+1):ℂ)‖ < 1 := by
        rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hg,div_lt_one hg]
        exact below_top i h
      simpa [h] using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hnorm).const_mul (amplitude i)
  have res := tendsto_finsetSum univ (fun i _ => single i)
  simp only [sum_ite_eq',mem_univ,if_true,top_weight] at res
  have hcplx : Tendsto (fun n : ℕ => (column (k+1) n:ℂ)/(growth (k+1):ℂ)^n)
      atTop (𝓝 (leading (k+1):ℂ)) := by
    apply res.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [column_modes _ _ hn,sum_div]
    apply sum_congr rfl
    intro i _
    rw [div_pow];ring
  have realLim : Tendsto (fun n : ℕ => (column (k+1) n:ℝ)/growth (k+1)^n)
      atTop (𝓝 (leading (k+1))) := by
    simpa [Function.comp_def,←Complex.ofReal_intCast,←Complex.ofReal_pow,←Complex.ofReal_div]
      using (Complex.continuous_re.tendsto _).comp hcplx
  have answer := realLim.div_const (leading (k+1))
  simp only [div_self hc.ne'] at answer
  refine answer.congr (fun n => ?_)
  dsimp
  ring

end
end Conjectures.MarkedComposition

theorem OMA.solution : type_of% @OMA.S_oeis_a261781.main := fun k hk => ⟨Conjectures.MarkedComposition.order_exact k,Conjectures.MarkedComposition.column_limit k hk⟩
