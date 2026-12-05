import OMAStatements.S_oeis_a358977
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.GCongr
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.Chebyshev

/-! The reciprocal-zeta factor in the visible-point density. -/

namespace Conjectures.Wythoff
open ArithmeticFunction Finset
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
noncomputable section

theorem coprime_indicator (g : ℕ) :
    (∑ d∈g.divisors,(moebius d:ℝ)) = if g=1 then 1 else 0 := by
  have e := DFunLike.congr_fun (coe_moebius_mul_coe_zeta (R:=ℝ)) g
  simpa only [coe_mul_zeta_apply,intCoe_apply,one_apply] using e

theorem mobius_series_value :
    (∑' d : ℕ,(moebius d:ℝ)/(d:ℝ)^2)=6/Real.pi^2 := by
  have hs : 1<(2:ℂ).re := by norm_num
  have h := LSeries_zeta_mul_Lseries_moebius hs
  rw [LSeries_zeta_eq_riemannZeta hs,riemannZeta_two] at h
  have e : LSeries (fun n : ℕ => (moebius n:ℂ)) 2=
      (↑(∑' d : ℕ,(moebius d:ℝ)/(d:ℝ)^2):ℂ) := by
    rw [Complex.ofReal_tsum]
    apply tsum_congr
    intro n
    by_cases hn : n=0
    · simp [hn,LSeries.term]
    · simp [LSeries.term,hn,Complex.cpow_ofNat]
  change ((Real.pi:ℂ)^2/6)*LSeries (fun n : ℕ => (moebius n:ℂ)) 2=1 at h
  rw [e] at h
  have hR : (Real.pi^2/6)*(∑' d : ℕ,(moebius d:ℝ)/(d:ℝ)^2)=1 := by exact_mod_cast h
  apply (eq_div_iff (by positivity : (Real.pi^2:ℝ)≠0)).mpr
  linarith

end
end Conjectures.Wythoff

/-! # Factorial and primorial digit systems with uniformly comparable radices -/
namespace Conjectures.MixedDigit
open Finset
noncomputable section

def width (r : ℕ → ℕ) (i : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => r i * width r (i+1) k

structure Radix where
  r : ℕ → ℕ
  lower : ∀ i, i+2 ≤ r i
  mono : Monotone r
  step_le : ∀ i, r (i+1) ≤ 2*r i
  factors : ∀ k p, p.Prime → (p ∣ width r 0 k ↔ p < r k)

theorem width_end (r : ℕ → ℕ) (i k : ℕ) :
    width r i (k+1)=width r i k*r (i+k) := by
  induction k generalizing i with
  | zero => simp [width]
  | succ k ih =>
    change r i*width r (i+1) (k+1)=r i*width r (i+1) k*r (i+(k+1))
    rw [ih,Nat.mul_assoc,show i+1+k=i+(k+1) by omega]

def weight (R : Radix) (k : ℕ) := width R.r 0 k

theorem weight_next (R : Radix) (k : ℕ) :
    weight R (k+1)=weight R k*R.r k := by simp [weight,width_end]

theorem radix_pos (R : Radix) (i : ℕ) : 0<R.r i := by have := R.lower i; omega

theorem width_pos (R : Radix) (i k : ℕ) : 0<width R.r i k := by
  induction k generalizing i with
  | zero => exact Nat.zero_lt_one
  | succ k ih => exact Nat.mul_pos (radix_pos _ _) (ih _)

def digitSum (R : Radix) (i n : ℕ) : ℕ :=
  if n=0 then 0 else n%R.r i + digitSum R (i+1) (n/R.r i)
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by have := R.lower i; omega)

theorem digits_zero (R : Radix) (i : ℕ) : digitSum R i 0=0 := by rw [digitSum]; simp

theorem digits_step (R : Radix) (i n : ℕ) :
    digitSum R i n = n%R.r i + digitSum R (i+1) (n/R.r i) := by
  rw [digitSum]
  split
  · subst n; simp [digits_zero]
  · rfl

theorem split_digits (R : Radix) (i k q x : ℕ) (hx : x < width R.r i k) :
    digitSum R i (width R.r i k*q+x) = digitSum R i x+digitSum R (i+k) q := by
  induction k generalizing i q x with
  | zero =>
    have : x=0 := by simpa [width] using hx
    simp [this,width,digits_zero]
  | succ k ih =>
    have hp := radix_pos R i
    have hd : x / R.r i < width R.r (i+1) k :=
      (Nat.div_lt_iff_lt_mul hp).mpr (by simpa [width,mul_comm] using hx)
    rw [digits_step R i (width R.r i (k+1)*q+x),digits_step R i x]
    simp only [width,Nat.mul_assoc,Nat.mul_add_mod,Nat.mul_add_div hp]
    rw [ih (i+1) q _ hd,show i+1+k=i+(k+1) by omega]
    omega

theorem upper_sum (R : Radix) (i k n : ℕ) (hn : n<width R.r i k) :
    digitSum R i n ≤ k*R.r (i+k) := by
  induction k generalizing i n with
  | zero =>
    have : n=0 := by simpa [width] using hn
    simp [this,digits_zero]
  | succ k ih =>
    have hp := radix_pos R i
    have hd : n/R.r i < width R.r (i+1) k :=
      (Nat.div_lt_iff_lt_mul hp).mpr (by simpa [width,mul_comm] using hn)
    have b := ih (i+1) _ hd
    have hr := Nat.mod_lt n hp
    have hm := R.mono (show i ≤ i+(k+1) by omega)
    rw [show i+1+k=i+(k+1) by omega] at b
    rw [digits_step,Nat.succ_mul]
    omega

theorem digits_pos (R : Radix) (i n : ℕ) (hn : 0<n) : 0<digitSum R i n := by
  induction n using Nat.strong_induction_on generalizing i with
  | h n ih =>
    rw [digits_step]
    by_cases e : n/R.r i=0
    · have := Nat.mod_add_div n (R.r i)
      rw [e,mul_zero,add_zero] at this
      omega
    · have := ih _ (Nat.div_lt_self hn (by have := R.lower i; omega)) (i+1) (Nat.pos_of_ne_zero e)
      omega

theorem factorial_factors (k p : ℕ) (hp : p.Prime) :
    p∣width (fun i => i+2) 0 k ↔ p<k+2 := by
  induction k with
  | zero => simp [width,hp.not_dvd_one,show ¬p<2 by have := hp.two_le;omega]
  | succ k ih =>
    rw [width_end,hp.dvd_mul,ih,Nat.zero_add]
    constructor
    · rintro (h|h)
      · omega
      · have := Nat.le_of_dvd (by omega : 0<k+2) h; omega
    · intro h
      rcases lt_or_ge p (k+2) with lt|ge
      · exact Or.inl lt
      · have e : p=k+2 := by omega
        exact Or.inr (e ▸ dvd_refl _)

def factorialRadix : Radix where
  r i := i+2
  lower _ := le_rfl
  mono _ _ h := Nat.add_le_add_right h 2
  step_le i := by omega
  factors := factorial_factors

def primeAt (i : ℕ) := Nat.nth Nat.Prime i

theorem primeAt_prime (i : ℕ) : (primeAt i).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i

theorem primeAt_strict : StrictMono primeAt :=
  fun _ _ h => (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mpr h

theorem primeAt_next {q i : ℕ} (hq : q.Prime) (h : primeAt i<q) : primeAt (i+1)≤q := by
  have eq : primeAt (Nat.count Nat.Prime q)=q := Nat.nth_count hq
  rw [← eq] at h ⊢
  exact primeAt_strict.monotone (primeAt_strict.lt_iff_lt.mp h)

theorem primorial_factors (k p : ℕ) (hp : p.Prime) :
    p∣width primeAt 0 k ↔ p<primeAt k := by
  induction k with
  | zero => simp [width,hp.not_dvd_one,primeAt,Nat.nth_prime_zero_eq_two,
      show ¬p<2 by have := hp.two_le;omega]
  | succ k ih =>
    rw [width_end,hp.dvd_mul,ih,Nat.zero_add,Nat.prime_dvd_prime_iff_eq hp (primeAt_prime _)]
    have hs : primeAt k < primeAt (k+1) := primeAt_strict (Nat.lt_succ_self k)
    constructor
    · rintro (lt|rfl) <;> omega
    · intro h
      rcases lt_trichotomy p (primeAt k) with h1|h1|h1
      · exact Or.inl h1
      · exact Or.inr h1
      · exact (Nat.not_le_of_lt h (primeAt_next hp h1)).elim

def primorialRadix : Radix where
  r := primeAt
  lower i := by
    induction i with
    | zero => simp [primeAt,Nat.nth_prime_zero_eq_two]
    | succ i ih => exact lt_of_le_of_lt ih (primeAt_strict (Nat.lt_succ_self i))
  mono := StrictMono.monotone primeAt_strict
  step_le i := by
    obtain ⟨p,hp,hi,hu⟩ := Nat.exists_prime_lt_and_le_two_mul (primeAt i) (primeAt_prime i).ne_zero
    exact (primeAt_next hp hi).trans hu
  factors := primorial_factors

end
end Conjectures.MixedDigit

/-! # Counting residue classes in mixed-radix blocks -/
namespace Conjectures.MixedDigit
open Finset
noncomputable section

open Classical in
def mark (P : Prop) : ℝ := if P then 1 else 0

theorem mark_nonneg (P : Prop) : 0≤mark P := by unfold mark; split <;> norm_num
theorem mark_le_one (P : Prop) : mark P≤1 := by unfold mark; split <;> norm_num

theorem mark_and (P Q : Prop) : mark (P ∧ Q)=mark P*mark Q := by
  by_cases h : P <;> by_cases e : Q <;> simp [mark,h,e]

theorem blocks_sum (f : ℕ → ℝ) (q w : ℕ) :
    ∑ n∈range (q*w),f n = ∑ j∈range q,∑ x∈range w,f (w*j+x) := by
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ,Nat.mul_comm q w]

theorem residue_period (d a : ℕ) (hd : 0<d) :
    ∑ u∈range d, mark (d ∣ a+u) = 1 := by
  letI : NeZero d := ⟨hd.ne'⟩
  let v := (-(a:ZMod d)).val
  have hv : v<d := ZMod.val_lt _
  have he : (v:ZMod d)= -(a:ZMod d) := ZMod.natCast_zmod_val _
  have hdv : d∣a+v := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    rw [he,add_neg_cancel]
  rw [sum_eq_single v]
  · simp [mark,hdv]
  · intro b hb hne
    have h : ¬ d∣a+b := by
      intro h
      have e := (ZMod.natCast_eq_zero_iff _ _).mpr h
      push_cast at e
      have eq : (b:ZMod d) = (v:ZMod d) := by rw [he]; exact eq_neg_of_add_eq_zero_right e
      have := congrArg ZMod.val eq
      apply hne
      simpa [ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp hb),Nat.mod_eq_of_lt hv] using this
    simp [mark,h]
  · exact fun h => (h (mem_range.mpr hv)).elim

theorem full_residues (d a q : ℕ) (hd : 0<d) :
    ∑ u∈range (q*d), mark (d∣a+u) = q := by
  rw [blocks_sum]
  have h (j : ℕ) : (∑ u∈range d,mark (d∣a+(d*j+u)))=1 := by
    simpa only [Nat.add_assoc] using residue_period d (a+d*j) hd
  simp_rw [h]
  simp

theorem residue_error (d a L : ℕ) (hd : 0<d) :
    |(∑ u∈range L,mark (d∣a+u)) - (L:ℝ)/d| ≤ 1 := by
  let q := L/d
  let r := L%d
  have e : q*d+r=L := Nat.div_add_mod' L d
  have hr : r<d := Nat.mod_lt _ hd
  have hd' : (0:ℝ)<d := by exact_mod_cast hd
  have hrr : (r:ℝ)/d ≤ 1 := (div_le_one hd').mpr (by exact_mod_cast hr.le)
  have part := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun u => mark (d∣(a+q*d)+u))
    (range_mono hr.le) (fun _ _ _ => mark_nonneg _)
  rw [residue_period d _ hd] at part
  have p0 : 0 ≤ ∑ u∈range r, mark (d∣(a+q*d)+u) := sum_nonneg fun _ _ => mark_nonneg _
  have eql : (L:ℝ)/d=q+(r:ℝ)/d := by
    have eq : (q:ℝ)*d+r=L := by exact_mod_cast e
    rw [← eq,add_div,mul_div_cancel_right₀ _ hd'.ne']
  conv_lhs => arg 1;lhs;rw [← e,sum_range_add,full_residues d a q hd]
  simp only [← Nat.add_assoc] at *
  rw [eql,abs_le]
  constructor <;> linarith [show 0≤(r:ℝ)/d by positivity]

end
end Conjectures.MixedDigit

/-! # Joint divisibility by a divisor of the lower place value -/
namespace Conjectures.MixedDigit
open Finset
noncomputable section

def both (R : Radix) (d n : ℕ) : ℝ := mark (d∣n ∧ d∣digitSum R 0 n)

def total (f : ℕ → ℝ) (L H : ℕ) := ∑ j∈range L,f (L*H+j)

theorem total_nonneg {f : ℕ → ℝ} (h : ∀ n, 0≤f n) (L H : ℕ) : 0≤total f L H :=
  sum_nonneg fun n _ => h _

theorem both_nonneg (R : Radix) (d n : ℕ) : 0≤both R d n := mark_nonneg _
theorem both_le (R : Radix) (d n : ℕ) : both R d n ≤ 1 := mark_le_one _

theorem small_block (R : Radix) (k H d : ℕ) (hd : 0<d) (hw : d∣weight R k) :
    |total (both R d) (weight R (k+1)) H - (weight R (k+1):ℝ)/d^2| ≤ (weight R k:ℝ)/d := by
  let W := weight R k
  let r := R.r k
  have hr := radix_pos R k
  have hd' : (0:ℝ)<d := by exact_mod_cast hd
  have split (u x : ℕ) (hu : u<r) (hx : x<W) :
      both R d (weight R (k+1)*H+(W*u+x)) =
      mark (d∣x)*mark (d∣(digitSum R 0 x+digitSum R (k+1) H)+u) := by
    have ep : weight R (k+1)*H+(W*u+x)=W*(r*H+u)+x := by
      rw [weight_next];dsimp [W,r];ring
    have ds := split_digits R 0 k (r*H+u) x hx
    change digitSum R 0 (W*(r*H+u)+x)=_ at ds
    rw [both,ep,mark_and,ds,Nat.zero_add,digits_step R k (r*H+u)]
    have dm := dvd_mul_of_dvd_left hw (r*H+u)
    rw [Nat.dvd_add_right dm]
    simp only [r,Nat.mul_add_mod,Nat.mul_add_div hr,Nat.mod_eq_of_lt hu,Nat.div_eq_of_lt hu,
      Nat.add_zero]
    simp only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  have count₀ : ∑ x∈range W,mark (d∣x)=(W:ℝ)/d := by
    obtain ⟨q,eq⟩ := hw
    change W=d*q at eq
    have qd : W=q*d := eq.trans (Nat.mul_comm _ _)
    have h := full_residues d 0 q hd
    rw [← qd] at h
    simpa only [Nat.zero_add] using h.trans (by rw [qd];push_cast;field_simp)
  let A := fun x => ∑ u∈range r, mark (d∣(digitSum R 0 x+digitSum R (k+1) H)+u)
  have expand : total (both R d) (weight R (k+1)) H =
      ∑ x∈range W,mark (d∣x)*A x := by
    unfold total
    conv_lhs => arg 1;rw [weight_next,Nat.mul_comm]
    rw [blocks_sum,sum_comm]
    apply sum_congr rfl
    intro x hx
    dsimp only [A]
    rw [mul_sum]
    exact sum_congr rfl fun u hu => split u x (mem_range.mp hu) (mem_range.mp hx)
  have center : (weight R (k+1):ℝ)/d^2 = ∑ x∈range W,mark (d∣x)*((r:ℝ)/d) := by
    rw [← sum_mul,count₀,weight_next]
    push_cast
    dsimp [W,r]
    field_simp
  rw [expand,center,← sum_sub_distrib]
  calc
    _ ≤ ∑ x∈range W,|mark (d∣x)*A x-mark (d∣x)*((r:ℝ)/d)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ x∈range W,mark (d∣x) := by
      apply sum_le_sum
      intro x _
      rw [← mul_sub,abs_mul,abs_of_nonneg (mark_nonneg _)]
      exact (mul_le_mul_of_nonneg_left (residue_error d _ r hd) (mark_nonneg _)).trans_eq (mul_one _)
    _ = _ := count₀

end
end Conjectures.MixedDigit

/-! # Common large prime divisors occupy at most two places in each digit rectangle -/
namespace Conjectures.MixedDigit
open Finset
noncomputable section

private theorem grid_bound (W r s A C p : ℕ) (hp : p.Prime) (hW : ¬p∣W) (hr : 1<r)
    (hrp : r≤p) (hs : s≤2*p) :
    (∑ v∈range s,∑ u∈range r,mark (p∣A+W*(u+r*v) ∧ p∣C+u+v)) ≤ 2 := by
  letI : Fact p.Prime := ⟨hp⟩
  let pick := fun z : ℕ×ℕ => p∣A+W*(z.2+r*z.1) ∧ p∣C+z.2+z.1
  let cells := ((range s) ×ˢ (range r)).filter pick
  have neq : (r:ZMod p) ≠ 1 := by
    intro e
    have eq := (ZMod.natCast_eq_natCast_iff' r 1 p).mp (by simpa using e)
    rw [Nat.mod_eq_of_lt hp.one_lt] at eq
    rcases eq_or_lt_of_le hrp with h|h
    · simp [h] at eq
    · rw [Nat.mod_eq_of_lt h] at eq;omega
  have W0 : (W:ZMod p) ≠ 0 := fun e => hW ((ZMod.natCast_eq_zero_iff _ _).mp e)
  have conn {u v u' v' : ℕ} (h1 : pick (v,u)) (h2 : pick (v',u')) :
      (v:ZMod p)=(v':ZMod p) ∧ (u:ZMod p)=(u':ZMod p) := by
    have e1 := (ZMod.natCast_eq_zero_iff _ _).mpr h1.1
    have e2 := (ZMod.natCast_eq_zero_iff _ _).mpr h2.1
    have f1 := (ZMod.natCast_eq_zero_iff _ _).mpr h1.2
    have f2 := (ZMod.natCast_eq_zero_iff _ _).mpr h2.2
    dsimp only at e1 e2 f1 f2
    push_cast at e1 e2 f1 f2
    have ez : (W:ZMod p)*((r:ZMod p)-1)*((v:ZMod p)-v')=0 := by
      linear_combination e1-e2-(W:ZMod p)*(f1-f2)
    have ev := sub_eq_zero.mp ((mul_eq_zero.mp ez).resolve_left (mul_ne_zero W0 (sub_ne_zero.mpr neq)))
    refine ⟨ev,?_⟩
    rw [ev] at f1
    linear_combination f1-f2
  have card : cells.card ≤ (range 2).card := by
    apply Finset.card_le_card_of_injOn (fun z : ℕ×ℕ => z.1/p)
    · rintro ⟨v,u⟩ hz
      have hrange := (mem_product.mp (mem_filter.mp hz).1).1
      apply mem_range.mpr
      exact (Nat.div_lt_iff_lt_mul hp.pos).mpr (by have := mem_range.mp hrange; omega)
    · rintro ⟨v,u⟩ hv ⟨v',u'⟩ hv' eq
      have H := conn (mem_filter.mp hv).2 (mem_filter.mp hv').2
      have ev := (ZMod.natCast_eq_natCast_iff' _ _ _).mp H.1
      have eu := (ZMod.natCast_eq_natCast_iff' _ _ _).mp H.2
      change v/p=v'/p at eq
      have lv := Nat.div_add_mod v p
      have lv' := Nat.div_add_mod v' p
      have eu₁ := (mem_range.mp (mem_product.mp (mem_filter.mp hv).1).2).trans_le hrp
      have eu₂ := (mem_range.mp (mem_product.mp (mem_filter.mp hv').1).2).trans_le hrp
      rw [Nat.mod_eq_of_lt eu₁,Nat.mod_eq_of_lt eu₂] at eu
      rw [eq,ev] at lv
      exact Prod.ext (by omega) eu
  have rep : (cells.card:ℝ) = ∑ v∈range s,∑ u∈range r,mark (pick (v,u)) := by
    rw [← sum_product',show (cells.card:ℝ)=_ from Finset.natCast_card_filter _ _]
    apply sum_congr rfl
    intro z _
    by_cases h : pick z <;> simp_all [mark,pick]
  rw [← rep]
  exact_mod_cast (by simpa using card : cells.card ≤ 2)

theorem large_block (R : Radix) (k H p : ℕ) (hp : p.Prime) (hpR : R.r k≤p) :
    total (both R p) (weight R (k+2)) H ≤ 2*weight R k := by
  let W := weight R k
  let r := R.r k
  let s := R.r (k+1)
  let L := weight R (k+2)
  have hr := radix_pos R k
  have hs := radix_pos R (k+1)
  have eL : L=s*(r*W) := by dsimp [L,W,r,s];rw [weight_next,weight_next];ring
  have hW : ¬p∣W := fun h => (Nat.not_lt_of_ge hpR) ((R.factors k p hp).mp h)
  have entry (v u x : ℕ) (hv : v<s) (hu : u<r) (hx : x<W) :
      both R p (L*H+(r*W*v+(W*u+x))) =
      mark (p∣(L*H+x)+W*(u+r*v) ∧ p∣(digitSum R 0 x+digitSum R (k+2) H)+u+v) := by
    have idx : L*H+(r*W*v+(W*u+x))=W*(r*(s*H+v)+u)+x := by rw [eL];ring
    have ds := split_digits R 0 k (r*(s*H+v)+u) x hx
    rw [Nat.zero_add,digits_step R k (r*(s*H+v)+u)] at ds
    simp only [r,Nat.mul_add_mod,Nat.mul_add_div hr,Nat.mod_eq_of_lt hu,Nat.div_eq_of_lt hu,
      Nat.add_zero] at ds
    rw [digits_step R (k+1) (s*H+v)] at ds
    simp only [s,Nat.mul_add_mod,Nat.mul_add_div hs,Nat.mod_eq_of_lt hv,Nat.div_eq_of_lt hv,
      Nat.add_zero] at ds
    change digitSum R 0 (W*(r*(s*H+v)+u)+x)=_ at ds
    unfold both
    rw [idx,ds,← idx]
    congr 1
    have eq : L*H+(r*W*v+(W*u+x))=L*H+x+W*(u+r*v) := by ring
    rw [eq]
    simp only [show k+1+1=k+2 by omega,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  have expand : total (both R p) L H =
      ∑ x∈range W,∑ v∈range s,∑ u∈range r,
      mark (p∣(L*H+x)+W*(u+r*v) ∧ p∣(digitSum R 0 x+digitSum R (k+2) H)+u+v) := by
    unfold total
    conv_lhs => arg 1;rw [eL]
    rw [blocks_sum]
    simp_rw [blocks_sum (q:=r) (w:=W)]
    calc
      _ = ∑ v∈range s,∑ u∈range r,∑ x∈range W,
            mark (p∣(L*H+x)+W*(u+r*v) ∧ p∣(digitSum R 0 x+digitSum R (k+2) H)+u+v) :=
        sum_congr rfl fun v hv => sum_congr rfl fun u hu => sum_congr rfl fun x hx =>
          entry v u x (mem_range.mp hv) (mem_range.mp hu) (mem_range.mp hx)
      _ = _ := by
        conv_lhs => rw [← sum_product',sum_comm]
        apply sum_congr rfl
        intro x _
        rw [sum_product]
  change total _ L H ≤ _
  rw [expand]
  calc
    _ ≤ ∑ _x∈range W,(2:ℝ) := sum_le_sum fun x _ =>
      grid_bound W r s _ _ p hp hW (by have := R.lower k;dsimp [r];omega) hpR
        ((R.step_le k).trans (Nat.mul_le_mul_left 2 hpR))
    _ = _ := by simp [W,mul_comm]

end
end Conjectures.MixedDigit

/-! # Passing from complete blocks to arbitrary initial intervals -/
namespace Conjectures.MixedDigit
open Finset Filter Topology
noncomputable section

def mean (f : ℕ → ℝ) (N : ℕ) := (∑ n∈range N,f n)/N

theorem mean_upper (f : ℕ → ℝ) {N w : ℕ} (hN : 0<N) (hw : 0<w) {c : ℝ} (hc : 0≤c)
    (hi : ∀ n<N, f n ≤ 1) (hb : ∀ j<N/w, total f w j ≤ w*c) :
    mean f N ≤ c+(w:ℝ)/N := by
  let q := N/w
  let u := N%w
  have e : q*w+u=N := Nat.div_add_mod' N w
  have hu : u<w := Nat.mod_lt _ hw
  have block : (∑ j∈range q,total f w j) ≤ (q:ℝ)*(w*c) := by
    simpa using sum_le_sum (s:=range q) (fun j hj => hb j (mem_range.mp hj))
  have rem : (∑ n∈range u,f (q*w+n)) ≤ (u:ℝ) := by
    simpa using sum_le_sum (s:=range u) (fun n hn => hi (q*w+n) (by have := mem_range.mp hn; omega))
  have er : (q:ℝ)*w+u=N := by exact_mod_cast e
  have u' : (u:ℝ)≤w := by exact_mod_cast hu.le
  rw [mean,div_le_iff₀ (by exact_mod_cast hN : (0:ℝ)<N)]
  rw [add_mul,div_mul_cancel₀ _ (by exact_mod_cast hN.ne' : (N:ℝ)≠0)]
  conv_lhs => arg 1;rw [← e]
  rw [sum_range_add,blocks_sum]
  change (∑ j∈range q,total f w j)+(∑ n∈range u,f (q*w+n)) ≤ _
  nlinarith [mul_nonneg (Nat.cast_nonneg u : (0:ℝ)≤u) hc]

theorem mean_error (f : ℕ → ℝ) {N w : ℕ} (hN : 0<N) (hw : 0<w)
    {c δ : ℝ} (hc : 0≤c) (hc1 : c≤1) (hδ : 0≤δ)
    (hi : ∀ n, 0≤f n ∧ f n≤1) (hb : ∀ j, |total f w j-w*c| ≤ w*δ) :
    |mean f N-c| ≤ δ+(w:ℝ)/N := by
  have upper := mean_upper f hN hw (c:=c+δ) (by linarith) (fun n _ => (hi n).2) (by
    intro j _
    have h := (abs_le.mp (hb j)).2
    linarith)
  let g := fun n => 1-f n
  have lower := mean_upper g hN hw (c:=1-c+δ) (by linarith) (fun n _ => by
    dsimp [g]; linarith [(hi n).1]) (by
    intro j _
    have h := (abs_le.mp (hb j)).1
    have e : total g w j=w-total f w j := by simp [total,g,sum_sub_distrib]
    rw [e]; linarith)
  have eg : mean g N=1-mean f N := by
    simp [mean,g,sum_sub_distrib,sub_div,(show (N:ℝ)≠0 by exact_mod_cast hN.ne')]
  rw [eg] at lower
  rw [abs_le]; constructor <;> linarith

theorem weight_pos (R : Radix) (k : ℕ) : 0<weight R k := width_pos R 0 k

theorem weight_strict (R : Radix) : StrictMono (weight R) := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [weight_next]
  exact lt_mul_of_one_lt_right (weight_pos R k) (by have := R.lower k;omega)

theorem weight_dvd (R : Radix) {i j : ℕ} (h : i≤j) : weight R i∣weight R j := by
  induction j,h using Nat.le_induction with
  | base => exact dvd_rfl
  | succ n _ ih => rw [weight_next]; exact ih.trans (dvd_mul_right _ _)

theorem level_exists (R : Radix) (N : ℕ) : ∃ j, N<weight R (j+4) := by
  exact ⟨N,lt_of_lt_of_le (by omega : N<N+4) ((weight_strict R).id_le _)⟩

def level (R : Radix) (N : ℕ) := Nat.find (level_exists R N)

theorem band_upper (R : Radix) (N : ℕ) : N<weight R (level R N+4) := Nat.find_spec (level_exists R N)

theorem band_lower (R : Radix) {N : ℕ} (hN : weight R 3≤N) : weight R (level R N+3)≤N := by
  cases e : level R N with
  | zero => simpa using hN
  | succ k =>
    have h : ¬N<weight R (k+4) := Nat.find_min (level_exists R N) (by change k<level R N;omega)
    exact Nat.le_of_not_gt h

theorem level_limit (R : Radix) : Tendsto (level R) atTop atTop := by
  apply tendsto_atTop.2
  intro K
  filter_upwards [eventually_ge_atTop (weight R (K+4))] with N hN
  have e := band_upper R N
  have := (weight_strict R).lt_iff_lt.mp (hN.trans_lt e)
  omega

theorem radix_limit (R : Radix) : Tendsto (fun N => R.r (level R N)) atTop atTop :=
  tendsto_atTop_mono (fun N => by have := R.lower (level R N);omega) (level_limit R)

end
end Conjectures.MixedDigit

/-! # Limiting joint divisibility for every fixed divisor of a place value -/
namespace Conjectures.MixedDigit
open Finset Filter Topology
noncomputable section

def invsq (d : ℕ) : ℝ := 1/(d:ℝ)^2

theorem invsq_nonneg (d : ℕ) : 0 ≤ invsq d := by unfold invsq; positivity

theorem invsq_le_one (d : ℕ) (hd : 0<d) : invsq d≤1 := by
  have h : (1:ℝ)≤d := by exact_mod_cast hd
  exact (div_le_one (by positivity : (0:ℝ)<(d:ℝ)^2)).mpr (by nlinarith)

theorem width_fraction (R : Radix) {N k j : ℕ} (hN : weight R (k+3)≤N) (hj : j≤k+2)
    (hkj : k≤j) : (weight R j:ℝ)/N ≤ 1/(R.r k:ℝ) := by
  have pos := (weight_pos R (k+3)).trans_le hN
  have hp := radix_pos R k
  have hr : weight R j*R.r k ≤ N := calc
    _ ≤ weight R j*R.r j := Nat.mul_le_mul_left _ (R.mono hkj)
    _ = weight R (j+1) := (weight_next R j).symm
    _ ≤ weight R (k+3) := (weight_strict R).monotone (by omega)
    _ ≤ N := hN
  apply (div_le_div_iff₀ (by exact_mod_cast pos) (by exact_mod_cast hp)).mpr
  simpa using (show (weight R j:ℝ)*R.r k ≤ N by exact_mod_cast hr)

theorem inv_radix_limit (R : Radix) :
    Tendsto (fun N => 1/(R.r (level R N):ℝ)) atTop (𝓝 0) := by
  have top : Tendsto (fun N => (R.r (level R N):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (radix_limit R)
  simpa only [Function.comp_def,one_div] using tendsto_inv_atTop_zero.comp top

theorem divisor_converges (R : Radix) {d K : ℕ} (hd : 0<d) (hK : d∣weight R K) :
    Tendsto (mean (both R d)) atTop (𝓝 (invsq d)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have lim := (inv_radix_limit R).const_mul 2
  have small : ∀ᶠ N in atTop, 2*(1/(R.r (level R N):ℝ))<ε :=
    (show Tendsto (fun N => 2*(1/(R.r (level R N):ℝ))) atTop (𝓝 0) by simpa using lim).eventually_lt_const hε
  filter_upwards [small,eventually_ge_atTop (weight R 3),(level_limit R).eventually_ge_atTop K]
    with N hsmall hN hlevel
  let k := level R N
  have w0 := weight_pos R (k+1)
  have r0 := radix_pos R k
  have dr : (1:ℝ)≤d := by exact_mod_cast hd
  have Wb := band_lower R hN
  have npos := (weight_pos R 3).trans_le hN
  have hdw : d∣weight R k := hK.trans (weight_dvd R hlevel)
  have loc (H : ℕ) :
      |total (both R d) (weight R (k+1)) H-(weight R (k+1):ℝ)*invsq d| ≤
        (weight R (k+1):ℝ)*(1/(R.r k:ℝ)) := by
    have B := small_block R k H d hd hdw
    rw [invsq,mul_one_div]
    apply B.trans
    rw [weight_next];push_cast
    have nz : (R.r k:ℝ)≠0 := by exact_mod_cast r0.ne'
    field_simp
    exact le_mul_of_one_le_right (by positivity) dr
  have b := mean_error (both R d) npos w0 (invsq_nonneg d) (invsq_le_one d hd)
    (by positivity : 0≤1/(R.r k:ℝ)) (fun n => ⟨both_nonneg _ _ _,both_le _ _ _⟩) loc
  have hwidth := width_fraction R (j:=k+1) Wb (by omega) (by omega)
  rw [Real.dist_eq]
  change 2*(1/(R.r k:ℝ))<ε at hsmall
  linarith

end
end Conjectures.MixedDigit

/-! # Finite sieving of the mixed-radix digit sum -/
namespace Conjectures.MixedDigit
open Finset Filter ArithmeticFunction Topology
noncomputable section

def passed (R : Radix) (K n : ℕ) : ℝ :=
  mark ((Nat.gcd n (digitSum R 0 n)).Coprime (weight R K))

def visible (R : Radix) (n : ℕ) : ℝ := mark (n.Coprime (digitSum R 0 n))

def sieveValue (R : Radix) (K : ℕ) :=
  ∑ d∈(weight R K).divisors, (moebius d:ℝ)*invsq d

theorem passed_formula (R : Radix) (K n : ℕ) : passed R K n =
    ∑ d∈(weight R K).divisors, (moebius d:ℝ)*both R d n := by
  let W := weight R K
  let D := digitSum R 0 n
  let g := Nat.gcd (Nat.gcd n D) W
  have hw : W≠0 := (weight_pos R K).ne'
  have hg : g≠0 := (Nat.gcd_pos_of_pos_right _ (weight_pos R K)).ne'
  have fs : W.divisors.filter (fun d => d∣n ∧ d∣D)=g.divisors := by
    ext d
    simp only [mem_filter,Nat.mem_divisors,hw,hg,ne_eq,not_false_eq_true,and_true,g,Nat.dvd_gcd_iff]
    tauto
  have F := Conjectures.Wythoff.coprime_indicator g
  change mark (g=1) = _
  have e : mark (g=1) = ∑ d∈g.divisors,(moebius d:ℝ) := by
    rw [F]; by_cases h : g=1 <;> simp [mark,h]
  rw [e,← fs,sum_filter]
  apply sum_congr rfl
  intro d _
  by_cases h : d∣n ∧ d∣D <;> simp [both,mark,D] at h ⊢ <;> simp_all [D]

theorem passed_mean (R : Radix) (K N : ℕ) : mean (passed R K) N =
    ∑ d∈(weight R K).divisors, (moebius d:ℝ)*mean (both R d) N := by
  simp only [mean,passed_formula,sum_comm (s:=range N),sum_div,mul_div_assoc,← mul_sum]

theorem passed_limit (R : Radix) (K : ℕ) :
    Tendsto (mean (passed R K)) atTop (𝓝 (sieveValue R K)) := by
  simp only [funext (passed_mean R K),sieveValue]
  apply tendsto_finsetSum
  intro d hd
  exact (divisor_converges R (Nat.pos_of_mem_divisors hd) (Nat.dvd_of_mem_divisors hd)).const_mul _

theorem squarefree_caught (R : Radix) {d K : ℕ} (hd : Squarefree d) (hK : d ≤ K) :
    d∣weight R K := by
  rw [← Nat.prod_primeFactors_of_squarefree hd]
  apply (Nat.prod_primeFactors_dvd_iff (weight_pos R K).ne').mpr
  intro p hp
  obtain ⟨prime,dv,hn⟩ := Nat.mem_primeFactors.mp hp
  have le := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) dv
  exact Nat.mem_primeFactors.mpr ⟨prime,(R.factors K p prime).mpr
    (by have := R.lower K;omega),(weight_pos R K).ne'⟩

theorem sieve_limit (R : Radix) : Tendsto (sieveValue R) atTop (𝓝 (6/Real.pi^2)) := by
  let f := fun K d : ℕ => if d∣weight R K then (moebius d:ℝ)*invsq d else 0
  have hs : Summable invsq := by exact (show Summable (fun n : ℕ => ((n:ℝ)^2)⁻¹) from Real.summable_nat_pow_inv.mpr (by decide : 1<2)) |>.congr (fun n => by simp only [invsq,one_div])
  have h : Tendsto (fun K => ∑' d, f K d) atTop (𝓝 (∑' d, (moebius d:ℝ)*invsq d)) := by
    apply tendsto_tsum_of_dominated_convergence hs
    · intro d
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop d] with K hK
      by_cases hsq : Squarefree d
      · simp [f,squarefree_caught R hsq hK]
      · simp [f,moebius_eq_zero_of_not_squarefree hsq]
    · apply Eventually.of_forall
      intro K d
      dsimp [f]
      split
      · rw [abs_mul,abs_of_nonneg (invsq_nonneg _)]
        have m : |(moebius d:ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n:=d))
        simpa using mul_le_mul_of_nonneg_right m (invsq_nonneg d)
      · simpa using invsq_nonneg d
  have eq (K : ℕ) : (∑' d, f K d)=sieveValue R K := by
    rw [tsum_eq_sum (s:=(weight R K).divisors) (fun d hd => by
      have nd : ¬d∣weight R K := fun dv => hd (Nat.mem_divisors.mpr ⟨dv,(weight_pos R K).ne'⟩)
      simp [f,nd])]
    apply sum_congr rfl
    intro d hd
    simp [f,Nat.dvd_of_mem_divisors hd]
  simp_rw [eq] at h
  simpa only [invsq,mul_one_div,Conjectures.Wythoff.mobius_series_value] using h

end
end Conjectures.MixedDigit

/-! # A uniform tail bound for common prime divisors -/
namespace Conjectures.MixedDigit
open Finset Filter Topology
noncomputable section

def bigHit (R : Radix) (cut n : ℕ) : ℝ := mark (0<n ∧
  ∃ p, p.Prime ∧ cut≤p ∧ p∣n ∧ p∣digitSum R 0 n)

def cutoff (R : Radix) (k : ℕ) := 32*(R.r k)^2

def tailSq (cut : ℕ) := ∑' d : ℕ, if cut≤d then invsq d else 0

theorem summable_sq : Summable invsq := by
  exact (show Summable (fun n : ℕ => ((n:ℝ)^2)⁻¹) from Real.summable_nat_pow_inv.mpr (by decide : 1<2)) |>.congr (fun n => by simp only [invsq,one_div])

theorem summable_tail (b : ℕ) : Summable (fun d : ℕ => if b≤d then invsq d else 0) :=
  Summable.of_nonneg_of_le (fun _ => by split <;> simp [invsq_nonneg])
    (fun _ => by split <;> simp [invsq_nonneg]) summable_sq

theorem tailSq_nonneg (b : ℕ) : 0 ≤ tailSq b := tsum_nonneg (fun d => by split <;> simp [invsq_nonneg])

theorem cutoff_sum (R : Radix) {k n : ℕ} (hn : n<weight R (k+4)) :
    digitSum R 0 n ≤ cutoff R k := by
  have b := upper_sum R 0 (k+4) n hn
  simp only [Nat.zero_add] at b
  have r0 := R.lower k
  have r1 := R.step_le k
  have r2 := R.step_le (k+1)
  have r3 := R.step_le (k+2)
  have r4 := R.step_le (k+3)
  change R.r (k+2)≤2*R.r (k+1) at r2
  change R.r (k+3)≤2*R.r (k+2) at r3
  change R.r (k+4)≤2*R.r (k+3) at r4
  have a : k+4≤2*R.r k := by omega
  have c : R.r (k+4)≤16*R.r k := by omega
  exact b.trans ((Nat.mul_le_mul a c).trans_eq (by dsimp [cutoff];ring))

theorem total_mul (f : ℕ → ℝ) (w s H : ℕ) :
    total f (w*s) H = ∑ v∈range s,total f w (s*H+v) := by
  unfold total
  conv_lhs => arg 1;rw [Nat.mul_comm]
  rw [blocks_sum]
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro x _
  congr 1
  ring

theorem small_wide (R : Radix) (k H p : ℕ) (hp : p.Prime) (hr : p<R.r k) :
    total (both R p) (weight R (k+2)) H ≤ (weight R (k+2):ℝ)*(2*invsq p) := by
  let w := weight R (k+1)
  let s := R.r (k+1)
  have hw := (R.factors k p hp).mpr hr
  have hp0 : (0:ℝ)<p := by exact_mod_cast hp.pos
  have hrp : (p:ℝ)≤R.r k := by exact_mod_cast hr.le
  have each (v : ℕ) : total (both R p) w (s*H+v) ≤ w*(2*invsq p) := by
    have b := (abs_le.mp (small_block R k (s*H+v) p hp.pos hw)).2
    have er : (weight R k:ℝ)/p ≤ w/p^2 := by
      dsimp [w];rw [weight_next];push_cast
      field_simp
      exact mul_le_mul_of_nonneg_left hrp (by positivity)
    rw [show (w:ℝ)*(2*invsq p)=2*((w:ℝ)/p^2) by unfold invsq;ring]
    dsimp only [w] at *
    linarith
  have e : weight R (k+2)=w*s := weight_next R (k+1)
  rw [e,total_mul]
  calc
    _ ≤ ∑ _v∈range s,(w:ℝ)*(2*invsq p) := sum_le_sum fun v _ => each v
    _ = _ := by simp;push_cast;ring

theorem bad_block (R : Radix) (k cut H N : ℕ) (hN : N<weight R (k+4))
    (hH : H<N/weight R (k+2)) :
    total (bigHit R cut) (weight R (k+2)) H ≤
      (weight R (k+2):ℝ)*(2*tailSq cut)+(2*weight R k)*Nat.primeCounting (cutoff R k) := by
  let L := weight R (k+2)
  let D := cutoff R k
  let S := (Nat.primesLE D).filter (fun p => cut≤p ∧ p<R.r k)
  let B := (Nat.primesLE D).filter (fun p => R.r k≤p)
  have small_mem {p : ℕ} (h : p∈S) := (mem_filter.mp h).2
  have sp {p : ℕ} (h : p∈S) := (Nat.mem_primesLE.mp (mem_filter.mp h).1)
  have bp {p : ℕ} (h : p∈B) := (Nat.mem_primesLE.mp (mem_filter.mp h).1)
  have posS (n : ℕ) : 0 ≤ ∑ p∈S,both R p n := sum_nonneg fun _ _ => both_nonneg _ _ _
  have posB (n : ℕ) : 0 ≤ ∑ p∈B,both R p n := sum_nonneg fun _ _ => both_nonneg _ _ _
  have point (n : ℕ) (hn : n<N) :
      bigHit R cut n ≤ (∑ p∈S,both R p n)+∑ p∈B,both R p n := by
    unfold bigHit mark
    split
    · rename_i ht
      obtain ⟨nz,p,hp,hcut,hpn,hpd⟩ := ht
      have hd : p≤D := (Nat.le_of_dvd (digits_pos R 0 n nz) hpd).trans (cutoff_sum R (hn.trans hN))
      have pr : p∈Nat.primesLE D := Nat.mem_primesLE.mpr ⟨hd,hp⟩
      have one : both R p n=1 := by simp [both,mark,hpn,hpd]
      by_cases he : p<R.r k
      · have h := Finset.single_le_sum (f:=fun q => both R q n)
          (fun _ _ => both_nonneg _ _ _) (show p∈S from mem_filter.mpr ⟨pr,hcut,he⟩)
        linarith [posB n]
      · have h := Finset.single_le_sum (f:=fun q => both R q n)
          (fun _ _ => both_nonneg _ _ _) (show p∈B from mem_filter.mpr ⟨pr,by omega⟩)
        linarith [posS n]
    · linarith [posS n,posB n]
  have summed : total (bigHit R cut) L H ≤
      (∑ p∈S,total (both R p) L H)+∑ p∈B,total (both R p) L H := by
    unfold total
    rw [sum_comm (s:=S),sum_comm (s:=B),← sum_add_distrib]
    apply sum_le_sum
    intro x hx
    have hq : (H+1)*L ≤ N := (Nat.le_div_iff_mul_le (weight_pos R (k+2))).mp hH
    rw [Nat.succ_mul,Nat.mul_comm H L] at hq
    exact point _ (by have := mem_range.mp hx;omega)
  have sumS : ∑ p∈S,invsq p ≤ tailSq cut := by
    calc
      _ = ∑ p∈S,if cut≤p then invsq p else 0 := sum_congr rfl fun p h => (if_pos (small_mem h).1).symm
      _ ≤ _ := (summable_tail cut).sum_le_tsum _ (fun p _ => by split <;> simp [invsq_nonneg])
  have sb : (B.card:ℝ)≤Nat.primeCounting D := by
    exact_mod_cast (Finset.card_le_card (filter_subset _ _)).trans_eq (Nat.primesLE_card_eq_primeCounting D)
  apply summed.trans
  apply add_le_add
  · calc
      _ ≤ ∑ p∈S,(L:ℝ)*(2*invsq p) := sum_le_sum fun p h => small_wide R k H p (sp h).2 (small_mem h).2
      _ = (L:ℝ)*(2*∑ p∈S,invsq p) := by rw [mul_sum,mul_sum]
      _ ≤ _ := by gcongr
  · calc
      _ ≤ ∑ _p∈B,(2:ℝ)*weight R k := sum_le_sum fun p h => large_block R k H p (bp h).2 (mem_filter.mp h).2
      _ = (2*weight R k)*(B.card:ℝ) := by simp [mul_comm]
      _ ≤ _ := by gcongr

end
end Conjectures.MixedDigit

/-! # The contribution of primes beyond the finite sieve vanishes -/
namespace Conjectures.MixedDigit
open Finset Filter Topology
noncomputable section

theorem tailSq_limit : Tendsto tailSq atTop (𝓝 0) := by
  have h : Tendsto (fun cut : ℕ => ∑' d : ℕ, if cut≤d then invsq d else 0) atTop
      (𝓝 (∑' _ : ℕ,(0:ℝ))) := by
    apply tendsto_tsum_of_dominated_convergence summable_sq
    · intro d
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop d] with cut hcut
      simp [Nat.not_le_of_lt hcut]
    · apply Eventually.of_forall
      intro cut d
      split <;> simp [Real.norm_eq_abs,abs_of_nonneg (invsq_nonneg d),invsq_nonneg]
  change Tendsto (fun cut : ℕ => ∑' d : ℕ, if cut≤d then invsq d else 0) _ _
  simpa only [tsum_zero] using h

theorem prime_density_zero :
    Tendsto (fun n : ℕ => (Nat.primeCounting n:ℝ)/n) atTop (𝓝 0) := by
  have top : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have bound := top.eventually (Chebyshev.eventually_primeCounting_le (by norm_num : (0:ℝ)<1))
  have zero := (tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp top)).const_mul (Real.log 4+1)
  apply squeeze_zero' (Eventually.of_forall (fun n => by positivity)) _ (by simpa using zero)
  filter_upwards [bound,eventually_gt_atTop 0] with n h hn
  simp only [Nat.floor_natCast] at h
  have nr : (0:ℝ)<n := by exact_mod_cast hn
  apply (div_le_iff₀ nr).mpr
  exact h.trans_eq (by simp only [Function.comp_def,div_eq_mul_inv];ring)


def remainder (R : Radix) (N : ℕ) : ℝ :=
  let k := level R N
  64*((Nat.primeCounting (cutoff R k):ℝ)/cutoff R k)+1/R.r k

theorem remainder_limit (R : Radix) : Tendsto (remainder R) atTop (𝓝 0) := by
  have ct : Tendsto (fun N => cutoff R (level R N)) atTop atTop := by
    apply tendsto_atTop_mono _ (radix_limit R)
    intro N
    dsimp [cutoff]
    have hr := radix_pos R (level R N)
    nlinarith
  change Tendsto (fun N => 64*((Nat.primeCounting (cutoff R (level R N)):ℝ)/cutoff R (level R N))+1/(R.r (level R N):ℝ)) _ _
  simpa only [Function.comp_def,mul_zero,add_zero] using
    ((prime_density_zero.comp ct).const_mul 64).add (inv_radix_limit R)

theorem bad_mean (R : Radix) (cut : ℕ) {N : ℕ} (hN : weight R 3≤N) :
    mean (bigHit R cut) N ≤ 2*tailSq cut+remainder R N := by
  let k := level R N
  let L := weight R (k+2)
  let P : ℝ := Nat.primeCounting (cutoff R k)
  let r := R.r k
  have hr := radix_pos R k
  have hw := weight_pos R k
  have r0 : (0:ℝ)<r := by exact_mod_cast hr
  have P0 : 0≤P := by dsimp [P];positivity
  have grow := R.mono (Nat.le_succ k)
  have scale : (2*weight R k:ℝ)*P ≤ L*(64*(P/(cutoff R k:ℝ))) := by
    have c : (cutoff R k:ℝ)=32*(r:ℝ)^2 := by dsimp [cutoff,r];push_cast;ring
    rw [c]
    dsimp [L]
    rw [weight_next,weight_next]
    push_cast
    have g : (r:ℝ)≤R.r (k+1) := by exact_mod_cast grow
    field_simp
    dsimp only [r] at *
    nlinarith [mul_nonneg P0 (mul_nonneg r0.le (sub_nonneg.mpr g))]
  have full (j : ℕ) (hj : j<N/L) : total (bigHit R cut) L j ≤
      L*(2*tailSq cut + 64*(P/(cutoff R k:ℝ))) := by
    have e := bad_block R k cut j N (band_upper R N) hj
    change total _ L j ≤ (L:ℝ)*_+_ at e
    rw [mul_add]
    exact e.trans (add_le_add_right scale _)
  have nn := (weight_pos R 3).trans_le hN
  have b := mean_upper (bigHit R cut) nn (weight_pos R (k+2))
    (c:=2*tailSq cut+64*(P/(cutoff R k:ℝ))) (by have := tailSq_nonneg cut;positivity)
    (fun n _ => mark_le_one _) full
  have w := width_fraction R (j:=k+2) (band_lower R hN) (by omega) (by omega)
  change mean _ _ ≤ 2*tailSq cut+(64*(P/(cutoff R k:ℝ))+1/r)
  dsimp only [L,k,r,P] at *
  linarith

end
end Conjectures.MixedDigit

/-! # Natural density of integers coprime to their mixed-radix digit sum -/
namespace Conjectures.MixedDigit
open Finset Filter Topology
noncomputable section

theorem compare (R : Radix) (K n : ℕ) (hK : 0<K) :
    visible R n ≤ passed R K n ∧
    passed R K n ≤ visible R n+bigHit R (R.r K) n := by
  let D := digitSum R 0 n
  let g := Nat.gcd n D
  by_cases cop : n.Coprime D
  · have hg : g=1 := cop
    have pass : g.Coprime (weight R K) := by rw [hg];exact Nat.coprime_one_left _
    change mark (n.Coprime D) ≤ mark (g.Coprime _) ∧ mark (g.Coprime _) ≤ mark (n.Coprime D)+_
    have hn : 0≤bigHit R (R.r K) n := mark_nonneg _
    unfold mark
    rw [if_pos cop,if_pos pass]
    constructor <;> linarith
  by_cases pass : g.Coprime (weight R K)
  · have nz : n≠0 := by
      intro hn
      have g0 : g=0 := by simp [g,D,hn,digits_zero]
      have hW : weight R K≠1 := by
        have ht := weight_strict R hK
        change 1<weight R K at ht
        omega
      rw [g0,Nat.coprime_zero_left] at pass
      exact hW pass
    let p := g.minFac
    have hg : g≠1 := cop
    have hp : p.Prime := Nat.minFac_prime hg
    have hd : p∣g := Nat.minFac_dvd _
    have hpW : ¬p∣weight R K := fun h => hp.not_dvd_one (pass ▸ Nat.dvd_gcd hd h)
    have hc : R.r K≤p := le_of_not_gt (fun lt => hpW ((R.factors K p hp).mpr lt))
    have hit : 0<n ∧ ∃ q, q.Prime ∧ R.r K≤q ∧ q∣n ∧ q∣D :=
      ⟨Nat.pos_of_ne_zero nz,p,hp,hc,(Nat.dvd_gcd_iff.mp hd).1,(Nat.dvd_gcd_iff.mp hd).2⟩
    change mark (n.Coprime D) ≤ mark (g.Coprime _) ∧ mark (g.Coprime _) ≤
      mark (n.Coprime D)+mark (0<n ∧ ∃ q, q.Prime ∧ R.r K≤q ∧ q∣n ∧ q∣D)
    unfold mark
    rw [if_neg cop,if_pos pass,if_pos hit]
    norm_num
  · have hn : 0≤bigHit R (R.r K) n := mark_nonneg _
    change mark (n.Coprime D) ≤ mark (g.Coprime _) ∧ mark (g.Coprime _) ≤ mark (n.Coprime D)+_
    unfold mark
    rw [if_neg cop,if_neg pass]
    constructor <;> linarith

theorem compare_means (R : Radix) (K N : ℕ) (hK : 0<K) :
    |mean (visible R) N-mean (passed R K) N| ≤ mean (bigHit R (R.r K)) N := by
  have f := Finset.sum_le_sum (s:=range N) (fun n _ => (compare R K n hK).1)
  have g := Finset.sum_le_sum (s:=range N) (fun n _ => (compare R K n hK).2)
  rw [sum_add_distrib] at g
  have n0 : (0:ℝ)≤N := by positivity
  rw [mean,mean,mean,abs_of_nonpos (sub_nonpos.mpr (div_le_div_of_nonneg_right f n0))]
  have h := div_le_div_of_nonneg_right g n0
  rw [add_div] at h
  linarith

theorem density (R : Radix) : Tendsto (mean (visible R)) atTop (𝓝 (6/Real.pi^2)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have e : 0<ε/8 := by linarith
  have rtop : Tendsto R.r atTop atTop :=
    tendsto_atTop_mono (fun k => by change k≤R.r k;have := R.lower k;omega) tendsto_id
  have s := (Metric.tendsto_nhds.mp (sieve_limit R)) _ e
  have t := (tailSq_limit.comp rtop).eventually_lt_const e
  obtain ⟨K,hK,hs,ht⟩ := ((eventually_gt_atTop 0).and (s.and t)).exists
  have a := (Metric.tendsto_nhds.mp (passed_limit R K)) _ e
  have b := (remainder_limit R).eventually_lt_const e
  filter_upwards [a,b,eventually_ge_atTop (weight R 3)] with N ha hb hn
  have diff := (compare_means R K N hK).trans (bad_mean R (R.r K) hn)
  rw [Real.dist_eq] at ha hs ⊢
  change tailSq (R.r K)<ε/8 at ht
  have triangle := abs_add_le (mean (visible R) N-mean (passed R K) N)
    (mean (passed R K) N-6/Real.pi^2)
  have inner := abs_add_le (mean (passed R K) N-sieveValue R K) (sieveValue R K-6/Real.pi^2)
  rw [sub_add_sub_cancel] at triangle inner
  linarith

export OMA.S_oeis_a358977 (raw)

theorem raw_eq (R : Radix) (i n : ℕ) : raw R.r i n=digitSum R i n := by
  induction n using Nat.strong_induction_on generalizing i with
  | h n ih =>
    by_cases z : n=0
    · simp [z,raw,digits_zero]
    · have rad : 1<R.r i := by have := R.lower i;omega
      rw [raw,if_neg z,dif_pos rad,digits_step,ih _ (Nat.div_lt_self (by omega) rad)]

export OMA.S_oeis_a358977 (frequency)

theorem frequency_eq (R : Radix) : frequency R.r=mean (visible R) := by
  funext N
  rw [frequency,mean,Finset.natCast_card_filter]
  apply congrArg (·/(N:ℝ))
  apply sum_congr rfl
  intro n _
  rw [raw_eq]
  by_cases h : n.Coprime (digitSum R 0 n) <;> simp [visible,mark,h]

end
end Conjectures.MixedDigit

/-! # Eldar's primorial-base digit sum has coprimality density 6/π² -/
namespace Conjectures.MixedDigit
open Filter Topology

theorem primorial_density :
    Tendsto (frequency (Nat.nth Nat.Prime)) atTop (𝓝 (6/Real.pi^2)) := by
  change Tendsto (frequency primorialRadix.r) _ _
  rw [frequency_eq]
  exact density _

end Conjectures.MixedDigit

theorem OMA.solution : type_of% @OMA.S_oeis_a358977.main := Conjectures.MixedDigit.primorial_density
