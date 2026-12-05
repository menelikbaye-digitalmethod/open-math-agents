import OMAStatements.S_mo_342810
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The elementary missing-residue lift is related to Lemma 3.1 of Nathan McNew and
Jai Setty, On the Densities of Covering Numbers and Abundant Numbers.
Source: https://www.nathanmcnew.com/covering.pdf
The additional bound comes from applying CRT to the pure prime-power classes.
-/
open scoped BigOperators
namespace Cover342810

def Q (n p : ℕ) : ℕ := p ^ n.factorization p

def W (n p : ℕ) : ℚ :=
  ∑ j ∈ Finset.Icc 1 (n.factorization p), (1 : ℚ) / (p ^ j : ℕ)

def R (n : ℕ) : ℚ := ∏ p ∈ n.primeFactors, (1 + W n p)

def S (n : ℕ) : ℚ := ∑ p ∈ n.primeFactors, W n p

def V (n : ℕ) : ℚ := ∏ p ∈ n.primeFactors, (1 - W n p)

end Cover342810

open scoped BigOperators
open Finset
namespace Cover342810

lemma exppos {n p : ℕ} (hp : p ∈ n.primeFactors) :
    0 < n.factorization p :=
  (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd
    (Nat.mem_primeFactors.mp hp).2.2 (Nat.dvd_of_mem_primeFactors hp)

lemma one_add_w (n p : ℕ) :
    1 + W n p = ∑ j ∈ range (n.factorization p + 1), 1 / (p : ℚ) ^ j := by
  have hi : Ico 1 (n.factorization p).succ = Icc 1 (n.factorization p) := by
    ext j
    simp only [mem_Ico, mem_Icc]
    omega
  rw [W, sum_range_eq_add_Ico _ (Nat.succ_pos _), hi]
  simp only [pow_zero, div_one, Nat.cast_pow]

lemma w_nonneg (n p : ℕ) : 0 ≤ W n p := by
  exact sum_nonneg (fun j _ ↦ div_nonneg (by norm_num) (Nat.cast_nonneg _))

lemma w_ge_inv (n p : ℕ) (hp : p ∈ n.primeFactors) :
    1 / (p : ℚ) ≤ W n p := by
  have hmem : 1 ∈ Icc 1 (n.factorization p) := mem_Icc.mpr ⟨le_rfl, exppos hp⟩
  have h := single_le_sum (f := fun j : ℕ ↦ (1 : ℚ) / (p ^ j : ℕ))
    (fun j _ ↦ div_nonneg (by norm_num) (Nat.cast_nonneg _)) hmem
  simpa [W] using h

lemma w_mul_sub_one (n p : ℕ) (hp : 0 < p) :
    W n p * ((p : ℚ) - 1) = 1 - 1 / (Q n p : ℚ) := by
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  have hsum : (∑ j ∈ range (n.factorization p + 1), ((p : ℚ)⁻¹)^j) = 1 + W n p := by
    simpa only [one_div, inv_pow] using (one_add_w n p).symm
  have h := geom_sum_mul_neg ((p : ℚ)⁻¹) (n.factorization p + 1)
  rw [hsum, pow_succ, inv_pow] at h
  simp only [Q, Nat.cast_pow, one_div]
  have hpone : (p : ℚ) * (1 - (p : ℚ)⁻¹) = (p : ℚ) - 1 := by
    rw [mul_sub, mul_one, mul_inv_cancel₀ hpq]
  have hh : (1 + W n p) * ((p : ℚ) - 1) =
      (p : ℚ) - ((p : ℚ) ^ n.factorization p)⁻¹ := by
    calc
      (1 + W n p) * ((p : ℚ) - 1) =
          (p : ℚ) * ((1 + W n p) * (1 - (p : ℚ)⁻¹)) := by rw [← hpone]; ring
      _ = (p : ℚ) - ((p : ℚ) ^ n.factorization p)⁻¹ := by
        rw [h, mul_sub, mul_one, mul_left_comm, mul_inv_cancel₀ hpq, mul_one]
  calc
    W n p * ((p : ℚ) - 1) =
        (1 + W n p) * ((p : ℚ) - 1) - ((p : ℚ) - 1) := by ring
    _ = 1 - ((p : ℚ) ^ n.factorization p)⁻¹ := by rw [hh]; ring

lemma w_bounds (n p : ℕ) (hp : p ∈ n.primeFactors) :
    1 / (p : ℚ) ≤ W n p ∧ W n p ≤ 1 / ((p : ℚ) - 1) := by
  refine ⟨w_ge_inv n p hp, ?_⟩
  have hp' : (1 : ℚ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
  apply (le_div_iff₀ (sub_pos.mpr hp')).mpr
  rw [w_mul_sub_one n p (Nat.pos_of_mem_primeFactors hp)]
  exact sub_le_self _ (div_nonneg (by norm_num) (Nat.cast_nonneg _))

lemma w_two (n : ℕ) : W n 2 = 1 - 1 / (Q n 2 : ℚ) := by
  have h := w_mul_sub_one n 2 (by decide)
  norm_num at h
  simpa only [one_div] using h

private lemma pow_div_reflect (p : ℕ) (hp : 0 < p) (e : ℕ) :
    (∑ i ∈ range (e+1), (p : ℚ)^i) / (p : ℚ)^e =
      ∑ i ∈ range (e+1), 1 / (p : ℚ)^i := by
  have hdist : (∑ i ∈ range (e + 1), (p : ℚ)^i) / (p : ℚ)^e =
      ∑ i ∈ range (e + 1), (p : ℚ)^i / (p : ℚ)^e := by
    simp only [div_eq_mul_inv, sum_mul]
  rw [hdist, ← sum_range_reflect (fun i ↦ (p : ℚ)^i / (p : ℚ)^e) (e+1)]
  refine sum_congr rfl (fun i hi ↦ ?_)
  have hie : i ≤ e := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have he : e = (e + 1 - 1 - i) + i := by omega
  have hpn : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  apply (div_eq_div_iff (pow_ne_zero _ hpn) (pow_ne_zero _ hpn)).2
  rw [one_mul, ← pow_add, ← he]

lemma ratio_sigma (n : ℕ) (hn : 0 < n) :
    R n = n.abundancyIndex := by
  have hd := Nat.prod_factorization_pow_eq_self hn.ne'
  rw [Finsupp.prod, Nat.support_factorization] at hd
  have hdn : (n : ℚ) = ∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p := by
    exact_mod_cast hd.symm
  have hσ :
      ((ArithmeticFunction.sigma 1 n : ℕ) : ℚ) =
        ∏ p ∈ n.primeFactors, ∑ i ∈ range (n.factorization p + 1), (p : ℚ) ^ i := by
    rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn.ne']
    push_cast
    simp
  rw [Nat.abundancyIndex, ← ArithmeticFunction.sigma_one_apply, hσ, hdn, ← prod_div_distrib]
  unfold R
  refine prod_congr rfl (fun p hp ↦ ?_)
  rw [one_add_w, pow_div_reflect p (Nat.pos_of_mem_primeFactors hp)]

lemma ratio_sum (n : ℕ) (hn : 0 < n) :
    R n = ∑ d ∈ n.divisors, (1 : ℚ) / (d : ℚ) := by
  rw [ratio_sigma n hn, Nat.abundancyIndex, ← ArithmeticFunction.sigma_one_apply,
    ArithmeticFunction.sigma_eq_sum_div, Nat.cast_sum]
  simp only [pow_one]
  have hdist : (∑ i ∈ n.divisors, ((n / i : ℕ) : ℚ)) / (n : ℚ) =
      ∑ i ∈ n.divisors, ((n / i : ℕ) : ℚ) / (n : ℚ) := by
    simp only [div_eq_mul_inv, sum_mul]
  rw [hdist]
  refine sum_congr rfl (fun d hd ↦ ?_)
  have h := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)
  apply (div_eq_div_iff (by positivity) (by have := Nat.pos_of_mem_divisors hd; positivity)).2
  rw [← Nat.cast_mul, h, one_mul]

lemma fact_div_same {n p : ℕ} (hp : p.Prime) (hd : p ∣ n) :
    (n / p).factorization p = n.factorization p - 1 := by
  simp [Nat.factorization_div hd, hp.factorization]

lemma fact_div_ne {n p r : ℕ} (hp : p.Prime) (hd : p ∣ n) (hr : r ≠ p) :
    (n / p).factorization r = n.factorization r := by
  simp [Nat.factorization_div hd, hp.factorization, Finsupp.single_eq_of_ne hr]

lemma ratio_del (n p : ℕ) (hn : 0 < n) (hp : p ∈ n.primeFactors) :
    R (n / p) = R n - (∏ x ∈ n.primeFactors.erase p, (1 + W n x)) / (Q n p : ℚ) := by
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hd := Nat.dvd_of_mem_primeFactors hp
  have hdn := Nat.div_pos (Nat.le_of_dvd hn hd) hpp.pos
  have hsub := Nat.primeFactors_mono (Nat.div_dvd_of_dvd hd) hn.ne'
  have hprod :
      R (n / p) = ∏ x ∈ n.primeFactors, (1 + W (n / p) x) := by
    apply prod_subset hsub
    intro x hx hmem
    have he : (n / p).factorization x = 0 := by
      by_contra hne
      apply hmem
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    simp [W, he]
  rw [hprod, R, ← mul_prod_erase _ _ hp, ← mul_prod_erase _ _ hp]
  have hprod' :
      (∏ x ∈ n.primeFactors.erase p, (1 + W (n / p) x)) =
      ∏ x ∈ n.primeFactors.erase p, (1 + W n x) := by
    refine prod_congr rfl (fun x hx ↦ ?_)
    rw [W, W, fact_div_ne hpp hd (mem_erase.mp hx).1]
  rw [hprod']
  have hw : W n p = W (n / p) p + 1 / (Q n p : ℚ) := by
    rw [W, W, fact_div_same hpp hd, Q]
    have he : n.factorization p - 1 + 1 = n.factorization p := by
      have := exppos hp
      omega
    let f : ℕ → ℚ := fun j ↦ 1 / (p ^ j : ℕ)
    change (∑ j ∈ Icc 1 (n.factorization p), f j) =
      (∑ j ∈ Icc 1 (n.factorization p - 1), f j) + f (n.factorization p)
    have hh := sum_Icc_succ_top (a := 1) (b := n.factorization p - 1) (by omega) f
    simpa only [he] using hh
  rw [hw]
  ring

lemma ratio_gt_two (n : ℕ) (hn : n.Abundant) : 2 < R n := by
  rw [ratio_sigma n hn.pos]
  exact Nat.abundant_iff_two_lt_abundancyIndex.mp hn

lemma ratio_le_two_of_not_abundant (n : ℕ) (hn : 0 < n) (ha : ¬ n.Abundant) : R n ≤ 2 := by
  rw [ratio_sigma n hn]
  exact le_of_not_gt (fun h ↦ ha (Nat.abundant_iff_two_lt_abundancyIndex.mpr h))

lemma ratio_del_le (n p : ℕ) (hn : 0 < n) (hp : p ∈ n.primeFactors)
    (hproper : ∀ d ∈ n.properDivisors, ¬d.Abundant) :
    R n - (∏ x ∈ n.primeFactors.erase p, (1 + W n x)) / (Q n p : ℚ) ≤ 2 := by
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hd := Nat.dvd_of_mem_primeFactors hp
  rw [← ratio_del n p hn hp, ratio_sigma _ (Nat.div_pos (Nat.le_of_dvd hn hd) hpp.pos)]
  apply le_of_not_gt
  intro h
  exact hproper (n/p) (Nat.mem_properDivisors.mpr
    ⟨Nat.div_dvd_of_dvd hd, Nat.div_lt_self hn hpp.one_lt⟩)
    (Nat.abundant_iff_two_lt_abundancyIndex.mpr h)



theorem ratio_excess_le (n p : ℕ) (hn : 0 < n)
    (hp : p ∈ n.primeFactors) (hproper : ∀ d ∈ n.properDivisors, ¬ d.Abundant) :
    Cover342810.R n - 2 ≤ 2 / ((Cover342810.Q n p : ℚ) - 1) := by
  have hQ : (1 : ℚ) < Q n p := by
    exact_mod_cast (Nat.one_lt_pow (exppos hp).ne' (Nat.prime_of_mem_primeFactors hp).one_lt)
  have ht : (1 : ℚ) ≤ 1 + Cover342810.W n p := by
    linarith [Cover342810.w_nonneg n p]
  let T : ℚ := ∏ x ∈ n.primeFactors.erase p, (1 + Cover342810.W n x)
  have hT : 0 ≤ T := Finset.prod_nonneg fun x _ ↦ by linarith [Cover342810.w_nonneg n x]
  have hRT : Cover342810.R n = (1 + Cover342810.W n p) * T := by
    exact (Finset.mul_prod_erase n.primeFactors (fun x ↦ 1 + Cover342810.W n x) hp).symm
  have hdel := Cover342810.ratio_del_le n p hn hp hproper
  change Cover342810.R n - T / (Cover342810.Q n p : ℚ) ≤ 2 at hdel
  have hTR : T ≤ Cover342810.R n := by
    calc
      T = 1 * T := (one_mul _).symm
      _ ≤ (1 + W n p) * T := mul_le_mul_of_nonneg_right ht hT
      _ = R n := hRT.symm
  have hQpos : 0 < (Cover342810.Q n p : ℚ) := zero_lt_one.trans hQ
  have hex : Cover342810.R n - 2 ≤ Cover342810.R n / (Cover342810.Q n p : ℚ) := by
    have h := div_le_div_of_nonneg_right hTR hQpos.le
    linarith
  apply (le_div_iff₀ (sub_pos.mpr hQ)).2
  rw [le_div_iff₀ hQpos] at hex
  nlinarith
end Cover342810

namespace Cover342810
open Finset
open scoped BigOperators

section WeightBounds

variable {ι : Type*}

def defect (A : Finset ι) (w : ι → ℚ) : ℚ :=
  (∑ i ∈ A, w i) - 1 + ∏ i ∈ A, (1 - w i)

private theorem sum_nonneg' (A : Finset ι) (w : ι → ℚ)
    (h0 : ∀ i ∈ A, 0 ≤ w i) : 0 ≤ ∑ i ∈ A, w i :=
  Finset.sum_nonneg h0

private theorem defect_insert [DecidableEq ι] {A : Finset ι} {i : ι} (hi : i ∉ A) (w : ι → ℚ) :
    defect (insert i A) w =
      (1 - w i) * defect A w + w i * (∑ j ∈ A, w j) := by
  classical
  unfold defect
  rw [sum_insert hi, prod_insert hi]
  ring

/-- The first two inclusion–exclusion bounds on the amount counted more than once. -/
theorem defect_bounds (A : Finset ι) (w : ι → ℚ)
    (h0 : ∀ i ∈ A, 0 ≤ w i) (h1 : ∀ i ∈ A, w i ≤ 1) :
    0 ≤ defect A w ∧ defect A w ≤ (∑ i ∈ A, w i)^2 / 2 := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [defect]
  | @insert i A hi ih =>
    have hw0 := h0 i (mem_insert_self i A)
    have hw1 := h1 i (mem_insert_self i A)
    have h0' : ∀ j ∈ A, 0 ≤ w j := fun j hj => h0 j (mem_insert_of_mem hj)
    have h1' : ∀ j ∈ A, w j ≤ 1 := fun j hj => h1 j (mem_insert_of_mem hj)
    obtain ⟨hd0, hd2⟩ := ih h0' h1'
    have hs0 := sum_nonneg' A w h0'
    rw [defect_insert hi, sum_insert hi]
    constructor
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr hw1) hd0) (mul_nonneg hw0 hs0)
    · nlinarith [mul_nonneg hw0 hd0, sq_nonneg (w i)]

/-- A cubic lower bound, avoiding any explicit sums over pairs and triples. -/
theorem defect_lower (A : Finset ι) (w : ι → ℚ) (m : ℚ) (hm : m ≤ 1)
    (h0 : ∀ i ∈ A, 0 ≤ w i) (h1 : ∀ i ∈ A, w i ≤ m) :
    let s := ∑ i ∈ A, w i
    s * (s - m) / 2 - s^3 / 6 ≤ defect A w := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [defect]
  | @insert i A hi ih =>
    have hw0 := h0 i (mem_insert_self i A)
    have hwm := h1 i (mem_insert_self i A)
    have h0' : ∀ j ∈ A, 0 ≤ w j := fun j hj => h0 j (mem_insert_of_mem hj)
    have h1' : ∀ j ∈ A, w j ≤ m := fun j hj => h1 j (mem_insert_of_mem hj)
    have hs0 := sum_nonneg' A w h0'
    have hd2 := (defect_bounds A w h0' fun j hj => (h1' j hj).trans hm).2
    have hind := ih h0' h1'
    dsimp only at hind ⊢
    rw [defect_insert hi, sum_insert hi]
    let s := ∑ j ∈ A, w j
    change (w i + s) * (w i + s - m) / 2 - (w i + s)^3 / 6 ≤
      (1 - w i) * defect A w + w i * s
    change defect A w ≤ s^2 / 2 at hd2
    change s * (s - m) / 2 - s^3 / 6 ≤ defect A w at hind
    change 0 ≤ s at hs0
    have hA := mul_nonneg hw0 (sub_nonneg.mpr hd2)
    have hB := mul_nonneg hw0 (sub_nonneg.mpr hwm)
    have hC := mul_nonneg hs0 (sq_nonneg (w i))
    have hD := mul_nonneg hw0 (sq_nonneg (w i))
    nlinarith only [hind, hA, hB, hC, hD]

theorem one_add_sum_le_prod (A : Finset ι) (w : ι → ℚ)
    (h0 : ∀ i ∈ A, 0 ≤ w i) :
    1 + (∑ i ∈ A, w i) ≤ ∏ i ∈ A, (1 + w i) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i A hi ih =>
    have h0' : ∀ j ∈ A, 0 ≤ w j := fun j hj => h0 j (mem_insert_of_mem hj)
    have hw0 := h0 i (mem_insert_self i A)
    have hs0 := sum_nonneg' A w h0'
    have hmul := mul_le_mul_of_nonneg_left (ih h0') (show 0 ≤ 1 + w i by linarith)
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    nlinarith [mul_nonneg hw0 hs0]

/-- A distinguished positive weight must overlap the other weights. -/
theorem defect_overlap (A : Finset ι) (w : ι → ℚ) (i : ι) (hi : i ∈ A)
    (h0 : ∀ j ∈ A, 0 ≤ w j) (h1 : ∀ j ∈ A, w j ≤ 1)
    (hi0 : 0 < w i) (hR : 2 < ∏ j ∈ A, (1 + w j)) :
    w i * (1 - (1 + w i) / 2) < defect A w := by
  classical
  let B := A.erase i
  let v := ∏ j ∈ B, (1 - w j)
  let r := ∏ j ∈ B, (1 + w j)
  have hBA : insert i B = A := insert_erase hi
  have hiB : i ∉ B := notMem_erase _ _
  have h0' : ∀ j ∈ B, 0 ≤ w j := fun j hj => h0 j (mem_of_mem_erase hj)
  have h1' : ∀ j ∈ B, w j ≤ 1 := fun j hj => h1 j (mem_of_mem_erase hj)
  have hrv : r * v ≤ 1 := by
    dsimp only [r, v]
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_le_one
    · intro j hj
      exact mul_nonneg (by linarith [h0' j hj]) (sub_nonneg.mpr (h1' j hj))
    · intro j hj
      nlinarith [sq_nonneg (w j)]
  have hr : 0 < r := Finset.prod_pos fun j hj => by linarith [h0' j hj]
  rw [← hBA, Finset.prod_insert hiB] at hR
  change 2 < (1 + w i) * r at hR
  have hv : v < (1 + w i) / 2 := by
    by_contra! hv'
    have hmul := mul_le_mul_of_nonneg_left hv' hr.le
    nlinarith
  have hd0 := (defect_bounds B w h0' h1').1
  have hsplit : defect A w = defect B w + w i * (1 - v) := by
    rw [← hBA]
    unfold defect
    rw [Finset.sum_insert hiB, Finset.prod_insert hiB]
    dsimp only [v]
    ring
  rw [hsplit]
  have hlt := mul_lt_mul_of_pos_left (show 1 - (1 + w i) / 2 < 1 - v by linarith) hi0
  linarith

private theorem prod_le_quadratic (A : Finset ι) (w : ι → ℚ)
    (h0 : ∀ i ∈ A, 0 ≤ w i) (hs : (∑ i ∈ A, w i) ≤ 2/3) :
    let s := ∑ i ∈ A, w i
    (∏ i ∈ A, (1 + w i)) ≤ 1 + s + (3/4)*s^2 := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i A hi ih =>
    have h0' : ∀ j ∈ A, 0 ≤ w j := fun j hj => h0 j (mem_insert_of_mem hj)
    have ht := h0 i (mem_insert_self i A)
    let s : ℚ := ∑ j ∈ A, w j
    have hS : 0 ≤ s := sum_nonneg' A w h0'
    rw [sum_insert hi] at hs
    change w i + s ≤ 2/3 at hs
    have hlo : s ≤ 2/3 := by linarith
    have hsmall := ih h0' hlo
    change (∏ j ∈ A, (1+w j)) ≤ 1+s+(3/4)*s^2 at hsmall
    have hM := mul_le_mul_of_nonneg_left hsmall (show 0 ≤ 1 + w i by linarith)
    dsimp only
    rw [sum_insert hi, prod_insert hi]
    change (1 + w i) * (∏ j ∈ A, (1+w j)) ≤ 1 + (w i+s) + (3/4)*(w i+s)^2
    have hN := mul_nonneg (mul_nonneg ht hS) (show 0 ≤ (1/2 : ℚ) - (3/4)*s by linarith)
    nlinarith only [hM, hN, sq_nonneg (w i)]

private theorem sum_gt_two_thirds (A : Finset ι) (w : ι → ℚ)
    (h0 : ∀ i ∈ A, 0 ≤ w i) (hR : 2 < ∏ i ∈ A, (1 + w i)) :
    (2/3 : ℚ) < ∑ i ∈ A, w i := by
  by_contra! h
  let s := ∑ i ∈ A, w i
  change s ≤ 2/3 at h
  have hbound := prod_le_quadratic A w h0 h
  change (∏ i ∈ A, (1+w i)) ≤ 1+s+(3/4)*s^2 at hbound
  have h0s : 0 ≤ s := sum_nonneg' A w h0
  nlinarith only [h, hR, hbound, mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ (2/3:ℚ)+s by linarith)]

/-- If all the weights are at most 1/4 and the product is barely greater than 2,
their overlap alone is already greater than 2/25. -/
theorem defect_gt_of_quarter_weights (A : Finset ι) (w : ι → ℚ)
    (h0 : ∀ i ∈ A, 0 ≤ w i) (h1 : ∀ i ∈ A, w i ≤ 1/4)
    (hR : 2 < ∏ i ∈ A, (1 + w i)) (hR' : (∏ i ∈ A, (1 + w i)) ≤ 2 + 2/25) :
    (2/25 : ℚ) < defect A w := by
  let s := ∑ i ∈ A, w i
  have hsmin : 2/3 < s := sum_gt_two_thirds A w h0 hR
  have hsmax : s ≤ 27/25 := by
    have := one_add_sum_le_prod A w h0
    change 1 + s ≤ ∏ i ∈ A, (1 + w i) at this
    linarith
  have hdef := defect_lower A w (1/4) (by norm_num) h0 h1
  change s * (s - 1/4) / 2 - s^3 / 6 ≤ defect A w at hdef
  have hs0 : 0 ≤ s := by linarith
  have hsq : s^2 ≤ (27/25)^2 := by nlinarith [mul_nonneg hs0 (sub_nonneg.mpr hsmax)]
  have hpoly : 0 ≤ s/2 + 5/24 - (s^2 + (2/3)*s + 4/9)/6 := by
    linarith
  have hmul := mul_nonneg (sub_nonneg.mpr hsmin.le) hpoly
  nlinarith only [hdef, hmul]

/-- A weight between 1/3 and 1/2 suffices to force the same odd-case obstruction. -/
theorem defect_gt_of_third_weight (A : Finset ι) (w : ι → ℚ) (i : ι) (hi : i ∈ A)
    (h0 : ∀ j ∈ A, 0 ≤ w j) (h1 : ∀ j ∈ A, w j ≤ 1)
    (hiLo : 1/3 ≤ w i) (hiHi : w i ≤ 1/2)
    (hR : 2 < ∏ j ∈ A, (1 + w j)) :
    (2/25 : ℚ) < defect A w := by
  have hiPos : 0 < w i := by linarith
  have hov := defect_overlap A w i hi h0 h1 hiPos hR
  have hfac : (1/4 : ℚ) ≤ 1 - (1 + w i) / 2 := by linarith
  have hmul := mul_le_mul hiLo hfac (by norm_num : (0 : ℚ) ≤ 1/4) hiPos.le
  linarith

end WeightBounds
end Cover342810

open scoped BigOperators
namespace Cover342810

theorem even_one_add_sum_le_prod {ι : Type*} (t : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ t, 0 ≤ f i) :
    1 + ∑ i ∈ t, f i ≤ ∏ i ∈ t, (1 + f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    have hfi := hf i (Finset.mem_insert_self _ _)
    have hft : ∀ j ∈ t, 0 ≤ f j := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hs : 0 ≤ ∑ j ∈ t, f j := Finset.sum_nonneg hft
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    calc
      1 + (f i + ∑ j ∈ t, f j) ≤ (1 + f i) * (1 + ∑ j ∈ t, f j) := by
        nlinarith [mul_nonneg hfi hs]
      _ ≤ _ := mul_le_mul_of_nonneg_left (ih hft) (by positivity)

theorem large_even_q_cap (a q δ E : ℚ) (ha : 8 ≤ a) (hq : 1 < q)
    (hd : (1 - 1/a)/(2*a) < δ) (hde : δ ≤ E) (he : E ≤ 2/(q-1)) :
    q < 1 + 32*a/7 := by
  have hap : 0 < a := by linarith
  have hsmall : 1/a ≤ (1:ℚ)/8 := by
    exact (div_le_div_iff_of_pos_left (by norm_num) hap (by norm_num)).2 ha
  have h1 : (7:ℚ)/(16*a) ≤ (1 - 1/a)/(2*a) := by
    have hx : (7:ℚ)/8 ≤ 1 - 1/a := by linarith
    have heq : (7:ℚ)/(16*a) = (7/8)/(2*a) := by
      field_simp [hap.ne'] <;> ring
    rw [heq]
    exact div_le_div_of_nonneg_right hx (by positivity)
  have he' : (7:ℚ)/(16*a) < 2/(q-1) := lt_of_le_of_lt h1 (lt_of_lt_of_le hd (hde.trans he))
  have hcross := (div_lt_div_iff₀ (by positivity : (0:ℚ)<16*a) (by linarith : 0<q-1)).1 he'
  linarith

theorem large_even_excess (a : ℚ) (ha : 8 ≤ a) :
    2 < (2 - 1/a)*(1 + 3/(1+32*a/7)) := by
  have hap : 0 < a := by linarith
  have hb : (0:ℚ) < 1+32*a/7 := by positivity
  have heq : (2 - 1/a)*(1 + 3/(1+32*a/7)) =
      ((2*a-1)*(1+32*a/7+3))/(a*(1+32*a/7)) := by
    field_simp [hap.ne', hb.ne'] <;> ring
  rw [heq, lt_div_iff₀ (mul_pos hap hb)]
  nlinarith

theorem large_even_square (a : ℚ) (ha : 8 ≤ a) :
    1 + 32*a/7 < (2*a-1)^2 := by
  nlinarith [mul_nonneg (show 0 ≤ a-8 by linarith) (show 0 ≤ 4*a+20 by linarith)]

theorem prime_powers_even_small (a q δ E : ℚ) (ha : a = 2 ∨ a = 4)
    (hq : 1 < q) (hd : (1 - 1/a)/(2*a) < δ)
    (hde : δ ≤ E) (he : E ≤ 2/(q-1)) : q < 23 := by
  have hx : (3:ℚ)/32 < 2/(q-1) := by
    rcases ha with rfl | rfl <;>
      norm_num at hd <;> linarith
  have hc := (lt_div_iff₀ (by linarith : 0<q-1)).1 hx
  linarith

end Cover342810

open scoped BigOperators
namespace Cover342810

/-- Only these nine primes can occur after the cap argument. -/
def boxPrime (i : Fin 9) : ℕ :=
  (#[2,3,5,7,11,13,17,19,23] : Array ℕ)[i.val]!

def boxExponent (a b c : Fin 3) (f : Fin 6 → Bool) (i : Fin 9) : ℕ :=
  if i.val = 0 then a.val
  else if i.val = 1 then b.val
  else if i.val = 2 then c.val
  else if h : 3 ≤ i.val then if f ⟨i.val - 3, by omega⟩ then 1 else 0
  else 0

def boxWeight (e : Fin 9 → ℕ) (i : Fin 9) : ℚ :=
  ∑ j ∈ Finset.Icc 1 (e i), (1 : ℚ) / (boxPrime i ^ j : ℕ)

def boxRatio (e : Fin 9 → ℕ) : ℚ := ∏ i : Fin 9, (1 + boxWeight e i)

def boxSum (e : Fin 9 → ℕ) : ℚ := ∑ i : Fin 9, boxWeight e i

def boxComplement (e : Fin 9 → ℕ) : ℚ := ∏ i : Fin 9, (1 - boxWeight e i)

def boxValue (e : Fin 9 → ℕ) : ℕ := ∏ i : Fin 9, boxPrime i ^ e i

def boxConditions (e : Fin 9 → ℕ) : Prop :=
  2 < boxRatio e ∧
  (∀ i : Fin 9, 0 < e i →
    boxRatio e - (∏ j ∈ (Finset.univ : Finset (Fin 9)).erase i, (1 + boxWeight e j)) /
      (boxPrime i ^ e i : ℕ) ≤ 2) ∧
  (∀ i : Fin 9, 0 < e i →
    boxPrime i ≤ ∏ j ∈ (Finset.univ : Finset (Fin 9)).erase i, (e j + 1)) ∧
  boxSum e - 1 + boxComplement e ≤ boxRatio e - 2

instance (e : Fin 9 → ℕ) : Decidable (boxConditions e) := by unfold boxConditions; infer_instance

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem boxCertificate :
    ∀ (a b c : Fin 3) (f : Fin 6 → Bool),
      boxConditions (boxExponent a b c f) → boxValue (boxExponent a b c f) = 12 := by
  decide +kernel

end Cover342810

open Finset
open scoped BigOperators
namespace Cover342810

private lemma weight_le_one (n p : ℕ) (hp : p ∈ n.primeFactors) : W n p ≤ 1 := by
  have h : (2 : ℚ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have b := (w_bounds n p hp).2
  exact b.trans ((div_le_iff₀ (by linarith : 0 < (p : ℚ)-1)).2 (by linarith))

private lemma weight_pos (n p : ℕ) (hp : p ∈ n.primeFactors) : 0 < W n p := by
  have h : (0:ℚ) < p := by exact_mod_cast Nat.pos_of_mem_primeFactors hp
  exact (one_div_pos.mpr h).trans_le (w_ge_inv n p hp)

private lemma q_gt_one (n p : ℕ) (hp : p ∈ n.primeFactors) : (1 : ℚ) < Q n p := by
  exact_mod_cast Nat.one_lt_pow (exppos hp).ne' (Nat.prime_of_mem_primeFactors hp).one_lt

lemma q_ge_p (n p : ℕ) (hp : p ∈ n.primeFactors) : (p : ℚ) ≤ Q n p := by
  have h := Nat.pow_le_pow_right (Nat.pos_of_mem_primeFactors hp) (exppos hp)
  change p^1 ≤ p^n.factorization p at h
  have hq : p ≤ Q n p := by simpa only [Q, pow_one] using h
  exact_mod_cast hq

private lemma weight_same_del (n p r : ℕ) (hr : r ∈ n.primeFactors) (hpr : p ≠ r) :
    W (n/r) p = W n p := by
  unfold W
  rw [fact_div_ne (Nat.prime_of_mem_primeFactors hr) (Nat.dvd_of_mem_primeFactors hr) hpr]

private lemma mem_same_del (n p r : ℕ) (hp : p ∈ n.primeFactors)
    (hr : r ∈ n.primeFactors) (hpr : p ≠ r) : p ∈ (n/r).primeFactors := by
  rw [← Nat.support_factorization, Finsupp.mem_support_iff,
    fact_div_ne (Nat.prime_of_mem_primeFactors hr) (Nat.dvd_of_mem_primeFactors hr) hpr]
  exact (exppos hp).ne'

private lemma ratio_le_after_del (n r : ℕ) (hn : 0 < n) (hr : r ∈ n.primeFactors)
    (hproper : ∀ d ∈ n.properDivisors, ¬d.Abundant) : R (n/r) ≤ 2 := by
  rw [ratio_del n r hn hr]
  exact ratio_del_le n r hn hr hproper

private lemma ratio_of_subset (n : ℕ) (A : Finset ℕ) (hA : A ⊆ n.primeFactors) :
    ∏ p ∈ A, (1+W n p) ≤ R n := by
  apply Finset.prod_le_prod_of_subset_of_one_le hA
  · intro p hp
    linarith [w_nonneg n p]
  · intro p hp hpa
    linarith [w_nonneg n p]

private lemma ratio_erase_two (n : ℕ) (h2 : 2 ∈ n.primeFactors) :
    R n = (2-1/(Q n 2 : ℚ)) * ∏ p ∈ n.primeFactors.erase 2, (1+W n p) := by
  unfold R
  rw [← Finset.mul_prod_erase _ _ h2, w_two]
  ring

private lemma even_overlap (n : ℕ) (h2 : 2 ∈ n.primeFactors) (hR : 2 < R n) :
    (1-1/(Q n 2 : ℚ))/(2*(Q n 2 : ℚ)) < defect n.primeFactors (W n) := by
  have h := defect_overlap n.primeFactors (W n) 2 h2
    (fun p _ => w_nonneg n p) (fun p hp => weight_le_one n p hp) (weight_pos n 2 h2) hR
  rw [w_two] at h
  have hpos : (Q n 2 : ℚ) ≠ 0 := by linarith [q_gt_one n 2 h2]
  convert h using 1 <;> field_simp [hpos] <;> ring

private lemma mul_first_weight (a x : ℚ) (ha : 0 < a) (hx : 0 < x)
    (h : (2-1/a)*(1+1/x) ≤ 2) : 2*a-1 ≤ x := by
  have heq : (2-1/a)*(1+1/x) = ((2*a-1)*(x+1))/(a*x) := by
    field_simp [ha.ne', hx.ne'] <;> ring
  rw [heq, div_le_iff₀ (mul_pos ha hx)] at h
  nlinarith

private lemma mul_after_two (a x : ℚ) (ha : 0 < a) (hx : 0 < x)
    (h : (2-2/a)*(1+1/x) ≤ 2) : a-1 ≤ x := by
  have heq : (2-2/a)*(1+1/x) = ((2*a-2)*(x+1))/(a*x) := by
    field_simp [ha.ne', hx.ne'] <;> ring
  rw [heq, div_le_iff₀ (mul_pos ha hx)] at h
  nlinarith

private lemma two_pow_growth : ∀ e : ℕ, 4 ≤ e → 4*(e+1) < 2*(2^e)-1 := by
  intro e he
  induction e with
  | zero => omega
  | succ e ih =>
    by_cases h : 4 ≤ e
    · have hi := ih h
      rw [pow_succ]
      omega
    · have : e = 3 := by omega
      subst e
      decide

private lemma two_pow_growth_small : ∀ e : ℕ, 3 ≤ e → e+1 < 2^e-1 := by
  intro e he
  induction e with
  | zero => omega
  | succ e ih =>
    by_cases h : 3 ≤ e
    · have hi := ih h
      rw [pow_succ]
      omega
    · have : e = 2 := by omega
      subst e
      decide

private lemma fixed_two_lower (a x y : ℚ) (ha : 8 ≤ a) (hx : 0 < x) (hy : 1/x ≤ y)
    (h : (2-1/a)*(1+y) ≤ 2) : 2*a-1 ≤ x := by
  have hap : 0 < a := by linarith
  have hinv : 1/a ≤ 1 := (div_le_iff₀ hap).2 (by linarith)
  apply mul_first_weight a x hap hx
  exact (mul_le_mul_of_nonneg_left (by linarith : 1+1/x ≤ 1+y) (by linarith)).trans h

private lemma even_odd_compare (n p r : ℕ) (hn : 0 < n) (h2 : 2 ∈ n.primeFactors)
    (hp : p ∈ n.primeFactors.erase 2) (hr : r ∈ n.primeFactors.erase 2) (hpr : p ≠ r)
    (ha : 8 ≤ (Q n 2 : ℚ)) (hproper : ∀ d ∈ n.properDivisors, ¬d.Abundant) :
    2*(Q n 2 : ℚ)-1 ≤ p := by
  have hp2 := (mem_erase.mp hp).1
  have hr2 := (mem_erase.mp hr).1
  have hp' := (mem_erase.mp hp).2
  have hr' := (mem_erase.mp hr).2
  have hs : ({2,p} : Finset ℕ) ⊆ (n/r).primeFactors := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with hx|hx
    · rw [hx]
      exact mem_same_del n 2 r h2 hr' hr2.symm
    · rw [hx]
      exact mem_same_del n p r hp' hr' hpr
  have h := (ratio_of_subset (n/r) {2,p} hs).trans (ratio_le_after_del n r hn hr' hproper)
  rw [prod_insert (by simpa using hp2.symm), prod_singleton,
    weight_same_del n 2 r hr' hr2.symm, weight_same_del n p r hr' hpr, w_two] at h
  have hnorm : 1+(1-1/(Q n 2 : ℚ)) = 2-1/(Q n 2 : ℚ) := by ring
  rw [hnorm] at h
  exact fixed_two_lower _ _ _ ha (by have := Nat.pos_of_mem_primeFactors hp'; positivity)
    (w_ge_inv n p hp') h

private lemma even_card_odd_le_three (n : ℕ) (hn : 0 < n) (h2 : 2 ∈ n.primeFactors)
    (ha : 8 ≤ (Q n 2 : ℚ)) (hproper : ∀ d ∈ n.properDivisors, ¬d.Abundant)
    (hcap : ∀ p ∈ n.primeFactors.erase 2, (Q n p : ℚ) < 1+32*(Q n 2 : ℚ)/7) :
    (n.primeFactors.erase 2).card ≤ 3 := by
  classical
  let A := n.primeFactors.erase 2
  change A.card ≤ 3
  by_contra! hlarge
  have hAn : A.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨r,hr⟩ := hAn
  let B := A.erase r
  have hBcard : 3 ≤ B.card := by
    have h := Finset.card_erase_of_mem hr
    change (A.erase r).card = A.card-1 at h
    change 3 ≤ (A.erase r).card
    omega
  have hBnon : B.Nonempty := Finset.card_pos.mp (by omega)
  have hr' := (mem_erase.mp hr).2
  have hr2 := (mem_erase.mp hr).1
  have h2B : 2 ∉ B := fun hm => notMem_erase 2 n.primeFactors (mem_of_mem_erase hm)
  have hsub : insert 2 B ⊆ (n/r).primeFactors := by
    intro p hp
    rcases mem_insert.mp hp with rfl | hpB
    · exact mem_same_del n 2 r h2 hr' hr2.symm
    · exact mem_same_del n p r (mem_of_mem_erase (mem_of_mem_erase hpB)) hr' (mem_erase.mp hpB).1
  have hdel := (ratio_of_subset (n/r) (insert 2 B) hsub).trans (ratio_le_after_del n r hn hr' hproper)
  rw [prod_insert h2B, weight_same_del n 2 r hr' hr2.symm, w_two] at hdel
  have hprod : (∏ p ∈ B, (1+W (n/r) p)) = ∏ p ∈ B, (1+W n p) := by
    exact prod_congr rfl (fun p hp => by rw [weight_same_del n p r hr' (mem_erase.mp hp).1])
  rw [hprod] at hdel
  let a : ℚ := Q n 2
  let c : ℚ := 1+32*a/7
  have hc : 0 < c := by dsimp [c]; positivity
  have hterm : ∀ p ∈ B, (1:ℚ)/c < W n p := by
    intro p hp
    have hpA := mem_of_mem_erase hp
    have hp' := mem_of_mem_erase hpA
    have hpc : (p : ℚ) < c := (q_ge_p n p hp').trans_lt (hcap p hpA)
    exact ((div_lt_div_iff_of_pos_left (by norm_num) hc (by have := Nat.pos_of_mem_primeFactors hp'; positivity)).2 hpc).trans_le (w_ge_inv n p hp')
  have hsum : (3:ℚ)/c < ∑ p ∈ B, W n p := by
    have hh := Finset.sum_lt_sum_of_nonempty hBnon hterm
    rw [Finset.sum_const, nsmul_eq_mul] at hh
    have hcast : (3:ℚ) ≤ B.card := by exact_mod_cast hBcard
    have hm := mul_le_mul_of_nonneg_right hcast (show (0:ℚ) ≤ 1/c by positivity)
    rw [show (3:ℚ)/c = 3*(1/c) by ring]
    exact hm.trans_lt hh
  have hprod' := Cover342810.even_one_add_sum_le_prod B (W n) (fun p _ => w_nonneg n p)
  have hlt : 1+3/c ≤ ∏ p ∈ B, (1+W n p) := by linarith
  have hfac : 0 ≤ 2-1/a := by
    have hi : 1/a ≤ 1 := (div_le_iff₀ (by linarith : 0<a)).2 (by linarith)
    linarith
  have hmul := mul_le_mul_of_nonneg_left hlt hfac
  have hs := large_even_excess a ha
  change 2 < (2-1/a)*(1+3/c) at hs
  change (1+(1-1/a)) * (∏ p ∈ B, (1+W n p)) ≤ 2 at hdel
  nlinarith only [hmul, hs, hdel]

private lemma other_primes_bound_many (n : ℕ) (hn : 0 < n) (h2 : 2 ∈ n.primeFactors)
    (ha : 8 ≤ (Q n 2 : ℚ)) (hproper : ∀ d ∈ n.properDivisors, ¬d.Abundant)
    (htau : ∀ p ∈ n.primeFactors, p ≤ ∏ x ∈ n.primeFactors.erase p, (n.factorization x+1))
    (hcap : ∀ p ∈ n.primeFactors.erase 2, (Q n p : ℚ) < 1+32*(Q n 2 : ℚ)/7)
    (hmany : 2 ≤ (n.primeFactors.erase 2).card) : False := by
  classical
  let A := n.primeFactors.erase 2
  change 2 ≤ A.card at hmany
  have hcard : A.card ≤ 3 := even_card_odd_le_three n hn h2 ha hproper hcap
  have hge : ∀ p ∈ A, 2*(Q n 2 : ℚ)-1 ≤ p := by
    intro p hp
    have hrem : (A.erase p).Nonempty := by
      apply Finset.card_pos.mp
      rw [Finset.card_erase_of_mem hp]
      omega
    obtain ⟨r,hr⟩ := hrem
    exact even_odd_compare n p r hn h2 hp (mem_of_mem_erase hr) (mem_erase.mp hr).1.symm ha hproper
  have hexps : ∀ p ∈ A, n.factorization p = 1 := by
    intro p hp
    have hp' := mem_of_mem_erase hp
    have epos := exppos hp'
    by_contra h
    have he : 2 ≤ n.factorization p := by omega
    have hpow : p^2 ≤ Q n p := Nat.pow_le_pow_right (Nat.pos_of_mem_primeFactors hp') he
    have hpow' : (p : ℚ)^2 ≤ Q n p := by exact_mod_cast hpow
    have hs := large_even_square (Q n 2 : ℚ) ha
    have hsq : (2*(Q n 2 : ℚ)-1)^2 ≤ (p : ℚ)^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr (hge p hp))
        (show 0 ≤ (p : ℚ) + (2*(Q n 2 : ℚ)-1) by
          have hp0 : (0:ℚ) ≤ p := by positivity
          linarith)]
    linarith [hcap p hp]
  have hpne : A.Nonempty := by apply Finset.card_pos.mp; omega
  obtain ⟨p,hp⟩ := hpne
  have hp' := mem_of_mem_erase hp
  have hp2 := (mem_erase.mp hp).1
  have hA : insert 2 A = n.primeFactors := insert_erase h2
  have h2not : 2 ∉ A.erase p := fun h => notMem_erase 2 n.primeFactors (mem_of_mem_erase h)
  have hA2 : n.primeFactors.erase p = insert 2 (A.erase p) := by
    rw [← hA, Finset.erase_insert_of_ne hp2.symm]
  have hprod : (∏ x ∈ A.erase p, (n.factorization x+1)) = 2^(A.erase p).card := by
    calc
      _ = ∏ _x ∈ A.erase p, (2:ℕ) := prod_congr rfl fun x hx => by
        rw [hexps x (mem_of_mem_erase hx)]
      _ = _ := prod_const _
  have hcount : (A.erase p).card ≤ 2 := by
    rw [Finset.card_erase_of_mem hp]
    omega
  have hcount' : 2^(A.erase p).card ≤ 4 := by
    exact Nat.pow_le_pow_right (by decide : 0 < 2) hcount
  have ht := htau p hp'
  rw [hA2, prod_insert h2not, hprod] at ht
  have hpU : p ≤ 4*(n.factorization 2+1) := by
    calc
      p ≤ (n.factorization 2+1) * 2^(A.erase p).card := ht
      _ ≤ (n.factorization 2+1) * 4 := Nat.mul_le_mul_left _ hcount'
      _ = _ := Nat.mul_comm _ _
  have hl := hge p hp
  have haN : 8 ≤ Q n 2 := by exact_mod_cast ha
  have hE : 3 ≤ n.factorization 2 := by
    by_contra! ht
    have hle : Q n 2 ≤ 2^2 := Nat.pow_le_pow_right (by decide : 0<2) (by omega)
    omega
  by_cases hsmall : n.factorization 2 = 3
  · have hq : Q n 2 = 8 := by simp [Q,hsmall]
    rw [hq] at hl
    norm_num at hl
    have hln : 15 ≤ p := by exact_mod_cast hl
    have : p = 15 ∨ p = 16 := by omega
    have hpr := Nat.prime_of_mem_primeFactors hp'
    rcases this with rfl | rfl <;> norm_num at hpr
  · have hg := two_pow_growth (n.factorization 2) (by omega)
    have hln : 2*(Q n 2)-1 ≤ p := by
      have hc : (1:ℕ) ≤ 2*Q n 2 := by omega
      exact_mod_cast (show (((2*(Q n 2)-1 : ℕ) : ℚ)) ≤ p by
        push_cast [Nat.cast_sub hc]
        linarith)
    change 4*(n.factorization 2+1) < 2*Q n 2-1 at hg
    omega

private lemma other_primes_bound_one (n p : ℕ) (hn : 0 < n) (h2 : 2 ∈ n.primeFactors)
    (ha : 8 ≤ (Q n 2 : ℚ)) (hproper : ∀ d ∈ n.properDivisors, ¬d.Abundant)
    (htau : ∀ p ∈ n.primeFactors, p ≤ ∏ x ∈ n.primeFactors.erase p, (n.factorization x+1))
    (hA : n.primeFactors.erase 2 = {p}) : False := by
  classical
  have hp : p ∈ n.primeFactors.erase 2 := by simp [hA]
  have hp' := mem_of_mem_erase hp
  have hp2 := (mem_erase.mp hp).1
  have hpr := Nat.prime_of_mem_primeFactors hp'
  have hps : n.primeFactors = {2,p} := by
    rw [← insert_erase h2, hA]
  have hrem : n.primeFactors.erase p = {2} := by
    rw [hps, erase_insert_of_ne hp2.symm]
    simp
  have hbound := htau p hp'
  rw [hrem, prod_singleton] at hbound
  have haN : 8 ≤ Q n 2 := by exact_mod_cast ha
  have hE : 3 ≤ n.factorization 2 := by
    by_contra! ht
    have hle : Q n 2 ≤ 2^2 := Nat.pow_le_pow_right (by decide : 0<2) (by omega)
    omega
  have hg := two_pow_growth_small (n.factorization 2) hE
  have hx : (0:ℚ) < p := by exact_mod_cast hpr.pos
  have hap : 0 < (Q n 2 : ℚ) := by linarith
  have hout : (Q n 2 : ℚ)-1 ≤ p := by
    by_cases hsingle : n.factorization p = 1
    · have h := ratio_del_le n 2 hn h2 hproper
      rw [ratio_erase_two n h2, hA, prod_singleton] at h
      have hw : W n p = 1/(p : ℚ) := by simp [W, hsingle]
      rw [hw] at h
      have hh : (2-2/(Q n 2 : ℚ))*(1+1/(p : ℚ)) ≤ 2 := by
        convert h using 1 <;> ring
      exact mul_after_two _ _ hap hx hh
    · have hm : p ∈ (n/p).primeFactors := by
        rw [← Nat.support_factorization, Finsupp.mem_support_iff,
          fact_div_same hpr (Nat.dvd_of_mem_primeFactors hp')]
        have := exppos hp'
        omega
      have hsub : ({2,p} : Finset ℕ) ⊆ (n/p).primeFactors := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with hx|hx
        · rw [hx]
          exact mem_same_del n 2 p h2 hp' hp2.symm
        · rwa [hx]
      have h := (ratio_of_subset (n/p) {2,p} hsub).trans (ratio_le_after_del n p hn hp' hproper)
      rw [prod_insert (by simpa using hp2.symm), prod_singleton,
        weight_same_del n 2 p hp' hp2.symm, w_two] at h
      have hnorm : 1+(1-1/(Q n 2 : ℚ)) = 2-1/(Q n 2 : ℚ) := by ring
      rw [hnorm] at h
      have hh := fixed_two_lower _ _ _ ha hx (w_ge_inv (n/p) p hm) h
      linarith
  have hh : Q n 2-1 ≤ p := by
    have hc : (1:ℕ) ≤ Q n 2 := by omega
    exact_mod_cast (show (((Q n 2-1 : ℕ) : ℚ)) ≤ p by
      push_cast [Nat.cast_sub hc]
      exact hout)
  change n.factorization 2+1 < Q n 2-1 at hg
  omega

theorem cap_even (n : ℕ) (hn : 0 < n) (h2 : 2 ∈ n.primeFactors)
    (hR : 2 < R n)
    (hproper : ∀ d ∈ n.properDivisors, ¬d.Abundant)
    (htau : ∀ p ∈ n.primeFactors, p ≤ ∏ x ∈ n.primeFactors.erase p, (n.factorization x+1))
    (hdef : defect n.primeFactors (W n) ≤ R n-2) :
    n.factorization 2 ≤ 2 ∧ ∀ p ∈ n.primeFactors.erase 2, Q n p ≤ 25 := by
  classical
  have hd := even_overlap n h2 hR
  have he : n.factorization 2 ≤ 2 := by
    by_contra! ht
    have hNat : 8 ≤ Q n 2 := by
      change (2:ℕ)^3 ≤ 2^n.factorization 2
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have ha : 8 ≤ (Q n 2 : ℚ) := by exact_mod_cast hNat
    have hcap : ∀ p ∈ n.primeFactors.erase 2, (Q n p : ℚ) < 1+32*(Q n 2 : ℚ)/7 := by
      intro p hp
      have hp' := mem_of_mem_erase hp
      exact large_even_q_cap _ _ _ _ ha (q_gt_one n p hp') hd hdef (ratio_excess_le n p hn hp' hproper)
    let A := n.primeFactors.erase 2
    by_cases hmany : 2 ≤ A.card
    · exact other_primes_bound_many n hn h2 ha hproper htau hcap hmany
    · by_cases hzero : A.card = 0
      · have hA : A = ∅ := Finset.card_eq_zero.mp hzero
        have h := ratio_erase_two n h2
        rw [show n.primeFactors.erase 2 = ∅ from hA, prod_empty] at h
        have hh : (0:ℚ) ≤ 1/(Q n 2 : ℚ) := by positivity
        linarith
      · have hone : A.card = 1 := by omega
        obtain ⟨p,hp⟩ := Finset.card_eq_one.mp hone
        exact other_primes_bound_one n p hn h2 ha hproper htau hp
  refine ⟨he, ?_⟩
  intro p hp
  have hp' := mem_of_mem_erase hp
  have hQ : (Q n 2 : ℚ) = 2 ∨ (Q n 2 : ℚ) = 4 := by
    have hp := exppos h2
    have hz : n.factorization 2 = 1 ∨ n.factorization 2 = 2 := by omega
    rcases hz with hz|hz <;> norm_num [Q, hz]
  have hh := prime_powers_even_small _ _ _ _ hQ (q_gt_one n p hp') hd hdef
    (ratio_excess_le n p hn hp' hproper)
  have hh' : Q n p < 23 := by exact_mod_cast hh
  omega

theorem cap_odd (n : ℕ) (hn : 0 < n) (h2 : 2 ∉ n.primeFactors)
    (hR : 2 < R n) (hproper : ∀ d ∈ n.properDivisors, ¬d.Abundant)
    (hdef : defect n.primeFactors (W n) ≤ R n-2) :
    ∀ p ∈ n.primeFactors, Q n p ≤ 25 := by
  intro p hp
  by_contra! hh
  have hq : (26:ℚ) ≤ Q n p := by exact_mod_cast (show 26 ≤ Q n p by omega)
  have hE := ratio_excess_le n p hn hp hproper
  have hB : R n-2 ≤ 2/25 := hE.trans
    ((div_le_div_iff_of_pos_left (by norm_num) (by linarith : 0 < (Q n p:ℚ)-1)
      (by norm_num : (0:ℚ)<25)).2 (by linarith))
  have h0 : ∀ i ∈ n.primeFactors, 0 ≤ W n i := fun i _ => w_nonneg n i
  have h1 : ∀ i ∈ n.primeFactors, W n i ≤ 1 := fun i hi => weight_le_one n i hi
  have hgt : (2/25:ℚ) < defect n.primeFactors (W n) := by
    by_cases h3 : 3 ∈ n.primeFactors
    · have hw := w_bounds n 3 h3
      exact defect_gt_of_third_weight n.primeFactors (W n) 3 h3 h0 h1
        (by norm_num at hw; exact hw.1) (by norm_num at hw; exact hw.2) hR
    · have hquarter : ∀ i ∈ n.primeFactors, W n i ≤ 1/4 := by
        intro i hi
        have hpr := Nat.prime_of_mem_primeFactors hi
        have hin : 5 ≤ i := by
          by_contra! hlt
          have hmin := hpr.two_le
          have he : i = 2 ∨ i = 3 ∨ i = 4 := by omega
          rcases he with rfl|rfl|rfl
          · exact h2 hi
          · exact h3 hi
          · norm_num at hpr
        have hrat : (5:ℚ) ≤ i := by exact_mod_cast hin
        exact (w_bounds n i hi).2.trans ((div_le_div_iff_of_pos_left (by norm_num)
          (by linarith : 0<(i:ℚ)-1) (by norm_num : (0:ℚ)<4)).2 (by linarith))
      have hrB : R n ≤ 2 + 2/25 := by linarith
      exact defect_gt_of_quarter_weights n.primeFactors (W n) h0 hquarter hR hrB
  linarith
end Cover342810

open Finset
open scoped BigOperators
namespace Cover342810

private lemma box_prime_inj : Function.Injective boxPrime := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

private lemma box_prime_lower : ∀ i : Fin 9, 2 ≤ boxPrime i := by decide
private lemma box_prime_large : ∀ i : Fin 9, 3 ≤ i.val → 7 ≤ boxPrime i := by decide
private lemma box_prime_two : boxPrime (0 : Fin 9) = 2 := by decide
private lemma box_prime_three : boxPrime (1 : Fin 9) = 3 := by decide
private lemma box_prime_five : boxPrime (2 : Fin 9) = 5 := by decide

private lemma find_box_prime (p : ℕ) (hp : p.Prime) (h : p ≤ 25) :
    ∃ i : Fin 9, boxPrime i = p := by
  have hp2 := hp.two_le
  interval_cases p <;> first
    | exact ⟨0, by decide⟩
    | exact ⟨1, by decide⟩
    | exact ⟨2, by decide⟩
    | exact ⟨3, by decide⟩
    | exact ⟨4, by decide⟩
    | exact ⟨5, by decide⟩
    | exact ⟨6, by decide⟩
    | exact ⟨7, by decide⟩
    | exact ⟨8, by decide⟩
    | norm_num at hp

private lemma exponent_zero_off {n p : ℕ} (h : p ∉ n.primeFactors) : n.factorization p = 0 := by
  by_contra hn
  apply h
  rwa [← Nat.support_factorization, Finsupp.mem_support_iff]

private lemma weight_zero_off {n p : ℕ} (h : p ∉ n.primeFactors) : W n p = 0 := by
  simp [W, exponent_zero_off h]

private lemma mem_from_exp {n p : ℕ} (h : 0 < n.factorization p) : p ∈ n.primeFactors := by
  rw [← Nat.support_factorization, Finsupp.mem_support_iff]
  exact h.ne'

private lemma choose_box_exponents (n : ℕ) (h2 : n.factorization 2 ≤ 2)
    (hcap : ∀ p ∈ n.primeFactors, p ≠ 2 → Q n p ≤ 25) :
    ∃ (a b c : Fin 3) (f : Fin 6 → Bool), boxExponent a b c f = fun i => n.factorization (boxPrime i) := by
  have ht : ∀ p : ℕ, 3 ≤ p → n.factorization p ≤ 2 := by
    intro p hp
    by_contra! hh
    have hm := mem_from_exp (by omega : 0 < n.factorization p)
    have a := Nat.pow_le_pow_left (show 3 ≤ p from hp) 3
    have b : p^3 ≤ Q n p := Nat.pow_le_pow_right (by omega) (by omega)
    have c := hcap p hm (by omega)
    omega
  have hlarge : ∀ (i : Fin 9), 3 ≤ i.val → n.factorization (boxPrime i) ≤ 1 := by
    intro i hi
    by_contra! hh
    have h := box_prime_large i hi
    have hm := mem_from_exp (by omega : 0 < n.factorization (boxPrime i))
    have a := Nat.pow_le_pow_left h 2
    have b : (boxPrime i)^2 ≤ Q n (boxPrime i) := Nat.pow_le_pow_right (by omega) (by omega)
    have c := hcap (boxPrime i) hm (by omega)
    omega
  let a : Fin 3 := ⟨n.factorization 2, by omega⟩
  let b : Fin 3 := ⟨n.factorization 3, by have := ht 3 (by omega); omega⟩
  let c : Fin 3 := ⟨n.factorization 5, by have := ht 5 (by omega); omega⟩
  let f : Fin 6 → Bool := fun j => decide (0 < n.factorization (boxPrime ⟨j.val+3, by omega⟩))
  refine ⟨a,b,c,f,?_⟩
  funext i
  by_cases hi : 3 ≤ i.val
  · have h := hlarge i hi
    have hn : i.val ≠ 0 ∧ i.val ≠ 1 ∧ i.val ≠ 2 := by omega
    have hid : (⟨i.val - 3 + 3, by omega⟩ : Fin 9) = i := by
      apply Fin.ext
      change i.val - 3 + 3 = i.val
      omega
    simp only [boxExponent, hn.1, hn.2.1, hn.2.2, if_false, dif_pos hi, f, hid, decide_eq_true_eq]
    split <;> omega
  · have hcases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
    rcases hcases with hh | hh | hh
    · have : i = (0 : Fin 9) := Fin.ext hh
      subst i
      simp [boxExponent, a, box_prime_two]
    · have : i = (1 : Fin 9) := Fin.ext hh
      subst i
      simp [boxExponent, b, box_prime_three]
    · have : i = (2 : Fin 9) := Fin.ext hh
      subst i
      simp [boxExponent, c, box_prime_five]

private lemma box_image_erase (i : Fin 9) :
    ((Finset.univ : Finset (Fin 9)).erase i).image boxPrime =
      ((Finset.univ : Finset (Fin 9)).image boxPrime).erase (boxPrime i) := by
  ext p
  simp only [mem_image, mem_erase, mem_univ, and_true, true_and]
  constructor
  · rintro ⟨j,hj,rfl⟩
    exact ⟨fun h => hj (box_prime_inj h), ⟨j,rfl⟩⟩
  · rintro ⟨hi,j,rfl⟩
    exact ⟨j,fun hj => hi (congrArg boxPrime hj),rfl⟩

private theorem extend_box_prod {M : Type*} [CommMonoid M] (B : Finset ℕ)
    (hB : B ⊆ (Finset.univ : Finset (Fin 9)).image boxPrime) (F : ℕ → M)
    (hF : ∀ p ∈ (Finset.univ : Finset (Fin 9)).image boxPrime, p ∉ B → F p = 1) :
    (∏ i : Fin 9, F (boxPrime i)) = ∏ p ∈ B, F p := by
  rw [← Finset.prod_image box_prime_inj.injOn]
  exact (Finset.prod_subset hB hF).symm

private theorem extend_box_prod_erase {M : Type*} [CommMonoid M] (B : Finset ℕ)
    (hB : B ⊆ (Finset.univ : Finset (Fin 9)).image boxPrime) (i : Fin 9) (F : ℕ → M)
    (hF : ∀ p ∈ (Finset.univ : Finset (Fin 9)).image boxPrime, p ∉ B → F p = 1) :
    (∏ j ∈ (Finset.univ : Finset (Fin 9)).erase i, F (boxPrime j)) =
      ∏ p ∈ B.erase (boxPrime i), F p := by
  rw [← Finset.prod_image box_prime_inj.injOn, box_image_erase]
  apply (Finset.prod_subset (Finset.erase_subset_erase _ hB) ?_).symm
  intro p hp hnot
  exact hF p (mem_of_mem_erase hp) (fun h => hnot (mem_erase.mpr ⟨(mem_erase.mp hp).1,h⟩))

theorem n_eq_twelve_of_cap (n : ℕ) (hn : 0 < n) (h2 : n.factorization 2 ≤ 2)
    (hcap : ∀ p ∈ n.primeFactors, p ≠ 2 → Q n p ≤ 25)
    (hR : 2 < R n)
    (hdel : ∀ p ∈ n.primeFactors, R n -
      (∏ x ∈ n.primeFactors.erase p, (1+W n x))/(Q n p : ℚ) ≤ 2)
    (htau : ∀ p ∈ n.primeFactors, p ≤ ∏ x ∈ n.primeFactors.erase p, (n.factorization x+1))
    (hdef : defect n.primeFactors (W n) ≤ R n-2) : n = 12 := by
  classical
  let A := (Finset.univ : Finset (Fin 9)).image boxPrime
  let e : Fin 9 → ℕ := fun i => n.factorization (boxPrime i)
  have hA : n.primeFactors ⊆ A := by
    intro p hp
    have hb : p ≤ 25 := by
      by_cases hh : p = 2
      · omega
      · have hr := q_ge_p n p hp
        have hr' : p ≤ Q n p := by exact_mod_cast hr
        exact hr'.trans (hcap p hp hh)
    obtain ⟨i,hi⟩ := find_box_prime p (Nat.prime_of_mem_primeFactors hp) hb
    exact mem_image.mpr ⟨i, mem_univ _,hi⟩
  have w_eq : ∀ i, boxWeight e i = W n (boxPrime i) := fun i => rfl
  have hRe : boxRatio e = R n := by
    simp only [boxRatio, w_eq, R]
    exact extend_box_prod n.primeFactors hA (fun p => 1 + W n p) (fun p _ hp => by rw [weight_zero_off hp, add_zero])
  have hSe : boxSum e = S n := by
    simp only [boxSum, w_eq, S]
    rw [← Finset.sum_image box_prime_inj.injOn]
    exact (Finset.sum_subset hA fun p _ hp => weight_zero_off hp).symm
  have hVe : boxComplement e = V n := by
    simp only [boxComplement, w_eq, V]
    exact extend_box_prod n.primeFactors hA (fun p => 1 - W n p) (fun p _ hp => by rw [weight_zero_off hp, sub_zero])
  have hconditions : boxConditions e := by
    refine ⟨by rwa [hRe], ?_, ?_, ?_⟩
    · intro i hi
      have hm : boxPrime i ∈ n.primeFactors := mem_from_exp hi
      simp only [hRe, w_eq]
      rw [extend_box_prod_erase n.primeFactors hA i (fun p => 1+W n p)
        (fun p _ hp => by rw [weight_zero_off hp, add_zero])]
      exact hdel _ hm
    · intro i hi
      have hm : boxPrime i ∈ n.primeFactors := mem_from_exp hi
      change boxPrime i ≤ ∏ j ∈ (Finset.univ : Finset (Fin 9)).erase i, (n.factorization (boxPrime j)+1)
      rw [extend_box_prod_erase n.primeFactors hA i (fun p => n.factorization p+1)
        (fun p _ hp => by rw [exponent_zero_off hp, zero_add])]
      exact htau _ hm
    · rw [hSe,hVe,hRe]
      exact hdef
  have hval : boxValue e = n := by
    unfold boxValue e
    rw [← Finset.prod_image (f := fun p : ℕ => p^n.factorization p) box_prime_inj.injOn]
    have hprod : (∏ p ∈ n.primeFactors, p^n.factorization p) = n := by
      have h := Nat.prod_factorization_pow_eq_self hn.ne'
      rwa [Finsupp.prod,Nat.support_factorization] at h
    exact (Finset.prod_subset hA (fun p _ hp => by simp [exponent_zero_off hp])).symm.trans hprod
  obtain ⟨a,b,c,f,h⟩ := choose_box_exponents n h2 hcap
  have hh : boxExponent a b c f = e := h
  have hc := boxCertificate a b c f
  rw [hh,hval] at hc
  exact hc hconditions
end Cover342810

namespace Cover342810
open OMA.S_mo_342810

/-- The top-power of p dividing n must divide every divisor lost on removing p. -/
private theorem qdvd_of_loss {n p k : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hpn : p ∣ n)
    (hkn : k ∣ n) (hk : ¬ k ∣ n / p) : Q n p ∣ k := by
  have hk0 : k ≠ 0 := by rintro rfl; exact hn (by simpa using hkn)
  have hd0 : n / p ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hpn) hp.pos).ne'
  have hfac := (Nat.factorization_le_iff_dvd hk0 hn).2 hkn
  apply (hp.pow_dvd_iff_le_factorization hk0).2
  by_contra hlt
  have hlt' : k.factorization p < n.factorization p := Nat.lt_of_not_ge hlt
  apply hk
  apply (Nat.factorization_le_iff_dvd hk0 hd0).1
  intro r
  have hr := hfac r
  change k.factorization r ≤ (n / p).factorization r
  rw [Nat.factorization_div hpn, Finsupp.tsub_apply, hp.factorization]
  by_cases heq : r = p
  · subst r
    simp only [Finsupp.single_eq_same]
    omega
  · simpa [Finsupp.single_eq_of_ne heq] using hr

/-- A high modulus can cover at most one lift of a residue modulo n/p. -/
private theorem high_unique {p d k i j : ℕ} {x : ℤ} (hp : p.Prime)
    (hi : i < p) (hj : j < p) (hkd : ¬ k ∣ d) (hkn : k ∣ p * d)
    (h : x + (i : ℤ) * d ≡ x + (j : ℤ) * d [ZMOD k]) : i = j := by
  have ord : ∀ {a b : ℕ}, a < b → b < p →
      (x + (a : ℤ) * d ≡ x + (b : ℤ) * d [ZMOD k]) → False := by
    intro a b hab hbp habmod
    have hdiff : k ∣ (b-a) * d := by
      have hcast := (Int.ModEq.add_left_cancel' x habmod).dvd
      rw [← sub_mul, ← Int.ofNat_sub (Nat.le_of_lt hab), ← Int.natCast_mul] at hcast
      exact Int.natCast_dvd_natCast.mp hcast
    have hnotdvd : ¬ p ∣ b - a := by
      intro hdvd
      have hpos : 0 < b - a := by omega
      have := Nat.le_of_dvd hpos hdvd
      omega
    have hcop : p.Coprime (b-a) := hp.coprime_iff_not_dvd.mpr hnotdvd
    have hgd := Nat.dvd_gcd hkn hdiff
    rw [Nat.gcd_mul_right, hcop.gcd_eq_one, Nat.one_mul] at hgd
    exact hkd hgd
  rcases lt_trichotomy i j with hij | hij | hji
  · exact False.elim (ord hij hj h)
  · exact hij
  · exact False.elim (ord hji hi h.symm)

/-- In a minimal covering number, the missing residue mod n/p has p distinct lifts,
each requiring a distinct modulus containing the entire p-primary part of n. -/
theorem coverLifts (n p : ℕ) (hn : 0 < n) (hp : p ∈ n.primeFactors)
    (h : IsMinimalCoveringNumber n) : p ≤ (n / Q n p).divisors.card := by
  classical
  let d := n / p
  have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors hp
  have hd : d * p = n := Nat.div_mul_cancel hpn
  have hdn' : p * d = n := by rw [Nat.mul_comm, hd]
  have hdn : d ∣ n := ⟨p, hd.symm⟩
  have hdlt : d < n := Nat.div_lt_self hn hprime.one_lt
  obtain ⟨⟨M, r, hsys, hM⟩, hproper⟩ := h
  have hmod (k : ℕ) (hk : k ∈ M) : k ∣ n := by
    rw [← hM]
    exact Finset.dvd_lcm hk
  let L := M.filter (· ∣ d)
  have hL_dvd : L.lcm id ∣ d := Finset.lcm_dvd fun t ht => (Finset.mem_filter.mp ht).2
  have hL_ne : L.lcm id ≠ n := by
    intro heq
    have hnd : n ∣ d := heq ▸ hL_dvd
    have hdpos : 0 < d := Nat.div_pos (Nat.le_of_dvd hn hpn) hprime.pos
    exact (not_le_of_gt hdlt) (Nat.le_of_dvd hdpos hnd)
  have missing : ∃ x : ℤ, ∀ k ∈ L, ¬ x ≡ r k [ZMOD k] := by
    by_contra hh
    have hcov (x : ℤ) : ∃ k ∈ L, x ≡ r k [ZMOD k] := by
      by_contra hx
      exact hh ⟨x, fun k hk hr => hx ⟨k, hk, hr⟩⟩
    have hc : IsCoveringLcm (L.lcm id) :=
      ⟨L, r, ⟨fun t ht => hsys.1 t (Finset.mem_filter.mp ht).1, hcov⟩, rfl⟩
    exact hproper _ (hL_dvd.trans hdn) hL_ne hc
  obtain ⟨x, hx⟩ := missing
  have lifts (i : Fin p) : ∃ k ∈ M,
      (x + (i.val : ℤ) * d ≡ r k [ZMOD k]) ∧ ¬ k ∣ d := by
    obtain ⟨k, hk, hm⟩ := hsys.2 (x + (i.val : ℤ) * d)
    refine ⟨k, hk, hm, fun hkd => ?_⟩
    apply hx k (Finset.mem_filter.mpr ⟨hk, hkd⟩)
    have shift : x ≡ x + (i.val : ℤ) * d [ZMOD k] := Int.modEq_iff_dvd.mpr (by
      have heq : x + (i.val : ℤ) * d - x = (i.val : ℤ) * d := by omega
      rw [heq]
      exact dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hkd) _)
    exact shift.trans hm
  let f (i : Fin p) : ℕ := Classical.choose (lifts i)
  have hfM (i : Fin p) : f i ∈ M := (Classical.choose_spec (lifts i)).1
  have hf (i : Fin p) : (x + (i.val : ℤ) * d ≡ r (f i) [ZMOD f i]) ∧ ¬ f i ∣ d :=
    (Classical.choose_spec (lifts i)).2
  have hf_inj : Function.Injective f := by
    intro i j hij
    apply Fin.ext
    have hk : f i ∣ p * d := by simpa only [hdn'] using hmod (f i) (hfM i)
    apply high_unique hprime i.isLt j.isLt (hf i).2 hk
    have hj := (hf j).1
    rw [← hij] at hj
    exact (hf i).1.trans hj.symm
  have hf_dvd (i : Fin p) : Q n p ∣ f i :=
    qdvd_of_loss hn.ne' hprime hpn (hmod _ (hfM i)) (hf i).2
  let g : Fin p → ℕ := fun i => f i / Q n p
  have hg_mul (i : Fin p) : g i * Q n p = f i := Nat.div_mul_cancel (hf_dvd i)
  have hg_inj : Function.Injective g := by
    intro i j heq
    apply hf_inj
    rw [← hg_mul i, ← hg_mul j, heq]
  have hQ : 0 < Q n p := Nat.pow_pos hprime.pos
  have hQn : Q n p ∣ n := Nat.ordProj_dvd n p
  have hg_mem (i : Fin p) : g i ∈ (n / Q n p).divisors := by
    apply Nat.mem_divisors.mpr
    refine ⟨?_, (Nat.div_pos (Nat.le_of_dvd hn hQn) hQ).ne'⟩
    rw [← Nat.mul_dvd_mul_iff_right hQ, Nat.div_mul_cancel hQn, hg_mul]
    exact hmod _ (hfM i)
  have hsub : Finset.univ.image g ⊆ (n / Q n p).divisors := by
    intro k hk
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hk
    exact hg_mem i
  calc
    p = (Finset.univ.image g).card := by
      rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fin]
    _ ≤ (n / Q n p).divisors.card := Finset.card_le_card hsub

end Cover342810

open scoped BigOperators
open Finset

namespace Cover342810
noncomputable section
open Classical

private lemma card_filter_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (P : α → Prop) (Q : β → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ x, P x ↔ Q (e x)) :
    (univ.filter P).card = (univ.filter Q).card := by
  apply Finset.card_bij (fun i _ => e i)
  · intro i hi; exact mem_filter.mpr ⟨mem_univ _, (h i).mp (mem_filter.mp hi).2⟩
  · intro a ha b hb hab; exact e.injective hab
  · intro b hb
    refine ⟨e.symm b, mem_filter.mpr ⟨mem_univ _, (h _).mpr ?_⟩, e.apply_symm_apply _⟩
    rw [e.apply_symm_apply]
    exact (mem_filter.mp hb).2

private def resSet (n d a : ℕ) : Finset (Fin n) :=
  univ.filter fun x => x.val ≡ a [MOD d]

private lemma resSet_card_mul {d n : ℕ} (hd : 0 < d) (h : d ∣ n) (a : ℕ) :
    (resSet n d a).card * d = n := by
  obtain ⟨k, rfl⟩ := h
  have he : d * k = k * d := mul_comm d k
  rw [he]
  let b : Fin d := ⟨a % d, Nat.mod_lt _ hd⟩
  have hc := card_filter_equiv (finProdFinEquiv : Fin k × Fin d ≃ Fin (k * d))
    (fun x => x.2 = b) (fun x => x.val ≡ a [MOD d]) (fun x => by
      rw [Fin.ext_iff]
      change x.2.val = a % d ↔ (x.2.val + d * x.1.val) % d = a % d
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt x.2.isLt])
  have hprod : (univ.filter (fun x : Fin k × Fin d => x.2 = b)) =
      (univ : Finset (Fin k)) ×ˢ {b} := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_product, mem_singleton]
  rw [hprod, card_product, card_univ, card_singleton, Fintype.card_fin, mul_one] at hc
  rw [resSet, ← hc]

private lemma resSet_density {d n : ℕ} (hd : 0 < d) (hn : 0 < n) (h : d ∣ n) (a : ℕ) :
    ((resSet n d a).card : ℚ) / n = 1 / d := by
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hn)
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hd)
  apply (div_eq_div_iff hn' hd').mpr
  rw [one_mul]
  exact_mod_cast resSet_card_mul hd h a

private def finCRT {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) :
    Fin (a*b) ≃ Fin a × Fin b where
  toFun x := (⟨x.val % a, Nat.mod_lt _ ha⟩, ⟨x.val % b, Nat.mod_lt _ hb⟩)
  invFun x := ⟨Nat.chineseRemainder hab x.1.val x.2.val,
    Nat.chineseRemainder_lt_mul hab _ _ ha.ne' hb.ne'⟩
  left_inv x := by
    apply Fin.ext
    have hm := Nat.chineseRemainder_modEq_unique hab
      (show x.val ≡ x.val % a [MOD a] by simp [Nat.ModEq])
      (show x.val ≡ x.val % b [MOD b] by simp [Nat.ModEq])
    have hlt := Nat.chineseRemainder_lt_mul hab (x.val % a) (x.val % b) ha.ne' hb.ne'
    unfold Nat.ModEq at hm
    rw [Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt hlt] at hm
    exact hm.symm
  right_inv x := by
    simp only [Prod.ext_iff, Fin.ext_iff]
    constructor
    · exact Eq.trans (Nat.chineseRemainder hab x.1.val x.2.val).2.1 (Nat.mod_eq_of_lt x.1.isLt)
    · exact Eq.trans (Nat.chineseRemainder hab x.1.val x.2.val).2.2 (Nat.mod_eq_of_lt x.2.isLt)


private def pure (n p : ℕ) : Finset ℕ :=
  (Icc 1 (n.factorization p)).image (p ^ ·)

private def avoid (n : ℕ) (F : Finset ℕ) (r : ℕ → ℕ) (x : Fin n) : Prop :=
  ∀ d ∈ F, ¬ x.val ≡ r d [MOD d]

private def density (n : ℕ) (P : Fin n → Prop) : ℚ :=
  ((univ.filter P).card : ℚ) / n

private lemma density_nonneg (n : ℕ) (P : Fin n → Prop) : 0 ≤ density n P :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private lemma density_nonavoid {n : ℕ} (hn : 0 < n)
    (F : Finset ℕ) (r : ℕ → ℕ) (h : ∀ d ∈ F, 0 < d ∧ d ∣ n) :
    1 - density n (avoid n F r) ≤ ∑ d ∈ F, (1 : ℚ) / d := by
  have heq : (univ.filter (avoid n F r))ᶜ = F.biUnion fun d => resSet n d (r d) := by
    ext x
    simp [avoid, resSet, not_forall]
  have huniv : (univ.filter (avoid n F r)).card +
      (F.biUnion fun d => resSet n d (r d)).card = n := by
    rw [← heq, Finset.card_add_card_compl, Fintype.card_fin]
  have hnq : (0 : ℚ) < n := by exact_mod_cast hn
  have hs := Finset.card_biUnion_le (s := F) (t := fun d => resSet n d (r d))
  have hq : ((F.biUnion fun d => resSet n d (r d)).card : ℚ) / n ≤
      (∑ d ∈ F, ((resSet n d (r d)).card : ℚ)) / n := by
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast hs
  rw [Finset.sum_div] at hq
  have hq' : (∑ d ∈ F, ((resSet n d (r d)).card : ℚ) / n) =
      ∑ d ∈ F, (1 : ℚ) / d := by
    apply Finset.sum_congr rfl
    intro d hd
    exact resSet_density (h d hd).1 hn (h d hd).2 _
  rw [hq'] at hq
  have heq' : ((univ.filter (avoid n F r)).card : ℚ) +
      ((F.biUnion fun d => resSet n d (r d)).card : ℚ) = n := by exact_mod_cast huniv
  unfold density
  calc
    1 - ((univ.filter (avoid n F r)).card : ℚ) / n =
        ((F.biUnion fun d => resSet n d (r d)).card : ℚ) / n := by
          field_simp
          linarith
    _ ≤ _ := hq

private lemma avoid_mod {a b : ℕ} {x : Fin a} {y : Fin b} (F : Finset ℕ)
    (r : ℕ → ℕ) (h : x.val ≡ y.val [MOD b]) (hd : ∀ d ∈ F, d ∣ b) :
    avoid a F r x ↔ avoid b F r y := by
  unfold avoid
  constructor
  · intro hx d hF hy; exact hx d hF ((h.of_dvd (hd d hF)).trans hy)
  · intro hy d hF hx; exact hy d hF ((h.of_dvd (hd d hF)).symm.trans hx)

private lemma avoidCRT {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (F H : Finset ℕ) (r : ℕ → ℕ)
    (hF : ∀ d ∈ F, d ∣ a) (hH : ∀ d ∈ H, d ∣ b) :
    density (a*b) (avoid (a*b) (F ∪ H) r) =
      density a (avoid a F r) * density b (avoid b H r) := by
  have hc := card_filter_equiv (finCRT ha hb hab)
    (avoid (a*b) (F ∪ H) r)
    (fun x => avoid a F r x.1 ∧ avoid b H r x.2)
    (fun x => by
      have h1 : x.val ≡ ((finCRT ha hb hab) x).1.val [MOD a] := by
        simp [finCRT, Nat.ModEq]
      have h2 : x.val ≡ ((finCRT ha hb hab) x).2.val [MOD b] := by
        simp [finCRT, Nat.ModEq]
      rw [← avoid_mod F r h1 hF, ← avoid_mod H r h2 hH]
      classical
      simp [avoid, or_imp, forall_and])
  have hprod : (univ.filter (fun x : Fin a × Fin b =>
      avoid a F r x.1 ∧ avoid b H r x.2)) =
      (univ.filter (avoid a F r)) ×ˢ (univ.filter (avoid b H r)) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_product]
  rw [hprod, card_product] at hc
  unfold density
  rw [hc, Nat.cast_mul, Nat.cast_mul, div_mul_div_comm]

private lemma pure_dvd_Q {n p d : ℕ} (hd : d ∈ pure n p) : d ∣ Q n p := by
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hd
  exact pow_dvd_pow _ (Finset.mem_Icc.mp hj).2

private lemma pure_gt_one {n p d : ℕ} (hp : p.Prime) (hd : d ∈ pure n p) : 1 < d := by
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hd
  exact one_lt_pow₀ hp.one_lt (by have := (Finset.mem_Icc.mp hj).1; omega)

private lemma pure_sum {n p : ℕ} (hp : p.Prime) :
    ∑ d ∈ pure n p, (1 : ℚ) / d = W n p := by
  unfold pure W
  rw [Finset.sum_image]
  intro a ha b hb hab
  exact (pow_right_injective₀ hp.pos hp.ne_one) hab

private lemma pure_density (n p : ℕ) (hp : p.Prime) (r : ℕ → ℕ) :
    1 - W n p ≤ density (Q n p) (avoid (Q n p) (pure n p) r) := by
  have hQ : 0 < Q n p := pow_pos hp.pos _
  have h := density_nonavoid hQ (pure n p) r
    (fun d hd => ⟨lt_trans Nat.zero_lt_one (pure_gt_one hp hd), pure_dvd_Q hd⟩)
  rw [pure_sum hp] at h
  linarith

private lemma pureProd_dvd {n : ℕ} {A : Finset ℕ} {d : ℕ}
    (hd : d ∈ A.biUnion (pure n)) : d ∣ ∏ p ∈ A, Q n p := by
  obtain ⟨p, hp, hd⟩ := Finset.mem_biUnion.mp hd
  exact (pure_dvd_Q hd).trans (Finset.dvd_prod_of_mem _ hp)

private lemma pureProd_pos {n : ℕ} {A : Finset ℕ}
    (hA : A ⊆ n.primeFactors) : 0 < ∏ p ∈ A, Q n p := by
  apply Finset.prod_pos
  intro p hp
  exact pow_pos (Nat.prime_of_mem_primeFactors (hA hp)).pos _

private lemma pureProd_density (n : ℕ) (r : ℕ → ℕ)
    (hw : ∀ p ∈ n.primeFactors, W n p ≤ 1) (A : Finset ℕ)
    (hA : A ⊆ n.primeFactors) :
    (∏ p ∈ A, (1 - W n p)) ≤
      density (∏ p ∈ A, Q n p) (avoid _ (A.biUnion (pure n)) r) := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    change (1 : ℚ) ≤ density 1 (avoid 1 ∅ r)
    have hAll : (univ.filter (avoid 1 ∅ r) : Finset (Fin 1)) = univ := by
      ext x
      simp [avoid]
    unfold density
    rw [hAll]
    norm_num
  | @insert p A hp ih =>
    have hpn := hA (Finset.mem_insert_self _ _)
    have hp' := Nat.prime_of_mem_primeFactors hpn
    have hA' : A ⊆ n.primeFactors := fun q hq => hA (mem_insert_of_mem hq)
    have hc : (Q n p).Coprime (∏ q ∈ A, Q n q) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      exact Nat.coprime_pow_primes _ _ hp' (Nat.prime_of_mem_primeFactors (hA' hq))
        (fun he => hp (he ▸ hq))
    rw [Finset.prod_insert hp, Finset.prod_insert hp, Finset.biUnion_insert]
    have hQ : 0 < Q n p := pow_pos hp'.pos _
    rw [avoidCRT hQ (pureProd_pos hA') hc (pure n p) (A.biUnion (pure n)) r
      (fun d hd => pure_dvd_Q hd) (fun d hd => pureProd_dvd hd)]
    exact mul_le_mul (pure_density n p hp' r) (ih hA') (Finset.prod_nonneg fun q hq =>
      sub_nonneg.mpr (hw q (hA' hq))) (density_nonneg _ _)

private lemma pure_disjoint {n p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    Disjoint (pure n p) (pure n q) := by
  rw [Finset.disjoint_left]
  intro d hd he
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hd
  obtain ⟨b, hb, hab⟩ := Finset.mem_image.mp he
  apply hne
  apply (Nat.prime_dvd_prime_iff_eq hp hq).mp
  apply hp.dvd_of_dvd_pow (n := b)
  rw [hab]
  exact dvd_pow_self _ (by have := (Finset.mem_Icc.mp ha).1; omega)

private lemma pure_sum_all (n : ℕ) :
    ∑ d ∈ (n.primeFactors.biUnion (pure n)), (1 : ℚ) / d = S n := by
  classical
  rw [Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro p hp
    exact pure_sum (Nat.prime_of_mem_primeFactors hp)
  · intro p hp q hq hne
    exact pure_disjoint (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq) hne

private lemma noCoverAvoid_eq (n : ℕ) (F H : Finset ℕ) (r : ℕ → ℕ)
    (h : ∀ x : Fin n, ∃ d ∈ F ∪ H, x.val ≡ r d [MOD d]) (hn : 0 < n)
    (hH : ∀ d ∈ H, 0 < d ∧ d ∣ n) :
    density n (avoid n F r) ≤ ∑ d ∈ H, (1 : ℚ) / d := by
  have hs : univ.filter (avoid n F r) ⊆ H.biUnion (fun d => resSet n d (r d)) := by
    intro x hx
    obtain ⟨d, hd, hr⟩ := h x
    rcases mem_union.mp hd with hf | hh
    · exact ((mem_filter.mp hx).2 d hf hr).elim
    · exact mem_biUnion.mpr ⟨d, hh, mem_filter.mpr ⟨mem_univ _, hr⟩⟩
  unfold density
  have hc := le_trans (Finset.card_le_card hs)
    (Finset.card_biUnion_le (s := H) (t := fun d => resSet n d (r d)))
  have hcq : ((univ.filter (avoid n F r)).card : ℚ) ≤
      ∑ d ∈ H, ((resSet n d (r d)).card : ℚ) := by exact_mod_cast hc
  calc
    _ ≤ (∑ d ∈ H, ((resSet n d (r d)).card : ℚ)) / n :=
      div_le_div_of_nonneg_right hcq (Nat.cast_nonneg _)
    _ = _ := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro d hd
      exact resSet_density (hH d hd).1 hn (hH d hd).2 _

private lemma coverOverlapAux (n : ℕ) (hn : 0 < n) (r : ℕ → ℤ)
    (h : ∀ x : ℤ, ∃ d ∈ n.divisors.erase 1, x ≡ r d [ZMOD (d : ℤ)])
    (hR : R n = ∑ d ∈ n.divisors, (1 : ℚ) / (d : ℚ))
    (hw : ∀ p ∈ n.primeFactors, W n p ≤ 1) :
    S n - 1 + V n ≤ R n - 2 := by
  classical
  let F := n.primeFactors.biUnion (pure n)
  let H := n.divisors.erase 1 \ F
  let a : ℕ → ℕ := fun d => (r d % (d : ℤ)).toNat
  have Fsub : F ⊆ n.divisors.erase 1 := by
    intro d hd
    obtain ⟨p, hp, hd'⟩ := mem_biUnion.mp hd
    have hPrime := Nat.prime_of_mem_primeFactors hp
    have hn' : (∏ p ∈ n.primeFactors, Q n p) = n := (Nat.prod_primeFactors_pow_factorization hn.ne').symm
    have hdiv : d ∣ n := by rw [← hn']; exact pureProd_dvd hd
    exact mem_erase.mpr ⟨(pure_gt_one hPrime hd').ne', Nat.mem_divisors.mpr ⟨hdiv, hn.ne'⟩⟩
  have hUnion : F ∪ H = n.divisors.erase 1 := Finset.union_sdiff_of_subset Fsub
  have hCover : ∀ x : Fin n, ∃ d ∈ F ∪ H, x.val ≡ a d [MOD d] := by
    intro x
    obtain ⟨d, hd, hxr⟩ := h (x.val : ℤ)
    have hdv := (Nat.mem_divisors.mp (mem_of_mem_erase hd)).1
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdv hn
    have hInt : (0 : ℤ) < d := by exact_mod_cast hd0
    have hc : (a d : ℤ) = r d % (d : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hInt.ne')
    refine ⟨d, ?_, Int.natCast_modEq_iff.mp ?_⟩
    · rw [hUnion]
      exact hd
    · rw [hc]
      exact hxr.trans (Int.mod_modEq _ _).symm
  have hHd : ∀ d ∈ H, 0 < d ∧ d ∣ n := by
    intro d hd
    have := Nat.mem_divisors.mp (mem_of_mem_erase (mem_sdiff.mp hd).1)
    exact ⟨Nat.pos_of_dvd_of_pos this.1 hn, this.1⟩
  have hAux (k : ℕ) (hk : (∏ p ∈ n.primeFactors, Q n p) = k) :
      V n ≤ density k (avoid k F a) := by
    subst k
    exact pureProd_density n a hw n.primeFactors (Subset.refl _)
  have hA' := hAux n ((Nat.prod_primeFactors_pow_factorization hn.ne').symm)
  have hB := noCoverAvoid_eq n F H a hCover hn hHd
  have hFS : ∑ d ∈ F, (1 : ℚ) / d = S n := pure_sum_all n
  have hOne : 1 ∈ n.divisors := Nat.mem_divisors.mpr ⟨one_dvd _, hn.ne'⟩
  have hE : (∑ d ∈ n.divisors.erase 1, (1 : ℚ) / d) + 1 = R n := by
    simpa [hR] using Finset.sum_erase_add n.divisors
      (fun d : ℕ => (1 : ℚ) / (d : ℚ)) hOne
  have hFHS : (∑ d ∈ F, (1 : ℚ) / d) + (∑ d ∈ H, (1 : ℚ) / d) =
      ∑ d ∈ n.divisors.erase 1, (1 : ℚ) / d := by
    have hdisj : Disjoint F H := by
      rw [Finset.disjoint_left]
      intro d hd hHd'
      exact (mem_sdiff.mp hHd').2 hd
    rw [← Finset.sum_union hdisj, hUnion]
  linarith

/-- A congruence cover by distinct divisors forces enough total reciprocal modulus mass
to pay for the overlap of congruence classes that have coprime prime-power moduli. -/
theorem coverOverlapFinset (n : ℕ) (hn : 0 < n) (M : Finset ℕ) (r : ℕ → ℤ)
    (hM : ∀ d ∈ M, 1 < d)
    (hcover : ∀ x : ℤ, ∃ d ∈ M, x ≡ r d [ZMOD (d : ℤ)])
    (hlcm : M.lcm id = n)
    (hR : R n = ∑ d ∈ n.divisors, (1 : ℚ) / (d : ℚ))
    (hw : ∀ p ∈ n.primeFactors, W n p ≤ 1) :
    S n - 1 + V n ≤ R n - 2 := by
  apply coverOverlapAux n hn r _ hR hw
  intro x
  obtain ⟨d, hd, hxd⟩ := hcover x
  have hdvd : d ∣ n := hlcm ▸ (Finset.dvd_lcm (f := id) hd)
  exact ⟨d, mem_erase.mpr ⟨(hM d hd).ne', Nat.mem_divisors.mpr ⟨hdvd, hn.ne'⟩⟩, hxd⟩

end
end Cover342810

namespace Cover342810
open OMA.S_mo_342810

private theorem lift_as_product (n p : ℕ) (hn : 0 < n) (hp : p ∈ n.primeFactors)
    (h : IsMinimalCoveringNumber n) :
    p ≤ ∏ x ∈ n.primeFactors.erase p, (n.factorization x+1) := by
  have hl := coverLifts n p hn hp h
  have hd : 0 < n / Q n p := Nat.ordCompl_pos p hn.ne'
  have he : (n / Q n p).factorization = n.factorization.erase p := Nat.factorization_ordCompl n p
  have hs : (n / Q n p).primeFactors = n.primeFactors.erase p := by
    rw [← Nat.support_factorization, he, Finsupp.support_erase, Nat.support_factorization]
  rw [Nat.card_divisors hd.ne', hs] at hl
  convert hl using 1
  apply Finset.prod_congr rfl
  intro x hx
  rw [he, Finsupp.erase_ne (Finset.mem_erase.mp hx).1]

private theorem weight_le_unit (n p : ℕ) (hp : p ∈ n.primeFactors) : W n p ≤ 1 := by
  have h : (2 : ℚ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  exact (w_bounds n p hp).2.trans ((div_le_iff₀ (by linarith : 0 < (p : ℚ)-1)).2 (by linarith))

theorem final_result (n : ℕ) (hc : IsMinimalCoveringNumber n) (ha : IsPrimitiveAbundant n) : n = 12 := by
  have hn : 0 < n := by
    by_contra! hh
    have he : n = 0 := by omega
    have h := ha.1
    simp [he, Nat.Abundant] at h
  have hR := ratio_gt_two n ha.1
  have hdel := fun p hp => ratio_del_le n p hn hp ha.2
  have htau := fun p hp => lift_as_product n p hn hp hc
  have hdef : defect n.primeFactors (W n) ≤ R n-2 := by
    obtain ⟨M,r,⟨hM,hcover⟩,hlcm⟩ := hc.1
    exact coverOverlapFinset n hn M r hM hcover hlcm (ratio_sum n hn) (weight_le_unit n)
  have hcap : n.factorization 2 ≤ 2 ∧ ∀ p ∈ n.primeFactors, p ≠ 2 → Q n p ≤ 25 := by
    by_cases h2 : 2 ∈ n.primeFactors
    · obtain ⟨h2e, hc⟩ := cap_even n hn h2 hR ha.2 htau hdef
      exact ⟨h2e, fun p hp hp2 => hc p (Finset.mem_erase.mpr ⟨hp2,hp⟩)⟩
    · have h2e : n.factorization 2 = 0 := by
        by_contra hnz
        apply h2
        rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
      exact ⟨by omega, fun p hp _ => cap_odd n hn h2 hR ha.2 hdef p hp⟩
  exact n_eq_twelve_of_cap n hn hcap.1 hcap.2 hR hdel htau hdef
end Cover342810

theorem OMA.solution : type_of% @OMA.S_mo_342810.main := Cover342810.final_result
