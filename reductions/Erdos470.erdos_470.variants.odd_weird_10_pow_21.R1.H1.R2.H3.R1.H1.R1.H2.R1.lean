import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H1_R1
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Forall2
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Data.Set.Card
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
For six distinct prime factors with nine and five dividing the number, a
checked divisor-sum certificate settles the case where seven also divides.
Without seven, ordered prime factors and abundancy bounds give four cases,
according to the exponents of three and five.
-/

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H1_R1_H2_R1

namespace Seven

open Finset ArithmeticFunction
open scoped BigOperators

private abbrev Coordinates := List (ℕ × ℕ)

private def powerSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => powerSum p e + p ^ (e + 1)

private theorem powerSum_eq_sum (p e : ℕ) : powerSum p e = ∑ i ∈ range (e + 1), p ^ i := by
  induction e with
  | zero => simp [powerSum]
  | succ e ih => rw [powerSum, sum_range_succ, ih]

private def number (fs : Coordinates) : ℕ := (fs.map fun (p, e) => p ^ e).prod

private def divisorSum (fs : Coordinates) : ℕ := (fs.map fun (p, e) => powerSum p e).prod

private def index (p e : ℕ) : ℚ := (powerSum p e : ℚ) / (p : ℚ) ^ e

private def limitingIndex (p : ℕ) : ℚ := (p : ℚ) / ((p : ℚ) - 1)

private structure Slot where
  prime : ℕ
  exponent : ℕ
  fixed : Bool

private def Slot.Fits (s : Slot) (x : ℕ × ℕ) : Prop :=
  x.1.Prime ∧ s.prime = x.1 ∧ s.exponent ≤ x.2 ∧ (s.fixed = true → s.exponent = x.2)

private def Slot.upper (s : Slot) : ℚ :=
  if s.fixed then index s.prime s.exponent else limitingIndex s.prime

private def Slot.minimum (s : Slot) : ℕ × ℕ := (s.prime, s.exponent)

private def TailFits : ℕ → Coordinates → Prop
  | _, [] => True
  | p, (q, e) :: qs => p ≤ q ∧ 2 < q ∧ q.Prime ∧ Odd q ∧ 0 < e ∧ TailFits (q + 2) qs

private def tailUpper : ℕ → ℕ → ℚ
  | _, 0 => 1
  | p, r + 1 => limitingIndex p * tailUpper (p + 2) r

private theorem index_le_limitingIndex {p e : ℕ} (hp : 1 < p) :
    index p e ≤ limitingIndex p := by
  have hpq : (1 : ℚ) < p := by exact_mod_cast hp
  have hpow : (0 : ℚ) < (p : ℚ) ^ e := pow_pos (by linarith) _
  unfold index limitingIndex
  rw [powerSum_eq_sum]
  push_cast
  rw [div_le_div_iff₀ hpow (sub_pos.mpr hpq), geom_sum_mul, pow_succ]
  linarith

private theorem limitingIndex_antitone {p q : ℕ} (hp : 1 < p) (hpq : p ≤ q) :
    limitingIndex q ≤ limitingIndex p := by
  have hp' : (1 : ℚ) < p := by exact_mod_cast hp
  have hpq' : (p : ℚ) ≤ q := by exact_mod_cast hpq
  unfold limitingIndex
  rw [div_le_div_iff₀ (sub_pos.mpr (hp'.trans_le hpq')) (sub_pos.mpr hp')]
  nlinarith

private theorem slot_index_le {s : Slot} {x : ℕ × ℕ} (h : s.Fits x) :
    index x.1 x.2 ≤ s.upper := by
  obtain ⟨hp, hs, _, he⟩ := h
  cases hf : s.fixed
  · simpa [Slot.upper, hf, hs] using (index_le_limitingIndex (e := x.2) hp.one_lt)
  · simp [Slot.upper, hf, hs, he hf]

private theorem index_nonneg (p e : ℕ) : 0 ≤ index p e := by unfold index; positivity

private theorem limitingIndex_nonneg {p : ℕ} (hp : 1 < p) : 0 ≤ limitingIndex p := by
  have hp' : (1 : ℚ) < p := by exact_mod_cast hp
  exact div_nonneg (by positivity) (sub_nonneg.mpr hp'.le)

private theorem coordinate_index_eq (xs : Coordinates) :
    (xs.map fun x => index x.1 x.2).prod = (divisorSum xs : ℚ) / (number xs : ℚ) := by
  induction xs with
  | nil => simp [divisorSum, number]
  | cons x xs ih =>
    rcases x with ⟨p, e⟩
    simp only [List.map_cons, List.prod_cons, ih]
    simp only [index, divisorSum, number, List.map_cons, List.prod_cons, Nat.cast_mul,
      Nat.cast_pow, div_mul_div_comm]

private theorem coordinate_prod_nonneg (xs : Coordinates) :
    0 ≤ (xs.map fun x => index x.1 x.2).prod := by
  induction xs with
  | nil => norm_num
  | cons x xs ih => exact mul_nonneg (index_nonneg _ _) ih

private theorem slot_prod_upper {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) :
    (xs.map fun x => index x.1 x.2).prod ≤ (ss.map Slot.upper).prod := by
  induction h with
  | nil => simp
  | cons h₁ _ ih =>
    simp only [List.map_cons, List.prod_cons]
    refine mul_le_mul (slot_index_le h₁) ih ?_ ((index_nonneg _ _).trans (slot_index_le h₁))
    exact coordinate_prod_nonneg _

private theorem tailUpper_nonneg {p : ℕ} (hp : 1 < p) (r : ℕ) : 0 ≤ tailUpper p r := by
  induction r generalizing p with
  | zero => simp [tailUpper]
  | succ r ih => exact mul_nonneg (limitingIndex_nonneg hp) (ih (by omega))

private theorem tailUpper_antitone {p q : ℕ} (hp : 1 < p) (hpq : p ≤ q) (r : ℕ) :
    tailUpper q r ≤ tailUpper p r := by
  induction r generalizing p q with
  | zero => simp [tailUpper]
  | succ r ih =>
    exact mul_le_mul (limitingIndex_antitone hp hpq) (ih (by omega) (by omega))
      (tailUpper_nonneg (show 1 < q + 2 by omega) r) (limitingIndex_nonneg hp)

private theorem tail_prod_upper {p : ℕ} {xs : Coordinates} (hp : 1 < p) (h : TailFits p xs) :
    (xs.map fun x => index x.1 x.2).prod ≤ tailUpper p xs.length := by
  induction xs generalizing p with
  | nil => simp [tailUpper]
  | cons x xs ih =>
    rcases x with ⟨q, e⟩
    obtain ⟨hpq, _, hq, _, _, ht⟩ := h
    simp only [List.map_cons, List.prod_cons, List.length_cons, tailUpper]
    exact mul_le_mul ((index_le_limitingIndex hq.one_lt).trans (limitingIndex_antitone hp hpq))
      ((ih (show 1 < q + 2 by omega) ht).trans
        (tailUpper_antitone (show 1 < p + 2 by omega) (by omega) xs.length))
      (coordinate_prod_nonneg xs) (limitingIndex_nonneg hp)

private theorem tailFits_of_sorted {xs : Coordinates} {p : ℕ}
    (hp : 2 < p)
    (hlo : ∀ x ∈ xs, p ≤ x.1)
    (hlocal : ∀ x ∈ xs, x.1.Prime ∧ Odd x.1 ∧ 0 < x.2)
    (horder : xs.Pairwise (fun x y => x.1 < y.1)) : TailFits p xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨q, e⟩ := x
    have hq := hlo (q, e) (by simp)
    obtain ⟨hprime, hodd, he⟩ := hlocal (q, e) (by simp)
    change p ≤ q at hq
    obtain ⟨horder, htail⟩ := List.pairwise_cons.mp horder
    refine ⟨hq, by omega, hprime, hodd, he, ih (by omega) ?_ ?_ htail⟩
    · intro z hz
      have hlt := horder z hz
      have hzodd := (hlocal z (List.mem_cons_of_mem _ hz)).2.1
      obtain ⟨a, ha⟩ := hodd
      obtain ⟨b, hb⟩ := hzodd
      change q < z.1 at hlt
      omega
    · intro z hz
      exact hlocal z (List.mem_cons_of_mem _ hz)

private def PrimeCoordinates (xs : Coordinates) : Prop :=
  (∀ x ∈ xs, x.1.Prime) ∧ xs.Pairwise (fun x y => x.1 < y.1)

private theorem number_cons (x : ℕ × ℕ) (xs : Coordinates) :
    number (x :: xs) = x.1 ^ x.2 * number xs := rfl

private theorem number_append (xs ys : Coordinates) : number (xs ++ ys) = number xs * number ys := by
  simp [number, List.prod_append]

private theorem divisorSum_append (xs ys : Coordinates) :
    divisorSum (xs ++ ys) = divisorSum xs * divisorSum ys := by
  simp [divisorSum, List.prod_append]

private theorem number_pos {xs : Coordinates} (h : ∀ x ∈ xs, Nat.Prime x.1) : 0 < number xs := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    rw [number_cons]
    exact Nat.mul_pos (pow_pos (h x (by simp)).pos _)
      (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

private theorem divisorSum_eq {xs : Coordinates} (hs : PrimeCoordinates xs) :
    divisorSum xs = ∑ d ∈ (number xs).divisors, d := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    obtain ⟨hp, hlt⟩ := hs
    obtain ⟨horder, htail⟩ := List.pairwise_cons.mp hlt
    have hp' : ∀ y ∈ xs, Nat.Prime y.1 := fun y hy => hp y (List.mem_cons_of_mem _ hy)
    have hcop : (x.1 ^ x.2).Coprime (number xs) := by
      apply Nat.coprime_list_prod_right_iff.mpr
      intro m hm
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
      exact Nat.coprime_pow_primes _ _ (hp x (by simp)) (hp' y hy) (horder y hy).ne
    rw [number_cons, hcop.sum_divisors_mul, ← ih ⟨hp', htail⟩,
      ← ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply_prime_pow (hp x (by simp))]
    change powerSum x.1 x.2 * divisorSum xs = _
    rw [powerSum_eq_sum]

private theorem deficient_iff_divisorSum_lt {xs : Coordinates} (hs : PrimeCoordinates xs) :
    (number xs).Deficient ↔ divisorSum xs < 2 * number xs := by
  rw [divisorSum_eq hs, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  unfold Nat.Deficient
  omega

private theorem slot_fits_split {s : Slot} {x : ℕ × ℕ} (h : s.Fits x) (hf : s.fixed = false) :
    ({s with fixed := true} : Slot).Fits x ∨ ({s with exponent := s.exponent + 1} : Slot).Fits x := by
  obtain ⟨hp, hq, he, _⟩ := h
  by_cases eq : s.exponent = x.2
  · exact Or.inl ⟨hp, hq, he, fun _ => eq⟩
  · exact Or.inr ⟨hp, hq, by dsimp; omega, by simp [hf]⟩

private theorem minimum_dvd {ss : List Slot} {xs : Coordinates} (h : List.Forall₂ Slot.Fits ss xs) :
    number (ss.map Slot.minimum) ∣ number xs := by
  induction h with
  | nil => exact dvd_rfl
  | @cons s x ss xs hfit _ ih =>
    simp only [List.map_cons, number_cons, Slot.minimum, hfit.2.1]
    exact Nat.mul_dvd_mul (pow_dvd_pow _ hfit.2.2.1) ih

private theorem exists_fit_of_mem {s : Slot} {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) (hm : s ∈ ss) : ∃ x ∈ xs, s.Fits x := by
  induction h with
  | nil => simp at hm
  | @cons t x ts xs hfit ht ih =>
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨x, by simp, hfit⟩
    · obtain ⟨y, hy, hsy⟩ := ih hm
      exact ⟨y, List.mem_cons_of_mem _ hy, hsy⟩

private theorem minimum_valid {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) (hxs : PrimeCoordinates xs) :
    PrimeCoordinates (ss.map Slot.minimum) := by
  induction h with
  | nil => simp [PrimeCoordinates]
  | @cons s x ss xs hfit ht ih =>
    obtain ⟨hp, hpw⟩ := hxs
    obtain ⟨horder, htail⟩ := List.pairwise_cons.mp hpw
    obtain ⟨htp, htw⟩ := ih ⟨fun y hy => hp y (List.mem_cons_of_mem _ hy), htail⟩
    constructor
    · simp only [List.map_cons, List.mem_cons, forall_eq_or_imp]
      exact ⟨by simpa only [Slot.minimum, hfit.2.1] using hfit.1, htp⟩
    · simp only [List.map_cons, List.pairwise_cons]
      refine ⟨?_, htw⟩
      intro y hy
      obtain ⟨t, htmem, rfl⟩ := List.mem_map.mp hy
      obtain ⟨z, hzmem, hzfit⟩ := exists_fit_of_mem ht htmem
      simpa only [Slot.minimum, hfit.2.1, hzfit.2.1] using horder z hzmem

private structure Box where
  slots : List Slot
  next : ℕ
  remaining : ℕ

private def Box.Matches (b : Box) (xs ys : Coordinates) : Prop :=
  List.Forall₂ Slot.Fits b.slots xs ∧ TailFits b.next ys ∧ ys.length = b.remaining

private def Box.Closed (b : Box) : Prop :=
  ∀ xs ys, b.Matches xs ys → PrimeCoordinates (xs ++ ys) →
    (number (xs ++ ys)).Weird →
    (∀ d ∈ (number (xs ++ ys)).properDivisors, d.Deficient) → number (xs ++ ys) < 10 ^ 21 → False

private def Box.minimum (b : Box) : Coordinates := b.slots.map Slot.minimum

private def Box.upper (b : Box) : ℚ := (b.slots.map Slot.upper).prod * tailUpper b.next b.remaining

private def Slot.upperNum (s : Slot) : ℕ :=
  if s.fixed then powerSum s.prime s.exponent else s.prime

private def Slot.upperDen (s : Slot) : ℕ :=
  if s.fixed then s.prime ^ s.exponent else s.prime - 1

private def tailNum : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, r + 1 => p * tailNum (p + 2) r

private def tailDen : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, r + 1 => (p - 1) * tailDen (p + 2) r

private def Box.upperNum (b : Box) : ℕ := (b.slots.map Slot.upperNum).prod * tailNum b.next b.remaining

private def Box.upperDen (b : Box) : ℕ := (b.slots.map Slot.upperDen).prod * tailDen b.next b.remaining

private theorem Slot.upper_eq (s : Slot) (hp : 1 < s.prime) :
    s.upper = (s.upperNum : ℚ) / (s.upperDen : ℚ) := by
  cases hs : s.fixed
  · have h : 1 ≤ s.prime := by omega
    simp [Slot.upper, Slot.upperNum, Slot.upperDen, hs, limitingIndex, Nat.cast_sub h]
  · simp [Slot.upper, Slot.upperNum, Slot.upperDen, hs, index]

private theorem slot_upper_eq {ss : List Slot} (h : ∀ s ∈ ss, 1 < s.prime) :
    (ss.map Slot.upper).prod = ((ss.map Slot.upperNum).prod : ℚ) /
      ((ss.map Slot.upperDen).prod : ℚ) := by
  induction ss with
  | nil => simp
  | cons s ss ih =>
    simp only [List.map_cons, List.prod_cons, Nat.cast_mul]
    rw [s.upper_eq (h s (by simp)), ih (fun t ht => h t (by simp [ht])), div_mul_div_comm]

private theorem tailUpper_eq {p : ℕ} (hp : 1 < p) (r : ℕ) :
    tailUpper p r = (tailNum p r : ℚ) / (tailDen p r : ℚ) := by
  induction r generalizing p with
  | zero => simp [tailUpper, tailNum, tailDen]
  | succ r ih =>
    simp only [tailUpper, tailNum, tailDen, Nat.cast_mul, limitingIndex]
    rw [ih (by omega), div_mul_div_comm, Nat.cast_sub (show 1 ≤ p by omega)]
    simp

private theorem Slot.upperDen_pos (s : Slot) (hp : 1 < s.prime) : 0 < s.upperDen := by
  unfold Slot.upperDen
  split
  · exact pow_pos (by omega) _
  · omega

private theorem slot_den_pos {ss : List Slot} (h : ∀ s ∈ ss, 1 < s.prime) :
    0 < (ss.map Slot.upperDen).prod := by
  induction ss with
  | nil => decide
  | cons s ss ih =>
    exact Nat.mul_pos (s.upperDen_pos (h s (by simp))) (ih (fun t ht => h t (by simp [ht])))

private theorem tail_den_pos {p : ℕ} (hp : 1 < p) (r : ℕ) : 0 < tailDen p r := by
  induction r generalizing p with
  | zero => simp [tailDen]
  | succ r ih => exact Nat.mul_pos (by omega) (ih (by omega))

private theorem close_of_upper_le_two {b : Box} (hnext : 1 < b.next) (hbound : b.upper ≤ 2) :
    b.Closed := by
  intro xs ys ⟨hxs, hys, hylen⟩ hvalid hw _ _
  have hprod :
      ((xs ++ ys).map fun x => index x.1 x.2).prod ≤ b.upper := by
    rw [List.map_append, List.prod_append, Box.upper, ← hylen]
    have h := slot_prod_upper hxs
    exact mul_le_mul h (tail_prod_upper hnext hys) (coordinate_prod_nonneg _)
      ((coordinate_prod_nonneg _).trans h)
  rw [coordinate_index_eq, divisorSum_eq hvalid, ← Nat.abundancyIndex] at hprod
  exact (Nat.abundant_iff_two_lt_abundancyIndex.mp hw.1).not_ge (hprod.trans hbound)

private theorem close_of_upperNum_le {b : Box} (hnext : 1 < b.next)
    (hbound : b.upperNum ≤ 2 * b.upperDen) : b.Closed := by
  intro xs ys hmatch hcoord hw hprim hsize
  have hslot (s : Slot) (hs : s ∈ b.slots) : 1 < s.prime := by
    obtain ⟨x, _, hfit⟩ := exists_fit_of_mem hmatch.1 hs
    rw [hfit.2.1]
    exact hfit.1.one_lt
  have hden : 0 < b.upperDen := Nat.mul_pos (slot_den_pos hslot) (tail_den_pos hnext _)
  have h : b.upper ≤ 2 := by
    rw [Box.upper, slot_upper_eq hslot, tailUpper_eq hnext, div_mul_div_comm, ← Nat.cast_mul, ← Nat.cast_mul]
    change (b.upperNum : ℚ) / (b.upperDen : ℚ) ≤ 2
    rw [div_le_iff₀ (by exact_mod_cast hden)]
    exact_mod_cast hbound
  exact close_of_upper_le_two hnext h xs ys hmatch hcoord hw hprim hsize

private theorem primeCoordinates_left {xs ys : Coordinates} (h : PrimeCoordinates (xs ++ ys)) :
    PrimeCoordinates xs :=
  ⟨fun x hx => h.1 x (List.mem_append_left _ hx), (List.pairwise_append.mp h.2).1⟩

private theorem close_at_nondeficient_minimum {b : Box}
    (hnondef : 2 * number b.minimum ≤ divisorSum b.minimum)
    (hpoint : ¬ (number b.minimum).Abundant ∨ (number b.minimum).Pseudoperfect ∨
      ∃ d ∈ (number b.minimum).properDivisors, ¬ d.Deficient) :
    b.Closed := by
  intro xs ys ⟨hfit, _, _⟩ hvalid hw hprimitive _
  have hdvd : number b.minimum ∣ number (xs ++ ys) := by
    rw [number_append]
    exact dvd_mul_of_dvd_left (minimum_dvd hfit) _
  have hmin : PrimeCoordinates b.minimum := minimum_valid hfit (primeCoordinates_left hvalid)
  have hnd : ¬ (number b.minimum).Deficient :=
    fun h => (deficient_iff_divisorSum_lt hmin).mp h |>.not_ge hnondef
  obtain hlt | heq := lt_or_eq_of_le (Nat.le_of_dvd hw.1.pos hdvd)
  · exact hnd (hprimitive _ (Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩))
  · rw [heq] at hpoint
    rcases hpoint with h | h | ⟨d, hd, h⟩
    · exact h hw.1
    · exact hw.2 h
    · exact h (hprimitive d hd)

private def tightlySorted : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: as => decide (a < b) && tightlySorted (b :: as)

private theorem tightlySorted_pairwise {ds : List ℕ} (h : tightlySorted ds = true) :
    ds.Pairwise (· < ·) := by
  induction ds with
  | nil => exact .nil
  | cons a ds ih =>
    cases ds with
    | nil => exact .cons (by simp) .nil
    | cons b ds =>
      simp only [tightlySorted, Bool.and_eq_true, decide_eq_true_eq] at h
      have hpw := ih h.2
      refine .cons ?_ hpw
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact h.1
      · exact h.1.trans ((List.pairwise_cons.mp hpw).1 c hc)

private theorem tightlySorted_nodup {ds : List ℕ} (h : tightlySorted ds = true) : ds.Nodup :=
  (tightlySorted_pairwise h).imp Nat.ne_of_lt

private theorem pseudoperfect_of_excess_list {n : ℕ} {ds : List ℕ}
    (hn : 0 < n) (hnodup : ds.Nodup) (hdivs : ∀ d ∈ ds, d ∣ n ∧ d < n)
    (hsum : ∑ d ∈ n.divisors, d = 2 * n + ds.sum) : n.Pseudoperfect := by
  have hds : ∑ d ∈ ds.toFinset, d = ds.sum := by
    clear hsum hdivs
    induction ds with
    | nil => simp
    | cons d ds ih =>
      obtain ⟨hd, hnd⟩ := List.nodup_cons.mp hnodup
      have hd' : d ∉ ds.toFinset := by simpa using hd
      rw [List.toFinset_cons, sum_insert hd', List.sum_cons, ih hnd]
  have hsub : ds.toFinset ⊆ n.properDivisors := by
    intro d hd
    exact Nat.mem_properDivisors.mpr (hdivs d (List.mem_toFinset.mp hd))
  refine ⟨hn, n.properDivisors \ ds.toFinset, sdiff_subset, ?_⟩
  have hdiff := sum_sdiff (f := fun d : ℕ => d) hsub
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at hsum
  omega

private theorem close_minimum_eq_two {b : Box}
    (h : divisorSum b.minimum = 2 * number b.minimum) : b.Closed := by
  intro xs ys hmatch hvalid hw hproper hsize
  have hv : PrimeCoordinates b.minimum := minimum_valid hmatch.1 (primeCoordinates_left hvalid)
  have hp : ¬ (number b.minimum).Abundant := by
    rw [Nat.abundant_iff_sum_divisors, ← divisorSum_eq hv, h]
    exact lt_irrefl _
  exact close_at_nondeficient_minimum h.ge (Or.inl hp) xs ys hmatch hvalid hw hproper hsize

private theorem close_minimum_witness {b : Box} {ds : List ℕ}
    (hnodup : ds.Nodup) (hdivs : ∀ d ∈ ds, d ∣ number b.minimum ∧ d < number b.minimum)
    (hsum : divisorSum b.minimum = 2 * number b.minimum + ds.sum) : b.Closed := by
  intro xs ys hmatch hvalid hw hproper hsize
  have hv : PrimeCoordinates b.minimum := minimum_valid hmatch.1 (primeCoordinates_left hvalid)
  have hnondef : 2 * number b.minimum ≤ divisorSum b.minimum := by omega
  have h : (number b.minimum).Pseudoperfect := pseudoperfect_of_excess_list
    (number_pos hv.1) hnodup hdivs (divisorSum_eq hv ▸ hsum)
  exact close_at_nondeficient_minimum hnondef (Or.inr (Or.inl h)) xs ys hmatch hvalid hw hproper hsize

private theorem close_minimum_has_nondeficient_divisor {b : Box} {d : ℕ}
    (hnondef : 2 * number b.minimum ≤ divisorSum b.minimum)
    (hdvd : d ∣ number b.minimum) (hdlt : d < number b.minimum) (hd : ¬ d.Deficient) :
    b.Closed :=
  close_at_nondeficient_minimum hnondef (Or.inr (Or.inr
    ⟨d, Nat.mem_properDivisors.mpr ⟨hdvd, hdlt⟩, hd⟩))

private theorem forall₂_slot_split {ss : List Slot} {xs : Coordinates} {i : ℕ} {s : Slot}
    (h : List.Forall₂ Slot.Fits ss xs) (hi : ss[i]? = some s) (hf : s.fixed = false) :
    List.Forall₂ Slot.Fits (ss.set i {s with fixed := true}) xs ∨
    List.Forall₂ Slot.Fits (ss.set i {s with exponent := s.exponent + 1}) xs := by
  induction h generalizing i with
  | nil => simp at hi
  | @cons t x ss xs hfit _ ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst t
      rcases slot_fits_split hfit hf with h | h
      · exact Or.inl (.cons h (by assumption))
      · exact Or.inr (.cons h (by assumption))
    | succ i =>
      simp only [List.getElem?_cons_succ] at hi
      rcases ih hi with h | h
      · exact Or.inl (.cons hfit h)
      · exact Or.inr (.cons hfit h)

private theorem close_split_slot {b : Box} {i : ℕ} {s : Slot}
    (hi : b.slots[i]? = some s) (hf : s.fixed = false)
    (h₁ : ({b with slots := b.slots.set i {s with fixed := true}} : Box).Closed)
    (h₂ : ({b with slots := b.slots.set i {s with exponent := s.exponent + 1}} : Box).Closed) :
    b.Closed := by
  intro xs ys ⟨hf₂, ht, hr⟩ hp hw hprim hsize
  rcases forall₂_slot_split hf₂ hi hf with h | h
  · exact h₁ xs ys ⟨h, ht, hr⟩ hp hw hprim hsize
  · exact h₂ xs ys ⟨h, ht, hr⟩ hp hw hprim hsize

private theorem close_split_next {ss : List Slot} {p r : ℕ} (hodd : Odd p)
    (hskip : (⟨ss, p + 2, r + 1⟩ : Box).Closed)
    (htake : p.Prime → (⟨ss ++ [⟨p, 1, false⟩], p + 2, r⟩ : Box).Closed) :
    (⟨ss, p, r + 1⟩ : Box).Closed := by
  intro xs ys ⟨hx, hy, hlen⟩ hcoord hw hprim hsize
  cases ys with
  | nil => simp at hlen
  | cons y ys =>
    obtain ⟨q, e⟩ := y
    obtain ⟨hpq, hqlo, hq, hqodd, he, ht⟩ := hy
    change p ≤ q at hpq
    by_cases heq : q = p
    · subst q
      have hfit : Slot.Fits ⟨p, 1, false⟩ (p, e) :=
        ⟨hq, rfl, he, by simp⟩
      have eq : xs ++ (p, e) :: ys = (xs ++ [(p, e)]) ++ ys := by
        simp [List.append_assoc]
      rw [eq] at hcoord hw hprim hsize
      exact htake hq (xs ++ [(p, e)]) ys
        ⟨List.rel_append hx (.cons hfit .nil), ht, by simpa using hlen⟩ hcoord hw hprim hsize
    · have hlt : p + 2 ≤ q := by
        obtain ⟨a, ha⟩ := hodd
        obtain ⟨b, hb⟩ := hqodd
        omega
      exact hskip xs ((q, e) :: ys) ⟨hx, ⟨hlt, hqlo, hq, hqodd, he, ht⟩, hlen⟩ hcoord hw hprim hsize

private theorem number_gt_one_of_tail {p : ℕ} {ys : Coordinates} (h : TailFits p ys)
    (hne : ys ≠ []) : 1 < number ys := by
  induction ys generalizing p with
  | nil => contradiction
  | cons y ys ih =>
    obtain ⟨q, e⟩ := y
    obtain ⟨_, hq, hprime, _, he, ht⟩ := h
    have hpow : 1 < q ^ e := one_lt_pow₀ (by omega) he.ne'
    rw [number_cons]
    change 1 < q ^ e * number ys
    by_cases hnil : ys = []
    · simpa [hnil, number] using hpow
    · exact hpow.trans_le (Nat.le_mul_of_pos_right _ (ih ht hnil).pos)

private theorem close_minimum_with_tail {b : Box} (hr : 0 < b.remaining)
    (hnondef : 2 * number b.minimum ≤ divisorSum b.minimum) : b.Closed := by
  intro xs ys ⟨hfit, htail, hylen⟩ hvalid hw hprimitive _
  have hne : ys ≠ [] := by
    rintro rfl
    simp at hylen
    omega
  have hlarge := number_gt_one_of_tail htail hne
  have hxs : 0 < number xs := number_pos (primeCoordinates_left hvalid).1
  have hdvd := minimum_dvd hfit
  have hlt : number b.minimum < number (xs ++ ys) := by
    rw [number_append]
    exact (Nat.le_of_dvd hxs hdvd).trans_lt (by
      simpa using (Nat.mul_lt_mul_of_pos_left hlarge hxs))
  have hmem : number b.minimum ∈ (number (xs ++ ys)).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨by
      rw [number_append]
      exact dvd_mul_of_dvd_left hdvd _, hlt⟩
  have hv : PrimeCoordinates b.minimum := minimum_valid hfit (primeCoordinates_left hvalid)
  exact (deficient_iff_divisorSum_lt hv).mp (hprimitive _ hmem) |>.not_ge hnondef

private def decrement : Coordinates → ℕ → Coordinates
  | [], _ => []
  | (p, e) :: xs, 0 => (p, e - 1) :: xs
  | x :: xs, i + 1 => x :: decrement xs i

private theorem decrement_primes (xs : Coordinates) (i : ℕ) :
    (decrement xs i).map Prod.fst = xs.map Prod.fst := by
  induction xs generalizing i with
  | nil => simp [decrement]
  | cons x xs ih =>
    rcases x with ⟨p, e⟩
    cases i with
    | zero => rfl
    | succ i => simp [decrement, ih i]

private theorem decrement_coordinates {xs : Coordinates} (h : PrimeCoordinates xs) (i : ℕ) :
    PrimeCoordinates (decrement xs i) := by
  have hprime (ls : Coordinates) :
      (∀ x ∈ ls, Nat.Prime x.1) ↔ ∀ p ∈ ls.map Prod.fst, Nat.Prime p := by simp
  have hordered (ls : Coordinates) :
      ls.Pairwise (fun x y => x.1 < y.1) ↔ (ls.map Prod.fst).Pairwise (· < ·) :=
    List.pairwise_map.symm
  rw [PrimeCoordinates, hprime, hordered, decrement_primes]
  exact ⟨(hprime xs).mp h.1, (hordered xs).mp h.2⟩

private theorem decrement_dvd (xs : Coordinates) (i : ℕ) :
    number (decrement xs i) ∣ number xs := by
  induction xs generalizing i with
  | nil => simp [decrement]
  | cons x xs ih =>
    rcases x with ⟨p, e⟩
    cases i with
    | zero =>
      simp only [decrement, number_cons]
      exact Nat.mul_dvd_mul (pow_dvd_pow p (Nat.sub_le e 1)) dvd_rfl
    | succ i =>
      exact Nat.mul_dvd_mul dvd_rfl (ih i)

private theorem close_minimum_decrement {b : Box} {i : ℕ}
    (hnondef : 2 * number b.minimum ≤ divisorSum b.minimum)
    (hlt : number (decrement b.minimum i) < number b.minimum)
    (hdec : 2 * number (decrement b.minimum i) ≤ divisorSum (decrement b.minimum i)) :
    b.Closed := by
  intro xs ys hfit hvalid hw hprim hsize
  have hv : PrimeCoordinates b.minimum := minimum_valid hfit.1 (primeCoordinates_left hvalid)
  have hd : ¬ (number (decrement b.minimum i)).Deficient :=
    fun h => (deficient_iff_divisorSum_lt (decrement_coordinates hv i)).mp h |>.not_ge hdec
  exact close_minimum_has_nondeficient_divisor hnondef (decrement_dvd b.minimum i)
    hlt hd xs ys hfit hvalid hw hprim hsize

private def primeCoordinates (n : ℕ) : List (ℕ × ℕ) :=
  n.primeFactors.sort.map (fun p => (p, n.factorization p))

private theorem mem_primeCoordinates {n p a : ℕ} :
    (p, a) ∈ primeCoordinates n ↔ p ∈ n.primeFactors ∧ a = n.factorization p := by
  simp only [primeCoordinates, List.mem_map, Finset.mem_sort, Prod.mk.injEq]
  constructor
  · rintro ⟨q, hq, rfl, rfl⟩
    exact ⟨hq, rfl⟩
  · rintro ⟨hp, rfl⟩
    exact ⟨p, hp, rfl, rfl⟩

private theorem primeCoordinates_pairwise (n : ℕ) :
    (primeCoordinates n).Pairwise (fun x y => x.1 < y.1) := by
  simpa only [primeCoordinates, List.pairwise_map] using n.primeFactors.sortedLT_sort.pairwise

private theorem primeCoordinates_length (n : ℕ) :
    (primeCoordinates n).length = n.primeFactors.card := by
  simp [primeCoordinates, Finset.length_sort]

private theorem primeCoordinates_prime_pos {n : ℕ} {x : ℕ × ℕ}
    (hx : x ∈ primeCoordinates n) : x.1.Prime ∧ 0 < x.2 := by
  obtain ⟨p, a⟩ := x
  obtain ⟨hp, rfl⟩ := mem_primeCoordinates.mp hx
  exact ⟨Nat.prime_of_mem_primeFactors hp, by
    rw [Nat.pos_iff_ne_zero, ← Finsupp.mem_support_iff, Nat.support_factorization]
    exact hp⟩

private theorem primeCoordinates_odd {n : ℕ} (hn : Odd n) {x : ℕ × ℕ}
    (hx : x ∈ primeCoordinates n) : Odd x.1 := by
  obtain ⟨p, a⟩ := x
  exact hn.of_dvd_nat (Nat.dvd_of_mem_primeFactors (mem_primeCoordinates.mp hx).1)

private theorem primeCoordinates_prod_map (n : ℕ) (f : ℕ × ℕ → ℕ) :
    ((primeCoordinates n).map f).prod =
      ∏ p ∈ n.primeFactors, f (p, n.factorization p) := by
  rw [primeCoordinates, List.map_map, ← List.prod_toFinset _ (Finset.sort_nodup _ _),
    Finset.sort_toFinset]
  rfl

private theorem primeCoordinates_prod {n : ℕ} (hn : n ≠ 0) :
    ((primeCoordinates n).map (fun x => x.1 ^ x.2)).prod = n := by
  rw [primeCoordinates_prod_map]
  exact (Nat.prod_primeFactors_pow_factorization hn).symm

private theorem primeCoordinates_three {n : ℕ} (hodd : Odd n) (hthree : 3 ∣ n) :
    ∃ xs : List (ℕ × ℕ), primeCoordinates n = (3, n.factorization 3) :: xs ∧
      ∀ x ∈ xs, 5 ≤ x.1 := by
  have hp : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide, hthree, hodd.pos.ne'⟩
  let tail := n.primeFactors.erase 3
  have htail (p : ℕ) (hp' : p ∈ tail) : 5 ≤ p := by
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hp'
    have hmin := (Nat.prime_of_mem_primeFactors hmem).one_lt
    obtain ⟨k, hk⟩ := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hmem)
    omega
  have hlo : ∀ p ∈ tail, 3 ≤ p := fun p hp' => (show 3 ≤ 5 by decide).trans (htail p hp')
  have hn3 : 3 ∉ tail := Finset.notMem_erase _ _
  refine ⟨tail.sort.map (fun p => (p, n.factorization p)), ?_, ?_⟩
  · rw [primeCoordinates, ← Finset.insert_erase hp, Finset.sort_insert (· ≤ ·) hlo hn3]
    rfl
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact htail p ((Finset.mem_sort (· ≤ ·)).mp hp)

private lemma sigma_one_prime_pow_one {p : ℕ} (hp : p.Prime) : sigma 1 (p ^ 1) = p + 1 := by
  rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]
  omega

private lemma sigma_prime_pow_succ {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ (e + 1)) = sigma 1 (p ^ e) * p + 1 := by
  rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp,
    Finset.sum_range_succ', pow_zero, Finset.sum_mul]
  simp_rw [pow_succ]

private lemma sigma_prime_pow_mul_pred_add_one {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ e) * (p - 1) + 1 = p ^ (e + 1) := by
  induction e with
  | zero =>
    simp only [pow_zero, zero_add, pow_one, sigma_one_apply, Nat.divisors_one, sum_singleton,
      one_mul]
    have := hp.two_le; omega
  | succ e ih =>
    rw [sigma_prime_pow_succ hp, add_mul, one_mul, mul_right_comm, pow_succ]
    have h1 : sigma 1 (p ^ e) * (p - 1) * p + p = p ^ (e + 1) * p := by
      have : (sigma 1 (p ^ e) * (p - 1) + 1) * p = p ^ (e + 1) * p := congrArg (· * p) ih
      linarith
    have := hp.two_le; omega

private lemma pseudoperfect_of_excess_subset {n : ℕ} {t : Finset ℕ}
    (ha : n.Abundant) (ht : t ⊆ n.properDivisors)
    (hsum : ∑ d ∈ t, d = sigma 1 n - 2 * n) : n.Pseudoperfect := by
  have hsig : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp ha
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0; simp at hsig
  refine ⟨hn_pos, n.properDivisors \ t, Finset.sdiff_subset, ?_⟩
  have hdiff := Finset.sum_sdiff (f := fun d : ℕ => d) ht
  have htot := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  rw [sigma_one_apply] at hsum
  omega

private lemma excess_lt_sigma_ordCompl3 {n : ℕ} (hn0 : n ≠ 0) (hk : 1 ≤ n.factorization 3)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient) :
    sigma 1 n - 2 * n < sigma 1 (ordCompl[3] n) := by
  set k := n.factorization 3
  set u := ordCompl[3] n
  have h3 : Nat.Prime 3 := Nat.prime_three
  have hn_eq : n = 3 ^ k * u := (Nat.ordProj_mul_ordCompl_eq_self n 3).symm
  have hu0 : u ≠ 0 := by intro h; rw [h, mul_zero] at hn_eq; exact hn0 hn_eq
  have hsu_pos : 0 < sigma 1 u := by
    rw [sigma_one_apply]
    exact Finset.sum_pos (fun d hd => Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd)
      (Nat.pos_of_ne_zero hu0)) ⟨1, Nat.one_mem_divisors.mpr hu0⟩
  have hcop : Nat.Coprime (3 ^ k) u := (Nat.coprime_ordCompl h3 hn0).pow_left k
  have hcop1 : Nat.Coprime (3 ^ (k - 1)) u := (Nat.coprime_ordCompl h3 hn0).pow_left (k - 1)
  set m := 3 ^ (k - 1) * u
  have hm_mul : 3 * m = n := by
    rw [hn_eq]
    have hpow : 3 * 3 ^ (k - 1) = 3 ^ k := by
      rw [← pow_succ', Nat.sub_add_cancel hk]
    calc 3 * (3 ^ (k - 1) * u) = (3 * 3 ^ (k - 1)) * u := by ring
      _ = 3 ^ k * u := by rw [hpow]
  have hm_pdiv : m ∈ n.properDivisors := by
    have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
    exact Nat.mem_properDivisors.mpr ⟨⟨3, by omega⟩, by omega⟩
  have hm_def : sigma 1 m < 2 * m := by
    have hd := hprim m hm_pdiv
    unfold Nat.Deficient at hd
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  have hsig3 : sigma 1 (3 ^ k) = 1 + 3 * sigma 1 (3 ^ (k - 1)) := by
    have hk1 : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
    conv_lhs => rw [hk1]
    rw [sigma_prime_pow_succ h3]
    ring
  have hsn : sigma 1 n = sigma 1 (3 ^ k) * sigma 1 u := by
    rw [hn_eq, isMultiplicative_sigma.map_mul_of_coprime hcop]
  have hsm : sigma 1 m = sigma 1 (3 ^ (k - 1)) * sigma 1 u :=
    isMultiplicative_sigma.map_mul_of_coprime hcop1
  have hsplit : sigma 1 n = sigma 1 u + 3 * sigma 1 m := by
    rw [hsn, hsm, hsig3]; ring
  omega

private def Covered (D : Finset ℕ) (a b : ℕ) : Prop :=
  ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x

private lemma subsetSumIntervalInsert {D : Finset ℕ} {v a b : ℕ}
    (hv : v ∉ D) (hcover : Covered D a b) (hstep : a + v ≤ b + 1) :
    Covered (insert v D) a (b + v) := by
  intro x hlo hhi
  by_cases hxb : x ≤ b
  · obtain ⟨t, ht, hs⟩ := hcover x hlo hxb
    exact ⟨t, ht.trans (Finset.subset_insert v D), hs⟩
  · obtain ⟨t, ht, hs⟩ := hcover (x - v) (by omega) (by omega)
    have hvt : v ∉ t := fun hmem => hv (ht hmem)
    refine ⟨insert v t, Finset.insert_subset_insert v ht, ?_⟩
    rw [Finset.sum_insert hvt, hs]
    omega

private lemma covered_mul_add {D E : Finset ℕ} {p C S T : ℕ}
    (hp : 2 ≤ p) (hC : 1 ≤ C)
    (hdisj : Disjoint D (E.image (p * ·)))
    (hS : ∑ d ∈ D, d = S) (hT : ∑ d ∈ E, d = T)
    (hcovD : Covered D C (S - C))
    (hcovE : Covered E C (T - C))
    (hstep : (p + 2) * C ≤ S + 1)
    (hT_ge : 2 * C ≤ T) :
    Covered (D ∪ E.image (p * ·)) C (S + p * T - C) := by
  have hp_pos : 0 < p := by omega
  have hstep' : p * C + 2 * C ≤ S + 1 := by linarith
  have hS_ge : 2 * C ≤ S := by nlinarith
  have hmul_inj : Function.Injective (p * ·) := fun a b h => Nat.eq_of_mul_eq_mul_left hp_pos h
  have hsum_img : ∀ t : Finset ℕ, ∑ d ∈ t.image (p * ·), d = p * ∑ d ∈ t, d := fun t => by
    rw [Finset.sum_image (fun a _ b _ h => hmul_inj h), Finset.mul_sum]
  intro x hxlo hxhi
  by_cases h1 : x ≤ S - C
  · obtain ⟨t, ht, hts⟩ := hcovD x hxlo h1
    exact ⟨t, ht.trans Finset.subset_union_left, hts⟩
  by_cases h2 : p * T + C ≤ x
  · obtain ⟨t, ht, hts⟩ := hcovD (x - p * T) (by omega) (by omega)
    have hdisj' : Disjoint t (E.image (p * ·)) := Disjoint.mono_left ht hdisj
    refine ⟨t ∪ E.image (p * ·), Finset.union_subset_union_left ht, ?_⟩
    rw [Finset.sum_union hdisj', hts, hsum_img, hT]
    omega
  · have hx_ge : p * C + C ≤ x := by omega
    have hx_le : x ≤ p * (T - C) + (S - C) := by
      have h1' : p * T + C ≤ p * (T - C) + (S - C) + 1 := by
        zify [show C ≤ T by omega, show C ≤ S by omega]
        nlinarith
      omega
    set y := min (T - C) ((x - C) / p)
    have hy_lo : C ≤ y := by
      apply le_min (by omega)
      have hcp : C * p ≤ x - C := by rw [mul_comm]; omega
      exact (Nat.le_div_iff_mul_le hp_pos).mpr hcp
    have hy_hi : y ≤ T - C := min_le_left _ _
    have hpy_le : p * y ≤ x - C :=
      (Nat.mul_le_mul_left p (min_le_right _ _)).trans (Nat.mul_div_le (x - C) p)
    set z := x - p * y
    have hz_hi : z ≤ S - C := by
      by_cases hmin : (x - C) / p ≤ T - C
      · have hy_eq : y = (x - C) / p := min_eq_right hmin
        have hmod : (x - C) - p * ((x - C) / p) < p := by
          have := Nat.div_add_mod (x - C) p
          have := Nat.mod_lt (x - C) hp_pos
          omega
        have hp_le : p ≤ S - 2 * C + 1 := by
          have : p ≤ p * C := Nat.le_mul_of_pos_right p hC
          omega
        change x - p * y ≤ S - C
        rw [hy_eq]; omega
      · have hy_eq : y = T - C := min_eq_left (by omega)
        change x - p * y ≤ S - C
        rw [hy_eq]; omega
    obtain ⟨t1, ht1, hts1⟩ := hcovD z (by omega) hz_hi
    obtain ⟨t2, ht2, hts2⟩ := hcovE y hy_lo hy_hi
    have hdisj' : Disjoint t1 (t2.image (p * ·)) :=
      Disjoint.mono ht1 (Finset.image_subset_image ht2) hdisj
    refine ⟨t1 ∪ t2.image (p * ·),
      Finset.union_subset_union ht1 (Finset.image_subset_image ht2), ?_⟩
    rw [Finset.sum_union hdisj', hts1, hsum_img, hts2]
    omega

/-- Lift a covered divisor set `D` of `m` through `p^k` using an auxiliary `p`-free covered set `A`
dividing `m`. Every element stays a proper divisor of `m * p^k`, and the sum grows by at least `p^k`. -/
private lemma covered_mul_prime_pow {D : Finset ℕ} {m p e C S : ℕ}
    (hp : p.Prime) (hpm : ¬ p ∣ m) (he : 1 ≤ e) (hC : 1 ≤ C)
    (hD_dvd : ∀ d ∈ D, d ∣ m ∧ d < m) (hS : ∑ d ∈ D, d = S)
    (hcov : Covered D C (S - C)) (hstep : (p + 2) * C ≤ S + 1) :
    ∃ D' : Finset ℕ,
      (∀ d ∈ D', d ∣ m * p ^ e ∧ d < m * p ^ e) ∧
      ∑ d ∈ D', d = sigma 1 (p ^ e) * S ∧
      Covered D' C (sigma 1 (p ^ e) * S - C) := by
  have hS_ge : 2 * C ≤ S := by have := hp.two_le; nlinarith
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, (Nat.sub_add_cancel he).symm⟩
  clear he
  induction k with
  | zero =>
    have hdisj : Disjoint D (D.image (p * ·)) := by
      rw [Finset.disjoint_left]
      intro x hx hxi
      obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hxi
      exact hpm ((dvd_mul_right p d).trans (hD_dvd _ hx).1)
    have hsum : ∑ d ∈ D ∪ D.image (p * ·), d = sigma 1 (p ^ 1) * S := by
      rw [Finset.sum_union hdisj,
        Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hp.pos h),
        ← Finset.mul_sum, hS, sigma_one_prime_pow_one hp]
      ring
    refine ⟨D ∪ D.image (p * ·), ?_, hsum, ?_⟩
    · intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · refine ⟨dvd_mul_of_dvd_left (hD_dvd x hx).1 _, ?_⟩
        exact lt_of_lt_of_le (hD_dvd x hx).2 (Nat.le_mul_of_pos_right m (pow_pos hp.pos 1))
      · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
        refine ⟨by rw [pow_one, mul_comm p d]; exact mul_dvd_mul (hD_dvd d hd).1 dvd_rfl, ?_⟩
        rw [pow_one, mul_comm p d]
        exact Nat.mul_lt_mul_of_pos_right (hD_dvd d hd).2 hp.pos
    · have hc := covered_mul_add hp.two_le hC hdisj hS hS hcov hcov hstep hS_ge
      have heq : S + p * S = sigma 1 (p ^ 1) * S := by rw [sigma_one_prime_pow_one hp]; ring
      rwa [heq] at hc
  | succ k ih =>
    obtain ⟨E, hE_prop, hE_sum, hE_cov⟩ := ih
    have hdisj : Disjoint D (E.image (p * ·)) := by
      rw [Finset.disjoint_left]
      intro x hx hxi
      obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hxi
      exact hpm ((dvd_mul_right p d).trans (hD_dvd _ hx).1)
    have hsig_rec : sigma 1 (p ^ (k + 1 + 1)) = 1 + p * sigma 1 (p ^ (k + 1)) := by
      rw [sigma_prime_pow_succ hp]; ring
    have hsum : ∑ d ∈ D ∪ E.image (p * ·), d = sigma 1 (p ^ (k + 1 + 1)) * S := by
      rw [Finset.sum_union hdisj,
        Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hp.pos h),
        ← Finset.mul_sum, hS, hE_sum, hsig_rec]
      ring
    have hsig_pos : 1 ≤ sigma 1 (p ^ (k + 1)) := by
      rw [sigma_prime_pow_succ hp]; omega
    have hT_ge : 2 * C ≤ sigma 1 (p ^ (k + 1)) * S := by nlinarith
    refine ⟨D ∪ E.image (p * ·), ?_, hsum, ?_⟩
    · intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · refine ⟨dvd_mul_of_dvd_left (hD_dvd x hx).1 _, ?_⟩
        exact lt_of_lt_of_le (hD_dvd x hx).2 (Nat.le_mul_of_pos_right m (pow_pos hp.pos _))
      · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨hd1, hd2⟩ := hE_prop d hd
        refine ⟨?_, ?_⟩
        · rw [pow_succ, ← mul_assoc, mul_comm p d]
          exact mul_dvd_mul hd1 dvd_rfl
        · rw [pow_succ, ← mul_assoc, mul_comm p d]
          exact Nat.mul_lt_mul_of_pos_right hd2 hp.pos
    · have hc := covered_mul_add hp.two_le hC hdisj hS hE_sum hcov hE_cov hstep hT_ge
      have heq : S + p * (sigma 1 (p ^ (k + 1)) * S) = sigma 1 (p ^ (k + 1 + 1)) * S := by
        rw [hsig_rec]; ring
      rwa [heq] at hc

private def subsetMask : List ℕ → ℕ
  | [] => 1
  | d :: ds =>
    let b := subsetMask ds
    b ||| (b <<< d)

private lemma subsetSum_of_testBit : ∀ {l : List ℕ} {x : ℕ},
    l.Nodup → (subsetMask l).testBit x = true →
    ∃ t ⊆ l.toFinset, ∑ d ∈ t, d = x
  | [], x, _, htb => by
    simp only [subsetMask] at htb
    have hx0 : x = 0 := by
      cases x with
      | zero => rfl
      | succ k => simp [Nat.testBit_one_eq_true_iff_self_eq_zero] at htb
    subst hx0
    exact ⟨∅, Finset.empty_subset _, by simp⟩
  | d :: ds, x, hnd, htb => by
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    simp only [subsetMask, Nat.testBit_or, Bool.or_eq_true] at htb
    rcases htb with h1 | h2
    · obtain ⟨t, ht, hts⟩ := subsetSum_of_testBit hnd' h1
      exact ⟨t, ht.trans (by rw [List.toFinset_cons]; exact Finset.subset_insert d _), hts⟩
    · rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      obtain ⟨hdx, htb'⟩ := h2
      obtain ⟨t, ht, hts⟩ := subsetSum_of_testBit hnd' htb'
      have hdt : d ∉ t := fun hm => hnot (List.mem_toFinset.mp (ht hm))
      refine ⟨insert d t, ?_, ?_⟩
      · rw [List.toFinset_cons]; exact Finset.insert_subset_insert d ht
      · rw [Finset.sum_insert hdt, hts]; omega

private def checkGreedy (C : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | S, d :: rest => decide (2 * C + d ≤ S + 1) && checkGreedy C (S + d) rest

private lemma checkGreedy_sound : ∀ {rest : List ℕ} {D : Finset ℕ} {C S : ℕ},
    checkGreedy C S rest = true →
    rest.Nodup →
    (∀ d ∈ rest, d ∉ D) →
    C ≤ S →
    Covered D C (S - C) →
    Covered (D ∪ rest.toFinset) C (S + rest.sum - C)
  | [], D, C, S, _, _, _, _, hcov => by simpa using hcov
  | d :: rest, D, C, S, hchk, hnd, hdisj, hCS, hcov => by
    simp only [checkGreedy, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    have hdD : d ∉ D := hdisj d (by simp)
    have hcov1 : Covered (insert d D) C (S + d - C) := by
      rw [show S + d - C = S - C + d by omega]
      exact subsetSumIntervalInsert hdD hcov (by omega)
    have hdisj' : ∀ x ∈ rest, x ∉ insert d D := by
      intro x hx hmem
      rcases Finset.mem_insert.mp hmem with rfl | hD
      · exact hnot hx
      · exact hdisj x (by simp [hx]) hD
    have hrec := checkGreedy_sound hchk.2 hnd' hdisj' (by omega) hcov1
    have hunion : insert d D ∪ rest.toFinset = D ∪ (d :: rest).toFinset := by
      ext x; simp [List.toFinset_cons]
    rw [hunion] at hrec
    simpa [List.sum_cons, add_assoc] using hrec

private def checkBitsRange (bits C B : ℕ) : Bool :=
  let len := B - C + 1
  let mask := (1 <<< len) - 1
  ((bits >>> C) &&& mask) == mask

private lemma testBit_of_checkBitsRange {bits C B x : ℕ}
    (hchk : checkBitsRange bits C B = true) (hlo : C ≤ x) (hhi : x ≤ B) :
    bits.testBit x = true := by
  simp only [checkBitsRange, beq_iff_eq] at hchk
  have h1 := congrArg (fun n => n.testBit (x - C)) hchk
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.shiftLeft_eq, one_mul,
    Nat.testBit_two_pow_sub_one] at h1
  have hlt : x - C < B - C + 1 := by omega
  simp only [hlt, decide_true, Bool.and_true] at h1
  rwa [show C + (x - C) = x by omega] at h1

private theorem covered_mono {D E : Finset ℕ} {a b : ℕ}
    (h : Covered D a b) (hle : D ⊆ E) : Covered E a b := by
  intro x hax hxb
  obtain ⟨t, ht, hs⟩ := h x hax hxb
  exact ⟨t, ht.trans hle, hs⟩

private theorem checkSeed_sound {ds : List ℕ} {k C : ℕ}
    (hnd : ds.Nodup) (hC : C ≤ (ds.take k).sum)
    (hmask : checkBitsRange (subsetMask (ds.take k)) C ((ds.take k).sum - C) = true)
    (hgreedy : checkGreedy C (ds.take k).sum (ds.drop k) = true) :
    Covered ds.toFinset C (ds.sum - C) := by
  have hnd' : (ds.take k ++ ds.drop k).Nodup := by simpa using hnd
  obtain ⟨hp, hq, hdis⟩ := List.nodup_append.mp hnd'
  have hcov : Covered (ds.take k).toFinset C ((ds.take k).sum - C) :=
    fun _ hx hy => subsetSum_of_testBit hp (testBit_of_checkBitsRange hmask hx hy)
  have h := checkGreedy_sound hgreedy hq
    (fun d hd hmem => hdis d (List.mem_toFinset.mp hmem) d hd rfl) hC hcov
  have hs := congrArg List.sum (List.take_append_drop k ds)
  rw [List.sum_append] at hs
  simpa only [← List.toFinset_append, List.take_append_drop, hs] using h

private theorem primeCoordinates_right {xs ys : Coordinates} (h : PrimeCoordinates (xs ++ ys)) :
    PrimeCoordinates ys :=
  ⟨fun x hx => h.1 x (List.mem_append_right _ hx), (List.pairwise_append.mp h.2).2.1⟩

private theorem coprime_number_of_forall {p : ℕ} {xs : Coordinates}
    (hp : p.Prime) (hx : ∀ x ∈ xs, x.1.Prime ∧ p ≠ x.1) :
    p.Coprime (number xs) := by
  apply Nat.coprime_list_prod_right_iff.mpr
  intro m hm
  obtain ⟨x, hmem, rfl⟩ := List.mem_map.mp hm
  exact (Nat.coprime_primes hp (hx x hmem).1).mpr (hx x hmem).2 |>.pow_right _

private theorem divisorSum_sigma {xs : Coordinates} (h : PrimeCoordinates xs) :
    divisorSum xs = sigma 1 (number xs) := by rw [divisorSum_eq h, sigma_one_apply]

private theorem excess_lt_tail_sigma {a : ℕ} {xs : Coordinates}
    (h : PrimeCoordinates ((3,a) :: xs)) (ha : 1 ≤ a)
    (hprim : ∀ d ∈ (number ((3,a) :: xs)).properDivisors, d.Deficient) :
    sigma 1 (number ((3,a) :: xs)) - 2 * number ((3,a) :: xs) < divisorSum xs := by
  obtain ⟨hlt, _⟩ := List.pairwise_cons.mp h.2
  have hr : PrimeCoordinates xs := ⟨fun x hx => h.1 x (by simp [hx]), (List.pairwise_cons.mp h.2).2⟩
  have hc := coprime_number_of_forall Nat.prime_three
    (fun x hx => ⟨hr.1 x hx, (hlt x hx).ne⟩)
  have he : (number ((3,a) :: xs)).factorization 3 = a := by
    rw [number_cons, Nat.factorization_mul_of_coprime (hc.pow_left _), Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_three]
    have hf : (number xs).factorization 3 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (fun hd => Nat.prime_three.not_dvd_one
        ((Nat.dvd_gcd (dvd_refl 3) hd).trans (hc.dvd)))
    simp [hf]
  have hn : number ((3,a) :: xs) ≠ 0 := (number_pos h.1).ne'
  have hcompl : ordCompl[3] (number ((3,a) :: xs)) = number xs := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < 3) a)
    have heq := Nat.ordProj_mul_ordCompl_eq_self (number ((3,a) :: xs)) 3
    rw [he] at heq
    change 3 ^ a * (number ((3,a) :: xs) / 3 ^ (number ((3,a) :: xs)).factorization 3) = _
    rw [he]
    exact heq
  rw [divisorSum_sigma hr]
  exact hcompl ▸ excess_lt_sigma_ordCompl3 hn (he.symm ▸ ha) hprim

private theorem tail_num_le {p : ℕ} {ys : Coordinates} (h : TailFits p ys) :
    tailNum p ys.length ≤ number ys := by
  induction ys generalizing p with
  | nil => simp [tailNum, number]
  | cons y ys ih =>
    obtain ⟨q, e⟩ := y
    obtain ⟨hpq, hq, _, _, he, ht⟩ := h
    change p ≤ q at hpq
    change 2 < q at hq
    have hpowe : q ≤ q ^ e := by
      simpa using (Nat.pow_le_pow_right (by omega : 0 < q) (show 1 ≤ e from he))
    have hh := ih ht
    have aux : ∀ {j p q}, p ≤ q → tailNum p j ≤ tailNum q j := by
      intro j
      induction j with
      | zero => simp [tailNum]
      | succ j ih =>
        intro p q h
        exact Nat.mul_le_mul h (ih (Nat.add_le_add_right h 2))
    exact Nat.mul_le_mul (hpq.trans hpowe) ((aux (Nat.add_le_add_right hpq 2)).trans hh)

private theorem close_of_size {b : Box}
    (h : 10 ^ 21 ≤ number b.minimum * tailNum b.next b.remaining) : b.Closed := by
  intro xs ys hm hv _ _ hsize
  have hx := minimum_dvd hm.1
  have hpos := number_pos (primeCoordinates_left hv).1
  have hy := tail_num_le hm.2.1
  rw [hm.2.2] at hy
  rw [number_append] at hsize
  exact (h.trans (Nat.mul_le_mul (Nat.le_of_dvd hpos hx) hy)).not_gt hsize

private theorem fits_fixed {ss : List Slot} {xs : Coordinates}
    (hfit : List.Forall₂ Slot.Fits ss xs) (hfixed : ss.all Slot.fixed = true) :
    ss.map Slot.minimum = xs := by
  induction hfit with
  | nil => rfl
  | @cons s x ss xs hs _ ih =>
    obtain ⟨hp, hq, _, he⟩ := hs
    simp only [List.all_cons, Bool.and_eq_true] at hfixed
    exact congrArg₂ List.cons (Prod.ext hq (he hfixed.1)) (ih hfixed.2)

private theorem index_tail_le {p : ℕ} {ys : Coordinates} (hp : 1 < p) (hlen : ys.length < p)
    (hm : ∀ y ∈ ys, p ≤ y.1) :
    (ys.map fun z => index z.1 z.2).prod ≤ (p : ℚ) / ((p : ℚ) - ys.length) := by
  induction ys with
  | nil =>
    have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
    simp [hpq]
  | cons y ys ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have hpy := hm y (by simp)
    have hindex := (index_le_limitingIndex (hp.trans_le hpy) (e := y.2)).trans
      (limitingIndex_antitone hp hpy)
    have hprev := ih (by simpa only [List.length_cons] using Nat.lt_of_succ_lt hlen)
      (fun z hz => hm z (by simp [hz]))
    have hpq : (1 : ℚ) < p := by exact_mod_cast hp
    have hh : (ys.length : ℚ) + 1 < p := by exact_mod_cast hlen
    refine (mul_le_mul hindex hprev (coordinate_prod_nonneg _)
      (limitingIndex_nonneg hp)).trans ?_
    rw [limitingIndex, div_mul_div_comm,
      div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
    have hnon : 0 ≤ (ys.length : ℚ) := by positivity
    have hmul : 0 ≤ (p : ℚ) * ys.length := mul_nonneg (by positivity) hnon
    nlinarith only [hmul]

private theorem tailFits_all_ge {p : ℕ} {ys : Coordinates} (h : TailFits p ys) :
    ∀ y ∈ ys, p ≤ y.1 := by
  induction ys generalizing p with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨q, e⟩ := y
    obtain ⟨hpq, _, _, _, _, ht⟩ := h
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hpq
    · have hle : p ≤ q + 2 := hpq.trans (Nat.le_add_right _ _)
      exact hle.trans (ih ht y hy)

private theorem abundance_tail_bound {xs ys : Coordinates} {p : ℕ}
    (hx : PrimeCoordinates xs) (hv : PrimeCoordinates (xs ++ ys))
    (hab : (number (xs ++ ys)).Abundant)
    (hp : 1 < p) (hlen : ys.length < p)
    (hm : ∀ y ∈ ys, p ≤ y.1)
    (hdef : divisorSum xs ≤ 2 * number xs) :
    (2 * number xs - divisorSum xs) * p < 2 * number xs * ys.length := by
  have h := index_tail_le hp hlen hm
  have hpq : (ys.length : ℚ) < p := by exact_mod_cast hlen
  have hxpos : (0 : ℚ) < (number xs : ℚ) := by exact_mod_cast number_pos hx.1
  have hnon : (0 : ℚ) ≤ (divisorSum xs : ℚ) / number xs := by positivity
  have hi := Nat.abundant_iff_two_lt_abundancyIndex.mp hab
  rw [Nat.abundancyIndex, ← divisorSum_eq hv, ← coordinate_index_eq, List.map_append,
    List.prod_append, coordinate_index_eq (xs := xs)] at hi
  have hi' : (2 : ℚ) < ((divisorSum xs : ℚ) / number xs) * (p / (p - (ys.length : ℚ))) :=
    hi.trans_le (mul_le_mul_of_nonneg_left h hnon)
  rw [div_mul_div_comm, lt_div_iff₀ (mul_pos hxpos (sub_pos.mpr hpq))] at hi'
  have hk : ((2 * number xs - divisorSum xs : ℕ) : ℚ) * p <
      2 * (number xs : ℚ) * (ys.length : ℚ) := by
    push_cast [Nat.cast_sub hdef]
    nlinarith only [hi']
  exact_mod_cast hk

private theorem deficiency_mul_bound {m p : ℕ} (hp : p.Prime) (hc : p.Coprime m)
    (hs : sigma 1 m ≤ 2 * m) (hbound : 2 * m ≤ (2 * m - sigma 1 m) * p)
    (e : ℕ) : 2 * m - sigma 1 m ≤ 2 * (m * p ^ e) - sigma 1 (m * p ^ e) := by
  set d := 2 * m - sigma 1 m
  have hd : d + sigma 1 m = 2 * m := Nat.sub_add_cancel hs
  have hh : d + sigma 1 m ≤ d * p := by omega
  have hle : d + sigma 1 (m * p ^ e) ≤ 2 * (m * p ^ e) := by
    induction e with
    | zero => simpa using hd.le
    | succ e ih =>
      have hcp (i : ℕ) : sigma 1 (m * p ^ i) = sigma 1 m * sigma 1 (p ^ i) :=
        isMultiplicative_sigma.map_mul_of_coprime (hc.symm.pow_right i)
      rw [hcp, sigma_prime_pow_succ hp, pow_succ]
      rw [hcp] at ih
      have hmul := Nat.mul_le_mul_right p ih
      simp only [mul_add, add_mul, mul_one] at hmul ⊢
      linarith only [hmul, hh]
  omega

private theorem extends_seed {D : Finset ℕ} {m p e C S L : ℕ} (hp : p.Prime)
    (hc : p.Coprime m) (he : 1 ≤ e) (hC : 1 ≤ C)
    (hD : ∀ d ∈ D, d ∣ m ∧ d < m) (hS : ∑ d ∈ D, d = S)
    (hcov : Covered D C (S - C)) (hbound : L + C ≤ S)
    (hstep : (p + 2) * C ≤ S + 1) :
    ∃ (D' : Finset ℕ) (S' : ℕ), (∀ d ∈ D', d ∣ m * p ^ e ∧ d < m * p ^ e) ∧
      ∑ d ∈ D', d = S' ∧ Covered D' C (S' - C) ∧
      sigma 1 (p ^ e) * L + C ≤ S' ∧
      S' = sigma 1 (p ^ e) * S := by
  have hnp : ¬ p ∣ m := fun hd => hp.not_dvd_one ((Nat.dvd_gcd dvd_rfl hd).trans hc.dvd)
  obtain ⟨D', hd, hs, hcover⟩ := covered_mul_prime_pow hp hnp he hC hD hS hcov hstep
  have hsig : 1 ≤ sigma 1 (p ^ e) := by
    obtain ⟨j, rfl⟩ : ∃ j, e = j+1 := ⟨e-1, (Nat.sub_add_cancel he).symm⟩
    rw [sigma_prime_pow_succ hp]; omega
  refine ⟨D', _, hd, hs, hcover, ?_, rfl⟩
  nlinarith only [Nat.mul_le_mul_left (sigma 1 (p ^ e)) hbound,
    Nat.le_mul_of_pos_left C hsig]

private theorem lift_covered_tail {a : ℕ} {zs ys : Coordinates} {next C S : ℕ} {D : Finset ℕ}
    (hv : PrimeCoordinates (((3,a) :: zs) ++ ys))
    (hab : (number (((3,a) :: zs) ++ ys)).Abundant)
    (htail : TailFits next ys) (hlen : ys.length ≤ 2)
    (hC : 1 ≤ C)
    (hd : ∀ d ∈ D, d ∣ number ((3,a) :: zs) ∧ d < number ((3,a) :: zs))
    (hs : ∑ d ∈ D, d = S) (hcov : Covered D C (S-C))
    (hS : divisorSum zs + C ≤ S)
    (h2C : 2 * C ≤ S)
    (hdef : divisorSum ((3,a) :: zs) ≤ 2 * number ((3,a) :: zs))
    (hdelta : 0 < 2 * number ((3,a) :: zs) - divisorSum ((3,a) :: zs))
    (hstable : ys.length = 2 →
      2 * number ((3,a) :: zs) ≤ (2 * number ((3,a) :: zs) - divisorSum ((3,a) :: zs)) * next)
    (hscale : 2 * number ((3,a) :: zs) * ys.length * C ≤
      (2 * number ((3,a) :: zs) - divisorSum ((3,a) :: zs)) * (S - 2 * C)) :
    ∃ E : Finset ℕ, (∀ d ∈ E, d ∣ number (((3,a) :: zs) ++ ys) ∧
      d < number (((3,a) :: zs) ++ ys)) ∧
      Covered E C (divisorSum (zs ++ ys)) := by
  induction ys generalizing zs next S D with
  | nil =>
    refine ⟨D, by simpa using hd, ?_⟩
    rw [List.append_nil]
    intro x hlo hhi
    exact hcov x hlo (hhi.trans (by omega))
  | cons y ys ih =>
    obtain ⟨p,e⟩ := y
    obtain ⟨hpnext, hpgt, hp, hpodd, he, hrest⟩ := htail
    change next ≤ p at hpnext
    change 2 < p at hpgt
    change 0 < e at he
    let xs : Coordinates := (3,a) :: zs
    let m := number xs
    let δ := 2 * m - divisorSum xs
    have hδ : 0 < δ := hdelta
    have hxs := primeCoordinates_left hv
    have hlenp : ((p,e) :: ys).length < p := hlen.trans_lt hpgt
    have htailp : TailFits p ((p,e) :: ys) := ⟨le_rfl, hpgt, hp, hpodd, he, hrest⟩
    have hpbd : δ * p < 2 * m * ((p,e) :: ys).length :=
      abundance_tail_bound hxs hv hab (by omega) hlenp (tailFits_all_ge htailp) hdef
    have hps : p * C < S - 2 * C := by
      have hm1 := Nat.mul_lt_mul_of_pos_right hpbd hC
      have hm2 := hm1.trans_le hscale
      rw [mul_assoc] at hm2
      exact Nat.lt_of_mul_lt_mul_left hm2
    have hstep : (p + 2) * C ≤ S + 1 := by rw [add_mul]; omega
    have hcp : p.Coprime m := by
      apply coprime_number_of_forall hp
      intro x hx
      have hlt := (List.pairwise_append.mp hv.2).2.2 x hx (p,e) (by simp)
      exact ⟨hxs.1 x hx, hlt.ne'⟩
    obtain ⟨D', S', hD', hS', hcov', hupper', heqS'⟩ :=
      extends_seed hp hcp he hC hd hs hcov hS hstep
    have hnum : number ((3,a) :: (zs ++ [(p,e)])) = m * p ^ e := by
      change number (xs ++ [(p,e)]) = _
      rw [number_append]
      simp only [number, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      rfl
    have hsigp : divisorSum (zs ++ [(p,e)]) = sigma 1 (p^e) * divisorSum zs := by
      rw [divisorSum_append]
      have hcoord : PrimeCoordinates [(p,e)] := ⟨by simpa, by simp⟩
      have hh : divisorSum [(p,e)] = sigma 1 (p^e) := by
        simpa only [number, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
          using divisorSum_sigma hcoord
      rw [hh, mul_comm]
    rw [← hnum] at hD'
    rw [← hsigp] at hupper'
    have hlist : (((3,a) :: zs) ++ (p,e) :: ys) =
        ((3,a) :: (zs ++ [(p,e)])) ++ ys := by simp [List.append_assoc]
    rw [hlist] at hv hab ⊢
    cases ys with
    | nil =>
      refine ⟨D', by simpa using hD', ?_⟩
      intro x hlo hhi
      exact hcov' x hlo (hhi.trans (by omega))
    | cons z ys =>
      have hlentwo : ((p,e) :: z :: ys).length = 2 := by
        simp only [List.length_cons] at hlen ⊢
        omega
      have hδp : 2 * m ≤ δ * p :=
        (hstable hlentwo).trans (Nat.mul_le_mul_left _ hpnext)
      have hleft := primeCoordinates_left hv
      have hσm : sigma 1 m = divisorSum xs := (divisorSum_sigma hxs).symm
      have hδnext := deficiency_mul_bound hp hcp (hσm.symm ▸ hdef)
        (hσm.symm ▸ hδp) e
      rw [← hnum, ← divisorSum_sigma hleft, hσm] at hδnext
      have hdef' : divisorSum ((3,a) :: (zs ++ [(p,e)])) ≤
          2 * number ((3,a) :: (zs ++ [(p,e)])) := by
        have hn := hδ.trans_le hδnext
        omega
      have hpow : p ^ e ≤ sigma 1 (p ^ e) := by
        rw [sigma_one_apply_prime_pow hp]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self e))
      have hpos : 0 < p ^ e := pow_pos hp.pos _
      have hscale' : 2 * number ((3,a) :: (zs ++ [(p,e)])) * (z :: ys).length * C ≤
          (2 * number ((3,a) :: (zs ++ [(p,e)])) -
            divisorSum ((3,a) :: (zs ++ [(p,e)]))) * (S' - 2 * C) := by
        have hscaled : p ^ e * (S - 2 * C) ≤ S' - 2 * C := by
          rw [heqS']
          have hle := Nat.mul_le_mul_right S hpow
          have hm := Nat.le_mul_of_pos_left (2*C) hpos
          rw [Nat.mul_sub] at *
          omega
        conv_lhs => rw [hnum]
        calc
          _ = p ^ e * (2 * m * (z :: ys).length * C) := by ring
          _ ≤ p ^ e * (2 * m * ((p,e) :: z :: ys).length * C) := by gcongr; simp
          _ ≤ p ^ e * (δ * (S - 2 * C)) := Nat.mul_le_mul_left _ hscale
          _ = δ * (p ^ e * (S - 2 * C)) := by ring
          _ ≤ _ := Nat.mul_le_mul hδnext hscaled
      have hremaining : (z :: ys).length = 1 := by
        simp only [List.length_cons] at hlentwo ⊢
        omega
      have hm' : 2 * C ≤ S' := by
        have hlow : S ≤ S' := by
          rw [heqS']
          exact Nat.le_mul_of_pos_left _ (hpos.trans_le hpow)
        exact h2C.trans hlow
      specialize ih hv hab hrest (by omega) hD' hS' hcov' hupper' hm' hdef'
        (hδ.trans_le hδnext) (by omega) hscale'
      simpa [List.append_assoc] using ih

private theorem close_bulk {b : Box} {a : ℕ} {zs : Coordinates} {D : Finset ℕ} {C S : ℕ}
    (heq : b.minimum = (3,a) :: zs) (ha : 1 ≤ a)
    (hfixed : b.slots.all Slot.fixed = true) (hlen : b.remaining ≤ 2)
    (hC : 1 ≤ C)
    (hd : ∀ d ∈ D, d ∣ number b.minimum ∧ d < number b.minimum)
    (hs : ∑ d ∈ D, d = S) (hcov : Covered D C (S-C))
    (hS : divisorSum zs + C ≤ S) (h2C : 2 * C ≤ S)
    (hdef : divisorSum b.minimum < 2 * number b.minimum)
    (hstable : b.remaining = 2 →
      2 * number b.minimum ≤ (2 * number b.minimum - divisorSum b.minimum) * b.next)
    (hscale : 2 * number b.minimum * b.remaining * C ≤
      (2 * number b.minimum - divisorSum b.minimum) * (S - 2 * C))
    (hsmall : ∀ x, 0 < x → x < C → Nat.gcd (2 * number b.minimum) (divisorSum b.minimum) ∣ x →
      ∃ t ⊆ D, ∑ d ∈ t, d = x) : b.Closed := by
  intro xs ys hm hv hw hprim _
  have hx : xs = (3,a) :: zs := (fits_fixed hm.1 hfixed).symm.trans heq
  subst xs
  rw [heq] at hd hdef hstable hscale hsmall
  let n := number (((3,a) :: zs) ++ ys)
  have hab : 2*n < sigma 1 n := by rw [sigma_one_apply]; exact Nat.abundant_iff_sum_divisors.mp hw.1
  let x := sigma 1 n - 2*n
  have hxpos : 0 < x := Nat.sub_pos_of_lt hab
  have hxhi : x < divisorSum (zs ++ ys) := excess_lt_tail_sigma hv ha hprim
  apply hw.2
  by_cases hlo : C ≤ x
  · have hlen' : ys.length ≤ 2 := hm.2.2.trans_le hlen
    rw [← hm.2.2] at hstable hscale
    obtain ⟨E, hE, hcovE⟩ := lift_covered_tail hv hw.1 hm.2.1 hlen' hC hd hs hcov
      hS h2C hdef.le (Nat.sub_pos_of_lt hdef) hstable hscale
    obtain ⟨t, ht, hts⟩ := hcovE x hlo hxhi.le
    exact pseudoperfect_of_excess_subset hw.1 (fun _ h => Nat.mem_properDivisors.mpr (hE _ (ht h))) hts
  · have hgcd : Nat.gcd (2 * number ((3,a) :: zs)) (divisorSum ((3,a) :: zs)) ∣ x := by
      unfold x
      apply Nat.dvd_sub
      · rw [← divisorSum_sigma hv, divisorSum_append]
        exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
      · change _ ∣ 2 * number (((3,a) :: zs) ++ ys)
        rw [number_append, ← mul_assoc]
        exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
    obtain ⟨t, ht, hs'⟩ := hsmall x hxpos (by omega) hgcd
    apply pseudoperfect_of_excess_subset hw.1 _ hs'
    intro d hdt
    obtain ⟨hdv, hlt⟩ := hd d (ht hdt)
    have hnle : number ((3,a) :: zs) ≤ n := by
      apply Nat.le_of_dvd hw.1.pos
      rw [number_append]
      exact dvd_mul_right _ _
    exact Nat.mem_properDivisors.mpr ⟨hdv.trans (by rw [number_append]; exact dvd_mul_right _ _),
      hlt.trans_le hnle⟩

private theorem minimum_coprime_next {b : Box} {xs ys : Coordinates} {q e : ℕ}
    (hf : List.Forall₂ Slot.Fits b.slots xs)
    (hv : PrimeCoordinates (xs ++ (q,e) :: ys)) :
    q.Coprime (number b.minimum) := by
  have hmin := minimum_valid hf (primeCoordinates_left hv)
  have hq := hv.1 (q,e) (by simp)
  apply coprime_number_of_forall hq
  intro x hx
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
  obtain ⟨y, hy, hfit⟩ := exists_fit_of_mem hf hs
  refine ⟨hmin.1 _ hx, ?_⟩
  change q ≠ s.prime
  rw [hfit.2.1]
  exact ((List.pairwise_append.mp hv.2).2.2 y hy (q,e) (by simp)).ne'

private def LastGood (b : Box) (q : ℕ) : Prop :=
  let n := number b.minimum * q
  let s := divisorSum b.minimum * (q+1)
  s ≤ 2*n ∨ ∃ ds : Finset ℕ, ds ⊆ n.properDivisors ∧ ∑ d ∈ ds, d = s - 2*n

private theorem close_jump {b : Box} {stop : ℕ}
    (hr : 0 < b.remaining)
    (hbound : (2 * number b.minimum - divisorSum b.minimum) * (stop - 2) ≤ divisorSum b.minimum)
    (hodd : Odd stop)
    (hgood : b.remaining = 1 → ∀ q, b.next ≤ q → q < stop → Odd q → q.Prime → q.Coprime (number b.minimum) → LastGood b q)
    (hskip : ({b with next := stop} : Box).Closed) :
    b.Closed := by
  intro xs ys ⟨hf, ht, hl⟩ hv hw hprim hsize
  cases ys with
  | nil => simp at hl; omega
  | cons y ys =>
    obtain ⟨q,e⟩ := y
    obtain ⟨hqlo, hq2, hq, hoq, he, htail⟩ := ht
    change b.next ≤ q at hqlo
    change 0 < e at he
    by_cases hqstop : stop ≤ q
    · exact hskip xs ((q,e) :: ys) ⟨hf, ⟨hqstop, hq2, hq, hoq, he, htail⟩, hl⟩ hv hw hprim hsize
    let m := number b.minimum
    let s := divisorSum b.minimum
    let n := number (xs ++ (q,e) :: ys)
    have hcp := minimum_coprime_next hf hv
    have hs : sigma 1 m = s := (divisorSum_sigma (minimum_valid hf (primeCoordinates_left hv))).symm
    have hsig : sigma 1 (m*q) = s*(q+1) := by
      rw [isMultiplicative_sigma.map_mul_of_coprime hcp.symm, hs, ← pow_one q,
        sigma_one_prime_pow_one hq, pow_one]
    have hqstop' : q ≤ stop - 2 := by
      obtain ⟨j,hj⟩ := hoq
      obtain ⟨k,hk⟩ := hodd
      omega
    have hle : (2*m-s)*q ≤ s :=
      (Nat.mul_le_mul_left _ hqstop').trans hbound
    have hsge : 2 * (m*q) ≤ sigma 1 (m*q) := by
      rw [hsig, mul_add, mul_one, ← mul_assoc]
      by_cases hh : 2*m ≤ s
      · exact (Nat.mul_le_mul_right q hh).trans (Nat.le_add_right _ _)
      · rw [Nat.sub_mul] at hle
        omega
    have hdv_mq : m*q ∣ n := by
      change _ ∣ number (xs ++ (q,e) :: ys)
      rw [number_append, number_cons]
      have hqpow : q ∣ q^e := by
        simpa using pow_dvd_pow q (show 1 ≤ e from he)
      exact Nat.mul_dvd_mul (minimum_dvd hf) (dvd_mul_of_dvd_left hqpow _)
    obtain hlt | heq := lt_or_eq_of_le (Nat.le_of_dvd hw.1.pos hdv_mq)
    · have hh := hprim (m*q) (Nat.mem_properDivisors.mpr ⟨hdv_mq, hlt⟩)
      unfold Nat.Deficient at hh
      rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at hsge
      omega
    · have hnoy : ys = [] := by
        by_contra hne
        have hz := number_gt_one_of_tail htail hne
        have hpos : 0 < m*q := Nat.mul_pos (number_pos (minimum_valid hf (primeCoordinates_left hv)).1) hq.pos
        have hdq : m*q ∣ number xs * q^e := Nat.mul_dvd_mul (minimum_dvd hf) (by
          simpa using pow_dvd_pow q (show 1 ≤ e from he))
        have hle := Nat.le_of_dvd (Nat.mul_pos (number_pos (primeCoordinates_left hv).1)
          (pow_pos hq.pos e)) hdq
        have hlt := Nat.mul_lt_mul_of_pos_left hz hpos
        change m*q = number (xs ++ (q,e) :: ys) at heq
        rw [number_append, number_cons, ← mul_assoc] at heq
        have hh := Nat.mul_le_mul_right (number ys) hle
        linarith only [hh, heq, hlt]
      have hr' : b.remaining = 1 := by simpa [hnoy] using hl.symm
      have hw' : (m*q).Weird := heq.symm ▸ hw
      rcases hgood hr' q hqlo (by omega) hoq hq hcp with hnot | ⟨ds, hds, hsum⟩
      · have := Nat.abundant_iff_sum_divisors.mp hw'.1
        rw [← sigma_one_apply, hsig] at this
        exact hnot.not_gt this
      · exact hw'.2 (pseudoperfect_of_excess_subset hw'.1 hds (hsig ▸ hsum))

private theorem close_composite_skip {b : Box} (hodd : Odd b.next) (hr : 0 < b.remaining)
    (hp : ¬ b.next.Prime) (h : ({b with next := b.next+2} : Box).Closed) : b.Closed := by
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  rcases b with ⟨ss,p,t⟩
  dsimp at hr
  subst t
  exact close_split_next hodd h (fun h => (hp h).elim)

private theorem lastGood_of_list {b : Box} {q : ℕ} {ds : List ℕ}
    (hnd : ds.Nodup)
    (hd : ∀ d ∈ ds, d ∣ number b.minimum * q ∧ d < number b.minimum * q)
    (hs : ds.sum = divisorSum b.minimum * (q+1) - 2 * (number b.minimum*q)) :
    LastGood b q := by
  right
  refine ⟨ds.toFinset, ?_, ?_⟩
  · intro d hd'
    exact Nat.mem_properDivisors.mpr (hd d (List.mem_toFinset.mp hd'))
  · rw [List.sum_toFinset _ hnd]
    change (ds.map id).sum = _
    simpa only [List.map_id] using hs

private theorem lastGood_of_affine {b : Box} {D : Finset ℕ} {q A B c : ℕ} {ds : List ℕ}
    (hq : 1 < q)
    (hc : q.Coprime (number b.minimum))
    (hD : ∀ d ∈ D, d ∣ number b.minimum ∧ d < number b.minimum)
    (hcov : Covered D A B)
    (hds : ∀ d ∈ ds, d ∣ number b.minimum ∧ d < number b.minimum)
    (hnd : ds.Nodup) (hc' : c = 0 ∨ c = number b.minimum)
    (hxlo : A + c + q * ds.sum + (2 * number b.minimum - divisorSum b.minimum) * q ≤ divisorSum b.minimum)
    (hxhi : divisorSum b.minimum ≤ B + c + q * ds.sum + (2 * number b.minimum - divisorSum b.minimum) * q)
    (hdef : divisorSum b.minimum ≤ 2 * number b.minimum) : LastGood b q := by
  let m := number b.minimum
  let s := divisorSum b.minimum
  let δ := 2*m-s
  let x := s - (c + q*ds.sum + δ*q)
  have hx : A ≤ x ∧ x ≤ B := by dsimp [x, δ, s, m]; omega
  obtain ⟨t, ht, hs⟩ := hcov x hx.1 hx.2
  have hqpos : 0 < q := by omega
  have hmp : 0 < m := by
    by_contra! hn
    have h0 : m = 0 := by omega
    change q.Coprime m at hc
    rw [h0] at hc
    simp [Nat.Coprime, show q ≠ 1 by omega] at hc
  let u := ds.toFinset.image (q * ·)
  have hsumu : ∑ d ∈ u, d = q * ds.sum := by
    rw [Finset.sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hqpos h),
      ← Finset.mul_sum, List.sum_toFinset _ hnd]
    change q * (ds.map id).sum = _
    rw [List.map_id]
  have hup : ∀ d ∈ u, d ∣ m*q ∧ d < m*q := by
    intro d hd
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hd', hl⟩ := hds a (List.mem_toFinset.mp ha)
    rw [mul_comm q a]
    exact ⟨Nat.mul_dvd_mul hd' dvd_rfl, Nat.mul_lt_mul_of_pos_right hl hqpos⟩
  let v := if c = 0 then t else insert m t
  have hmemv : ∀ d ∈ v, d ∣ m := by
    intro d hd
    dsimp [v] at hd
    split at hd
    · exact (hD d (ht hd)).1
    · rcases Finset.mem_insert.mp hd with rfl | hh
      · exact dvd_rfl
      · exact (hD d (ht hh)).1
  have hsumv : ∑ d ∈ v, d = x+c := by
    dsimp [v]
    rcases hc' with rfl | rfl
    · simp [hs]
    · have hm : m ∉ t := fun h => (Nat.lt_irrefl m) (hD _ (ht h)).2
      change (∑ d ∈ (if m = 0 then t else insert m t), d) = x + m
      rw [if_neg hmp.ne', Finset.sum_insert hm, hs, Nat.add_comm]
  have hdis : Disjoint v u := by
    rw [Finset.disjoint_left]
    intro d hdv hdu
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hdu
    have hh := (dvd_mul_right q a).trans (hmemv _ hdv)
    have hq1 := (Nat.dvd_gcd dvd_rfl hh).trans hc.dvd
    exact (show ¬ q ∣ 1 by simpa using (show q ≠ 1 by omega)) hq1
  right
  refine ⟨v ∪ u, ?_, ?_⟩
  · intro d hd
    rcases Finset.mem_union.mp hd with hd | hd
    · exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left (hmemv _ hd) _,
        (Nat.le_of_dvd hmp (hmemv _ hd)).trans_lt (by simpa using Nat.mul_lt_mul_of_pos_left hq hmp)⟩
    · exact Nat.mem_properDivisors.mpr (hup d hd)
  · rw [Finset.sum_union hdis, hsumv, hsumu]
    have hle : c + q*ds.sum + δ*q ≤ s := by dsimp [δ, s, m]; omega
    have hh : δ*q = 2*(m*q)-s*q := by dsimp [δ]; rw [Nat.sub_mul, mul_assoc]
    have hmul : s*q ≤ 2*(m*q) := by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ hdef
    change x+c+q*ds.sum = s*(q+1)-2*(m*q)
    rw [mul_add, mul_one]
    dsimp [x]
    omega

private def divListOk (m : ℕ) (ds : List ℕ) : Bool :=
  tightlySorted ds && ds.all (fun d => decide (d ∣ m ∧ d < m))

private theorem divListOk_sound {m : ℕ} {ds : List ℕ} (h : divListOk m ds = true) :
    ds.Nodup ∧ ∀ d ∈ ds, d ∣ m ∧ d < m := by
  simp only [divListOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨tightlySorted_nodup h.1, h.2⟩

private def intervalOk (ds : List ℕ) (k A B : ℕ) : Bool :=
  let pref := ds.take k
  let mask := subsetMask pref
  (decide (A ≤ pref.sum) &&
    checkBitsRange mask A (pref.sum-A) &&
    checkGreedy A pref.sum (ds.drop k) && decide (B ≤ ds.sum - A)) ||
  (decide (B ≤ pref.sum) && checkBitsRange mask A B)

private theorem intervalOk_sound {ds : List ℕ} {k A B : ℕ}
    (hnd : ds.Nodup) (h : intervalOk ds k A B = true) : Covered ds.toFinset A B := by
  simp only [intervalOk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨ha, hb⟩, hg⟩, hB⟩ | hm
  · intro x hlo hhi
    exact checkSeed_sound hnd ha hb hg x hlo (hhi.trans hB)
  · have htake := hnd.sublist (List.take_sublist k ds)
    have hsub : (ds.take k).toFinset ⊆ ds.toFinset := by
      intro x hx
      exact List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hx))
    exact covered_mono (fun x hxlo hxhi =>
      subsetSum_of_testBit htake (testBit_of_checkBitsRange hm.2 hxlo hxhi)) hsub

private def allSmallCovered (ds : List ℕ) (k C g : ℕ) : Bool :=
  (List.range C).all (fun x => x == 0 || x % g != 0 || (subsetMask (ds.take k)).testBit x)

private theorem allSmallCovered_sound {ds : List ℕ} {k C g : ℕ}
    (hnd : ds.Nodup) (h : allSmallCovered ds k C g = true) :
    ∀ x, 0 < x → x < C → g ∣ x → ∃ t ⊆ ds.toFinset, ∑ d ∈ t, d = x := by
  intro x hx hxC hg
  have hh := List.all_eq_true.mp h x (List.mem_range.mpr hxC)
  have htst : (subsetMask (ds.take k)).testBit x = true := by
    simpa [show x ≠ 0 from hx.ne', Nat.mod_eq_zero_of_dvd hg] using hh
  obtain ⟨t, ht, hs⟩ := subsetSum_of_testBit (hnd.sublist (List.take_sublist k ds)) htst
  exact ⟨t, fun _ hz => List.mem_toFinset.mpr
    (List.mem_of_mem_take (List.mem_toFinset.mp (ht hz))), hs⟩

private def bulkCheck (b : Box) (ds : List ℕ) (k C : ℕ) : Bool :=
  match b.minimum with
  | (3,a) :: zs =>
    let m := number b.minimum
    let s := divisorSum b.minimum
    let d := 2*m-s
    b.slots.all Slot.fixed &&
      decide (1 ≤ a ∧ b.remaining ≤ 2 ∧ 1 ≤ C ∧ s < 2*m) &&
      decide (b.remaining ≠ 2 ∨ 2*m ≤ d*b.next) &&
      decide (divisorSum zs+C ≤ ds.sum ∧ 2*C ≤ ds.sum ∧
        2*m*b.remaining*C ≤ d*(ds.sum-2*C)) &&
      divListOk m ds && intervalOk ds k C (ds.sum-C) &&
      allSmallCovered ds k C (Nat.gcd (2*m) s)
  | _ => false

private theorem bulkCheck_sound {b : Box} {ds : List ℕ} {k C : ℕ} (h : bulkCheck b ds k C = true) : b.Closed := by
  rw [bulkCheck] at h
  split at h
  next a zs heq =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨hfix, ha, hlen, hC, hdef⟩, hstab⟩, hu, h2, hscale⟩, hd⟩, hi⟩, hsmall⟩
    obtain ⟨hnd, hd'⟩ := divListOk_sound hd
    have hs : ∑ d ∈ (ds).toFinset, d = (ds).sum := by
      rw [List.sum_toFinset _ hnd]
      change ((ds).map id).sum = _
      rw [List.map_id]
    exact close_bulk heq ha hfix hlen hC (fun _ hx => hd' _ (List.mem_toFinset.mp hx)) hs
      (intervalOk_sound hnd hi) hu h2 hdef (fun h => hstab.resolve_left (by simpa using h))
      hscale (allSmallCovered_sound hnd hsmall)
  next => contradiction

private structure Span where
  last : ℕ
  low : ℕ
  high : ℕ
  offset : ℕ
  scaled : List ℕ

private def spanOk (b : Box) (ds : List ℕ) (k q : ℕ) (z : Span) : Bool :=
  let m := number b.minimum
  let s := divisorSum b.minimum
  let d := 2*m-s
  decide (q ≤ z.last ∧ (z.offset = 0 ∨ z.offset = m) ∧ s ≤ 2*m) &&
  divListOk m z.scaled &&
  decide (z.low + z.offset + z.last*z.scaled.sum + d*z.last ≤ s ∧
    s ≤ z.high + z.offset + q*z.scaled.sum + d*q) &&
  intervalOk ds k z.low z.high

private theorem spanOk_sound {b : Box} {ds : List ℕ} {k q : ℕ} {z : Span}
    (hd : divListOk (number b.minimum) ds = true)
    (h : spanOk b ds k q z = true) {p : ℕ}
    (hp : 1 < p) (hcop : p.Coprime (number b.minimum)) (hlo : q ≤ p) (hhi : p ≤ z.last) :
    LastGood b p := by
  simp only [spanOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨_, hoff, hdef⟩, hscaled⟩, hol, hoh⟩, hcov⟩ := h
  obtain ⟨hnd, hd⟩ := divListOk_sound hd
  obtain ⟨hsc, hscd⟩ := divListOk_sound hscaled
  apply lastGood_of_affine hp hcop (fun _ hx => hd _ (List.mem_toFinset.mp hx))
    (intervalOk_sound hnd hcov) hscd hsc hoff _ _ hdef
  · exact (Nat.add_le_add
      (Nat.add_le_add_left (Nat.mul_le_mul_right z.scaled.sum hhi) _)
      (Nat.mul_le_mul_left _ hhi)).trans hol
  · exact hoh.trans (Nat.add_le_add
      (Nat.add_le_add_left (Nat.mul_le_mul_right z.scaled.sum hlo) _)
      (Nat.mul_le_mul_left _ hlo))

private def pointOk (b : Box) (q : ℕ) (ds : List ℕ) : Bool :=
  let m := number b.minimum * q
  let s := divisorSum b.minimum * (q+1)
  decide (s ≤ 2*m) || (divListOk m ds && decide (ds.sum = s-2*m))

private theorem pointOk_sound {b : Box} {q : ℕ} {ds : List ℕ}
    (h : pointOk b q ds = true) : LastGood b q := by
  simp only [pointOk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | ⟨hds, h⟩
  · exact Or.inl h
  · obtain ⟨hnd, hdiv⟩ := divListOk_sound hds
    exact lastGood_of_list hnd hdiv h

private def compositeOk (p d : ℕ) : Bool := decide (1 < d ∧ d < p ∧ d ∣ p)

private theorem compositeOk_sound {p d : ℕ} (h : compositeOk p d = true) : ¬ p.Prime := by
  intro hp
  obtain ⟨h1, h2, h3⟩ := of_decide_eq_true h
  rcases hp.eq_one_or_self_of_dvd d h3 with h | h <;> omega

private inductive Sweep
  | span (z : Span)
  | composite (factor : ℕ)
  | point (divs : List ℕ)

private def checkSweep (b : Box) (ds : List ℕ) (k stop : ℕ) : ℕ → List Sweep → Bool
  | p, [] => decide (stop ≤ p)
  | p, .span z :: rest =>
    decide (p ≤ z.last ∧ z.last % 2 = 1) && spanOk b ds k p z &&
      checkSweep b ds k stop (z.last+2) rest
  | p, .composite d :: rest =>
    compositeOk p d && checkSweep b ds k stop (p+2) rest
  | p, .point xs :: rest =>
    pointOk b p xs && checkSweep b ds k stop (p+2) rest

private theorem checkSweep_sound {b : Box} {ds : List ℕ} {k stop p : ℕ} {sweep : List Sweep}
    (hdiv : divListOk (number b.minimum) ds = true) (hp : Odd p)
    (h : checkSweep b ds k stop p sweep = true) :
    ∀ q, p ≤ q → q < stop → Odd q → q.Prime → q.Coprime (number b.minimum) → LastGood b q := by
  induction sweep generalizing p with
  | nil =>
    have hh : stop ≤ p := of_decide_eq_true h
    intro q hqlo hqhi
    omega
  | cons s sweep ih =>
    intro q hlo hhi hqodd hq hcop
    have hgaps {j : ℕ} (hj : Odd j) (hlt : j < q) : j + 2 ≤ q := by
      obtain ⟨a, ha⟩ := hj
      obtain ⟨c, hc⟩ := hqodd
      omega
    have hoddnext {j : ℕ} (hj : Odd j) : Odd (j+2) := by
      obtain ⟨a, ha⟩ := hj
      exact ⟨a+1, by omega⟩
    cases s with
    | span z =>
      simp only [checkSweep, Bool.and_eq_true, decide_eq_true_eq] at h
      have hz : Odd z.last := Nat.odd_iff.mpr h.1.1.2
      by_cases hh : q ≤ z.last
      · exact spanOk_sound hdiv h.1.2 hq.one_lt hcop hlo hh
      · exact ih (hoddnext hz) h.2 q (hgaps hz (by omega)) hhi hqodd hq hcop
    | composite d =>
      simp only [checkSweep, Bool.and_eq_true] at h
      by_cases hh : q = p
      · exact (compositeOk_sound h.1 (hh ▸ hq)).elim
      · exact ih (hoddnext hp) h.2 q (hgaps hp (by omega)) hhi hqodd hq hcop
    | point xs =>
      simp only [checkSweep, Bool.and_eq_true] at h
      by_cases hh : q = p
      · exact hh.symm ▸ pointOk_sound h.1
      · exact ih (hoddnext hp) h.2 q (hgaps hp (by omega)) hhi hqodd hq hcop

private inductive Certificate
  | upper
  | size
  | nondeficient
  | perfect
  | decrement (i : ℕ)
  | witness (ds : List ℕ)
  | bulk (ds : List ℕ) (k C : ℕ)
  | primeSplit (take skip : Certificate)
  | compositeSkip (d : ℕ) (skip : Certificate)
  | exponentSplit (i : ℕ) (fix bump : Certificate)
  | jump (stop k : ℕ) (ds : List ℕ) (sweep : List Sweep) (skip : Certificate)

private def certOk : Certificate → Box → Bool
  | .upper, b => decide (b.upperNum ≤ 2*b.upperDen)
  | .size, b => decide (10^21 ≤ number b.minimum * tailNum b.next b.remaining)
  | .nondeficient, b => decide (0 < b.remaining ∧ 2*number b.minimum ≤ divisorSum b.minimum)
  | .perfect, b => decide (divisorSum b.minimum = 2*number b.minimum)
  | .decrement i, b =>
    let ds := decrement b.minimum i
    decide (2*number b.minimum ≤ divisorSum b.minimum ∧ number ds < number b.minimum ∧
      2*number ds ≤ divisorSum ds)
  | .witness ds, b => divListOk (number b.minimum) ds &&
    decide (divisorSum b.minimum = 2*number b.minimum + ds.sum)
  | .bulk ds k C, b => bulkCheck b ds k C
  | .primeSplit yes no, b =>
    match b.remaining with
    | 0 => false
    | r+1 => certOk yes ⟨b.slots ++ [⟨b.next,1,false⟩], b.next+2, r⟩ &&
      certOk no {b with next := b.next+2}
  | .compositeSkip d no, b =>
    decide (0 < b.remaining) && compositeOk b.next d &&
      certOk no {b with next := b.next+2}
  | .exponentSplit i yes no, b =>
    match b.slots[i]? with
    | none => false
    | some s => !s.fixed &&
      certOk yes {b with slots := b.slots.set i {s with fixed := true}} &&
      certOk no {b with slots := b.slots.set i {s with exponent := s.exponent+1}}
  | .jump stop k ds sweep no, b =>
    decide (0 < b.remaining ∧ 1 < stop ∧ stop % 2 = 1 ∧
      (2*number b.minimum-divisorSum b.minimum)*(stop-2) ≤ divisorSum b.minimum) &&
    (if b.remaining = 1 then
        divListOk (number b.minimum) ds && checkSweep b ds k stop b.next sweep
    else true) &&
    certOk no {b with next := stop}

private theorem odd_add_two {p : ℕ} (h : Odd p) : Odd (p+2) := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k+1, by omega⟩

private theorem certOk_closes {c : Certificate} {b : Box}
    (hnext : 1 < b.next) (hodd : Odd b.next) (h : certOk c b = true) : b.Closed := by
  induction c generalizing b with
  | upper => exact close_of_upperNum_le hnext (of_decide_eq_true h)
  | size => exact close_of_size (of_decide_eq_true h)
  | nondeficient =>
    obtain ⟨hr, hn⟩ := of_decide_eq_true h
    exact close_minimum_with_tail hr hn
  | perfect => exact close_minimum_eq_two (of_decide_eq_true h)
  | decrement i =>
    obtain ⟨hn, hl, hdec⟩ := of_decide_eq_true h
    exact close_minimum_decrement hn hl hdec
  | witness ds =>
    obtain ⟨hdiv, hsum⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hnd, hd⟩ := divListOk_sound hdiv
    exact close_minimum_witness hnd hd (of_decide_eq_true hsum)
  | bulk ds k C => exact bulkCheck_sound h
  | primeSplit yes no ih₁ ih₂ =>
    obtain ⟨ss,p,r⟩ := b
    cases r with
    | zero => contradiction
    | succ r =>
      obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
      have hp : 1 < p+2 := by omega
      exact close_split_next hodd (ih₂ hp (odd_add_two hodd) h₂)
        (fun _ => ih₁ hp (odd_add_two hodd) h₁)
  | compositeSkip d no ih =>
    simp only [certOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact close_composite_skip hodd h.1.1 (compositeOk_sound h.1.2)
      (ih (by dsimp; omega) (odd_add_two hodd) h.2)
  | exponentSplit i yes no ih₁ ih₂ =>
    rw [certOk] at h
    cases hh : b.slots[i]? with
    | none => simp [hh] at h
    | some s =>
      simp only [hh, Bool.and_eq_true, Bool.not_eq_true'] at h
      exact close_split_slot hh h.1.1 (ih₁ hnext hodd h.1.2) (ih₂ hnext hodd h.2)
  | jump stop k ds sweep no ih =>
    simp only [certOk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hr, hlo, hodd', hmul⟩, htake⟩, hskip⟩ := h
    have ho : Odd stop := Nat.odd_iff.mpr hodd'
    apply close_jump hr hmul ho _ (ih hlo ho hskip)
    intro heq
    simp only [heq, ↓reduceIte, Bool.and_eq_true] at htake
    exact checkSweep_sound htake.1 hodd htake.2

private def rootSeven : Box := ⟨[⟨3,2,true⟩, ⟨5,1,true⟩, ⟨7,1,true⟩],13,3⟩
private theorem head_of_lower_bound {ls : Coordinates} {x : ℕ × ℕ}
    (hw : ls.Pairwise (fun a b => a.1 < b.1)) (hm : x ∈ ls) (hl : ∀ y ∈ ls, x.1 ≤ y.1) :
    ∃ rest, ls = x :: rest := by
  cases ls with
  | nil => simp at hm
  | cons y ys =>
    rcases List.mem_cons.mp hm with rfl | hmem
    · exact ⟨ys,rfl⟩
    · exact ((List.pairwise_cons.mp hw).1 x hmem).not_ge (hl y (by simp)) |>.elim

private theorem proper_nondef_forbidden {n d : ℕ} (ha : n.Abundant)
    (hprim : ∀ q ∈ n.properDivisors, q.Deficient) (hc : n.primeFactors.card = 6)
    (hd : d ∣ n) (hcard : d.primeFactors.card ≠ 6) (hab : d.Abundant) : False := by
  have hne : d ≠ n := fun h => hcard (h.symm ▸ hc)
  have hlt := lt_of_le_of_ne (Nat.le_of_dvd ha.pos hd) hne
  exact (Nat.deficient_iff_not_abundant_and_not_perfect hab.pos.ne').mp
    (hprim d (Nat.mem_properDivisors.mpr ⟨hd,hlt⟩)) |>.1 hab

private theorem primeCoordinates_three_five {n : ℕ} (ho : Odd n) (hthree : 3 ∣ n)
    (hfive : 5 ∣ n) :
    ∃ ys, primeCoordinates n = [(3, n.factorization 3), (5, n.factorization 5)] ++ ys := by
  have h5mem : (5, n.factorization 5) ∈ primeCoordinates n :=
    mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide, hfive, ho.pos.ne'⟩, rfl⟩
  obtain ⟨x, hx, hxmin⟩ := primeCoordinates_three ho hthree
  have hsorted := primeCoordinates_pairwise n
  rw [hx] at hsorted h5mem
  have h5x : (5, n.factorization 5) ∈ x := (List.mem_cons.mp h5mem).resolve_left (by simp)
  obtain ⟨y, rfl⟩ := head_of_lower_bound (List.pairwise_cons.mp hsorted).2 h5x hxmin
  exact ⟨y, hx⟩

private theorem close_seven {n : ℕ} (hn : n < 10 ^ 21) (ho : Odd n) (ha : n.Abundant)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient) (hc : n.primeFactors.card = 6)
    (h3 : 2 ≤ n.factorization 3) (h5 : 5 ∣ n) (h7 : 7 ∣ n)
    (h7rule : n.factorization 3 = 2 ∧ ¬ 11 ∣ n) (hclosed : rootSeven.Closed) :
    n.Pseudoperfect := by
  by_contra hnps
  have hn0 := ha.pos.ne'
  have h9 : 9 ∣ n := (Nat.prime_three.pow_dvd_iff_le_factorization (k := 2) hn0).mpr h3
  have hthree : 3 ∣ n := (by decide : 3 ∣ 9).trans h9
  have hmem {p : ℕ} (hp : p.Prime) (hd : p ∣ n) : (p,n.factorization p) ∈ primeCoordinates n :=
    mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hd,hn0⟩,rfl⟩
  have hp5 : Nat.Prime 5 := by decide
  have h5val := hp5.factorization_pos_of_dvd hn0 h5
  let xs : Coordinates := [(3,n.factorization 3),(5,n.factorization 5)]
  obtain ⟨y, hxy⟩ := primeCoordinates_three_five ho hthree h5
  change primeCoordinates n = xs ++ y at hxy
  have hv : PrimeCoordinates (xs ++ y) := by
    rw [← hxy]
    exact ⟨fun _ h => (primeCoordinates_prime_pos h).1, primeCoordinates_pairwise n⟩
  have hin {z : ℕ × ℕ} (hz : z ∈ y) : z ∈ primeCoordinates n := by
    rw [hxy]
    exact List.mem_append_right xs hz
  have hPy {z : ℕ × ℕ} (hz : z ∈ y) := primeCoordinates_prime_pos (hin hz)
  have hOy {z : ℕ × ℕ} (hz : z ∈ y) := primeCoordinates_odd ho (hin hz)
  have hy5 {z : ℕ × ℕ} (hz : z ∈ y) : 5 < z.1 :=
    (List.pairwise_append.mp hv.2).2.2 (5,n.factorization 5) (by simp [xs]) z hz
  have hl : y.length = 4 := by
    have hlen := primeCoordinates_length n
    rw [hc, hxy, List.length_append] at hlen
    change 2 + y.length = 6 at hlen
    omega
  have hnumber : number (xs ++ y) = n := by
    rw [← hxy]
    exact primeCoordinates_prod hn0
  obtain ⟨h3eq, h11⟩ := h7rule
  have hp7 : Nat.Prime 7 := by decide
  have h7y : (7,n.factorization 7) ∈ y := by
    have hh := hmem hp7 h7
    rw [hxy, List.mem_append] at hh
    exact hh.resolve_left (by simp [xs])
  obtain ⟨z, hz⟩ := head_of_lower_bound (primeCoordinates_right hv).2 h7y (by
    intro v hv
    have hlt := hy5 hv
    obtain ⟨k,hk⟩ := hOy hv
    omega)
  have h5eq : n.factorization 5 = 1 := by
    by_contra h
    have h25 : 25 ∣ n := (hp5.pow_dvd_iff_le_factorization (k := 2) hn0).mpr (by omega)
    have h225 : 225 ∣ n := (by decide : Nat.Coprime 9 25).mul_dvd_of_dvd_of_dvd h9 h25
    have h1575 : 1575 ∣ n := (by decide : Nat.Coprime 225 7).mul_dvd_of_dvd_of_dvd h225 h7
    exact proper_nondef_forbidden ha hprim hc h1575 (by decide +kernel) (by decide +kernel)
  have h7eq : n.factorization 7 = 1 := by
    by_contra h
    have hp := hp7.factorization_pos_of_dvd hn0 h7
    have h49 : 49 ∣ n := (hp7.pow_dvd_iff_le_factorization (k := 2) hn0).mpr (by omega)
    have h45 : 45 ∣ n := (by decide : Nat.Coprime 9 5).mul_dvd_of_dvd_of_dvd h9 h5
    have h2205 : 2205 ∣ n := (by decide : Nat.Coprime 45 49).mul_dvd_of_dvd_of_dvd h45 h49
    exact proper_nondef_forbidden ha hprim hc h2205 (by decide +kernel) (by decide +kernel)
  have hxyz : xs ++ y = [(3,2),(5,1),(7,1)] ++ z := by simp [xs, hz, h3eq, h5eq, h7eq]
  have hztail : TailFits 13 z := by
    rw [hxyz] at hv
    apply tailFits_of_sorted (by decide) _ _ (primeCoordinates_right hv).2
    · intro v hvm
      have hvy : v ∈ y := by rw [hz]; exact List.mem_cons_of_mem _ hvm
      have hlt : 7 < v.1 :=
        (List.pairwise_append.mp hv.2).2.2 (7,1) (by simp) v hvm
      obtain ⟨k,hk⟩ := hOy hvy
      have h9 : v.1 ≠ 9 := fun h => (by decide : ¬ Nat.Prime 9) (h ▸ (hPy hvy).1)
      have h11' : v.1 ≠ 11 := by
        intro e
        have hd := Nat.dvd_of_mem_primeFactors (mem_primeCoordinates.mp
          (hin hvy)).1
        exact h11 (e ▸ hd)
      omega
    · intro v hvm
      have hvy : v ∈ y := by rw [hz]; exact List.mem_cons_of_mem _ hvm
      exact ⟨(hPy hvy).1,hOy hvy,(hPy hvy).2⟩
  have hzlen : z.length = 3 := by rw [hz, List.length_cons] at hl; omega
  have hfit : List.Forall₂ Slot.Fits rootSeven.slots [(3,2),(5,1),(7,1)] :=
    .cons ⟨Nat.prime_three,rfl,le_rfl,fun _ => rfl⟩
      (.cons ⟨hp5,rfl,le_rfl,fun _ => rfl⟩
        (.cons ⟨hp7,rfl,le_rfl,fun _ => rfl⟩ .nil))
  rw [hxyz] at hv hnumber
  exact hclosed _ _ ⟨hfit,hztail,hzlen⟩ hv (hnumber.symm ▸ ⟨ha,hnps⟩)
    (hnumber.symm ▸ hprim) (hnumber.symm ▸ hn)

/- The branches for the fixed prefix 3² · 5 · 7. Each leaf checks
an abundancy or size bound, a nondeficient proper divisor, or a subset sum. -/

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private def sevenPart0 : Certificate :=
  .exponentSplit 3 (.primeSplit (.jump 567945 17 [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 127, 315, 381, 601,
  635, 889, 1143, 1803, 1905, 2667, 3005, 4207, 4445, 5409, 5715, 8001, 9015, 12621, 13335, 16129, 21035,
  27045, 37863, 40005, 48387, 63105, 76327, 80645, 112903, 145161, 189315, 228981, 241935, 338709, 381635,
  534289, 564515, 686943, 725805, 1016127, 1144905, 1602867, 1693545, 2048383, 2671445, 3434715, 4808601,
  5080635, 6145149, 8014335, 9693529, 10241915, 14338681, 18435447, 24043005, 29080587, 30725745, 43016043,
  48467645, 67854703, 71693405, 87241761, 92177235, 129048129, 145402935, 203564109, 215080215, 260144641,
  339273515, 436208805, 610692327, 645240645, 780433923, 1017820545, 1231078183, 1300723205, 1821012487,
  2341301769, 3053461635, 3693234549, 3902169615, 5463037461, 6155390915, 8617547281, 9105062435, 11079703647,
  11706508845, 16389112383, 18466172745, 25852641843, 27315187305, 33038369407, 43087736405, 55398518235,
  77557925529, 81945561915, 99115108221, 129263209215, 156346929241, 165191847035, 231268585849, 297345324663,
  387789627645, 469040787723, 495575541105, 693805757547, 781734646205, 1094428504687, 1156342929245,
  1407122363169, 1486726623315, 2081417272641, 2345203938615, 3283285514061, 3469028787735, 5472142523435,
  7035611815845, 9849856542183, 10407086363205, 16416427570305, 19856060013607, 49249282710915,
  59568180040821, 99280300068035, 138992420095249, 178704540122463, 297840900204105, 416977260285747,
  694962100476245, 893522700612315, 1250931780857241, 2084886301428735] [.span ⟨283971, 3, 6254636878703616,
  6254658904286205, []⟩, .span ⟨567943, 3, 6254636878703616, 0, []⟩] (.size)) (.bulk [1, 3, 5, 7, 9, 15, 21,
  35, 45, 63, 105, 127, 315, 381, 635, 889, 1143, 1905, 2667, 4445, 5715, 8001, 13335, 16129, 40005, 48387,
  80645, 112903, 145161, 241935, 338709, 564515, 725805, 1016127, 1693545, 2048383, 5080635, 6145149,
  10241915, 14338681, 18435447, 30725745, 43016043, 71693405, 92177235, 129048129, 215080215, 260144641,
  645240645, 780433923, 1300723205, 1821012487, 2341301769, 3902169615, 5463037461, 9105062435, 11706508845,
  16389112383, 27315187305, 33038369407, 81945561915, 99115108221, 165191847035, 231268585849, 297345324663,
  495575541105, 693805757547, 1156342929245, 1486726623315, 2081417272641, 3469028787735] 17 3))
  (.exponentSplit 3 (.primeSplit (.jump 567945 17 [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 127, 315, 381, 601,
  635, 889, 1143, 1803, 1905, 2667, 3005, 4207, 4445, 5409, 5715, 8001, 9015, 12621, 13335, 16129, 21035,
  27045, 37863, 40005, 48387, 63105, 76327, 80645, 112903, 145161, 189315, 228981, 241935, 338709, 381635,
  534289, 564515, 686943, 725805, 1016127, 1144905, 1602867, 1693545, 2048383, 2671445, 3434715, 4808601,
  5080635, 6145149, 8014335, 9693529, 10241915, 14338681, 18435447, 24043005, 29080587, 30725745, 43016043,
  48467645, 67854703, 71693405, 87241761, 92177235, 129048129, 145402935, 203564109, 215080215, 260144641,
  339273515, 436208805, 610692327, 645240645, 780433923, 1017820545, 1231078183, 1300723205, 1821012487,
  2341301769, 3053461635, 3693234549, 3902169615, 5463037461, 6155390915, 8617547281, 9105062435, 11079703647,
  11706508845, 16389112383, 18466172745, 25852641843, 27315187305, 33038369407, 43087736405, 55398518235,
  77557925529, 81945561915, 99115108221, 129263209215, 156346929241, 165191847035, 231268585849, 297345324663,
  387789627645, 469040787723, 495575541105, 693805757547, 781734646205, 1094428504687, 1156342929245,
  1407122363169, 1486726623315, 2081417272641, 2345203938615, 3283285514061, 3469028787735, 4195872914689,
  5472142523435, 7035611815845, 9849856542183, 10407086363205, 12587618744067, 16416427570305, 19856060013607,
  20979364573445, 29371110402823, 37762856232201, 49249282710915, 59568180040821, 62938093720335,
  88113331208469, 99280300068035, 138992420095249, 146855552014115, 178704540122463, 188814281161005,
  264339993625407, 297840900204105, 416977260285747, 440566656042345, 694962100476245, 893522700612315,
  1250931780857241, 1321699968127035, 2084886301428735, 2521719621728089, 6254658904286205, 7565158865184267,
  12608598108640445, 17652037352096623, 22695476595552801, 37825794325921335, 52956112056289869,
  88260186760483115, 113477382977764005, 158868336168869607, 264780560281449345] [.span ⟨283971, 3,
  794338883595735258, 794341680844348035, []⟩, .span ⟨567943, 3, 794338883595735258, 0, []⟩] (.size)) (.bulk
  [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 127, 315, 381, 635, 889, 1143, 1905, 2667, 4445, 5715, 8001, 13335,
  16129, 40005, 48387, 80645, 112903, 145161, 241935, 338709, 564515, 725805, 1016127, 1693545, 2048383,
  5080635, 6145149, 10241915, 14338681, 18435447, 30725745, 43016043, 71693405, 92177235, 129048129,
  215080215, 260144641, 645240645, 780433923, 1300723205, 1821012487, 2341301769, 3902169615, 5463037461,
  9105062435, 11706508845, 16389112383, 27315187305, 33038369407, 81945561915, 99115108221, 165191847035,
  231268585849, 297345324663, 495575541105, 693805757547, 1156342929245, 1486726623315, 2081417272641,
  3469028787735, 4195872914689, 10407086363205, 12587618744067, 20979364573445, 29371110402823,
  37762856232201, 62938093720335, 88113331208469, 146855552014115, 188814281161005, 264339993625407,
  440566656042345] 17 3)) (.size))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private def sevenPart1 : Certificate :=
  .exponentSplit 3 (.primeSplit (.jump 566707 17 [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 127, 315, 381, 601,
  635, 889, 1143, 1803, 1905, 2667, 3005, 4207, 4445, 5409, 5715, 8001, 9015, 12621, 13335, 16129, 21035,
  27045, 37863, 40005, 48387, 63105, 76327, 80645, 112903, 145161, 189315, 228981, 241935, 338709, 381635,
  534289, 564515, 686943, 725805, 1016127, 1144905, 1602867, 1693545, 2048383, 2671445, 3434715, 4808601,
  5080635, 6145149, 8014335, 9693529, 10241915, 14338681, 18435447, 24043005, 29080587, 30725745, 43016043,
  48467645, 67854703, 71693405, 87241761, 92177235, 129048129, 145402935, 203564109, 215080215, 339273515,
  436208805, 610692327, 645240645, 1017820545, 1231078183, 3053461635, 3693234549, 6155390915, 8617547281,
  11079703647, 18466172745, 25852641843, 43087736405, 55398518235, 77557925529, 129263209215] [.span ⟨283351,
  3, 387788259072, 387789627645, []⟩, .span ⟨566703, 3, 387788259072, 0, [5]⟩, .span ⟨566705, 3, 387788259072,
  0, []⟩] (.exponentSplit 4 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 127, 315, 381, 601, 635, 889,
  1143, 1803, 1905, 2667, 3005, 4207, 4445, 5409, 5715, 8001, 9015, 12621, 13335, 16129, 21035, 27045, 37863,
  40005, 48387, 63105, 76327, 80645, 112903, 145161, 189315, 228981, 241935, 338709, 381635, 534289, 564515,
  686943, 725805, 1016127, 1144905, 1602867, 1693545, 2048383, 2671445, 3434715, 4808601, 5080635, 6145149,
  8014335, 9693529, 10241915, 14338681, 18435447, 24043005, 29080587, 30725745, 43016043, 48467645, 67854703,
  71693405, 87241761, 92177235, 129048129, 145402935, 203564109, 215080215, 339273515, 436208805, 610692327,
  645240645, 1017820545, 1231078183, 3053461635, 3693234549, 6155390915, 8617547281, 11079703647, 18466172745,
  25852641843, 43087736405, 55398518235, 77557925529, 129263209215] 17 3) (.nondeficient))) (.bulk [1, 3, 5,
  7, 9, 15, 21, 35, 45, 63, 105, 127, 315, 381, 635, 889, 1143, 1905, 2667, 4445, 5715, 8001, 13335, 16129,
  40005, 48387, 80645, 112903, 145161, 241935, 338709, 564515, 725805, 1016127, 1693545, 2048383, 5080635,
  6145149, 10241915, 14338681, 18435447, 30725745, 43016043, 71693405, 92177235, 129048129, 215080215] 17 3))
  (.exponentSplit 3 (.primeSplit (.jump 567935 17 [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 127, 315, 381, 601,
  635, 889, 1143, 1803, 1905, 2667, 3005, 4207, 4445, 5409, 5715, 8001, 9015, 12621, 13335, 16129, 21035,
  27045, 37863, 40005, 48387, 63105, 76327, 80645, 112903, 145161, 189315, 228981, 241935, 338709, 381635,
  534289, 564515, 686943, 725805, 1016127, 1144905, 1602867, 1693545, 2048383, 2671445, 3434715, 4808601,
  5080635, 6145149, 8014335, 9693529, 10241915, 14338681, 18435447, 24043005, 29080587, 30725745, 43016043,
  48467645, 67854703, 71693405, 87241761, 92177235, 129048129, 145402935, 203564109, 215080215, 260144641,
  339273515, 436208805, 610692327, 645240645, 780433923, 1017820545, 1231078183, 1300723205, 1821012487,
  2341301769, 3053461635, 3693234549, 3902169615, 5463037461, 6155390915, 8617547281, 9105062435, 11079703647,
  11706508845, 16389112383, 18466172745, 25852641843, 27315187305, 43087736405, 55398518235, 77557925529,
  81945561915, 129263209215, 156346929241, 387789627645, 469040787723, 781734646205, 1094428504687,
  1407122363169, 2345203938615, 3283285514061, 5472142523435, 7035611815845, 9849856542183, 16416427570305]
  [.span ⟨283965, 3, 49249109278170, 49249282710915, []⟩, .span ⟨567931, 3, 49249109278170, 0, [601]⟩, .span
  ⟨567933, 3, 49249109278170, 0, []⟩] (.exponentSplit 4 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 127,
  315, 381, 601, 635, 889, 1143, 1803, 1905, 2667, 3005, 4207, 4445, 5409, 5715, 8001, 9015, 12621, 13335,
  16129, 21035, 27045, 37863, 40005, 48387, 63105, 76327, 80645, 112903, 145161, 189315, 228981, 241935,
  338709, 381635, 534289, 564515, 686943, 725805, 1016127, 1144905, 1602867, 1693545, 2048383, 2671445,
  3434715, 4808601, 5080635, 6145149, 8014335, 9693529, 10241915, 14338681, 18435447, 24043005, 29080587,
  30725745, 43016043, 48467645, 67854703, 71693405, 87241761, 92177235, 129048129, 145402935, 203564109,
  215080215, 260144641, 339273515, 436208805, 610692327, 645240645, 780433923, 1017820545, 1231078183,
  1300723205, 1821012487, 2341301769, 3053461635, 3693234549, 3902169615, 5463037461, 6155390915, 8617547281,
  9105062435, 11079703647, 11706508845, 16389112383, 18466172745, 25852641843, 27315187305, 43087736405,
  55398518235, 77557925529, 81945561915, 129263209215, 156346929241, 387789627645, 469040787723, 781734646205,
  1094428504687, 1407122363169, 2345203938615, 3283285514061, 5472142523435, 7035611815845, 9849856542183,
  16416427570305] 17 3) (.size))) (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 127, 315, 381, 635, 889,
  1143, 1905, 2667, 4445, 5715, 8001, 13335, 16129, 40005, 48387, 80645, 112903, 145161, 241935, 338709,
  564515, 725805, 1016127, 1693545, 2048383, 5080635, 6145149, 10241915, 14338681, 18435447, 30725745,
  43016043, 71693405, 92177235, 129048129, 215080215, 260144641, 645240645, 780433923, 1300723205, 1821012487,
  2341301769, 3902169615, 5463037461, 9105062435, 11706508845, 16389112383, 27315187305] 17 3)) sevenPart0)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private def sevenPart2 : Certificate :=
  .exponentSplit 3 (.primeSplit (.jump 466753 17 [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 131, 315, 393, 509,
  655, 917, 1179, 1527, 1965, 2545, 2751, 3563, 4581, 4585, 5895, 7635, 8253, 10689, 13755, 17815, 22905,
  32067, 41265, 53445, 66679, 160335, 200037, 333395, 466753, 600111, 1000185, 1400259, 2333765, 3000555,
  4200777, 7001295] [.span ⟨233375, 3, 21003792, 21003885, []⟩, .span ⟨466751, 3, 21003792, 0, []⟩]
  (.exponentSplit 4 (.upper) (.nondeficient))) (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 131, 315, 393,
  655, 917, 1179, 1965, 2751, 4585, 5895, 8253, 13755] 17 3)) (.jump 525 0 [] [] (.exponentSplit 3 (.bulk [1,
  3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 131, 315, 393, 655, 917, 1179, 1965, 2751, 4585, 5895, 8253, 13755,
  17161, 41265, 51483, 85805, 120127, 154449, 257415, 360381, 600635, 772245, 1081143, 1801905] 17 3)
  (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 131, 315, 393, 655, 917, 1179, 1965, 2751,
  4585, 5895, 8253, 13755, 17161, 41265, 51483, 85805, 120127, 154449, 257415, 360381, 600635, 772245,
  1081143, 1801905, 2248091, 5405715, 6744273, 11240455, 15736637, 20232819, 33721365, 47209911, 78683185,
  101164095, 141629733, 236049555] 17 3) (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105,
  131, 315, 393, 655, 917, 1179, 1965, 2751, 4585, 5895, 8253, 13755, 17161, 41265, 51483, 85805, 120127,
  154449, 257415, 360381, 600635, 772245, 1081143, 1801905, 2248091, 5405715, 6744273, 11240455, 15736637,
  20232819, 33721365, 47209911, 78683185, 101164095, 141629733, 236049555, 294499921, 708148665, 883499763,
  1472499605, 2061499447, 2650499289, 4417498815, 6184498341, 10307497235, 13252496445, 18553495023,
  30922491705] 17 3) (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 131, 315, 393, 655,
  917, 1179, 1965, 2751, 4585, 5895, 8253, 13755, 17161, 41265, 51483, 85805, 120127, 154449, 257415, 360381,
  600635, 772245, 1081143, 1801905, 2248091, 5405715, 6744273, 11240455, 15736637, 20232819, 33721365,
  47209911, 78683185, 101164095, 141629733, 236049555, 294499921, 708148665, 883499763, 1472499605,
  2061499447, 2650499289, 4417498815, 6184498341, 10307497235, 13252496445, 18553495023, 30922491705,
  38579489651, 92767475115, 115738468953, 192897448255, 270056427557, 347215406859, 578692344765,
  810169282671, 1350282137785, 1736077034295, 2430507848013, 4050846413355] 17 3) (.exponentSplit 3 (.bulk [1,
  3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 131, 315, 393, 655, 917, 1179, 1965, 2751, 4585, 5895, 8253, 13755,
  17161, 41265, 51483, 85805, 120127, 154449, 257415, 360381, 600635, 772245, 1081143, 1801905, 2248091,
  5405715, 6744273, 11240455, 15736637, 20232819, 33721365, 47209911, 78683185, 101164095, 141629733,
  236049555, 294499921, 708148665, 883499763, 1472499605, 2061499447, 2650499289, 4417498815, 6184498341,
  10307497235, 13252496445, 18553495023, 30922491705, 38579489651, 92767475115, 115738468953, 192897448255,
  270056427557, 347215406859, 578692344765, 810169282671, 1350282137785, 1736077034295, 2430507848013,
  4050846413355, 5053913144281, 12152539240065, 15161739432843, 25269565721405, 35377392009967,
  45485218298529, 75808697164215, 106132176029901, 176886960049835, 227426091492645, 318396528089703,
  530660880149505] 17 3) (.size)))))))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private def sevenPart3 : Certificate :=
  .exponentSplit 3 (.primeSplit (.jump 152379 17 [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 149, 315, 353, 447,
  745, 1043, 1059, 1341, 1765, 2235, 2471, 3129, 3177, 5215, 5295, 6705, 7413, 9387, 12355, 15645, 15885,
  22201, 22239, 37065, 46935, 52597, 66603, 111005, 111195, 155407, 157791, 199809, 262985, 333015, 368179,
  466221, 473373, 777035, 788955, 999045, 1104537, 1398663, 1840895, 2331105, 2366865, 3307949, 3313611,
  5522685, 6993315, 7836953, 9923847, 16539745, 16568055, 23155643, 23510859, 29771541, 39184765, 49619235,
  54858671, 69466929, 70532577, 115778215, 117554295, 148857705, 164576013, 208400787, 274293355, 347334645,
  352662885, 492884401, 493728039, 822880065, 1042003935, 1167705997, 1478653203, 2464422005, 2468640195,
  3450190807, 3503117991, 4435959609, 5838529985, 7393266015, 8173941979, 10350572421, 10509353973,
  17250954035, 17515589955, 22179798045, 24521825937, 31051717263, 40869709895, 51752862105, 52546769865,
  73439775749, 73565477811, 122609129685, 155258586315, 173988193553, 220319327247, 367198878745,
  367827389055, 514078430243, 521964580659, 660957981741, 869940967765, 1101596636235, 1217917354871,
  1542235290729, 1565893741977, 2570392151215, 2609822903295, 3304789908705, 3653752064613, 4626705872187,
  6089586774355, 7711176453645, 7829468709885, 10961256193839, 18268760323065, 23133529360935, 25924240839397,
  54806280969195, 77772722518191, 129621204196985, 181469685875779, 233318167554573, 388863612590955,
  544409057627337, 907348429378895, 1166590837772865, 1633227172882011, 2722045288136685] [.span ⟨76187, 3,
  8166028682033142, 8166135864410055, []⟩, .composite 61, .span ⟨152377, 3, 8166028682033142, 0, []⟩] (.size))
  (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 149, 315, 447, 745, 1043, 1341, 2235, 3129, 5215, 6705,
  9387, 15645, 22201, 46935, 66603, 111005, 155407, 199809, 333015, 466221, 777035, 999045, 1398663, 2331105,
  3307949, 6993315, 9923847, 16539745, 23155643, 29771541, 49619235, 69466929, 115778215, 148857705,
  208400787, 347334645, 492884401, 1042003935, 1478653203, 2464422005, 3450190807, 4435959609, 7393266015,
  10350572421, 17250954035, 22179798045, 31051717263, 51752862105, 73439775749, 155258586315, 220319327247,
  367198878745, 514078430243, 660957981741, 1101596636235, 1542235290729, 2570392151215, 3304789908705,
  4626705872187, 7711176453645] 16 3)) (.exponentSplit 3 (.primeSplit (.jump 152379 17 [1, 3, 5, 7, 9, 15, 21,
  35, 45, 63, 105, 149, 315, 353, 447, 745, 1043, 1059, 1341, 1765, 2235, 2471, 3129, 3177, 5215, 5295, 6705,
  7413, 9387, 12355, 15645, 15885, 22201, 22239, 37065, 46935, 52597, 66603, 111005, 111195, 155407, 157791,
  199809, 262985, 333015, 368179, 466221, 473373, 777035, 788955, 999045, 1104537, 1398663, 1840895, 2331105,
  2366865, 3307949, 3313611, 5522685, 6993315, 7836953, 9923847, 16539745, 16568055, 23155643, 23510859,
  29771541, 39184765, 49619235, 54858671, 69466929, 70532577, 115778215, 117554295, 148857705, 164576013,
  208400787, 274293355, 347334645, 352662885, 492884401, 493728039, 822880065, 1042003935, 1167705997,
  1478653203, 2464422005, 2468640195, 3450190807, 3503117991, 4435959609, 5838529985, 7393266015, 8173941979,
  10350572421, 10509353973, 17250954035, 17515589955, 22179798045, 24521825937, 31051717263, 40869709895,
  51752862105, 52546769865, 73439775749, 73565477811, 122609129685, 155258586315, 173988193553, 220319327247,
  367198878745, 367827389055, 514078430243, 521964580659, 660957981741, 869940967765, 1101596636235,
  1217917354871, 1542235290729, 1565893741977, 2570392151215, 2609822903295, 3304789908705, 3653752064613,
  4626705872187, 6089586774355, 7711176453645, 7829468709885, 10942526586601, 10961256193839, 18268760323065,
  23133529360935, 25924240839397, 32827579759803, 54712632933005, 54806280969195, 76597686106207,
  77772722518191, 98482739279409, 129621204196985, 164137898799015, 181469685875779, 229793058318621,
  233318167554573, 382988430531035, 388863612590955, 492413696397045, 544409057627337, 689379174955863,
  907348429378895, 1148965291593105, 1166590837772865, 1633227172882011, 2722045288136685, 3446895874779315,
  3862711885070153, 8166135864410055, 11588135655210459, 19313559425350765, 27038983195491071,
  34764406965631377, 57940678276052295, 81116949586473213, 135194915977455355, 173822034828156885,
  243350848759419639, 405584747932366065] [.span ⟨76187, 3, 1216738273623159498, 1216754243797098195, []⟩,
  .composite 61, .span ⟨152377, 3, 1216738273623159498, 0, []⟩] (.size)) (.bulk [1, 3, 5, 7, 9, 15, 21, 35,
  45, 63, 105, 149, 315, 447, 745, 1043, 1341, 2235, 3129, 5215, 6705, 9387, 15645, 22201, 46935, 66603,
  111005, 155407, 199809, 333015, 466221, 777035, 999045, 1398663, 2331105, 3307949, 6993315, 9923847,
  16539745, 23155643, 29771541, 49619235, 69466929, 115778215, 148857705, 208400787, 347334645, 492884401,
  1042003935, 1478653203, 2464422005, 3450190807, 4435959609, 7393266015, 10350572421, 17250954035,
  22179798045, 31051717263, 51752862105, 73439775749, 155258586315, 220319327247, 367198878745, 514078430243,
  660957981741, 1101596636235, 1542235290729, 2570392151215, 3304789908705, 4626705872187, 7711176453645,
  10942526586601, 23133529360935, 32827579759803, 54712632933005, 76597686106207, 98482739279409,
  164137898799015, 229793058318621, 382988430531035, 492413696397045, 689379174955863, 1148965291593105] 16
  3)) (.size))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private def sevenPart4 : Certificate :=
  .exponentSplit 3 (.primeSplit (.jump 152331 17 [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 149, 315, 353, 447,
  745, 1043, 1059, 1341, 1765, 2235, 2471, 3129, 3177, 5215, 5295, 6705, 7413, 9387, 12355, 15645, 15885,
  22201, 22239, 37065, 46935, 52597, 66603, 111005, 111195, 155407, 157791, 199809, 262985, 333015, 368179,
  466221, 473373, 777035, 788955, 999045, 1104537, 1398663, 1840895, 2331105, 2366865, 3307949, 3313611,
  5522685, 6993315, 7836953, 9923847, 16539745, 16568055, 23155643, 23510859, 29771541, 39184765, 49619235,
  54858671, 69466929, 70532577, 115778215, 117554295, 148857705, 164576013, 208400787, 274293355, 347334645,
  352662885, 493728039, 822880065, 1042003935, 1167705997, 2468640195, 3503117991, 5838529985, 8173941979,
  10509353973, 17515589955, 24521825937, 40869709895, 52546769865, 73565477811, 122609129685] [.span ⟨76163,
  3, 367822559742, 367827389055, []⟩, .span ⟨152325, 3, 367822559742, 0, [149]⟩, .span ⟨152329, 3,
  367822559742, 0, []⟩] (.exponentSplit 4 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 149, 315, 353, 447,
  745, 1043, 1059, 1341, 1765, 2235, 2471, 3129, 3177, 5215, 5295, 6705, 7413, 9387, 12355, 15645, 15885,
  22201, 22239, 37065, 46935, 52597, 66603, 111005, 111195, 155407, 157791, 199809, 262985, 333015, 368179,
  466221, 473373, 777035, 788955, 999045, 1104537, 1398663, 1840895, 2331105, 2366865, 3307949, 3313611,
  5522685, 6993315, 7836953, 9923847, 16539745, 16568055, 23155643, 23510859, 29771541, 39184765, 49619235,
  54858671, 69466929, 70532577, 115778215, 117554295, 148857705, 164576013, 208400787, 274293355, 347334645,
  352662885, 493728039, 822880065, 1042003935, 1167705997, 2468640195, 3503117991, 5838529985, 8173941979,
  10509353973, 17515589955, 24521825937, 40869709895, 52546769865, 73565477811, 122609129685] 17 3)
  (.nondeficient))) (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 149, 315, 447, 745, 1043, 1341, 2235,
  3129, 5215, 6705, 9387, 15645, 22201, 46935, 66603, 111005, 155407, 199809, 333015, 466221, 777035, 999045,
  1398663, 2331105, 3307949, 6993315, 9923847, 16539745, 23155643, 29771541, 49619235, 69466929, 115778215,
  148857705, 208400787, 347334645] 16 3)) (.exponentSplit 3 (.primeSplit (.jump 152379 17 [1, 3, 5, 7, 9, 15,
  21, 35, 45, 63, 105, 149, 315, 353, 447, 745, 1043, 1059, 1341, 1765, 2235, 2471, 3129, 3177, 5215, 5295,
  6705, 7413, 9387, 12355, 15645, 15885, 22201, 22239, 37065, 46935, 52597, 66603, 111005, 111195, 155407,
  157791, 199809, 262985, 333015, 368179, 466221, 473373, 777035, 788955, 999045, 1104537, 1398663, 1840895,
  2331105, 2366865, 3307949, 3313611, 5522685, 6993315, 7836953, 9923847, 16539745, 16568055, 23155643,
  23510859, 29771541, 39184765, 49619235, 54858671, 69466929, 70532577, 115778215, 117554295, 148857705,
  164576013, 208400787, 274293355, 347334645, 352662885, 492884401, 493728039, 822880065, 1042003935,
  1167705997, 1478653203, 2464422005, 2468640195, 3450190807, 3503117991, 4435959609, 5838529985, 7393266015,
  8173941979, 10350572421, 10509353973, 17250954035, 17515589955, 22179798045, 24521825937, 31051717263,
  40869709895, 51752862105, 52546769865, 73565477811, 122609129685, 155258586315, 173988193553, 367827389055,
  521964580659, 869940967765, 1217917354871, 1565893741977, 2609822903295, 3653752064613, 6089586774355,
  7829468709885, 10961256193839, 18268760323065] [.span ⟨76187, 3, 54805561622898, 54806280969195, []⟩, .span
  ⟨152375, 3, 54805561622898, 0, [149]⟩, .span ⟨152377, 3, 54805561622898, 0, []⟩] (.exponentSplit 4 (.upper)
  (.size))) (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 149, 315, 447, 745, 1043, 1341, 2235, 3129, 5215,
  6705, 9387, 15645, 22201, 46935, 66603, 111005, 155407, 199809, 333015, 466221, 777035, 999045, 1398663,
  2331105, 3307949, 6993315, 9923847, 16539745, 23155643, 29771541, 49619235, 69466929, 115778215, 148857705,
  208400787, 347334645, 492884401, 1042003935, 1478653203, 2464422005, 3450190807, 4435959609, 7393266015,
  10350572421, 17250954035, 22179798045, 31051717263, 51752862105] 16 3)) sevenPart3)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private def sevenPart5 : Certificate :=
  .exponentSplit 3 (.primeSplit (.jump 172359 17 [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 151, 315, 337, 453,
  755, 1011, 1057, 1359, 1685, 2265, 2359, 3033, 3171, 5055, 5285, 6795, 7077, 9513, 11795, 15165, 15855,
  21231, 35385, 47565, 50887, 106155, 152661, 254435, 356209, 457983, 763305, 1068627, 1781045, 2289915,
  3205881, 5343135] [.span ⟨86177, 3, 16029216, 16029405, []⟩, .span ⟨171435, 3, 16029216, 0, [1]⟩, .span
  ⟨172357, 3, 16029216, 0, []⟩] (.exponentSplit 4 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 151, 315,
  337, 453, 755, 1011, 1057, 1359, 1685, 2265, 2359, 3033, 3171, 5055, 5285, 6795, 7077, 9513, 11795, 15165,
  15855, 21231, 35385, 47565, 50887, 106155, 152661, 254435, 356209, 457983, 763305, 1068627, 1781045,
  2289915, 3205881, 5343135] 17 3) (.nondeficient))) (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 151, 315,
  453, 755, 1057, 1359, 2265, 3171, 5285, 6795, 9513, 15855] 16 3)) (.jump 343 0 [] [] (.exponentSplit 3
  (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 151, 315, 453, 755, 1057, 1359, 2265, 3171, 5285, 6795,
  9513, 15855, 22801, 47565, 68403, 114005, 159607, 205209, 342015, 478821, 798035, 1026045, 1436463, 2394105]
  16 3) (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 151, 315, 453, 755, 1057, 1359,
  2265, 3171, 5285, 6795, 9513, 15855, 22801, 47565, 68403, 114005, 159607, 205209, 342015, 478821, 798035,
  1026045, 1436463, 2394105, 3442951, 7182315, 10328853, 17214755, 24100657, 30986559, 51644265, 72301971,
  120503285, 154932795, 216905913, 361509855] 16 3) (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45,
  63, 105, 151, 315, 453, 755, 1057, 1359, 2265, 3171, 5285, 6795, 9513, 15855, 22801, 47565, 68403, 114005,
  159607, 205209, 342015, 478821, 798035, 1026045, 1436463, 2394105, 3442951, 7182315, 10328853, 17214755,
  24100657, 30986559, 51644265, 72301971, 120503285, 154932795, 216905913, 361509855, 519885601, 1084529565,
  1559656803, 2599428005, 3639199207, 4678970409, 7798284015, 10917597621, 18195996035, 23394852045,
  32752792863, 54587988105] 16 3) (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 151, 315,
  453, 755, 1057, 1359, 2265, 3171, 5285, 6795, 9513, 15855, 22801, 47565, 68403, 114005, 159607, 205209,
  342015, 478821, 798035, 1026045, 1436463, 2394105, 3442951, 7182315, 10328853, 17214755, 24100657, 30986559,
  51644265, 72301971, 120503285, 154932795, 216905913, 361509855, 519885601, 1084529565, 1559656803,
  2599428005, 3639199207, 4678970409, 7798284015, 10917597621, 18195996035, 23394852045, 32752792863,
  54587988105, 78502725751, 163763964315, 235508177253, 392513628755, 549519080257, 706524531759,
  1177540886265, 1648557240771, 2747595401285, 3532622658795, 4945671722313, 8242786203855] 16 3)
  (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 151, 315, 453, 755, 1057, 1359, 2265,
  3171, 5285, 6795, 9513, 15855, 22801, 47565, 68403, 114005, 159607, 205209, 342015, 478821, 798035, 1026045,
  1436463, 2394105, 3442951, 7182315, 10328853, 17214755, 24100657, 30986559, 51644265, 72301971, 120503285,
  154932795, 216905913, 361509855, 519885601, 1084529565, 1559656803, 2599428005, 3639199207, 4678970409,
  7798284015, 10917597621, 18195996035, 23394852045, 32752792863, 54587988105, 78502725751, 163763964315,
  235508177253, 392513628755, 549519080257, 706524531759, 1177540886265, 1648557240771, 2747595401285,
  3532622658795, 4945671722313, 8242786203855, 11853911588401, 24728358611565, 35561734765203, 59269557942005,
  82977381118807, 106685204295609, 177808673826015, 248932143356421, 414886905594035, 533426021478045,
  746796430069263, 1244660716782105] 16 3) (.size)))))))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private def sevenPart6 : Certificate :=
  .exponentSplit 3 (.primeSplit (.jump 100527 17 [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 157, 311, 315, 471,
  785, 933, 1099, 1413, 1555, 2177, 2355, 2799, 3297, 4665, 5495, 6531, 7065, 9891, 10885, 13995, 16485,
  19593, 32655, 48827, 49455, 97965, 146481, 244135, 341789, 439443, 732405, 1025367, 1708945, 2197215,
  3076101, 5126835] [.span ⟨50261, 3, 15380196, 15380505, []⟩, .span ⟨100197, 3, 15380196, 0, [1]⟩, .span
  ⟨100525, 3, 15380196, 0, []⟩] (.exponentSplit 4 (.upper) (.nondeficient))) (.bulk [1, 3, 5, 7, 9, 15, 21,
  35, 45, 63, 105, 157, 315, 471, 785, 1099, 1413, 2355, 3297, 5495, 7065, 9891, 16485] 16 3)) (.jump 315 0 []
  [] (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 157, 315, 471, 785, 1099, 1413, 2355,
  3297, 5495, 7065, 9891, 16485, 24649, 49455, 73947, 123245, 172543, 221841, 369735, 517629, 862715, 1109205,
  1552887, 2588145] 16 3) (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 157, 315, 471,
  785, 1099, 1413, 2355, 3297, 5495, 7065, 9891, 16485, 24649, 49455, 73947, 123245, 172543, 221841, 369735,
  517629, 862715, 1109205, 1552887, 2588145, 3869893, 7764435, 11609679, 19349465, 27089251, 34829037,
  58048395, 81267753, 135446255, 174145185, 243803259, 406338765] 16 3) (.exponentSplit 3 (.bulk [1, 3, 5, 7,
  9, 15, 21, 35, 45, 63, 105, 157, 315, 471, 785, 1099, 1413, 2355, 3297, 5495, 7065, 9891, 16485, 24649,
  49455, 73947, 123245, 172543, 221841, 369735, 517629, 862715, 1109205, 1552887, 2588145, 3869893, 7764435,
  11609679, 19349465, 27089251, 34829037, 58048395, 81267753, 135446255, 174145185, 243803259, 406338765,
  607573201, 1219016295, 1822719603, 3037866005, 4253012407, 5468158809, 9113598015, 12759037221, 21265062035,
  27340794045, 38277111663, 63795186105] 16 3) (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63,
  105, 157, 315, 471, 785, 1099, 1413, 2355, 3297, 5495, 7065, 9891, 16485, 24649, 49455, 73947, 123245,
  172543, 221841, 369735, 517629, 862715, 1109205, 1552887, 2588145, 3869893, 7764435, 11609679, 19349465,
  27089251, 34829037, 58048395, 81267753, 135446255, 174145185, 243803259, 406338765, 607573201, 1219016295,
  1822719603, 3037866005, 4253012407, 5468158809, 9113598015, 12759037221, 21265062035, 27340794045,
  38277111663, 63795186105, 95388992557, 191385558315, 286166977671, 476944962785, 667722947899, 858500933013,
  1430834888355, 2003168843697, 3338614739495, 4292504665065, 6009506531091, 10015844218485] 16 3)
  (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 157, 315, 471, 785, 1099, 1413, 2355,
  3297, 5495, 7065, 9891, 16485, 24649, 49455, 73947, 123245, 172543, 221841, 369735, 517629, 862715, 1109205,
  1552887, 2588145, 3869893, 7764435, 11609679, 19349465, 27089251, 34829037, 58048395, 81267753, 135446255,
  174145185, 243803259, 406338765, 607573201, 1219016295, 1822719603, 3037866005, 4253012407, 5468158809,
  9113598015, 12759037221, 21265062035, 27340794045, 38277111663, 63795186105, 95388992557, 191385558315,
  286166977671, 476944962785, 667722947899, 858500933013, 1430834888355, 2003168843697, 3338614739495,
  4292504665065, 6009506531091, 10015844218485, 14976071831449, 30047532655455, 44928215494347,
  74880359157245, 104832502820143, 134784646483041, 224641077471735, 314497508460429, 524162514100715,
  673923232415205, 943492525381287, 1572487542302145] 16 3) (.size)))))))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private def sevenPart7 : Certificate :=
  .exponentSplit 3 (.primeSplit (.jump 118665 17 [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 163, 293, 315, 489,
  815, 879, 1141, 1465, 1467, 2051, 2445, 2637, 3423, 4395, 5705, 6153, 7335, 10255, 10269, 13185, 17115,
  18459, 26569, 30765, 47759, 51345, 79707, 92295, 132845, 143277, 185983, 238795, 239121, 334313, 398535,
  429831, 557949, 716385, 929915, 1002939, 1195605, 1671565, 1673847, 2149155, 2789745, 3008817, 4330747,
  5014695, 7784717, 8369235, 12992241, 15044085, 21653735, 23354151, 30315229, 38923585, 38976723, 54493019,
  64961205, 70062453, 90945687, 116770755, 151576145, 163479057, 194883615, 272465095, 272837061, 350312265,
  454728435, 490437171, 705911761, 817395285, 1268908871, 1364185305, 2117735283, 2452185855, 3529558805,
  3806726613, 4941382327, 6344544355, 6353205849, 8882362097, 10588676415, 11420179839, 14824146981,
  19033633065, 24706911635, 26647086291, 31766029245, 44411810485, 44472440943, 57100899195, 74120734905,
  79941258873, 115063617043, 133235431455, 206832145973, 222362204715, 345190851129, 399706294365,
  575318085215, 620496437919, 805445319301, 1034160729865, 1035572553387, 1447825021811, 1725954255645,
  1861489313757, 2416335957903, 3102482189595, 4027226596505, 4343475065433, 5177862766935, 7239125109055,
  7249007873709, 9307446568785, 12081679789515, 13030425196299, 21717375327165, 33713639793599,
  36245039368545, 65152125981495, 101140919380797, 168568198967995, 235995478555193, 303422758142391,
  505704596903985, 707986435665579, 1179977392775965, 1517113790711955, 2123959306996737, 3539932178327895]
  [.span ⟨59331, 3, 10619617547133816, 10619796534983685, []⟩, .span ⟨118663, 3, 10619617547133816, 0, []⟩]
  (.size)) (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 163, 315, 489, 815, 1141, 1467, 2445, 3423, 5705,
  7335, 10269, 17115, 26569, 51345, 79707, 132845, 185983, 239121, 398535, 557949, 929915, 1195605, 1673847,
  2789745, 4330747, 8369235, 12992241, 21653735, 30315229, 38976723, 64961205, 90945687, 151576145, 194883615,
  272837061, 454728435, 705911761, 1364185305, 2117735283, 3529558805, 4941382327, 6353205849, 10588676415,
  14824146981, 24706911635, 31766029245, 44472440943, 74120734905, 115063617043, 222362204715, 345190851129,
  575318085215, 805445319301, 1035572553387, 1725954255645, 2416335957903, 4027226596505, 5177862766935,
  7249007873709, 12081679789515] 16 3)) (.exponentSplit 3 (.primeSplit (.jump 118665 17 [1, 3, 5, 7, 9, 15,
  21, 35, 45, 63, 105, 163, 293, 315, 489, 815, 879, 1141, 1465, 1467, 2051, 2445, 2637, 3423, 4395, 5705,
  6153, 7335, 10255, 10269, 13185, 17115, 18459, 26569, 30765, 47759, 51345, 79707, 92295, 132845, 143277,
  185983, 238795, 239121, 334313, 398535, 429831, 557949, 716385, 929915, 1002939, 1195605, 1671565, 1673847,
  2149155, 2789745, 3008817, 4330747, 5014695, 7784717, 8369235, 12992241, 15044085, 21653735, 23354151,
  30315229, 38923585, 38976723, 54493019, 64961205, 70062453, 90945687, 116770755, 151576145, 163479057,
  194883615, 272465095, 272837061, 350312265, 454728435, 490437171, 705911761, 817395285, 1268908871,
  1364185305, 2117735283, 2452185855, 3529558805, 3806726613, 4941382327, 6344544355, 6353205849, 8882362097,
  10588676415, 11420179839, 14824146981, 19033633065, 24706911635, 26647086291, 31766029245, 44411810485,
  44472440943, 57100899195, 74120734905, 79941258873, 115063617043, 133235431455, 206832145973, 222362204715,
  345190851129, 399706294365, 575318085215, 620496437919, 805445319301, 1034160729865, 1035572553387,
  1447825021811, 1725954255645, 1861489313757, 2416335957903, 3102482189595, 4027226596505, 4343475065433,
  5177862766935, 7239125109055, 7249007873709, 9307446568785, 12081679789515, 13030425196299, 18755369578009,
  21717375327165, 33713639793599, 36245039368545, 56266108734027, 65152125981495, 93776847890045,
  101140919380797, 131287587046063, 168568198967995, 168798326202081, 235995478555193, 281330543670135,
  303422758142391, 393862761138189, 505704596903985, 656437935230315, 707986435665579, 843991631010405,
  1179977392775965, 1181588283414567, 1517113790711955, 1969313805690945, 2123959306996737, 3539932178327895,
  5495323286356637, 5907941417072835, 10619796534983685, 16485969859069911, 27476616431783185,
  38467263004496459, 49457909577209733, 82429849295349555, 115401789013489377, 192336315022482295,
  247289547886048665, 346205367040468131, 577008945067446885] [.span ⟨59331, 3, 1730997660182995950,
  1731026835202340655, []⟩, .span ⟨118663, 3, 1730997660182995950, 0, []⟩] (.size)) (.bulk [1, 3, 5, 7, 9, 15,
  21, 35, 45, 63, 105, 163, 315, 489, 815, 1141, 1467, 2445, 3423, 5705, 7335, 10269, 17115, 26569, 51345,
  79707, 132845, 185983, 239121, 398535, 557949, 929915, 1195605, 1673847, 2789745, 4330747, 8369235,
  12992241, 21653735, 30315229, 38976723, 64961205, 90945687, 151576145, 194883615, 272837061, 454728435,
  705911761, 1364185305, 2117735283, 3529558805, 4941382327, 6353205849, 10588676415, 14824146981,
  24706911635, 31766029245, 44472440943, 74120734905, 115063617043, 222362204715, 345190851129, 575318085215,
  805445319301, 1035572553387, 1725954255645, 2416335957903, 4027226596505, 5177862766935, 7249007873709,
  12081679789515, 18755369578009, 36245039368545, 56266108734027, 93776847890045, 131287587046063,
  168798326202081, 281330543670135, 393862761138189, 656437935230315, 843991631010405, 1181588283414567,
  1969313805690945] 16 3)) (.size))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private def sevenPart8 : Certificate :=
  .exponentSplit 3 (.primeSplit (.jump 118645 17 [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 163, 293, 315, 489,
  815, 879, 1141, 1465, 1467, 2051, 2445, 2637, 3423, 4395, 5705, 6153, 7335, 10255, 10269, 13185, 17115,
  18459, 26569, 30765, 47759, 51345, 79707, 92295, 132845, 143277, 185983, 238795, 239121, 334313, 398535,
  429831, 557949, 716385, 929915, 1002939, 1195605, 1671565, 1673847, 2149155, 2789745, 3008817, 4330747,
  5014695, 7784717, 8369235, 12992241, 15044085, 21653735, 23354151, 30315229, 38923585, 38976723, 54493019,
  64961205, 70062453, 90945687, 116770755, 151576145, 163479057, 194883615, 272465095, 272837061, 350312265,
  454728435, 490437171, 817395285, 1268908871, 1364185305, 2452185855, 3806726613, 6344544355, 8882362097,
  11420179839, 19033633065, 26647086291, 44411810485, 57100899195, 79941258873, 133235431455] [.span ⟨59321,
  3, 399699556512, 399706294365, []⟩, .span ⟨118643, 3, 399699556512, 0, []⟩] (.exponentSplit 4 (.bulk [1, 3,
  5, 7, 9, 15, 21, 35, 45, 63, 105, 163, 293, 315, 489, 815, 879, 1141, 1465, 1467, 2051, 2445, 2637, 3423,
  4395, 5705, 6153, 7335, 10255, 10269, 13185, 17115, 18459, 26569, 30765, 47759, 51345, 79707, 92295, 132845,
  143277, 185983, 238795, 239121, 334313, 398535, 429831, 557949, 716385, 929915, 1002939, 1195605, 1671565,
  1673847, 2149155, 2789745, 3008817, 4330747, 5014695, 7784717, 8369235, 12992241, 15044085, 21653735,
  23354151, 30315229, 38923585, 38976723, 54493019, 64961205, 70062453, 90945687, 116770755, 151576145,
  163479057, 194883615, 272465095, 272837061, 350312265, 454728435, 490437171, 817395285, 1268908871,
  1364185305, 2452185855, 3806726613, 6344544355, 8882362097, 11420179839, 19033633065, 26647086291,
  44411810485, 57100899195, 79941258873, 133235431455] 17 3) (.nondeficient))) (.bulk [1, 3, 5, 7, 9, 15, 21,
  35, 45, 63, 105, 163, 315, 489, 815, 1141, 1467, 2445, 3423, 5705, 7335, 10269, 17115, 26569, 51345, 79707,
  132845, 185983, 239121, 398535, 557949, 929915, 1195605, 1673847, 2789745, 4330747, 8369235, 12992241,
  21653735, 30315229, 38976723, 64961205, 90945687, 151576145, 194883615, 272837061, 454728435] 16 3))
  (.exponentSplit 3 (.primeSplit (.jump 118665 17 [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 163, 293, 315, 489,
  815, 879, 1141, 1465, 1467, 2051, 2445, 2637, 3423, 4395, 5705, 6153, 7335, 10255, 10269, 13185, 17115,
  18459, 26569, 30765, 47759, 51345, 79707, 92295, 132845, 143277, 185983, 238795, 239121, 334313, 398535,
  429831, 557949, 716385, 929915, 1002939, 1195605, 1671565, 1673847, 2149155, 2789745, 3008817, 4330747,
  5014695, 7784717, 8369235, 12992241, 15044085, 21653735, 23354151, 30315229, 38923585, 38976723, 54493019,
  64961205, 70062453, 90945687, 116770755, 151576145, 163479057, 194883615, 272465095, 272837061, 350312265,
  454728435, 490437171, 705911761, 817395285, 1268908871, 1364185305, 2117735283, 2452185855, 3529558805,
  3806726613, 4941382327, 6344544355, 6353205849, 8882362097, 10588676415, 11420179839, 14824146981,
  19033633065, 24706911635, 26647086291, 31766029245, 44411810485, 44472440943, 57100899195, 74120734905,
  79941258873, 133235431455, 206832145973, 222362204715, 399706294365, 620496437919, 1034160729865,
  1447825021811, 1861489313757, 3102482189595, 4343475065433, 7239125109055, 9307446568785, 13030425196299,
  21717375327165] [.span ⟨59331, 3, 65151027895398, 65152125981495, []⟩, .span ⟨118663, 3, 65151027895398, 0,
  []⟩] (.exponentSplit 4 (.upper) (.size))) (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 163, 315, 489,
  815, 1141, 1467, 2445, 3423, 5705, 7335, 10269, 17115, 26569, 51345, 79707, 132845, 185983, 239121, 398535,
  557949, 929915, 1195605, 1673847, 2789745, 4330747, 8369235, 12992241, 21653735, 30315229, 38976723,
  64961205, 90945687, 151576145, 194883615, 272837061, 454728435, 705911761, 1364185305, 2117735283,
  3529558805, 4941382327, 6353205849, 10588676415, 14824146981, 24706911635, 31766029245, 44472440943,
  74120734905] 16 3)) sevenPart7)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private def sevenPart9 : Certificate :=
  .exponentSplit 3 (.primeSplit (.jump 90701 17 [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 167, 281, 315, 501,
  835, 843, 1169, 1405, 1503, 1967, 2505, 2529, 3507, 4215, 5845, 5901, 7515, 9835, 10521, 12645, 17535,
  17703, 27889, 29505, 46927, 52605, 83667, 88515, 139445, 140781, 195223, 234635, 251001, 328489, 418335,
  422343, 585669, 703905, 976115, 985467, 1255005, 1642445, 1757007, 2111715, 2928345, 2956401, 4657463,
  4927335, 7836809, 8785035, 13972389, 14782005, 23287315, 23510427, 32602241, 39184045, 41917167, 54857663,
  69861945, 70531281, 97806723, 117552135, 163011205, 164572989, 209585835, 274288315, 293420169, 352656405,
  489033615, 493718967, 777796321, 822864945, 1308747103, 1467100845, 2333388963, 2468594835, 3888981605,
  3926241309, 5444574247, 6543735515, 7000166889, 9161229721, 11666944815, 11778723927, 16333722741,
  19631206545, 27222871235, 27483689163, 35000834445, 45806148605, 49001168223, 58893619635, 81668613705,
  82451067489, 129891985607, 137418445815, 218560766201, 245005841115, 389675956821, 412255337445,
  649459928035, 655682298603, 909243899249, 1092803831005, 1169027870463, 1529925363407, 1948379784105,
  1967046895809, 2727731697747, 3278411493015, 4546219496245, 4589776090221, 5845139352315, 7649626817035,
  8183195093241, 9835234479045, 13638658488735, 13769328270663, 22948880451105, 36499647955567,
  40915975466205, 68846641353315, 109498943866701, 182498239777835, 255497535688969, 328496831600103,
  547494719333505, 766492607066907, 1277487678444845, 1642484158000515, 2299477821200721, 3832463035334535]
  [.span ⟨45349, 3, 11497135581886056, 11497389106003605, []⟩, .span ⟨90699, 3, 11497135581886056, 0, []⟩]
  (.size)) (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 167, 315, 501, 835, 1169, 1503, 2505, 3507, 5845,
  7515, 10521, 17535, 27889, 52605, 83667, 139445, 195223, 251001, 418335, 585669, 976115, 1255005, 1757007,
  2928345, 4657463, 8785035, 13972389, 23287315, 32602241, 41917167, 69861945, 97806723, 163011205, 209585835,
  293420169, 489033615, 777796321, 1467100845, 2333388963, 3888981605, 5444574247, 7000166889, 11666944815,
  16333722741, 27222871235, 35000834445, 49001168223, 81668613705, 129891985607, 245005841115, 389675956821,
  649459928035, 909243899249, 1169027870463, 1948379784105, 2727731697747, 4546219496245, 5845139352315,
  8183195093241, 13638658488735] 16 3)) (.exponentSplit 3 (.primeSplit (.jump 90701 17 [1, 3, 5, 7, 9, 15, 21,
  35, 45, 63, 105, 167, 281, 315, 501, 835, 843, 1169, 1405, 1503, 1967, 2505, 2529, 3507, 4215, 5845, 5901,
  7515, 9835, 10521, 12645, 17535, 17703, 27889, 29505, 46927, 52605, 83667, 88515, 139445, 140781, 195223,
  234635, 251001, 328489, 418335, 422343, 585669, 703905, 976115, 985467, 1255005, 1642445, 1757007, 2111715,
  2928345, 2956401, 4657463, 4927335, 7836809, 8785035, 13972389, 14782005, 23287315, 23510427, 32602241,
  39184045, 41917167, 54857663, 69861945, 70531281, 97806723, 117552135, 163011205, 164572989, 209585835,
  274288315, 293420169, 352656405, 489033615, 493718967, 777796321, 822864945, 1308747103, 1467100845,
  2333388963, 2468594835, 3888981605, 3926241309, 5444574247, 6543735515, 7000166889, 9161229721, 11666944815,
  11778723927, 16333722741, 19631206545, 27222871235, 27483689163, 35000834445, 45806148605, 49001168223,
  58893619635, 81668613705, 82451067489, 129891985607, 137418445815, 218560766201, 245005841115, 389675956821,
  412255337445, 649459928035, 655682298603, 909243899249, 1092803831005, 1169027870463, 1529925363407,
  1948379784105, 1967046895809, 2727731697747, 3278411493015, 4546219496245, 4589776090221, 5845139352315,
  7649626817035, 8183195093241, 9835234479045, 13638658488735, 13769328270663, 21691961596369, 22948880451105,
  36499647955567, 40915975466205, 65075884789107, 68846641353315, 108459807981845, 109498943866701,
  151843731174583, 182498239777835, 195227654367321, 255497535688969, 325379423945535, 328496831600103,
  455531193523749, 547494719333505, 759218655872915, 766492607066907, 976138271836605, 1277487678444845,
  1366593580571247, 1642484158000515, 2277655967618745, 2299477821200721, 3832463035334535, 6095441208579689,
  6832967902856235, 11497389106003605, 18286323625739067, 30477206042898445, 42668088460057823,
  54858970877217201, 91431618128695335, 128004265380173469, 213340442300289115, 274294854386086005,
  384012796140520407, 640021326900867345] [.span ⟨45349, 3, 1920021642175147818, 1920063980702602035, []⟩,
  .span ⟨90699, 3, 1920021642175147818, 0, []⟩] (.size)) (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 167,
  315, 501, 835, 1169, 1503, 2505, 3507, 5845, 7515, 10521, 17535, 27889, 52605, 83667, 139445, 195223,
  251001, 418335, 585669, 976115, 1255005, 1757007, 2928345, 4657463, 8785035, 13972389, 23287315, 32602241,
  41917167, 69861945, 97806723, 163011205, 209585835, 293420169, 489033615, 777796321, 1467100845, 2333388963,
  3888981605, 5444574247, 7000166889, 11666944815, 16333722741, 27222871235, 35000834445, 49001168223,
  81668613705, 129891985607, 245005841115, 389675956821, 649459928035, 909243899249, 1169027870463,
  1948379784105, 2727731697747, 4546219496245, 5845139352315, 8183195093241, 13638658488735, 21691961596369,
  40915975466205, 65075884789107, 108459807981845, 151843731174583, 195227654367321, 325379423945535,
  455531193523749, 759218655872915, 976138271836605, 1366593580571247, 2277655967618745] 16 3)) (.size))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private def sevenPart10 : Certificate :=
  .exponentSplit 3 (.primeSplit (.jump 90689 17 [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 167, 281, 315, 501,
  835, 843, 1169, 1405, 1503, 1967, 2505, 2529, 3507, 4215, 5845, 5901, 7515, 9835, 10521, 12645, 17535,
  17703, 27889, 29505, 46927, 52605, 83667, 88515, 139445, 140781, 195223, 234635, 251001, 328489, 418335,
  422343, 585669, 703905, 976115, 985467, 1255005, 1642445, 1757007, 2111715, 2928345, 2956401, 4657463,
  4927335, 7836809, 8785035, 13972389, 14782005, 23287315, 23510427, 32602241, 39184045, 41917167, 54857663,
  69861945, 70531281, 97806723, 117552135, 163011205, 164572989, 209585835, 274288315, 293420169, 352656405,
  489033615, 493718967, 822864945, 1308747103, 1467100845, 2468594835, 3926241309, 6543735515, 9161229721,
  11778723927, 19631206545, 27483689163, 45806148605, 58893619635, 82451067489, 137418445815] [.span ⟨45343,
  3, 412246245912, 412255337445, []⟩, .span ⟨90687, 3, 412246245912, 0, []⟩] (.exponentSplit 4 (.bulk [1, 3,
  5, 7, 9, 15, 21, 35, 45, 63, 105, 167, 281, 315, 501, 835, 843, 1169, 1405, 1503, 1967, 2505, 2529, 3507,
  4215, 5845, 5901, 7515, 9835, 10521, 12645, 17535, 17703, 27889, 29505, 46927, 52605, 83667, 88515, 139445,
  140781, 195223, 234635, 251001, 328489, 418335, 422343, 585669, 703905, 976115, 985467, 1255005, 1642445,
  1757007, 2111715, 2928345, 2956401, 4657463, 4927335, 7836809, 8785035, 13972389, 14782005, 23287315,
  23510427, 32602241, 39184045, 41917167, 54857663, 69861945, 70531281, 97806723, 117552135, 163011205,
  164572989, 209585835, 274288315, 293420169, 352656405, 489033615, 493718967, 822864945, 1308747103,
  1467100845, 2468594835, 3926241309, 6543735515, 9161229721, 11778723927, 19631206545, 27483689163,
  45806148605, 58893619635, 82451067489, 137418445815] 17 3) (.nondeficient))) (.bulk [1, 3, 5, 7, 9, 15, 21,
  35, 45, 63, 105, 167, 315, 501, 835, 1169, 1503, 2505, 3507, 5845, 7515, 10521, 17535, 27889, 52605, 83667,
  139445, 195223, 251001, 418335, 585669, 976115, 1255005, 1757007, 2928345, 4657463, 8785035, 13972389,
  23287315, 32602241, 41917167, 69861945, 97806723, 163011205, 209585835, 293420169, 489033615] 16 3))
  (.exponentSplit 3 (.primeSplit (.jump 90701 17 [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 167, 281, 315, 501,
  835, 843, 1169, 1405, 1503, 1967, 2505, 2529, 3507, 4215, 5845, 5901, 7515, 9835, 10521, 12645, 17535,
  17703, 27889, 29505, 46927, 52605, 83667, 88515, 139445, 140781, 195223, 234635, 251001, 328489, 418335,
  422343, 585669, 703905, 976115, 985467, 1255005, 1642445, 1757007, 2111715, 2928345, 2956401, 4657463,
  4927335, 7836809, 8785035, 13972389, 14782005, 23287315, 23510427, 32602241, 39184045, 41917167, 54857663,
  69861945, 70531281, 97806723, 117552135, 163011205, 164572989, 209585835, 274288315, 293420169, 352656405,
  489033615, 493718967, 777796321, 822864945, 1308747103, 1467100845, 2333388963, 2468594835, 3888981605,
  3926241309, 5444574247, 6543735515, 7000166889, 9161229721, 11666944815, 11778723927, 16333722741,
  19631206545, 27222871235, 27483689163, 35000834445, 45806148605, 49001168223, 58893619635, 81668613705,
  82451067489, 137418445815, 218560766201, 245005841115, 412255337445, 655682298603, 1092803831005,
  1529925363407, 1967046895809, 3278411493015, 4589776090221, 7649626817035, 9835234479045, 13769328270663,
  22948880451105] [.span ⟨45349, 3, 68845123243770, 68846641353315, []⟩, .span ⟨90699, 3, 68845123243770, 0,
  []⟩] (.exponentSplit 4 (.upper) (.size))) (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 167, 315, 501,
  835, 1169, 1503, 2505, 3507, 5845, 7515, 10521, 17535, 27889, 52605, 83667, 139445, 195223, 251001, 418335,
  585669, 976115, 1255005, 1757007, 2928345, 4657463, 8785035, 13972389, 23287315, 32602241, 41917167,
  69861945, 97806723, 163011205, 209585835, 293420169, 489033615, 777796321, 1467100845, 2333388963,
  3888981605, 5444574247, 7000166889, 11666944815, 16333722741, 27222871235, 35000834445, 49001168223,
  81668613705] 16 3)) sevenPart9)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private def sevenPart11 : Certificate :=
  .exponentSplit 3 (.primeSplit (.jump 93675 17 [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 173, 263, 315, 519,
  789, 865, 1211, 1315, 1557, 1841, 2367, 2595, 3633, 3945, 5523, 6055, 7785, 9205, 10899, 11835, 16569,
  18165, 27615, 45499, 54495, 82845, 136497, 227495, 318493, 409491, 682485, 955479, 1592465, 2047455,
  2866437, 4777395] [.span ⟨46835, 3, 14331876, 14332185, []⟩, .span ⟨93367, 3, 14331876, 0, [1]⟩, .span
  ⟨93673, 3, 14331876, 0, []⟩] (.exponentSplit 4 (.upper) (.nondeficient))) (.bulk [1, 3, 5, 7, 9, 15, 21, 35,
  45, 63, 105, 173, 315, 519, 865, 1211, 1557, 2595, 3633, 6055, 7785, 10899, 18165] 16 3)) (.jump 265 0 [] []
  (.exponentSplit 3 (.compositeSkip 5 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 173, 315, 519, 865,
  1211, 1557, 2595, 3633, 6055, 7785, 10899, 18165, 29929, 54495, 89787, 149645, 209503, 269361, 448935,
  628509, 1047515, 1346805, 1885527, 3142545] 16 3)) (.exponentSplit 3 (.compositeSkip 5 (.bulk [1, 3, 5, 7,
  9, 15, 21, 35, 45, 63, 105, 173, 315, 519, 865, 1211, 1557, 2595, 3633, 6055, 7785, 10899, 18165, 29929,
  54495, 89787, 149645, 209503, 269361, 448935, 628509, 1047515, 1346805, 1885527, 3142545, 5177717, 9427635,
  15533151, 25888585, 36244019, 46599453, 77665755, 108732057, 181220095, 232997265, 326196171, 543660285] 16
  3)) (.exponentSplit 3 (.compositeSkip 5 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 173, 315, 519, 865,
  1211, 1557, 2595, 3633, 6055, 7785, 10899, 18165, 29929, 54495, 89787, 149645, 209503, 269361, 448935,
  628509, 1047515, 1346805, 1885527, 3142545, 5177717, 9427635, 15533151, 25888585, 36244019, 46599453,
  77665755, 108732057, 181220095, 232997265, 326196171, 543660285, 895745041, 1630980855, 2687235123,
  4478725205, 6270215287, 8061705369, 13436175615, 18810645861, 31351076435, 40308526845, 56431937583,
  94053229305] 16 3)) (.exponentSplit 3 (.compositeSkip 5 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 173,
  315, 519, 865, 1211, 1557, 2595, 3633, 6055, 7785, 10899, 18165, 29929, 54495, 89787, 149645, 209503,
  269361, 448935, 628509, 1047515, 1346805, 1885527, 3142545, 5177717, 9427635, 15533151, 25888585, 36244019,
  46599453, 77665755, 108732057, 181220095, 232997265, 326196171, 543660285, 895745041, 1630980855,
  2687235123, 4478725205, 6270215287, 8061705369, 13436175615, 18810645861, 31351076435, 40308526845,
  56431937583, 94053229305, 154963892093, 282159687915, 464891676279, 774819460465, 1084747244651,
  1394675028837, 2324458381395, 3254241733953, 5423736223255, 6973375144185, 9762725201859, 16271208669765] 16
  3)) (.exponentSplit 3 (.compositeSkip 5 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 173, 315, 519, 865,
  1211, 1557, 2595, 3633, 6055, 7785, 10899, 18165, 29929, 54495, 89787, 149645, 209503, 269361, 448935,
  628509, 1047515, 1346805, 1885527, 3142545, 5177717, 9427635, 15533151, 25888585, 36244019, 46599453,
  77665755, 108732057, 181220095, 232997265, 326196171, 543660285, 895745041, 1630980855, 2687235123,
  4478725205, 6270215287, 8061705369, 13436175615, 18810645861, 31351076435, 40308526845, 56431937583,
  94053229305, 154963892093, 282159687915, 464891676279, 774819460465, 1084747244651, 1394675028837,
  2324458381395, 3254241733953, 5423736223255, 6973375144185, 9762725201859, 16271208669765, 26808753332089,
  48813626009295, 80426259996267, 134043766660445, 187661273324623, 241278779988801, 402131299981335,
  562983819973869, 938306366623115, 1206393899944005, 1688951459921607, 2814919099869345] 16 3)) (.size)))))))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private def sevenPart12 : Certificate :=
  .primeSplit (.jump 57707 17 [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 193, 229, 315, 579, 687, 965, 1145,
  1351, 1603, 1737, 2061, 2895, 3435, 4053, 4809, 6755, 8015, 8685, 10305, 12159, 14427, 20265, 24045, 37249,
  44197, 60795, 72135, 111747, 132591, 186245, 220985, 260743, 309379, 335241, 397773, 558735, 662955, 782229,
  928137, 1303715, 1546895, 1676205, 1988865, 2346687, 2784411, 3911145, 4640685, 7189057, 8530021, 11733435,
  13922055, 21567171, 25590063, 35945285, 42650105, 50323399, 59710147, 64701513, 76770189, 107835855,
  127950315, 150970197, 179130441, 251616995, 298550735, 323507565, 383850945, 452910591, 537391323,
  754850985, 895652205, 1387488001, 1646294053, 2264552955, 2686956615, 4162464003, 4938882159, 6937440005,
  8231470265, 9712416007, 11524058371, 12487392009, 14816646477, 20812320015, 24694410795, 29137248021,
  34572175113, 48562080035, 57620291855, 62436960045, 74083232385, 87411744063, 103716525339, 145686240105,
  172860875565, 267785184193, 317734752229, 437058720315, 518582626695, 803355552579, 953204256687,
  1338925920965, 1588673761145, 1874496289351, 2224143265603, 2410066657737, 2859612770061, 4016777762895,
  4766021283435, 5623488868053, 6672429796809, 9372481446755, 11120716328015, 12050333288685, 14298063850305,
  16870466604159, 20017289390427, 28117444340265, 33362148984045, 51682540549249, 61322807180197,
  84352333020795, 100086446952135, 155047621647747, 183968421540591, 258412702746245, 306614035900985,
  361777783844743, 429259650261379, 465142864943241, 551905264621773, 775238108238735, 919842107702955,
  1085333351534229, 1287778950784137, 1808888919223715, 2146298251306895, 2325714324716205, 2759526323108865,
  3256000054602687, 3863336852352411, 5426666757671145, 6438894753920685, 11835301785778021,
  16280000273013435, 19316684261762055, 35505905357334063, 59176508928890105, 82847112500446147,
  106517716072002189, 177529526786670315, 248541337501338441, 414235562502230735, 532588580360010945,
  745624012504015323, 1242706687506692205] [.span ⟨28851, 3, 3727990856168702742, 3728120062520076615, []⟩,
  .composite 11, .span ⟨57705, 3, 3727990856168702742, 0, []⟩] (.size)) (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45,
  63, 105, 193, 315, 579, 965, 1351, 1737, 2895, 4053, 6755, 8685, 12159, 20265, 37249, 60795, 111747, 186245,
  260743, 335241, 558735, 782229, 1303715, 1676205, 2346687, 3911145, 7189057, 11733435, 21567171, 35945285,
  50323399, 64701513, 107835855, 150970197, 251616995, 323507565, 452910591, 754850985, 1387488001,
  2264552955, 4162464003, 6937440005, 9712416007, 12487392009, 20812320015, 29137248021, 48562080035,
  62436960045, 87411744063, 145686240105, 267785184193, 437058720315, 803355552579, 1338925920965,
  1874496289351, 2410066657737, 4016777762895, 5623488868053, 9372481446755, 12050333288685, 16870466604159,
  28117444340265, 51682540549249, 84352333020795, 155047621647747, 258412702746245, 361777783844743,
  465142864943241, 775238108238735, 1085333351534229, 1808888919223715, 2325714324716205, 3256000054602687,
  5426666757671145] 16 3)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private def sevenPart13 : Certificate :=
  .exponentSplit 3 (.primeSplit (.jump 57707 17 [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 193, 229, 315, 579,
  687, 965, 1145, 1351, 1603, 1737, 2061, 2895, 3435, 4053, 4809, 6755, 8015, 8685, 10305, 12159, 14427,
  20265, 24045, 37249, 44197, 60795, 72135, 111747, 132591, 186245, 220985, 260743, 309379, 335241, 397773,
  558735, 662955, 782229, 928137, 1303715, 1546895, 1676205, 1988865, 2346687, 2784411, 3911145, 4640685,
  7189057, 8530021, 11733435, 13922055, 21567171, 25590063, 35945285, 42650105, 50323399, 59710147, 64701513,
  76770189, 107835855, 127950315, 150970197, 179130441, 251616995, 298550735, 323507565, 383850945, 452910591,
  537391323, 754850985, 895652205, 1387488001, 1646294053, 2264552955, 2686956615, 4162464003, 4938882159,
  6937440005, 8231470265, 9712416007, 11524058371, 12487392009, 14816646477, 20812320015, 24694410795,
  29137248021, 34572175113, 48562080035, 57620291855, 62436960045, 74083232385, 87411744063, 103716525339,
  145686240105, 172860875565, 317734752229, 437058720315, 518582626695, 953204256687, 1588673761145,
  2224143265603, 2859612770061, 4766021283435, 6672429796809, 11120716328015, 14298063850305, 20017289390427,
  33362148984045] [.span ⟨28851, 3, 100082978231382, 100086446952135, []⟩, .composite 11, .span ⟨57705, 3,
  100082978231382, 0, []⟩] (.exponentSplit 4 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 193, 229, 315,
  579, 687, 965, 1145, 1351, 1603, 1737, 2061, 2895, 3435, 4053, 4809, 6755, 8015, 8685, 10305, 12159, 14427,
  20265, 24045, 37249, 44197, 60795, 72135, 111747, 132591, 186245, 220985, 260743, 309379, 335241, 397773,
  558735, 662955, 782229, 928137, 1303715, 1546895, 1676205, 1988865, 2346687, 2784411, 3911145, 4640685,
  7189057, 8530021, 11733435, 13922055, 21567171, 25590063, 35945285, 42650105, 50323399, 59710147, 64701513,
  76770189, 107835855, 127950315, 150970197, 179130441, 251616995, 298550735, 323507565, 383850945, 452910591,
  537391323, 754850985, 895652205, 1387488001, 1646294053, 2264552955, 2686956615, 4162464003, 4938882159,
  6937440005, 8231470265, 9712416007, 11524058371, 12487392009, 14816646477, 20812320015, 24694410795,
  29137248021, 34572175113, 48562080035, 57620291855, 62436960045, 74083232385, 87411744063, 103716525339,
  145686240105, 172860875565, 317734752229, 437058720315, 518582626695, 953204256687, 1588673761145,
  2224143265603, 2859612770061, 4766021283435, 6672429796809, 11120716328015, 14298063850305, 20017289390427,
  33362148984045] 17 3) (.size))) (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 193, 315, 579, 965, 1351,
  1737, 2895, 4053, 6755, 8685, 12159, 20265, 37249, 60795, 111747, 186245, 260743, 335241, 558735, 782229,
  1303715, 1676205, 2346687, 3911145, 7189057, 11733435, 21567171, 35945285, 50323399, 64701513, 107835855,
  150970197, 251616995, 323507565, 452910591, 754850985, 1387488001, 2264552955, 4162464003, 6937440005,
  9712416007, 12487392009, 20812320015, 29137248021, 48562080035, 62436960045, 87411744063, 145686240105] 16
  3)) (.exponentSplit 3 (.primeSplit (.jump 57707 17 [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 193, 229, 315,
  579, 687, 965, 1145, 1351, 1603, 1737, 2061, 2895, 3435, 4053, 4809, 6755, 8015, 8685, 10305, 12159, 14427,
  20265, 24045, 37249, 44197, 60795, 72135, 111747, 132591, 186245, 220985, 260743, 309379, 335241, 397773,
  558735, 662955, 782229, 928137, 1303715, 1546895, 1676205, 1988865, 2346687, 2784411, 3911145, 4640685,
  7189057, 8530021, 11733435, 13922055, 21567171, 25590063, 35945285, 42650105, 50323399, 59710147, 64701513,
  76770189, 107835855, 127950315, 150970197, 179130441, 251616995, 298550735, 323507565, 383850945, 452910591,
  537391323, 754850985, 895652205, 1387488001, 1646294053, 2264552955, 2686956615, 4162464003, 4938882159,
  6937440005, 8231470265, 9712416007, 11524058371, 12487392009, 14816646477, 20812320015, 24694410795,
  29137248021, 34572175113, 48562080035, 57620291855, 62436960045, 74083232385, 87411744063, 103716525339,
  145686240105, 172860875565, 267785184193, 317734752229, 437058720315, 518582626695, 803355552579,
  953204256687, 1338925920965, 1588673761145, 1874496289351, 2224143265603, 2410066657737, 2859612770061,
  4016777762895, 4766021283435, 5623488868053, 6672429796809, 9372481446755, 11120716328015, 12050333288685,
  14298063850305, 16870466604159, 20017289390427, 28117444340265, 33362148984045, 61322807180197,
  84352333020795, 100086446952135, 183968421540591, 306614035900985, 429259650261379, 551905264621773,
  919842107702955, 1287778950784137, 2146298251306895, 2759526323108865, 3863336852352411, 6438894753920685]
  [.span ⟨28851, 3, 19316014798800822, 19316684261762055, []⟩, .composite 11, .span ⟨57705, 3,
  19316014798800822, 0, []⟩] (.size)) (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 193, 315, 579, 965,
  1351, 1737, 2895, 4053, 6755, 8685, 12159, 20265, 37249, 60795, 111747, 186245, 260743, 335241, 558735,
  782229, 1303715, 1676205, 2346687, 3911145, 7189057, 11733435, 21567171, 35945285, 50323399, 64701513,
  107835855, 150970197, 251616995, 323507565, 452910591, 754850985, 1387488001, 2264552955, 4162464003,
  6937440005, 9712416007, 12487392009, 20812320015, 29137248021, 48562080035, 62436960045, 87411744063,
  145686240105, 267785184193, 437058720315, 803355552579, 1338925920965, 1874496289351, 2410066657737,
  4016777762895, 5623488868053, 9372481446755, 12050333288685, 16870466604159, 28117444340265] 16 3))
  (.exponentSplit 3 sevenPart12 (.size)))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private def sevenPart14 : Certificate :=
  .exponentSplit 3 (.primeSplit (.jump 57249 17 [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 193, 229, 315, 579,
  687, 965, 1145, 1351, 1603, 1737, 2061, 2895, 3435, 4053, 4809, 6755, 8015, 8685, 10305, 12159, 14427,
  20265, 24045, 37249, 44197, 60795, 72135, 111747, 132591, 186245, 220985, 260743, 309379, 335241, 397773,
  558735, 662955, 782229, 928137, 1303715, 1546895, 1676205, 1988865, 2346687, 2784411, 3911145, 4640685,
  8530021, 11733435, 13922055, 25590063, 42650105, 59710147, 76770189, 127950315, 179130441, 298550735,
  383850945, 537391323, 895652205] [.span ⟨28623, 3, 2686862742, 2686956615, []⟩, .span ⟨57247, 3, 2686862742,
  0, []⟩] (.exponentSplit 4 (.upper) (.nondeficient))) (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 193,
  315, 579, 965, 1351, 1737, 2895, 4053, 6755, 8685, 12159, 20265, 37249, 60795, 111747, 186245, 260743,
  335241, 558735, 782229, 1303715, 1676205, 2346687, 3911145] 16 3)) (.exponentSplit 3 (.primeSplit (.jump
  57705 17 [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 193, 229, 315, 579, 687, 965, 1145, 1351, 1603, 1737,
  2061, 2895, 3435, 4053, 4809, 6755, 8015, 8685, 10305, 12159, 14427, 20265, 24045, 37249, 44197, 60795,
  72135, 111747, 132591, 186245, 220985, 260743, 309379, 335241, 397773, 558735, 662955, 782229, 928137,
  1303715, 1546895, 1676205, 1988865, 2346687, 2784411, 3911145, 4640685, 7189057, 8530021, 11733435,
  13922055, 21567171, 25590063, 35945285, 42650105, 50323399, 59710147, 64701513, 76770189, 107835855,
  127950315, 150970197, 179130441, 251616995, 298550735, 323507565, 383850945, 452910591, 537391323,
  754850985, 895652205, 1646294053, 2264552955, 2686956615, 4938882159, 8231470265, 11524058371, 14816646477,
  24694410795, 34572175113, 57620291855, 74083232385, 103716525339, 172860875565] [.span ⟨28851, 3,
  518564653302, 518582626695, []⟩, .span ⟨57703, 3, 518564653302, 0, []⟩] (.exponentSplit 4 (.bulk [1, 3, 5,
  7, 9, 15, 21, 35, 45, 63, 105, 193, 229, 315, 579, 687, 965, 1145, 1351, 1603, 1737, 2061, 2895, 3435, 4053,
  4809, 6755, 8015, 8685, 10305, 12159, 14427, 20265, 24045, 37249, 44197, 60795, 72135, 111747, 132591,
  186245, 220985, 260743, 309379, 335241, 397773, 558735, 662955, 782229, 928137, 1303715, 1546895, 1676205,
  1988865, 2346687, 2784411, 3911145, 4640685, 7189057, 8530021, 11733435, 13922055, 21567171, 25590063,
  35945285, 42650105, 50323399, 59710147, 64701513, 76770189, 107835855, 127950315, 150970197, 179130441,
  251616995, 298550735, 323507565, 383850945, 452910591, 537391323, 754850985, 895652205, 1646294053,
  2264552955, 2686956615, 4938882159, 8231470265, 11524058371, 14816646477, 24694410795, 34572175113,
  57620291855, 74083232385, 103716525339, 172860875565] 17 3) (.nondeficient))) (.bulk [1, 3, 5, 7, 9, 15, 21,
  35, 45, 63, 105, 193, 315, 579, 965, 1351, 1737, 2895, 4053, 6755, 8685, 12159, 20265, 37249, 60795, 111747,
  186245, 260743, 335241, 558735, 782229, 1303715, 1676205, 2346687, 3911145, 7189057, 11733435, 21567171,
  35945285, 50323399, 64701513, 107835855, 150970197, 251616995, 323507565, 452910591, 754850985] 16 3))
  sevenPart13)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private def sevenPart15 : Certificate :=
  .primeSplit (.jump 163905 17 [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 197, 223, 315, 591, 669, 985, 1115,
  1379, 1561, 1773, 2007, 2955, 3345, 4137, 4683, 6895, 7805, 8865, 10035, 12411, 14049, 20685, 23415, 38809,
  43931, 62055, 70245, 116427, 131793, 194045, 219655, 271663, 307517, 349281, 395379, 582135, 658965, 814989,
  922551, 1358315, 1537585, 1746405, 1976895, 2444967, 2767653, 4074945, 4612755, 7645373, 8654407, 12224835,
  13838265, 22936119, 25963221, 38226865, 43272035, 53517611, 60580849, 68808357, 77889663, 114680595,
  129816105, 160552833, 181742547, 267588055, 302904245, 344041785, 389448315, 481658499, 545227641,
  802764165, 908712735, 1506138481, 1704918179, 2408292495, 2726138205, 4518415443, 5114754537, 7530692405,
  8524590895, 10542969367, 11934427253, 13555246329, 15344263611, 22592077215, 25573772685, 31628908101,
  35803281759, 52714846835, 59672136265, 67776231645, 76721318055, 94886724303, 107409845277, 158144540505,
  179016408795, 296709280757, 335868881263, 474433621515, 537049226385, 890127842271, 1007606643789,
  1483546403785, 1679344406315, 2076964965299, 2351082168841, 2670383526813, 3022819931367, 4450639211355,
  5038033218945, 6230894895897, 7053246506523, 10384824826495, 11755410844205, 13351917634065, 15114099656835,
  18692684687691, 21159739519569, 31154474479485, 35266232532615, 58451728309129, 66166169608811,
  93463423438455, 105798697597845, 175355184927387, 198498508826433, 292258641545645, 330830848044055,
  409162098163903, 463163187261677, 526065554782161, 595495526479299, 876775924636935, 992492544132165,
  1227486294491709, 1389489561785031, 2045810490819515, 2315815936308385, 2630327773910805, 2977477632396495,
  3682458883475127, 4168468685355093, 6137431472458545, 6947447808925155, 13034735412935767,
  18412294417375635, 20842343426775465, 39104206238807301, 65173677064678835, 91243147890550369,
  117312618716421903, 195521031194036505, 273729443671651107, 456215739452751845, 586563093582109515,
  821188331014953321, 1368647218358255535] [.span ⟨81951, 3, 4105891553593358064, 4105941655074766605, []⟩,
  .span ⟨163903, 3, 4105891553593358064, 0, []⟩] (.size)) (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 197,
  315, 591, 985, 1379, 1773, 2955, 4137, 6895, 8865, 12411, 20685, 38809, 62055, 116427, 194045, 271663,
  349281, 582135, 814989, 1358315, 1746405, 2444967, 4074945, 7645373, 12224835, 22936119, 38226865, 53517611,
  68808357, 114680595, 160552833, 267588055, 344041785, 481658499, 802764165, 1506138481, 2408292495,
  4518415443, 7530692405, 10542969367, 13555246329, 22592077215, 31628908101, 52714846835, 67776231645,
  94886724303, 158144540505, 296709280757, 474433621515, 890127842271, 1483546403785, 2076964965299,
  2670383526813, 4450639211355, 6230894895897, 10384824826495, 13351917634065, 18692684687691, 31154474479485,
  58451728309129, 93463423438455, 175355184927387, 292258641545645, 409162098163903, 526065554782161,
  876775924636935, 1227486294491709, 2045810490819515, 2630327773910805, 3682458883475127, 6137431472458545]
  16 3)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private def sevenPart16 : Certificate :=
  .exponentSplit 3 (.primeSplit (.jump 163905 17 [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 197, 223, 315, 591,
  669, 985, 1115, 1379, 1561, 1773, 2007, 2955, 3345, 4137, 4683, 6895, 7805, 8865, 10035, 12411, 14049,
  20685, 23415, 38809, 43931, 62055, 70245, 116427, 131793, 194045, 219655, 271663, 307517, 349281, 395379,
  582135, 658965, 814989, 922551, 1358315, 1537585, 1746405, 1976895, 2444967, 2767653, 4074945, 4612755,
  7645373, 8654407, 12224835, 13838265, 22936119, 25963221, 38226865, 43272035, 53517611, 60580849, 68808357,
  77889663, 114680595, 129816105, 160552833, 181742547, 267588055, 302904245, 344041785, 389448315, 481658499,
  545227641, 802764165, 908712735, 1506138481, 1704918179, 2408292495, 2726138205, 4518415443, 5114754537,
  7530692405, 8524590895, 10542969367, 11934427253, 13555246329, 15344263611, 22592077215, 25573772685,
  31628908101, 35803281759, 52714846835, 59672136265, 67776231645, 76721318055, 94886724303, 107409845277,
  158144540505, 179016408795, 335868881263, 474433621515, 537049226385, 1007606643789, 1679344406315,
  2351082168841, 3022819931367, 5038033218945, 7053246506523, 11755410844205, 15114099656835, 21159739519569,
  35266232532615] [.span ⟨81951, 3, 105797406621288, 105798697597845, []⟩, .span ⟨163903, 3, 105797406621288,
  0, []⟩] (.exponentSplit 4 (.upper) (.size))) (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 197, 315, 591,
  985, 1379, 1773, 2955, 4137, 6895, 8865, 12411, 20685, 38809, 62055, 116427, 194045, 271663, 349281, 582135,
  814989, 1358315, 1746405, 2444967, 4074945, 7645373, 12224835, 22936119, 38226865, 53517611, 68808357,
  114680595, 160552833, 267588055, 344041785, 481658499, 802764165, 1506138481, 2408292495, 4518415443,
  7530692405, 10542969367, 13555246329, 22592077215, 31628908101, 52714846835, 67776231645, 94886724303,
  158144540505] 16 3)) (.exponentSplit 3 (.primeSplit (.jump 163905 17 [1, 3, 5, 7, 9, 15, 21, 35, 45, 63,
  105, 197, 223, 315, 591, 669, 985, 1115, 1379, 1561, 1773, 2007, 2955, 3345, 4137, 4683, 6895, 7805, 8865,
  10035, 12411, 14049, 20685, 23415, 38809, 43931, 62055, 70245, 116427, 131793, 194045, 219655, 271663,
  307517, 349281, 395379, 582135, 658965, 814989, 922551, 1358315, 1537585, 1746405, 1976895, 2444967,
  2767653, 4074945, 4612755, 7645373, 8654407, 12224835, 13838265, 22936119, 25963221, 38226865, 43272035,
  53517611, 60580849, 68808357, 77889663, 114680595, 129816105, 160552833, 181742547, 267588055, 302904245,
  344041785, 389448315, 481658499, 545227641, 802764165, 908712735, 1506138481, 1704918179, 2408292495,
  2726138205, 4518415443, 5114754537, 7530692405, 8524590895, 10542969367, 11934427253, 13555246329,
  15344263611, 22592077215, 25573772685, 31628908101, 35803281759, 52714846835, 59672136265, 67776231645,
  76721318055, 94886724303, 107409845277, 158144540505, 179016408795, 296709280757, 335868881263,
  474433621515, 537049226385, 890127842271, 1007606643789, 1483546403785, 1679344406315, 2076964965299,
  2351082168841, 2670383526813, 3022819931367, 4450639211355, 5038033218945, 6230894895897, 7053246506523,
  10384824826495, 11755410844205, 13351917634065, 15114099656835, 18692684687691, 21159739519569,
  31154474479485, 35266232532615, 66166169608811, 93463423438455, 105798697597845, 198498508826433,
  330830848044055, 463163187261677, 595495526479299, 992492544132165, 1389489561785031, 2315815936308385,
  2977477632396495, 4168468685355093, 6947447808925155] [.span ⟨81951, 3, 20842089104534100,
  20842343426775465, []⟩, .span ⟨163903, 3, 20842089104534100, 0, []⟩] (.size)) (.bulk [1, 3, 5, 7, 9, 15, 21,
  35, 45, 63, 105, 197, 315, 591, 985, 1379, 1773, 2955, 4137, 6895, 8865, 12411, 20685, 38809, 62055, 116427,
  194045, 271663, 349281, 582135, 814989, 1358315, 1746405, 2444967, 4074945, 7645373, 12224835, 22936119,
  38226865, 53517611, 68808357, 114680595, 160552833, 267588055, 344041785, 481658499, 802764165, 1506138481,
  2408292495, 4518415443, 7530692405, 10542969367, 13555246329, 22592077215, 31628908101, 52714846835,
  67776231645, 94886724303, 158144540505, 296709280757, 474433621515, 890127842271, 1483546403785,
  2076964965299, 2670383526813, 4450639211355, 6230894895897, 10384824826495, 13351917634065, 18692684687691,
  31154474479485] 16 3)) (.exponentSplit 3 sevenPart15 (.size)))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private def sevenPart17 : Certificate :=
  .exponentSplit 3 (.primeSplit (.jump 160465 17 [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 197, 223, 315, 591,
  669, 985, 1115, 1379, 1561, 1773, 2007, 2955, 3345, 4137, 4683, 6895, 7805, 8865, 10035, 12411, 14049,
  20685, 23415, 38809, 43931, 62055, 70245, 116427, 131793, 194045, 219655, 271663, 307517, 349281, 395379,
  582135, 658965, 814989, 922551, 1358315, 1537585, 1746405, 1976895, 2444967, 2767653, 4074945, 4612755,
  8654407, 12224835, 13838265, 25963221, 43272035, 60580849, 77889663, 129816105, 181742547, 302904245,
  389448315, 545227641, 908712735] [.span ⟨80231, 3, 2726104224, 2726138205, []⟩, .span ⟨160463, 3,
  2726104224, 0, []⟩] (.exponentSplit 4 (.upper) (.nondeficient))) (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63,
  105, 197, 315, 591, 985, 1379, 1773, 2955, 4137, 6895, 8865, 12411, 20685, 38809, 62055, 116427, 194045,
  271663, 349281, 582135, 814989, 1358315, 1746405, 2444967, 4074945] 16 3)) (.exponentSplit 3 (.primeSplit
  (.jump 163887 17 [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 197, 223, 315, 591, 669, 985, 1115, 1379, 1561,
  1773, 2007, 2955, 3345, 4137, 4683, 6895, 7805, 8865, 10035, 12411, 14049, 20685, 23415, 38809, 43931,
  62055, 70245, 116427, 131793, 194045, 219655, 271663, 307517, 349281, 395379, 582135, 658965, 814989,
  922551, 1358315, 1537585, 1746405, 1976895, 2444967, 2767653, 4074945, 4612755, 7645373, 8654407, 12224835,
  13838265, 22936119, 25963221, 38226865, 43272035, 53517611, 60580849, 68808357, 77889663, 114680595,
  129816105, 160552833, 181742547, 267588055, 302904245, 344041785, 389448315, 481658499, 545227641,
  802764165, 908712735, 1704918179, 2408292495, 2726138205, 5114754537, 8524590895, 11934427253, 15344263611,
  25573772685, 35803281759, 59672136265, 76721318055, 107409845277, 179016408795] [.span ⟨81941, 3,
  537042672492, 537049226385, []⟩, .span ⟨163881, 3, 537042672492, 0, [197]⟩, .span ⟨163885, 3, 537042672492,
  0, []⟩] (.exponentSplit 4 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 197, 223, 315, 591, 669, 985,
  1115, 1379, 1561, 1773, 2007, 2955, 3345, 4137, 4683, 6895, 7805, 8865, 10035, 12411, 14049, 20685, 23415,
  38809, 43931, 62055, 70245, 116427, 131793, 194045, 219655, 271663, 307517, 349281, 395379, 582135, 658965,
  814989, 922551, 1358315, 1537585, 1746405, 1976895, 2444967, 2767653, 4074945, 4612755, 7645373, 8654407,
  12224835, 13838265, 22936119, 25963221, 38226865, 43272035, 53517611, 60580849, 68808357, 77889663,
  114680595, 129816105, 160552833, 181742547, 267588055, 302904245, 344041785, 389448315, 481658499,
  545227641, 802764165, 908712735, 1704918179, 2408292495, 2726138205, 5114754537, 8524590895, 11934427253,
  15344263611, 25573772685, 35803281759, 59672136265, 76721318055, 107409845277, 179016408795] 17 3)
  (.nondeficient))) (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 197, 315, 591, 985, 1379, 1773, 2955,
  4137, 6895, 8865, 12411, 20685, 38809, 62055, 116427, 194045, 271663, 349281, 582135, 814989, 1358315,
  1746405, 2444967, 4074945, 7645373, 12224835, 22936119, 38226865, 53517611, 68808357, 114680595, 160552833,
  267588055, 344041785, 481658499, 802764165] 16 3)) sevenPart16)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private def sevenPart18 : Certificate :=
  .exponentSplit 3 (.compositeSkip 3 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 199, 315, 597, 995, 1393,
  1791, 2985, 4179, 6965, 8955, 12537, 20895] 16 3)) (.jump 221 0 [] [] (.exponentSplit 3 (.compositeSkip 13
  (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 199, 315, 597, 995, 1393, 1791, 2985, 4179, 6965, 8955,
  12537, 20895, 39601, 62685, 118803, 198005, 277207, 356409, 594015, 831621, 1386035, 1782045, 2494863,
  4158105] 16 3)) (.exponentSplit 3 (.compositeSkip 13 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 199,
  315, 597, 995, 1393, 1791, 2985, 4179, 6965, 8955, 12537, 20895, 39601, 62685, 118803, 198005, 277207,
  356409, 594015, 831621, 1386035, 1782045, 2494863, 4158105, 7880599, 12474315, 23641797, 39402995, 55164193,
  70925391, 118208985, 165492579, 275820965, 354626955, 496477737, 827462895] 16 3)) (.exponentSplit 3
  (.compositeSkip 13 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 199, 315, 597, 995, 1393, 1791, 2985,
  4179, 6965, 8955, 12537, 20895, 39601, 62685, 118803, 198005, 277207, 356409, 594015, 831621, 1386035,
  1782045, 2494863, 4158105, 7880599, 12474315, 23641797, 39402995, 55164193, 70925391, 118208985, 165492579,
  275820965, 354626955, 496477737, 827462895, 1568239201, 2482388685, 4704717603, 7841196005, 10977674407,
  14114152809, 23523588015, 32933023221, 54888372035, 70570764045, 98799069663, 164665116105] 16 3))
  (.exponentSplit 3 (.compositeSkip 13 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 199, 315, 597, 995,
  1393, 1791, 2985, 4179, 6965, 8955, 12537, 20895, 39601, 62685, 118803, 198005, 277207, 356409, 594015,
  831621, 1386035, 1782045, 2494863, 4158105, 7880599, 12474315, 23641797, 39402995, 55164193, 70925391,
  118208985, 165492579, 275820965, 354626955, 496477737, 827462895, 1568239201, 2482388685, 4704717603,
  7841196005, 10977674407, 14114152809, 23523588015, 32933023221, 54888372035, 70570764045, 98799069663,
  164665116105, 312079600999, 493995348315, 936238802997, 1560398004995, 2184557206993, 2808716408991,
  4681194014985, 6553671620979, 10922786034965, 14043582044955, 19661014862937, 32768358104895] 16 3))
  (.exponentSplit 3 (.compositeSkip 13 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 199, 315, 597, 995,
  1393, 1791, 2985, 4179, 6965, 8955, 12537, 20895, 39601, 62685, 118803, 198005, 277207, 356409, 594015,
  831621, 1386035, 1782045, 2494863, 4158105, 7880599, 12474315, 23641797, 39402995, 55164193, 70925391,
  118208985, 165492579, 275820965, 354626955, 496477737, 827462895, 1568239201, 2482388685, 4704717603,
  7841196005, 10977674407, 14114152809, 23523588015, 32933023221, 54888372035, 70570764045, 98799069663,
  164665116105, 312079600999, 493995348315, 936238802997, 1560398004995, 2184557206993, 2808716408991,
  4681194014985, 6553671620979, 10922786034965, 14043582044955, 19661014862937, 32768358104895,
  62103840598801, 98305074314685, 186311521796403, 310519202994005, 434726884191607, 558934565389209,
  931557608982015, 1304180652574821, 2173634420958035, 2794672826946045, 3912541957724463, 6520903262874105]
  16 3)) (.size)))))))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private def sevenPart19 : Certificate :=
  .exponentSplit 3 (.primeSplit (.jump 317 16 [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 311, 313, 315, 933,
  939, 1555, 1565, 2177, 2191, 2799, 2817, 4665, 4695, 6531, 6573, 10885, 10955, 13995, 14085, 19593, 19719,
  32655, 32865, 96721, 97343, 97965, 98595, 290163, 292029, 483605, 486715, 677047, 681401, 870489, 876087,
  1450815, 1460145, 2031141, 2044203, 3385235, 3407005, 4352445, 4380435, 6093423, 6132609, 10155705,
  10221015, 30080231, 30273673, 30467115, 30663045, 90240693, 90821019, 150401155, 151368365, 210561617,
  211915711, 270722079, 272463057, 451203465, 454105095, 631684851, 635747133, 1052808085, 1059578555,
  1353610395, 1362315285, 1895054553, 1907241399, 3158424255, 3178735665, 9354951841, 9415112303, 9475272765,
  9536206995, 28064855523, 28245336909, 46774759205, 47075561515, 65484662887, 65905786121, 84194566569,
  84736010727, 140324277615, 141226684545, 196453988661, 197717358363, 327423314435, 329528930605,
  420972832845, 423680053635, 589361965983, 593152075089, 982269943305, 988586791815, 2928099926233,
  2946809829915, 2965760375445, 8784299778699, 14640499631165, 20496699483631, 26352899336097, 43921498893495,
  61490098450893, 102483497418155, 131764496680485, 184470295352679, 307450492254465] [.span ⟨315, 311,
  916533179553574, 0, []⟩] (.primeSplit (.exponentSplit 4 (.exponentSplit 5 (.upper) (.decrement 3))
  (.decrement 3)) (.upper))) (.upper)) (.exponentSplit 3 (.primeSplit (.jump 317 16 [1, 3, 5, 7, 9, 15, 21,
  35, 45, 63, 105, 311, 313, 315, 933, 939, 1555, 1565, 2177, 2191, 2799, 2817, 4665, 4695, 6531, 6573, 10885,
  10955, 13995, 14085, 19593, 19719, 32655, 32865, 96721, 97343, 97965, 98595, 290163, 292029, 483605, 486715,
  677047, 681401, 870489, 876087, 1450815, 1460145, 2031141, 2044203, 3385235, 3407005, 4352445, 4380435,
  6093423, 6132609, 10155705, 10221015, 30080231, 30273673, 30467115, 30663045, 90240693, 90821019, 150401155,
  151368365, 210561617, 211915711, 270722079, 272463057, 451203465, 454105095, 631684851, 635747133,
  1052808085, 1059578555, 1353610395, 1362315285, 1895054553, 1907241399, 3158424255, 3178735665, 9354951841,
  9415112303, 9475272765, 9536206995, 28064855523, 28245336909, 46774759205, 47075561515, 65484662887,
  65905786121, 84194566569, 84736010727, 140324277615, 141226684545, 196453988661, 197717358363, 327423314435,
  329528930605, 420972832845, 423680053635, 589361965983, 593152075089, 982269943305, 988586791815,
  2909390022551, 2928099926233, 2946809829915, 2965760375445, 8728170067653, 8784299778699, 14546950112755,
  14640499631165, 20365730157857, 20496699483631, 26184510202959, 26352899336097, 43640850338265,
  43921498893495, 61097190473571, 61490098450893, 101828650789285, 102483497418155, 130922551014795,
  131764496680485, 183291571420713, 184470295352679, 305485952367855, 307450492254465, 910639077058463,
  916457857103565, 922351476763395, 2731917231175389, 4553195385292315, 6374473539409241, 8195751693526167,
  13659586155876945, 19123420618227723, 31872367697046205, 40978758467630835, 57370261854683169,
  95617103091138615] [.span ⟨315, 311, 285041818841453860, 0, []⟩] (.primeSplit (.exponentSplit 4
  (.exponentSplit 5 (.upper) (.size)) (.size)) (.upper))) (.upper)) (.size))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private def sevenPart20 : Certificate :=
  .primeSplit (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 307, 315, 921, 1535, 2149,
  2763, 4605, 6447, 10745, 13815, 19341, 32235] 15 3) (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45,
  63, 105, 307, 315, 921, 1535, 2149, 2763, 4605, 6447, 10745, 13815, 19341, 32235, 94249, 96705, 282747,
  471245, 659743, 848241, 1413735, 1979229, 3298715, 4241205, 5937687, 9896145] 15 3) (.exponentSplit 3 (.bulk
  [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 307, 315, 921, 1535, 2149, 2763, 4605, 6447, 10745, 13815, 19341,
  32235, 94249, 96705, 282747, 471245, 659743, 848241, 1413735, 1979229, 3298715, 4241205, 5937687, 9896145,
  28934443, 29688435, 86803329, 144672215, 202541101, 260409987, 434016645, 607623303, 1012705505, 1302049935,
  1822869909, 3038116515] 15 3) (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 307, 315,
  921, 1535, 2149, 2763, 4605, 6447, 10745, 13815, 19341, 32235, 94249, 96705, 282747, 471245, 659743, 848241,
  1413735, 1979229, 3298715, 4241205, 5937687, 9896145, 28934443, 29688435, 86803329, 144672215, 202541101,
  260409987, 434016645, 607623303, 1012705505, 1302049935, 1822869909, 3038116515, 8882874001, 9114349545,
  26648622003, 44414370005, 62180118007, 79945866009, 133243110015, 186540354021, 310900590035, 399729330045,
  559621062063, 932701770105] 15 3) (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 307,
  315, 921, 1535, 2149, 2763, 4605, 6447, 10745, 13815, 19341, 32235, 94249, 96705, 282747, 471245, 659743,
  848241, 1413735, 1979229, 3298715, 4241205, 5937687, 9896145, 28934443, 29688435, 86803329, 144672215,
  202541101, 260409987, 434016645, 607623303, 1012705505, 1302049935, 1822869909, 3038116515, 8882874001,
  9114349545, 26648622003, 44414370005, 62180118007, 79945866009, 133243110015, 186540354021, 310900590035,
  399729330045, 559621062063, 932701770105, 2727042318307, 2798105310315, 8181126954921, 13635211591535,
  19089296228149, 24543380864763, 40905634774605, 57267888684447, 95446481140745, 122716904323815,
  171803666053341, 286339443422235] 15 3) (.size)))))) (.compositeSkip 3 (.primeSplit (.exponentSplit 3
  (.primeSplit (.jump 317 16 [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 311, 313, 315, 933, 939, 1555, 1565,
  2177, 2191, 2799, 2817, 4665, 4695, 6531, 6573, 10885, 10955, 13995, 14085, 19593, 19719, 32655, 32865,
  97343, 97965, 98595, 292029, 486715, 681401, 876087, 1460145, 2044203, 3407005, 4380435, 6132609, 10221015]
  [.span ⟨315, 311, 30468676, 0, []⟩] (.primeSplit (.exponentSplit 4 (.upper) (.exponentSplit 5 (.upper)
  (.witness [5, 7, 9, 15, 35, 45, 63, 1585, 11095, 100489, 152341795, 471795855]))) (.upper))) (.upper))
  (.exponentSplit 3 (.primeSplit (.jump 317 16 [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 311, 313, 315, 933,
  939, 1555, 1565, 2177, 2191, 2799, 2817, 4665, 4695, 6531, 6573, 10885, 10955, 13995, 14085, 19593, 19719,
  32655, 32865, 96721, 97343, 97965, 98595, 290163, 292029, 483605, 486715, 677047, 681401, 870489, 876087,
  1450815, 1460145, 2031141, 2044203, 3385235, 3407005, 4352445, 4380435, 6093423, 6132609, 10155705,
  10221015, 30273673, 30467115, 30663045, 90821019, 151368365, 211915711, 272463057, 454105095, 635747133,
  1059578555, 1362315285, 1907241399, 3178735665] [.span ⟨315, 311, 9476050582, 0, []⟩] (.primeSplit
  (.exponentSplit 4 (.exponentSplit 5 (.upper) (.witness [1, 3, 15, 63, 317, 32865, 33285, 100489, 904401,
  10418205, 10551345, 31654035, 157265285, 660514197])) (.witness [7, 21, 63, 951, 14265, 694547, 6250923,
  31254615, 217393211, 1086966055])) (.upper))) (.upper)) (.exponentSplit 3 (.primeSplit (.jump 317 16 [1, 3,
  5, 7, 9, 15, 21, 35, 45, 63, 105, 311, 313, 315, 933, 939, 1555, 1565, 2177, 2191, 2799, 2817, 4665, 4695,
  6531, 6573, 10885, 10955, 13995, 14085, 19593, 19719, 32655, 32865, 96721, 97343, 97965, 98595, 290163,
  292029, 483605, 486715, 677047, 681401, 870489, 876087, 1450815, 1460145, 2031141, 2044203, 3385235,
  3407005, 4352445, 4380435, 6093423, 6132609, 10155705, 10221015, 30080231, 30273673, 30467115, 30663045,
  90240693, 90821019, 150401155, 151368365, 210561617, 211915711, 270722079, 272463057, 451203465, 454105095,
  631684851, 635747133, 1052808085, 1059578555, 1353610395, 1362315285, 1895054553, 1907241399, 3158424255,
  3178735665, 9415112303, 9475272765, 9536206995, 28245336909, 47075561515, 65905786121, 84736010727,
  141226684545, 197717358363, 329528930605, 423680053635, 593152075089, 988586791815] [.span ⟨315, 311,
  2947052023348, 0, []⟩] (.primeSplit (.exponentSplit 4 (.exponentSplit 5 (.upper) (.decrement 3)) (.decrement
  3)) (.upper))) (.upper)) sevenPart19))) (.upper)))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private def sevenPart21 : Certificate :=
  .primeSplit (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 283, 315, 849, 1415, 1981,
  2547, 4245, 5943, 9905, 12735, 17829, 29715] 15 3) (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45,
  63, 105, 283, 315, 849, 1415, 1981, 2547, 4245, 5943, 9905, 12735, 17829, 29715, 80089, 89145, 240267,
  400445, 560623, 720801, 1201335, 1681869, 2803115, 3604005, 5045607, 8409345] 15 3) (.exponentSplit 3 (.bulk
  [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 283, 315, 849, 1415, 1981, 2547, 4245, 5943, 9905, 12735, 17829,
  29715, 80089, 89145, 240267, 400445, 560623, 720801, 1201335, 1681869, 2803115, 3604005, 5045607, 8409345,
  22665187, 25228035, 67995561, 113325935, 158656309, 203986683, 339977805, 475968927, 793281545, 1019933415,
  1427906781, 2379844635] 15 3) (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 283, 315,
  849, 1415, 1981, 2547, 4245, 5943, 9905, 12735, 17829, 29715, 80089, 89145, 240267, 400445, 560623, 720801,
  1201335, 1681869, 2803115, 3604005, 5045607, 8409345, 22665187, 25228035, 67995561, 113325935, 158656309,
  203986683, 339977805, 475968927, 793281545, 1019933415, 1427906781, 2379844635, 6414247921, 7139533905,
  19242743763, 32071239605, 44899735447, 57728231289, 96213718815, 134699206341, 224498677235, 288641156445,
  404097619023, 673496031705] 15 3) (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 283,
  315, 849, 1415, 1981, 2547, 4245, 5943, 9905, 12735, 17829, 29715, 80089, 89145, 240267, 400445, 560623,
  720801, 1201335, 1681869, 2803115, 3604005, 5045607, 8409345, 22665187, 25228035, 67995561, 113325935,
  158656309, 203986683, 339977805, 475968927, 793281545, 1019933415, 1427906781, 2379844635, 6414247921,
  7139533905, 19242743763, 32071239605, 44899735447, 57728231289, 96213718815, 134699206341, 224498677235,
  288641156445, 404097619023, 673496031705, 1815232161643, 2020488095115, 5445696484929, 9076160808215,
  12706625131501, 16337089454787, 27228482424645, 38119875394503, 63533125657505, 81685447273935,
  114359626183509, 190599376972515] 15 3) (.size)))))) (.compositeSkip 3 (.compositeSkip 7 (.compositeSkip 17
  (.compositeSkip 3 (.primeSplit (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 293, 315,
  879, 1465, 2051, 2637, 4395, 6153, 10255, 13185, 18459, 30765] 15 3) (.exponentSplit 3 (.bulk [1, 3, 5, 7,
  9, 15, 21, 35, 45, 63, 105, 293, 315, 879, 1465, 2051, 2637, 4395, 6153, 10255, 13185, 18459, 30765, 85849,
  92295, 257547, 429245, 600943, 772641, 1287735, 1802829, 3004715, 3863205, 5408487, 9014145] 15 3)
  (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 293, 315, 879, 1465, 2051, 2637, 4395,
  6153, 10255, 13185, 18459, 30765, 85849, 92295, 257547, 429245, 600943, 772641, 1287735, 1802829, 3004715,
  3863205, 5408487, 9014145, 25153757, 27042435, 75461271, 125768785, 176076299, 226383813, 377306355,
  528228897, 880381495, 1131919065, 1584686691, 2641144485] 15 3) (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15,
  21, 35, 45, 63, 105, 293, 315, 879, 1465, 2051, 2637, 4395, 6153, 10255, 13185, 18459, 30765, 85849, 92295,
  257547, 429245, 600943, 772641, 1287735, 1802829, 3004715, 3863205, 5408487, 9014145, 25153757, 27042435,
  75461271, 125768785, 176076299, 226383813, 377306355, 528228897, 880381495, 1131919065, 1584686691,
  2641144485, 7370050801, 7923433455, 22110152403, 36850254005, 51590355607, 66330457209, 110550762015,
  154771066821, 257951778035, 331652286045, 464313200463, 773855334105] 15 3) (.exponentSplit 3 (.bulk [1, 3,
  5, 7, 9, 15, 21, 35, 45, 63, 105, 293, 315, 879, 1465, 2051, 2637, 4395, 6153, 10255, 13185, 18459, 30765,
  85849, 92295, 257547, 429245, 600943, 772641, 1287735, 1802829, 3004715, 3863205, 5408487, 9014145,
  25153757, 27042435, 75461271, 125768785, 176076299, 226383813, 377306355, 528228897, 880381495, 1131919065,
  1584686691, 2641144485, 7370050801, 7923433455, 22110152403, 36850254005, 51590355607, 66330457209,
  110550762015, 154771066821, 257951778035, 331652286045, 464313200463, 773855334105, 2159424884693,
  2321566002315, 6478274654079, 10797124423465, 15115974192851, 19434823962237, 32391373270395,
  45347922578553, 75579870964255, 97174119811185, 136043767735659, 226739612892765] 15 3) (.size))))))
  (.compositeSkip 5 (.compositeSkip 3 (.compositeSkip 13 (.compositeSkip 7 (.compositeSkip 3 (.compositeSkip 5
  sevenPart20)))))))))))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private def sevenPart22 : Certificate :=
  .primeSplit (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 277, 315, 831, 1385, 1939,
  2493, 4155, 5817, 9695, 12465, 17451, 29085] 15 3) (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45,
  63, 105, 277, 315, 831, 1385, 1939, 2493, 4155, 5817, 9695, 12465, 17451, 29085, 76729, 87255, 230187,
  383645, 537103, 690561, 1150935, 1611309, 2685515, 3452805, 4833927, 8056545] 15 3) (.exponentSplit 3 (.bulk
  [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 277, 315, 831, 1385, 1939, 2493, 4155, 5817, 9695, 12465, 17451,
  29085, 76729, 87255, 230187, 383645, 537103, 690561, 1150935, 1611309, 2685515, 3452805, 4833927, 8056545,
  21253933, 24169635, 63761799, 106269665, 148777531, 191285397, 318808995, 446332593, 743887655, 956426985,
  1338997779, 2231662965] 15 3) (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 277, 315,
  831, 1385, 1939, 2493, 4155, 5817, 9695, 12465, 17451, 29085, 76729, 87255, 230187, 383645, 537103, 690561,
  1150935, 1611309, 2685515, 3452805, 4833927, 8056545, 21253933, 24169635, 63761799, 106269665, 148777531,
  191285397, 318808995, 446332593, 743887655, 956426985, 1338997779, 2231662965, 5887339441, 6694988895,
  17662018323, 29436697205, 41211376087, 52986054969, 88310091615, 123634128261, 206056880435, 264930274845,
  370902384783, 618170641305] 15 3) (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 277,
  315, 831, 1385, 1939, 2493, 4155, 5817, 9695, 12465, 17451, 29085, 76729, 87255, 230187, 383645, 537103,
  690561, 1150935, 1611309, 2685515, 3452805, 4833927, 8056545, 21253933, 24169635, 63761799, 106269665,
  148777531, 191285397, 318808995, 446332593, 743887655, 956426985, 1338997779, 2231662965, 5887339441,
  6694988895, 17662018323, 29436697205, 41211376087, 52986054969, 88310091615, 123634128261, 206056880435,
  264930274845, 370902384783, 618170641305, 1630793025157, 1854511923915, 4892379075471, 8153965125785,
  11415551176099, 14677137226413, 24461895377355, 34246653528297, 57077755880495, 73385686132065,
  102739960584891, 171233267641485] 15 3) (.size)))))) (.compositeSkip 3 (.primeSplit (.exponentSplit 3 (.bulk
  [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 281, 315, 843, 1405, 1967, 2529, 4215, 5901, 9835, 12645, 17703,
  29505] 15 3) (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 281, 315, 843, 1405, 1967,
  2529, 4215, 5901, 9835, 12645, 17703, 29505, 78961, 88515, 236883, 394805, 552727, 710649, 1184415, 1658181,
  2763635, 3553245, 4974543, 8290905] 15 3) (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105,
  281, 315, 843, 1405, 1967, 2529, 4215, 5901, 9835, 12645, 17703, 29505, 78961, 88515, 236883, 394805,
  552727, 710649, 1184415, 1658181, 2763635, 3553245, 4974543, 8290905, 22188041, 24872715, 66564123,
  110940205, 155316287, 199692369, 332820615, 465948861, 776581435, 998461845, 1397846583, 2329744305] 15 3)
  (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 281, 315, 843, 1405, 1967, 2529, 4215,
  5901, 9835, 12645, 17703, 29505, 78961, 88515, 236883, 394805, 552727, 710649, 1184415, 1658181, 2763635,
  3553245, 4974543, 8290905, 22188041, 24872715, 66564123, 110940205, 155316287, 199692369, 332820615,
  465948861, 776581435, 998461845, 1397846583, 2329744305, 6234839521, 6989232915, 18704518563, 31174197605,
  43643876647, 56113555689, 93522592815, 130931629941, 218219383235, 280567778445, 392794889823, 654658149705]
  15 3) (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 281, 315, 843, 1405, 1967, 2529,
  4215, 5901, 9835, 12645, 17703, 29505, 78961, 88515, 236883, 394805, 552727, 710649, 1184415, 1658181,
  2763635, 3553245, 4974543, 8290905, 22188041, 24872715, 66564123, 110940205, 155316287, 199692369,
  332820615, 465948861, 776581435, 998461845, 1397846583, 2329744305, 6234839521, 6989232915, 18704518563,
  31174197605, 43643876647, 56113555689, 93522592815, 130931629941, 218219383235, 280567778445, 392794889823,
  654658149705, 1751989905401, 1963974449115, 5255969716203, 8759949527005, 12263929337807, 15767909148609,
  26279848581015, 36791788013421, 61319646689035, 78839545743045, 110375364040263, 183958940067105] 15 3)
  (.size)))))) sevenPart21))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private def sevenPart23 : Certificate :=
  .primeSplit (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 269, 315, 807, 1345, 1883,
  2421, 4035, 5649, 9415, 12105, 16947, 28245] 15 3) (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45,
  63, 105, 269, 315, 807, 1345, 1883, 2421, 4035, 5649, 9415, 12105, 16947, 28245, 72361, 84735, 217083,
  361805, 506527, 651249, 1085415, 1519581, 2532635, 3256245, 4558743, 7597905] 15 3) (.exponentSplit 3 (.bulk
  [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 269, 315, 807, 1345, 1883, 2421, 4035, 5649, 9415, 12105, 16947,
  28245, 72361, 84735, 217083, 361805, 506527, 651249, 1085415, 1519581, 2532635, 3256245, 4558743, 7597905,
  19465109, 22793715, 58395327, 97325545, 136255763, 175185981, 291976635, 408767289, 681278815, 875929905,
  1226301867, 2043836445] 15 3) (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 269, 315,
  807, 1345, 1883, 2421, 4035, 5649, 9415, 12105, 16947, 28245, 72361, 84735, 217083, 361805, 506527, 651249,
  1085415, 1519581, 2532635, 3256245, 4558743, 7597905, 19465109, 22793715, 58395327, 97325545, 136255763,
  175185981, 291976635, 408767289, 681278815, 875929905, 1226301867, 2043836445, 5236114321, 6131509335,
  15708342963, 26180571605, 36652800247, 47125028889, 78541714815, 109958400741, 183264001235, 235625144445,
  329875202223, 549792003705] 15 3) (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 269,
  315, 807, 1345, 1883, 2421, 4035, 5649, 9415, 12105, 16947, 28245, 72361, 84735, 217083, 361805, 506527,
  651249, 1085415, 1519581, 2532635, 3256245, 4558743, 7597905, 19465109, 22793715, 58395327, 97325545,
  136255763, 175185981, 291976635, 408767289, 681278815, 875929905, 1226301867, 2043836445, 5236114321,
  6131509335, 15708342963, 26180571605, 36652800247, 47125028889, 78541714815, 109958400741, 183264001235,
  235625144445, 329875202223, 549792003705, 1408514752349, 1649376011115, 4225544257047, 7042573761745,
  9859603266443, 12676632771141, 21127721285235, 29578809799329, 49298016332215, 63383163855705,
  88736429397987, 147894048996645] 15 3) (.size)))))) (.primeSplit (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9,
  15, 21, 35, 45, 63, 105, 271, 315, 813, 1355, 1897, 2439, 4065, 5691, 9485, 12195, 17073, 28455] 15 3)
  (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 271, 315, 813, 1355, 1897, 2439, 4065,
  5691, 9485, 12195, 17073, 28455, 73441, 85365, 220323, 367205, 514087, 660969, 1101615, 1542261, 2570435,
  3304845, 4626783, 7711305] 15 3) (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 271, 315,
  813, 1355, 1897, 2439, 4065, 5691, 9485, 12195, 17073, 28455, 73441, 85365, 220323, 367205, 514087, 660969,
  1101615, 1542261, 2570435, 3304845, 4626783, 7711305, 19902511, 23133915, 59707533, 99512555, 139317577,
  179122599, 298537665, 417952731, 696587885, 895612995, 1253858193, 2089763655] 15 3) (.exponentSplit 3
  (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 271, 315, 813, 1355, 1897, 2439, 4065, 5691, 9485, 12195,
  17073, 28455, 73441, 85365, 220323, 367205, 514087, 660969, 1101615, 1542261, 2570435, 3304845, 4626783,
  7711305, 19902511, 23133915, 59707533, 99512555, 139317577, 179122599, 298537665, 417952731, 696587885,
  895612995, 1253858193, 2089763655, 5393580481, 6269290965, 16180741443, 26967902405, 37755063367,
  48542224329, 80903707215, 113265190101, 188775316835, 242711121645, 339795570303, 566325950505] 15 3)
  (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 271, 315, 813, 1355, 1897, 2439, 4065,
  5691, 9485, 12195, 17073, 28455, 73441, 85365, 220323, 367205, 514087, 660969, 1101615, 1542261, 2570435,
  3304845, 4626783, 7711305, 19902511, 23133915, 59707533, 99512555, 139317577, 179122599, 298537665,
  417952731, 696587885, 895612995, 1253858193, 2089763655, 5393580481, 6269290965, 16180741443, 26967902405,
  37755063367, 48542224329, 80903707215, 113265190101, 188775316835, 242711121645, 339795570303, 566325950505,
  1461660310351, 1698977851515, 4384980931053, 7308301551755, 10231622172457, 13154942793159, 21924904655265,
  30694866517371, 51158110862285, 65774713965795, 92084599552113, 153474332586855] 15 3) (.size))))))
  (.compositeSkip 3 (.compositeSkip 5 sevenPart22)))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private def sevenPart24 : Certificate :=
  .primeSplit (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 257, 315, 771, 1285, 1799,
  2313, 3855, 5397, 8995, 11565, 16191, 26985] 15 3) (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45,
  63, 105, 257, 315, 771, 1285, 1799, 2313, 3855, 5397, 8995, 11565, 16191, 26985, 66049, 80955, 198147,
  330245, 462343, 594441, 990735, 1387029, 2311715, 2972205, 4161087, 6935145] 15 3) (.exponentSplit 3 (.bulk
  [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 257, 315, 771, 1285, 1799, 2313, 3855, 5397, 8995, 11565, 16191,
  26985, 66049, 80955, 198147, 330245, 462343, 594441, 990735, 1387029, 2311715, 2972205, 4161087, 6935145,
  16974593, 20805435, 50923779, 84872965, 118822151, 152771337, 254618895, 356466453, 594110755, 763856685,
  1069399359, 1782332265] 15 3) (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 257, 315,
  771, 1285, 1799, 2313, 3855, 5397, 8995, 11565, 16191, 26985, 66049, 80955, 198147, 330245, 462343, 594441,
  990735, 1387029, 2311715, 2972205, 4161087, 6935145, 16974593, 20805435, 50923779, 84872965, 118822151,
  152771337, 254618895, 356466453, 594110755, 763856685, 1069399359, 1782332265, 4362470401, 5346996795,
  13087411203, 21812352005, 30537292807, 39262233609, 65437056015, 91611878421, 152686464035, 196311168045,
  274835635263, 458059392105] 15 3) (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 257,
  315, 771, 1285, 1799, 2313, 3855, 5397, 8995, 11565, 16191, 26985, 66049, 80955, 198147, 330245, 462343,
  594441, 990735, 1387029, 2311715, 2972205, 4161087, 6935145, 16974593, 20805435, 50923779, 84872965,
  118822151, 152771337, 254618895, 356466453, 594110755, 763856685, 1069399359, 1782332265, 4362470401,
  5346996795, 13087411203, 21812352005, 30537292807, 39262233609, 65437056015, 91611878421, 152686464035,
  196311168045, 274835635263, 458059392105, 1121154893057, 1374178176315, 3363464679171, 5605774465285,
  7848084251399, 10090394037513, 16817323395855, 23544252754197, 39240421256995, 50451970187565,
  70632758262591, 117721263770985] 15 3) (.size)))))) (.compositeSkip 7 (.compositeSkip 3 (.primeSplit
  (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 263, 315, 789, 1315, 1841, 2367, 3945,
  5523, 9205, 11835, 16569, 27615] 15 3) (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105,
  263, 315, 789, 1315, 1841, 2367, 3945, 5523, 9205, 11835, 16569, 27615, 69169, 82845, 207507, 345845,
  484183, 622521, 1037535, 1452549, 2420915, 3112605, 4357647, 7262745] 15 3) (.exponentSplit 3 (.bulk [1, 3,
  5, 7, 9, 15, 21, 35, 45, 63, 105, 263, 315, 789, 1315, 1841, 2367, 3945, 5523, 9205, 11835, 16569, 27615,
  69169, 82845, 207507, 345845, 484183, 622521, 1037535, 1452549, 2420915, 3112605, 4357647, 7262745,
  18191447, 21788235, 54574341, 90957235, 127340129, 163723023, 272871705, 382020387, 636700645, 818615115,
  1146061161, 1910101935] 15 3) (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 263, 315,
  789, 1315, 1841, 2367, 3945, 5523, 9205, 11835, 16569, 27615, 69169, 82845, 207507, 345845, 484183, 622521,
  1037535, 1452549, 2420915, 3112605, 4357647, 7262745, 18191447, 21788235, 54574341, 90957235, 127340129,
  163723023, 272871705, 382020387, 636700645, 818615115, 1146061161, 1910101935, 4784350561, 5730305805,
  14353051683, 23921752805, 33490453927, 43059155049, 71765258415, 100471361781, 167452269635, 215295775245,
  301414085343, 502356808905] 15 3) (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 263,
  315, 789, 1315, 1841, 2367, 3945, 5523, 9205, 11835, 16569, 27615, 69169, 82845, 207507, 345845, 484183,
  622521, 1037535, 1452549, 2420915, 3112605, 4357647, 7262745, 18191447, 21788235, 54574341, 90957235,
  127340129, 163723023, 272871705, 382020387, 636700645, 818615115, 1146061161, 1910101935, 4784350561,
  5730305805, 14353051683, 23921752805, 33490453927, 43059155049, 71765258415, 100471361781, 167452269635,
  215295775245, 301414085343, 502356808905, 1258284197543, 1507070426715, 3774852592629, 6291420987715,
  8807989382801, 11324557777887, 18874262963145, 26423968148403, 44039946914005, 56622788889435,
  79271904445209, 132119840742015] 15 3) (.size)))))) (.compositeSkip 5 (.compositeSkip 3 sevenPart23)))))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private def sevenPart25 : Certificate :=
  .primeSplit (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 241, 315, 723, 1205, 1687,
  2169, 3615, 5061, 8435, 10845, 15183, 25305] 15 3) (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45,
  63, 105, 241, 315, 723, 1205, 1687, 2169, 3615, 5061, 8435, 10845, 15183, 25305, 58081, 75915, 174243,
  290405, 406567, 522729, 871215, 1219701, 2032835, 2613645, 3659103, 6098505] 15 3) (.exponentSplit 3 (.bulk
  [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 241, 315, 723, 1205, 1687, 2169, 3615, 5061, 8435, 10845, 15183,
  25305, 58081, 75915, 174243, 290405, 406567, 522729, 871215, 1219701, 2032835, 2613645, 3659103, 6098505,
  13997521, 18295515, 41992563, 69987605, 97982647, 125977689, 209962815, 293947941, 489913235, 629888445,
  881843823, 1469739705] 15 3) (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 241, 315,
  723, 1205, 1687, 2169, 3615, 5061, 8435, 10845, 15183, 25305, 58081, 75915, 174243, 290405, 406567, 522729,
  871215, 1219701, 2032835, 2613645, 3659103, 6098505, 13997521, 18295515, 41992563, 69987605, 97982647,
  125977689, 209962815, 293947941, 489913235, 629888445, 881843823, 1469739705, 3373402561, 4409219115,
  10120207683, 16867012805, 23613817927, 30360623049, 50601038415, 70841453781, 118069089635, 151803115245,
  212524361343, 354207268905] 15 3) (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 241,
  315, 723, 1205, 1687, 2169, 3615, 5061, 8435, 10845, 15183, 25305, 58081, 75915, 174243, 290405, 406567,
  522729, 871215, 1219701, 2032835, 2613645, 3659103, 6098505, 13997521, 18295515, 41992563, 69987605,
  97982647, 125977689, 209962815, 293947941, 489913235, 629888445, 881843823, 1469739705, 3373402561,
  4409219115, 10120207683, 16867012805, 23613817927, 30360623049, 50601038415, 70841453781, 118069089635,
  151803115245, 212524361343, 354207268905, 812990017201, 1062621806715, 2438970051603, 4064950086005,
  5690930120407, 7316910154809, 12194850258015, 17072790361221, 28454650602035, 36584550774045,
  51218371083663, 85363951806105] 15 3) (.size)))))) (.compositeSkip 3 (.compositeSkip 5 (.compositeSkip 13
  (.compositeSkip 3 (.primeSplit (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 251, 315,
  753, 1255, 1757, 2259, 3765, 5271, 8785, 11295, 15813, 26355] 15 3) (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9,
  15, 21, 35, 45, 63, 105, 251, 315, 753, 1255, 1757, 2259, 3765, 5271, 8785, 11295, 15813, 26355, 63001,
  79065, 189003, 315005, 441007, 567009, 945015, 1323021, 2205035, 2835045, 3969063, 6615105] 15 3)
  (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 251, 315, 753, 1255, 1757, 2259, 3765,
  5271, 8785, 11295, 15813, 26355, 63001, 79065, 189003, 315005, 441007, 567009, 945015, 1323021, 2205035,
  2835045, 3969063, 6615105, 15813251, 19845315, 47439753, 79066255, 110692757, 142319259, 237198765,
  332078271, 553463785, 711596295, 996234813, 1660391355] 15 3) (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15,
  21, 35, 45, 63, 105, 251, 315, 753, 1255, 1757, 2259, 3765, 5271, 8785, 11295, 15813, 26355, 63001, 79065,
  189003, 315005, 441007, 567009, 945015, 1323021, 2205035, 2835045, 3969063, 6615105, 15813251, 19845315,
  47439753, 79066255, 110692757, 142319259, 237198765, 332078271, 553463785, 711596295, 996234813, 1660391355,
  3969126001, 4981174065, 11907378003, 19845630005, 27783882007, 35722134009, 59536890015, 83351646021,
  138919410035, 178610670045, 250054938063, 416758230105] 15 3) (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15,
  21, 35, 45, 63, 105, 251, 315, 753, 1255, 1757, 2259, 3765, 5271, 8785, 11295, 15813, 26355, 63001, 79065,
  189003, 315005, 441007, 567009, 945015, 1323021, 2205035, 2835045, 3969063, 6615105, 15813251, 19845315,
  47439753, 79066255, 110692757, 142319259, 237198765, 332078271, 553463785, 711596295, 996234813, 1660391355,
  3969126001, 4981174065, 11907378003, 19845630005, 27783882007, 35722134009, 59536890015, 83351646021,
  138919410035, 178610670045, 250054938063, 416758230105, 996250626251, 1250274690315, 2988751878753,
  4981253131255, 6973754383757, 8966255636259, 14943759393765, 20921263151271, 34868771918785, 44831278181295,
  62763789453813, 104606315756355] 15 3) (.size)))))) (.compositeSkip 11 (.compositeSkip 3 sevenPart24)))))))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private def sevenPart26 : Certificate :=
  .primeSplit (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 233, 315, 699, 1165, 1631,
  2097, 3495, 4893, 8155, 10485, 14679, 24465] 15 3) (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45,
  63, 105, 233, 315, 699, 1165, 1631, 2097, 3495, 4893, 8155, 10485, 14679, 24465, 54289, 73395, 162867,
  271445, 380023, 488601, 814335, 1140069, 1900115, 2443005, 3420207, 5700345] 15 3) (.exponentSplit 3 (.bulk
  [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 233, 315, 699, 1165, 1631, 2097, 3495, 4893, 8155, 10485, 14679,
  24465, 54289, 73395, 162867, 271445, 380023, 488601, 814335, 1140069, 1900115, 2443005, 3420207, 5700345,
  12649337, 17101035, 37948011, 63246685, 88545359, 113844033, 189740055, 265636077, 442726795, 569220165,
  796908231, 1328180385] 15 3) (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 233, 315,
  699, 1165, 1631, 2097, 3495, 4893, 8155, 10485, 14679, 24465, 54289, 73395, 162867, 271445, 380023, 488601,
  814335, 1140069, 1900115, 2443005, 3420207, 5700345, 12649337, 17101035, 37948011, 63246685, 88545359,
  113844033, 189740055, 265636077, 442726795, 569220165, 796908231, 1328180385, 2947295521, 3984541155,
  8841886563, 14736477605, 20631068647, 26525659689, 44209432815, 61893205941, 103155343235, 132628298445,
  185679617823, 309466029705] 15 3) (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 233,
  315, 699, 1165, 1631, 2097, 3495, 4893, 8155, 10485, 14679, 24465, 54289, 73395, 162867, 271445, 380023,
  488601, 814335, 1140069, 1900115, 2443005, 3420207, 5700345, 12649337, 17101035, 37948011, 63246685,
  88545359, 113844033, 189740055, 265636077, 442726795, 569220165, 796908231, 1328180385, 2947295521,
  3984541155, 8841886563, 14736477605, 20631068647, 26525659689, 44209432815, 61893205941, 103155343235,
  132628298445, 185679617823, 309466029705, 686719856393, 928398089115, 2060159569179, 3433599281965,
  4807038994751, 6180478707537, 10300797845895, 14421116984253, 24035194973755, 30902393537685,
  43263350952759, 72105584921265] 15 3) (.size)))))) (.compositeSkip 5 (.compositeSkip 3 (.primeSplit
  (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 239, 315, 717, 1195, 1673, 2151, 3585,
  5019, 8365, 10755, 15057, 25095] 15 3) (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105,
  239, 315, 717, 1195, 1673, 2151, 3585, 5019, 8365, 10755, 15057, 25095, 57121, 75285, 171363, 285605,
  399847, 514089, 856815, 1199541, 1999235, 2570445, 3598623, 5997705] 15 3) (.exponentSplit 3 (.bulk [1, 3,
  5, 7, 9, 15, 21, 35, 45, 63, 105, 239, 315, 717, 1195, 1673, 2151, 3585, 5019, 8365, 10755, 15057, 25095,
  57121, 75285, 171363, 285605, 399847, 514089, 856815, 1199541, 1999235, 2570445, 3598623, 5997705, 13651919,
  17993115, 40955757, 68259595, 95563433, 122867271, 204778785, 286690299, 477817165, 614336355, 860070897,
  1433451495] 15 3) (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 239, 315, 717, 1195,
  1673, 2151, 3585, 5019, 8365, 10755, 15057, 25095, 57121, 75285, 171363, 285605, 399847, 514089, 856815,
  1199541, 1999235, 2570445, 3598623, 5997705, 13651919, 17993115, 40955757, 68259595, 95563433, 122867271,
  204778785, 286690299, 477817165, 614336355, 860070897, 1433451495, 3262808641, 4300354485, 9788425923,
  16314043205, 22839660487, 29365277769, 48942129615, 68518981461, 114198302435, 146826388845, 205556944383,
  342594907305] 15 3) (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 239, 315, 717, 1195,
  1673, 2151, 3585, 5019, 8365, 10755, 15057, 25095, 57121, 75285, 171363, 285605, 399847, 514089, 856815,
  1199541, 1999235, 2570445, 3598623, 5997705, 13651919, 17993115, 40955757, 68259595, 95563433, 122867271,
  204778785, 286690299, 477817165, 614336355, 860070897, 1433451495, 3262808641, 4300354485, 9788425923,
  16314043205, 22839660487, 29365277769, 48942129615, 68518981461, 114198302435, 146826388845, 205556944383,
  342594907305, 779811265199, 1027784721915, 2339433795597, 3899056325995, 5458678856393, 7018301386791,
  11697168977985, 16376036569179, 27293394281965, 35091506933955, 49128109707537, 81880182845895] 15 3)
  (.size)))))) sevenPart25)))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private def sevenPart27 : Certificate :=
  .primeSplit (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 227, 315, 681, 1135, 1589,
  2043, 3405, 4767, 7945, 10215, 14301, 23835] 15 3) (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45,
  63, 105, 227, 315, 681, 1135, 1589, 2043, 3405, 4767, 7945, 10215, 14301, 23835, 51529, 71505, 154587,
  257645, 360703, 463761, 772935, 1082109, 1803515, 2318805, 3246327, 5410545] 15 3) (.exponentSplit 3 (.bulk
  [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 227, 315, 681, 1135, 1589, 2043, 3405, 4767, 7945, 10215, 14301,
  23835, 51529, 71505, 154587, 257645, 360703, 463761, 772935, 1082109, 1803515, 2318805, 3246327, 5410545,
  11697083, 16231635, 35091249, 58485415, 81879581, 105273747, 175456245, 245638743, 409397905, 526368735,
  736916229, 1228193715] 15 3) (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 227, 315,
  681, 1135, 1589, 2043, 3405, 4767, 7945, 10215, 14301, 23835, 51529, 71505, 154587, 257645, 360703, 463761,
  772935, 1082109, 1803515, 2318805, 3246327, 5410545, 11697083, 16231635, 35091249, 58485415, 81879581,
  105273747, 175456245, 245638743, 409397905, 526368735, 736916229, 1228193715, 2655237841, 3684581145,
  7965713523, 13276189205, 18586664887, 23897140569, 39828567615, 55759994661, 92933324435, 119485702845,
  167279983983, 278799973305] 15 3) (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 227,
  315, 681, 1135, 1589, 2043, 3405, 4767, 7945, 10215, 14301, 23835, 51529, 71505, 154587, 257645, 360703,
  463761, 772935, 1082109, 1803515, 2318805, 3246327, 5410545, 11697083, 16231635, 35091249, 58485415,
  81879581, 105273747, 175456245, 245638743, 409397905, 526368735, 736916229, 1228193715, 2655237841,
  3684581145, 7965713523, 13276189205, 18586664887, 23897140569, 39828567615, 55759994661, 92933324435,
  119485702845, 167279983983, 278799973305, 602738989907, 836399919915, 1808216969721, 3013694949535,
  4219172929349, 5424650909163, 9041084848605, 12657518788047, 21095864646745, 27123254545815, 37972556364141,
  63287593940235] 15 3) (.size)))))) (.primeSplit (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63,
  105, 229, 315, 687, 1145, 1603, 2061, 3435, 4809, 8015, 10305, 14427, 24045] 15 3) (.exponentSplit 3 (.bulk
  [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 229, 315, 687, 1145, 1603, 2061, 3435, 4809, 8015, 10305, 14427,
  24045, 52441, 72135, 157323, 262205, 367087, 471969, 786615, 1101261, 1835435, 2359845, 3303783, 5506305] 15
  3) (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 229, 315, 687, 1145, 1603, 2061, 3435,
  4809, 8015, 10305, 14427, 24045, 52441, 72135, 157323, 262205, 367087, 471969, 786615, 1101261, 1835435,
  2359845, 3303783, 5506305, 12008989, 16518915, 36026967, 60044945, 84062923, 108080901, 180134835,
  252188769, 420314615, 540404505, 756566307, 1260943845] 15 3) (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15,
  21, 35, 45, 63, 105, 229, 315, 687, 1145, 1603, 2061, 3435, 4809, 8015, 10305, 14427, 24045, 52441, 72135,
  157323, 262205, 367087, 471969, 786615, 1101261, 1835435, 2359845, 3303783, 5506305, 12008989, 16518915,
  36026967, 60044945, 84062923, 108080901, 180134835, 252188769, 420314615, 540404505, 756566307, 1260943845,
  2750058481, 3782831535, 8250175443, 13750292405, 19250409367, 24750526329, 41250877215, 57751228101,
  96252046835, 123752631645, 173253684303, 288756140505] 15 3) (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15,
  21, 35, 45, 63, 105, 229, 315, 687, 1145, 1603, 2061, 3435, 4809, 8015, 10305, 14427, 24045, 52441, 72135,
  157323, 262205, 367087, 471969, 786615, 1101261, 1835435, 2359845, 3303783, 5506305, 12008989, 16518915,
  36026967, 60044945, 84062923, 108080901, 180134835, 252188769, 420314615, 540404505, 756566307, 1260943845,
  2750058481, 3782831535, 8250175443, 13750292405, 19250409367, 24750526329, 41250877215, 57751228101,
  96252046835, 123752631645, 173253684303, 288756140505, 629763392149, 866268421515, 1889290176447,
  3148816960745, 4408343745043, 5667870529341, 9446450882235, 13225031235129, 22041718725215, 28339352646705,
  39675093705387, 66125156175645] 15 3) (.size)))))) (.compositeSkip 3 sevenPart26))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private def sevenPart28 : Certificate :=
  .primeSplit (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 211, 315, 633, 1055, 1477,
  1899, 3165, 4431, 7385, 9495, 13293, 22155] 16 3) (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45,
  63, 105, 211, 315, 633, 1055, 1477, 1899, 3165, 4431, 7385, 9495, 13293, 22155, 44521, 66465, 133563,
  222605, 311647, 400689, 667815, 934941, 1558235, 2003445, 2804823, 4674705] 16 3) (.exponentSplit 3 (.bulk
  [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 211, 315, 633, 1055, 1477, 1899, 3165, 4431, 7385, 9495, 13293,
  22155, 44521, 66465, 133563, 222605, 311647, 400689, 667815, 934941, 1558235, 2003445, 2804823, 4674705,
  9393931, 14024115, 28181793, 46969655, 65757517, 84545379, 140908965, 197272551, 328787585, 422726895,
  591817653, 986362755] 16 3) (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 211, 315, 633,
  1055, 1477, 1899, 3165, 4431, 7385, 9495, 13293, 22155, 44521, 66465, 133563, 222605, 311647, 400689,
  667815, 934941, 1558235, 2003445, 2804823, 4674705, 9393931, 14024115, 28181793, 46969655, 65757517,
  84545379, 140908965, 197272551, 328787585, 422726895, 591817653, 986362755, 1982119441, 2959088265,
  5946358323, 9910597205, 13874836087, 17839074969, 29731791615, 41624508261, 69374180435, 89195374845,
  124873524783, 208122541305] 16 3) (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 211,
  315, 633, 1055, 1477, 1899, 3165, 4431, 7385, 9495, 13293, 22155, 44521, 66465, 133563, 222605, 311647,
  400689, 667815, 934941, 1558235, 2003445, 2804823, 4674705, 9393931, 14024115, 28181793, 46969655, 65757517,
  84545379, 140908965, 197272551, 328787585, 422726895, 591817653, 986362755, 1982119441, 2959088265,
  5946358323, 9910597205, 13874836087, 17839074969, 29731791615, 41624508261, 69374180435, 89195374845,
  124873524783, 208122541305, 418227202051, 624367623915, 1254681606153, 2091136010255, 2927590414357,
  3764044818459, 6273408030765, 8782771243071, 14637952071785, 18820224092295, 26348313729213, 43913856215355]
  16 3) (.size)))))) (.compositeSkip 3 (.compositeSkip 5 (.compositeSkip 7 (.compositeSkip 3 (.compositeSkip
  13 (.primeSplit (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 223, 315, 669, 1115, 1561,
  2007, 3345, 4683, 7805, 10035, 14049, 23415] 15 3) (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45,
  63, 105, 223, 315, 669, 1115, 1561, 2007, 3345, 4683, 7805, 10035, 14049, 23415, 49729, 70245, 149187,
  248645, 348103, 447561, 745935, 1044309, 1740515, 2237805, 3132927, 5221545] 15 3) (.exponentSplit 3 (.bulk
  [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 223, 315, 669, 1115, 1561, 2007, 3345, 4683, 7805, 10035, 14049,
  23415, 49729, 70245, 149187, 248645, 348103, 447561, 745935, 1044309, 1740515, 2237805, 3132927, 5221545,
  11089567, 15664635, 33268701, 55447835, 77626969, 99806103, 166343505, 232880907, 388134845, 499030515,
  698642721, 1164404535] 15 3) (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 223, 315,
  669, 1115, 1561, 2007, 3345, 4683, 7805, 10035, 14049, 23415, 49729, 70245, 149187, 248645, 348103, 447561,
  745935, 1044309, 1740515, 2237805, 3132927, 5221545, 11089567, 15664635, 33268701, 55447835, 77626969,
  99806103, 166343505, 232880907, 388134845, 499030515, 698642721, 1164404535, 2472973441, 3493213605,
  7418920323, 12364867205, 17310814087, 22256760969, 37094601615, 51932442261, 86554070435, 111283804845,
  155797326783, 259662211305] 15 3) (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 223,
  315, 669, 1115, 1561, 2007, 3345, 4683, 7805, 10035, 14049, 23415, 49729, 70245, 149187, 248645, 348103,
  447561, 745935, 1044309, 1740515, 2237805, 3132927, 5221545, 11089567, 15664635, 33268701, 55447835,
  77626969, 99806103, 166343505, 232880907, 388134845, 499030515, 698642721, 1164404535, 2472973441,
  3493213605, 7418920323, 12364867205, 17310814087, 22256760969, 37094601615, 51932442261, 86554070435,
  111283804845, 155797326783, 259662211305, 551473077343, 778986633915, 1654419232029, 2757365386715,
  3860311541401, 4963257696087, 8272096160145, 11580934624203, 19301557707005, 24816288480435, 34742803872609,
  57904673121015] 15 3) (.size)))))) (.compositeSkip 3 sevenPart27)))))))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private def sevenPart29 : Certificate :=
  .primeSplit (.jump 231 0 [] [] (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 191, 315,
  573, 955, 1337, 1719, 2865, 4011, 6685, 8595, 12033, 20055] 16 3) (.exponentSplit 3 (.compositeSkip 3 (.bulk
  [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 191, 315, 573, 955, 1337, 1719, 2865, 4011, 6685, 8595, 12033,
  20055, 36481, 60165, 109443, 182405, 255367, 328329, 547215, 766101, 1276835, 1641645, 2298303, 3830505] 16
  3)) (.exponentSplit 3 (.compositeSkip 3 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 191, 315, 573, 955,
  1337, 1719, 2865, 4011, 6685, 8595, 12033, 20055, 36481, 60165, 109443, 182405, 255367, 328329, 547215,
  766101, 1276835, 1641645, 2298303, 3830505, 6967871, 11491515, 20903613, 34839355, 48775097, 62710839,
  104518065, 146325291, 243875485, 313554195, 438975873, 731626455] 16 3)) (.exponentSplit 3 (.compositeSkip 3
  (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 191, 315, 573, 955, 1337, 1719, 2865, 4011, 6685, 8595,
  12033, 20055, 36481, 60165, 109443, 182405, 255367, 328329, 547215, 766101, 1276835, 1641645, 2298303,
  3830505, 6967871, 11491515, 20903613, 34839355, 48775097, 62710839, 104518065, 146325291, 243875485,
  313554195, 438975873, 731626455, 1330863361, 2194879365, 3992590083, 6654316805, 9316043527, 11977770249,
  19962950415, 27948130581, 46580217635, 59888851245, 83844391743, 139740652905] 16 3)) (.exponentSplit 3
  (.compositeSkip 3 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 191, 315, 573, 955, 1337, 1719, 2865,
  4011, 6685, 8595, 12033, 20055, 36481, 60165, 109443, 182405, 255367, 328329, 547215, 766101, 1276835,
  1641645, 2298303, 3830505, 6967871, 11491515, 20903613, 34839355, 48775097, 62710839, 104518065, 146325291,
  243875485, 313554195, 438975873, 731626455, 1330863361, 2194879365, 3992590083, 6654316805, 9316043527,
  11977770249, 19962950415, 27948130581, 46580217635, 59888851245, 83844391743, 139740652905, 254194901951,
  419221958715, 762584705853, 1270974509755, 1779364313657, 2287754117559, 3812923529265, 5338092940971,
  8896821568285, 11438770587795, 16014278822913, 26690464704855] 16 3)) (.exponentSplit 3 (.compositeSkip 3
  (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 191, 315, 573, 955, 1337, 1719, 2865, 4011, 6685, 8595,
  12033, 20055, 36481, 60165, 109443, 182405, 255367, 328329, 547215, 766101, 1276835, 1641645, 2298303,
  3830505, 6967871, 11491515, 20903613, 34839355, 48775097, 62710839, 104518065, 146325291, 243875485,
  313554195, 438975873, 731626455, 1330863361, 2194879365, 3992590083, 6654316805, 9316043527, 11977770249,
  19962950415, 27948130581, 46580217635, 59888851245, 83844391743, 139740652905, 254194901951, 419221958715,
  762584705853, 1270974509755, 1779364313657, 2287754117559, 3812923529265, 5338092940971, 8896821568285,
  11438770587795, 16014278822913, 26690464704855, 48551226272641, 80071394114565, 145653678817923,
  242756131363205, 339858583908487, 436961036453769, 728268394089615, 1019575751725461, 1699292919542435,
  2184805182268845, 3058727255176383, 5097878758627305] 16 3)) (.size)))))))) (.primeSplit (.jump 227 0 [] []
  (.exponentSplit 3 (.primeSplit (.jump 170377 17 [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 193, 227, 315, 579,
  681, 965, 1135, 1351, 1589, 1737, 2043, 2895, 3405, 4053, 4767, 6755, 7945, 8685, 10215, 12159, 14301,
  20265, 23835, 43811, 60795, 71505, 131433, 219055, 306677, 394299, 657165, 920031, 1533385, 1971495,
  2760093, 4600155] [.span ⟨85187, 3, 13800300, 13800465, []⟩, .span ⟨170375, 3, 13800300, 0, []⟩]
  (.exponentSplit 4 (.upper) (.nondeficient))) (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 193, 315, 579,
  965, 1351, 1737, 2895, 4053, 6755, 8685, 12159, 20265] 16 3)) (.jump 229 0 [] [] sevenPart14)))
  (.compositeSkip 3 (.primeSplit (.jump 223 0 [] [] (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45,
  63, 105, 197, 315, 591, 985, 1379, 1773, 2955, 4137, 6895, 8865, 12411, 20685] 16 3) sevenPart17))
  (.primeSplit (.jump 219 0 [] [] sevenPart18) (.compositeSkip 3 (.compositeSkip 7 (.compositeSkip 5
  (.compositeSkip 3 (.compositeSkip 11 sevenPart28)))))))))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private def sevenPart30 : Certificate :=
  .primeSplit (.jump 247 0 [] [] (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 181, 315,
  543, 905, 1267, 1629, 2715, 3801, 6335, 8145, 11403, 19005] 16 3) (.jump 249 0 [] [] (.exponentSplit 3
  (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 181, 315, 543, 905, 1267, 1629, 2715, 3801, 6335, 8145,
  11403, 19005, 32761, 57015, 98283, 163805, 229327, 294849, 491415, 687981, 1146635, 1474245, 2063943,
  3439905] 16 3) (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 181, 315, 543, 905, 1267,
  1629, 2715, 3801, 6335, 8145, 11403, 19005, 32761, 57015, 98283, 163805, 229327, 294849, 491415, 687981,
  1146635, 1474245, 2063943, 3439905, 5929741, 10319715, 17789223, 29648705, 41508187, 53367669, 88946115,
  124524561, 207540935, 266838345, 373573683, 622622805] 16 3) (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15,
  21, 35, 45, 63, 105, 181, 315, 543, 905, 1267, 1629, 2715, 3801, 6335, 8145, 11403, 19005, 32761, 57015,
  98283, 163805, 229327, 294849, 491415, 687981, 1146635, 1474245, 2063943, 3439905, 5929741, 10319715,
  17789223, 29648705, 41508187, 53367669, 88946115, 124524561, 207540935, 266838345, 373573683, 622622805,
  1073283121, 1867868415, 3219849363, 5366415605, 7512981847, 9659548089, 16099246815, 22538945541,
  37564909235, 48297740445, 67616836623, 112694727705] 16 3) (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15, 21,
  35, 45, 63, 105, 181, 315, 543, 905, 1267, 1629, 2715, 3801, 6335, 8145, 11403, 19005, 32761, 57015, 98283,
  163805, 229327, 294849, 491415, 687981, 1146635, 1474245, 2063943, 3439905, 5929741, 10319715, 17789223,
  29648705, 41508187, 53367669, 88946115, 124524561, 207540935, 266838345, 373573683, 622622805, 1073283121,
  1867868415, 3219849363, 5366415605, 7512981847, 9659548089, 16099246815, 22538945541, 37564909235,
  48297740445, 67616836623, 112694727705, 194264244901, 338084183115, 582792734703, 971321224505,
  1359849714307, 1748378204109, 2913963673515, 4079549142921, 6799248571535, 8741891020545, 12238647428763,
  20397745714605] 16 3) (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 181, 315, 543, 905,
  1267, 1629, 2715, 3801, 6335, 8145, 11403, 19005, 32761, 57015, 98283, 163805, 229327, 294849, 491415,
  687981, 1146635, 1474245, 2063943, 3439905, 5929741, 10319715, 17789223, 29648705, 41508187, 53367669,
  88946115, 124524561, 207540935, 266838345, 373573683, 622622805, 1073283121, 1867868415, 3219849363,
  5366415605, 7512981847, 9659548089, 16099246815, 22538945541, 37564909235, 48297740445, 67616836623,
  112694727705, 194264244901, 338084183115, 582792734703, 971321224505, 1359849714307, 1748378204109,
  2913963673515, 4079549142921, 6799248571535, 8741891020545, 12238647428763, 20397745714605, 35161828327081,
  61193237143815, 105485484981243, 175809141635405, 246132798289567, 316456454943729, 527427424906215,
  738398394868701, 1230663991447835, 1582282274718645, 2215195184606103, 3691991974343505] 16 3)
  (.size))))))))) (.compositeSkip 3 (.compositeSkip 5 (.compositeSkip 11 (.compositeSkip 3 sevenPart29))))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private def sevenPart31 : Certificate :=
  .primeSplit (.jump 263 0 [] [] sevenPart11) (.compositeSkip 5 (.compositeSkip 3 (.primeSplit (.jump 251 0 []
  [] (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 179, 315, 537, 895, 1253, 1611, 2685,
  3759, 6265, 8055, 11277, 18795] 16 3) (.jump 253 0 [] [] (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15, 21,
  35, 45, 63, 105, 179, 315, 537, 895, 1253, 1611, 2685, 3759, 6265, 8055, 11277, 18795, 32041, 56385, 96123,
  160205, 224287, 288369, 480615, 672861, 1121435, 1441845, 2018583, 3364305] 16 3) (.exponentSplit 3 (.bulk
  [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 179, 315, 537, 895, 1253, 1611, 2685, 3759, 6265, 8055, 11277,
  18795, 32041, 56385, 96123, 160205, 224287, 288369, 480615, 672861, 1121435, 1441845, 2018583, 3364305,
  5735339, 10092915, 17206017, 28676695, 40147373, 51618051, 86030085, 120442119, 200736865, 258090255,
  361326357, 602210595] 16 3) (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 179, 315, 537,
  895, 1253, 1611, 2685, 3759, 6265, 8055, 11277, 18795, 32041, 56385, 96123, 160205, 224287, 288369, 480615,
  672861, 1121435, 1441845, 2018583, 3364305, 5735339, 10092915, 17206017, 28676695, 40147373, 51618051,
  86030085, 120442119, 200736865, 258090255, 361326357, 602210595, 1026625681, 1806631785, 3079877043,
  5133128405, 7186379767, 9239631129, 15399385215, 21559139301, 35931898835, 46198155645, 64677417903,
  107795696505] 16 3) (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 179, 315, 537, 895,
  1253, 1611, 2685, 3759, 6265, 8055, 11277, 18795, 32041, 56385, 96123, 160205, 224287, 288369, 480615,
  672861, 1121435, 1441845, 2018583, 3364305, 5735339, 10092915, 17206017, 28676695, 40147373, 51618051,
  86030085, 120442119, 200736865, 258090255, 361326357, 602210595, 1026625681, 1806631785, 3079877043,
  5133128405, 7186379767, 9239631129, 15399385215, 21559139301, 35931898835, 46198155645, 64677417903,
  107795696505, 183765996899, 323387089515, 551297990697, 918829984495, 1286361978293, 1653893972091,
  2756489953485, 3859085934879, 6431809891465, 8269469860455, 11577257804637, 19295429674395] 16 3)
  (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 179, 315, 537, 895, 1253, 1611, 2685,
  3759, 6265, 8055, 11277, 18795, 32041, 56385, 96123, 160205, 224287, 288369, 480615, 672861, 1121435,
  1441845, 2018583, 3364305, 5735339, 10092915, 17206017, 28676695, 40147373, 51618051, 86030085, 120442119,
  200736865, 258090255, 361326357, 602210595, 1026625681, 1806631785, 3079877043, 5133128405, 7186379767,
  9239631129, 15399385215, 21559139301, 35931898835, 46198155645, 64677417903, 107795696505, 183765996899,
  323387089515, 551297990697, 918829984495, 1286361978293, 1653893972091, 2756489953485, 3859085934879,
  6431809891465, 8269469860455, 11577257804637, 19295429674395, 32894113444921, 57886289023185,
  98682340334763, 164470567224605, 230258794114447, 296047021004289, 493411701673815, 690776382343341,
  1151293970572235, 1480235105021445, 2072329147030023, 3453881911716705] 16 3) (.size))))))))) sevenPart30)))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private def sevenPart32 : Certificate :=
  .primeSplit (.jump 337 0 [] [] sevenPart5) (.compositeSkip 3 (.compositeSkip 5 (.primeSplit (.jump 311 0 []
  [] sevenPart6) (.compositeSkip 3 (.compositeSkip 7 (.primeSplit (.jump 291 0 [] [] (.exponentSplit 3 (.bulk
  [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 163, 315, 489, 815, 1141, 1467, 2445, 3423, 5705, 7335, 10269,
  17115] 16 3) (.jump 293 0 [] [] (.exponentSplit 3 (.primeSplit (.jump 115501 17 [1, 3, 5, 7, 9, 15, 21, 35,
  45, 63, 105, 163, 293, 315, 489, 815, 879, 1141, 1465, 1467, 2051, 2445, 2637, 3423, 4395, 5705, 6153, 7335,
  10255, 10269, 13185, 17115, 18459, 26569, 30765, 47759, 51345, 79707, 92295, 132845, 143277, 185983, 238795,
  239121, 334313, 398535, 429831, 557949, 716385, 929915, 1002939, 1195605, 1671565, 1673847, 2149155,
  2789745, 3008817, 5014695, 7784717, 8369235, 15044085, 23354151, 38923585, 54493019, 70062453, 116770755,
  163479057, 272465095, 350312265, 490437171, 817395285] [.span ⟨57749, 3, 2452143390, 2452185855, []⟩, .span
  ⟨115499, 3, 2452143390, 0, []⟩] (.exponentSplit 4 (.upper) (.nondeficient))) (.bulk [1, 3, 5, 7, 9, 15, 21,
  35, 45, 63, 105, 163, 315, 489, 815, 1141, 1467, 2445, 3423, 5705, 7335, 10269, 17115, 26569, 51345, 79707,
  132845, 185983, 239121, 398535, 557949, 929915, 1195605, 1673847, 2789745] 16 3)) sevenPart8))))
  (.compositeSkip 3 (.primeSplit (.jump 279 0 [] [] (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45,
  63, 105, 167, 315, 501, 835, 1169, 1503, 2505, 3507, 5845, 7515, 10521, 17535] 16 3) (.jump 281 0 [] []
  (.exponentSplit 3 (.primeSplit (.jump 88967 17 [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 167, 281, 315, 501,
  835, 843, 1169, 1405, 1503, 1967, 2505, 2529, 3507, 4215, 5845, 5901, 7515, 9835, 10521, 12645, 17535,
  17703, 27889, 29505, 46927, 52605, 83667, 88515, 139445, 140781, 195223, 234635, 251001, 328489, 418335,
  422343, 585669, 703905, 976115, 985467, 1255005, 1642445, 1757007, 2111715, 2928345, 2956401, 4927335,
  7836809, 8785035, 14782005, 23510427, 39184045, 54857663, 70531281, 117552135, 164572989, 274288315,
  352656405, 493718967, 822864945] [.span ⟨44481, 3, 2468539338, 2468594835, []⟩, .span ⟨88961, 3, 2468539338,
  0, [3]⟩, .span ⟨88965, 3, 2468539338, 0, []⟩] (.exponentSplit 4 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63,
  105, 167, 281, 315, 501, 835, 843, 1169, 1405, 1503, 1967, 2505, 2529, 3507, 4215, 5845, 5901, 7515, 9835,
  10521, 12645, 17535, 17703, 27889, 29505, 46927, 52605, 83667, 88515, 139445, 140781, 195223, 234635,
  251001, 328489, 418335, 422343, 585669, 703905, 976115, 985467, 1255005, 1642445, 1757007, 2111715, 2928345,
  2956401, 4927335, 7836809, 8785035, 14782005, 23510427, 39184045, 54857663, 70531281, 117552135, 164572989,
  274288315, 352656405, 493718967, 822864945] 17 3) (.nondeficient))) (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45,
  63, 105, 167, 315, 501, 835, 1169, 1503, 2505, 3507, 5845, 7515, 10521, 17535, 27889, 52605, 83667, 139445,
  195223, 251001, 418335, 585669, 976115, 1255005, 1757007, 2928345] 16 3)) sevenPart10)))) (.compositeSkip 13
  (.compositeSkip 3 sevenPart31))))))))))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private def sevenPart33 : Certificate :=
  .primeSplit (.jump 417 0 [] [] (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 139, 315,
  417, 695, 973, 1251, 2085, 2919, 4865, 6255, 8757, 14595] 16 3) (.jump 427 0 [] [] (.exponentSplit 3 (.bulk
  [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 139, 315, 417, 695, 973, 1251, 2085, 2919, 4865, 6255, 8757, 14595,
  19321, 43785, 57963, 96605, 135247, 173889, 289815, 405741, 676235, 869445, 1217223, 2028705] 16 3)
  (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 139, 315, 417, 695, 973, 1251, 2085, 2919,
  4865, 6255, 8757, 14595, 19321, 43785, 57963, 96605, 135247, 173889, 289815, 405741, 676235, 869445,
  1217223, 2028705, 2685619, 6086115, 8056857, 13428095, 18799333, 24170571, 40284285, 56397999, 93996665,
  120852855, 169193997, 281989995] 16 3) (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105,
  139, 315, 417, 695, 973, 1251, 2085, 2919, 4865, 6255, 8757, 14595, 19321, 43785, 57963, 96605, 135247,
  173889, 289815, 405741, 676235, 869445, 1217223, 2028705, 2685619, 6086115, 8056857, 13428095, 18799333,
  24170571, 40284285, 56397999, 93996665, 120852855, 169193997, 281989995, 373301041, 845969985, 1119903123,
  1866505205, 2613107287, 3359709369, 5599515615, 7839321861, 13065536435, 16798546845, 23517965583,
  39196609305] 16 3) (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 139, 315, 417, 695,
  973, 1251, 2085, 2919, 4865, 6255, 8757, 14595, 19321, 43785, 57963, 96605, 135247, 173889, 289815, 405741,
  676235, 869445, 1217223, 2028705, 2685619, 6086115, 8056857, 13428095, 18799333, 24170571, 40284285,
  56397999, 93996665, 120852855, 169193997, 281989995, 373301041, 845969985, 1119903123, 1866505205,
  2613107287, 3359709369, 5599515615, 7839321861, 13065536435, 16798546845, 23517965583, 39196609305,
  51888844699, 117589827915, 155666534097, 259444223495, 363221912893, 466999602291, 778332670485,
  1089665738679, 1816109564465, 2334998011455, 3268997216037, 5448328693395] 16 3) (.exponentSplit 3 (.bulk
  [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 139, 315, 417, 695, 973, 1251, 2085, 2919, 4865, 6255, 8757, 14595,
  19321, 43785, 57963, 96605, 135247, 173889, 289815, 405741, 676235, 869445, 1217223, 2028705, 2685619,
  6086115, 8056857, 13428095, 18799333, 24170571, 40284285, 56397999, 93996665, 120852855, 169193997,
  281989995, 373301041, 845969985, 1119903123, 1866505205, 2613107287, 3359709369, 5599515615, 7839321861,
  13065536435, 16798546845, 23517965583, 39196609305, 51888844699, 117589827915, 155666534097, 259444223495,
  363221912893, 466999602291, 778332670485, 1089665738679, 1816109564465, 2334998011455, 3268997216037,
  5448328693395, 7212549413161, 16344986080185, 21637648239483, 36062747065805, 50487845892127,
  64912944718449, 108188241197415, 151463537676381, 252439229460635, 324564723592245, 454390613029143,
  757317688381905] 16 3) (.size))))))))) (.compositeSkip 3 (.compositeSkip 11 (.compositeSkip 5
  (.compositeSkip 3 (.primeSplit (.jump 347 0 [] [] (.exponentSplit 3 (.primeSplit (.jump 361921 17 [1, 3, 5,
  7, 9, 15, 21, 35, 45, 63, 105, 149, 315, 347, 447, 745, 1041, 1043, 1341, 1735, 2235, 2429, 3123, 3129,
  5205, 5215, 6705, 7287, 9387, 12145, 15615, 15645, 21861, 36435, 46935, 51703, 109305, 155109, 258515,
  361921, 465327, 775545, 1085763, 1809605, 2326635, 3257289, 5428815] [.span ⟨180959, 3, 16286352, 16286445,
  []⟩, .span ⟨361919, 3, 16286352, 0, []⟩] (.exponentSplit 4 (.upper) (.nondeficient))) (.bulk [1, 3, 5, 7, 9,
  15, 21, 35, 45, 63, 105, 149, 315, 447, 745, 1043, 1341, 2235, 3129, 5215, 6705, 9387, 15645] 16 3)) (.jump
  353 0 [] [] (.exponentSplit 3 (.primeSplit (.jump 145669 17 [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 149,
  315, 353, 447, 745, 1043, 1059, 1341, 1765, 2235, 2471, 3129, 3177, 5215, 5295, 6705, 7413, 9387, 12355,
  15645, 15885, 22201, 22239, 37065, 46935, 52597, 66603, 111005, 111195, 155407, 157791, 199809, 262985,
  333015, 368179, 466221, 473373, 777035, 788955, 999045, 1104537, 1398663, 1840895, 2331105, 2366865,
  3313611, 5522685, 6993315, 7836953, 16568055, 23510859, 39184765, 54858671, 70532577, 117554295, 164576013,
  274293355, 352662885, 493728039, 822880065] [.span ⟨72833, 3, 2468606298, 2468640195, []⟩, .span ⟨145667, 3,
  2468606298, 0, []⟩] (.exponentSplit 4 (.upper) (.nondeficient))) (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63,
  105, 149, 315, 447, 745, 1043, 1341, 2235, 3129, 5215, 6705, 9387, 15645, 22201, 46935, 66603, 111005,
  155407, 199809, 333015, 466221, 777035, 999045, 1398663, 2331105] 16 3)) sevenPart4)))) sevenPart32)))))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private def sevenPart34 : Certificate :=
  .primeSplit (.jump 579 0 [] [] (.exponentSplit 3 (.compositeSkip 3 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45,
  63, 105, 127, 315, 381, 635, 889, 1143, 1905, 2667, 4445, 5715, 8001, 13335] 17 3)) (.jump 601 0 [] []
  (.exponentSplit 3 (.primeSplit (.jump 444657 17 [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 127, 315, 381, 601,
  635, 889, 1143, 1803, 1905, 2667, 3005, 4207, 4445, 5409, 5715, 8001, 9015, 12621, 13335, 16129, 21035,
  27045, 37863, 40005, 48387, 63105, 76327, 80645, 112903, 145161, 189315, 228981, 241935, 338709, 381635,
  534289, 564515, 686943, 725805, 1016127, 1144905, 1602867, 1693545, 2671445, 3434715, 4808601, 5080635,
  8014335, 9693529, 24043005, 29080587, 48467645, 67854703, 87241761, 145402935, 203564109, 339273515,
  436208805, 610692327, 1017820545] [.span ⟨222327, 3, 3053447898, 3053461635, []⟩, .span ⟨444655, 3,
  3053447898, 0, []⟩] (.exponentSplit 4 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 127, 315, 381, 601,
  635, 889, 1143, 1803, 1905, 2667, 3005, 4207, 4445, 5409, 5715, 8001, 9015, 12621, 13335, 16129, 21035,
  27045, 37863, 40005, 48387, 63105, 76327, 80645, 112903, 145161, 189315, 228981, 241935, 338709, 381635,
  534289, 564515, 686943, 725805, 1016127, 1144905, 1602867, 1693545, 2671445, 3434715, 4808601, 5080635,
  8014335, 9693529, 24043005, 29080587, 48467645, 67854703, 87241761, 145402935, 203564109, 339273515,
  436208805, 610692327, 1017820545] 17 3) (.nondeficient))) (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105,
  127, 315, 381, 635, 889, 1143, 1905, 2667, 4445, 5715, 8001, 13335, 16129, 40005, 48387, 80645, 112903,
  145161, 241935, 338709, 564515, 725805, 1016127, 1693545] 17 3)) sevenPart1)))) (.compositeSkip 3
  (.primeSplit (.jump 509 0 [] [] sevenPart2) (.compositeSkip 7 (.compositeSkip 3 (.primeSplit (.jump 435 0 []
  [] (.exponentSplit 3 (.compositeSkip 3 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 137, 315, 411, 685,
  959, 1233, 2055, 2877, 4795, 6165, 8631, 14385] 17 3)) (.jump 447 0 [] [] (.exponentSplit 3 (.bulk [1, 3, 5,
  7, 9, 15, 21, 35, 45, 63, 105, 137, 315, 411, 685, 959, 1233, 2055, 2877, 4795, 6165, 8631, 14385, 18769,
  43155, 56307, 93845, 131383, 168921, 281535, 394149, 656915, 844605, 1182447, 1970745] 17 3) (.exponentSplit
  3 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 137, 315, 411, 685, 959, 1233, 2055, 2877, 4795, 6165,
  8631, 14385, 18769, 43155, 56307, 93845, 131383, 168921, 281535, 394149, 656915, 844605, 1182447, 1970745,
  2571353, 5912235, 7714059, 12856765, 17999471, 23142177, 38570295, 53998413, 89997355, 115710885, 161995239,
  269992065] 17 3) (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 137, 315, 411, 685, 959,
  1233, 2055, 2877, 4795, 6165, 8631, 14385, 18769, 43155, 56307, 93845, 131383, 168921, 281535, 394149,
  656915, 844605, 1182447, 1970745, 2571353, 5912235, 7714059, 12856765, 17999471, 23142177, 38570295,
  53998413, 89997355, 115710885, 161995239, 269992065, 352275361, 809976195, 1056826083, 1761376805,
  2465927527, 3170478249, 5284130415, 7397782581, 12329637635, 15852391245, 22193347743, 36988912905] 17 3)
  (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 137, 315, 411, 685, 959, 1233, 2055, 2877,
  4795, 6165, 8631, 14385, 18769, 43155, 56307, 93845, 131383, 168921, 281535, 394149, 656915, 844605,
  1182447, 1970745, 2571353, 5912235, 7714059, 12856765, 17999471, 23142177, 38570295, 53998413, 89997355,
  115710885, 161995239, 269992065, 352275361, 809976195, 1056826083, 1761376805, 2465927527, 3170478249,
  5284130415, 7397782581, 12329637635, 15852391245, 22193347743, 36988912905, 48261724457, 110966738715,
  144785173371, 241308622285, 337832071199, 434355520113, 723925866855, 1013496213597, 1689160355995,
  2171777600565, 3040488640791, 5067481067985] 17 3) (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45,
  63, 105, 137, 315, 411, 685, 959, 1233, 2055, 2877, 4795, 6165, 8631, 14385, 18769, 43155, 56307, 93845,
  131383, 168921, 281535, 394149, 656915, 844605, 1182447, 1970745, 2571353, 5912235, 7714059, 12856765,
  17999471, 23142177, 38570295, 53998413, 89997355, 115710885, 161995239, 269992065, 352275361, 809976195,
  1056826083, 1761376805, 2465927527, 3170478249, 5284130415, 7397782581, 12329637635, 15852391245,
  22193347743, 36988912905, 48261724457, 110966738715, 144785173371, 241308622285, 337832071199, 434355520113,
  723925866855, 1013496213597, 1689160355995, 2171777600565, 3040488640791, 5067481067985, 6611856250609,
  15202443203955, 19835568751827, 33059281253045, 46282993754263, 59506706255481, 99177843759135,
  138848981262789, 231414968771315, 297533531277405, 416546943788367, 694244906313945] 17 3) (.size)))))))))
  sevenPart33)))))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private def sevenPart35 : Certificate :=
  .primeSplit (.jump 2289 0 [] [] (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 109, 315,
  327, 545, 763, 981, 1635, 2289, 3815, 4905, 6867, 11445] 17 3) (.jump 2829 0 [] [] (.exponentSplit 3 (.bulk
  [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 109, 315, 327, 545, 763, 981, 1635, 2289, 3815, 4905, 6867, 11445,
  11881, 34335, 35643, 59405, 83167, 106929, 178215, 249501, 415835, 534645, 748503, 1247505] 17 3) (.jump
  2835 0 [] [] (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 109, 315, 327, 545, 763, 981,
  1635, 2289, 3815, 4905, 6867, 11445, 11881, 34335, 35643, 59405, 83167, 106929, 178215, 249501, 415835,
  534645, 748503, 1247505, 1295029, 3742515, 3885087, 6475145, 9065203, 11655261, 19425435, 27195609,
  45326015, 58276305, 81586827, 135978045] 17 3) (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63,
  105, 109, 315, 327, 545, 763, 981, 1635, 2289, 3815, 4905, 6867, 11445, 11881, 34335, 35643, 59405, 83167,
  106929, 178215, 249501, 415835, 534645, 748503, 1247505, 1295029, 3742515, 3885087, 6475145, 9065203,
  11655261, 19425435, 27195609, 45326015, 58276305, 81586827, 135978045, 141158161, 407934135, 423474483,
  705790805, 988107127, 1270423449, 2117372415, 2964321381, 4940535635, 6352117245, 8892964143, 14821606905]
  17 3) (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 109, 315, 327, 545, 763, 981, 1635,
  2289, 3815, 4905, 6867, 11445, 11881, 34335, 35643, 59405, 83167, 106929, 178215, 249501, 415835, 534645,
  748503, 1247505, 1295029, 3742515, 3885087, 6475145, 9065203, 11655261, 19425435, 27195609, 45326015,
  58276305, 81586827, 135978045, 141158161, 407934135, 423474483, 705790805, 988107127, 1270423449,
  2117372415, 2964321381, 4940535635, 6352117245, 8892964143, 14821606905, 15386239549, 44464820715,
  46158718647, 76931197745, 107703676843, 138476155941, 230793593235, 323111030529, 538518384215,
  692380779705, 969333091587, 1615555152645] 17 3) (.size))))))))) (.compositeSkip 3 (.primeSplit (.jump 1319
  0 [] [] (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 113, 315, 339, 565, 791, 1017,
  1695, 2373, 3955, 5085, 7119, 11865] 17 3) (.jump 1469 0 [] [] (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15,
  21, 35, 45, 63, 105, 113, 315, 339, 565, 791, 1017, 1695, 2373, 3955, 5085, 7119, 11865, 12769, 35595,
  38307, 63845, 89383, 114921, 191535, 268149, 446915, 574605, 804447, 1340745] 17 3) (.exponentSplit 3
  (.compositeSkip 13 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 113, 315, 339, 565, 791, 1017, 1695,
  2373, 3955, 5085, 7119, 11865, 12769, 35595, 38307, 63845, 89383, 114921, 191535, 268149, 446915, 574605,
  804447, 1340745, 1442897, 4022235, 4328691, 7214485, 10100279, 12986073, 21643455, 30300837, 50501395,
  64930365, 90902511, 151504185] 17 3)) (.exponentSplit 3 (.compositeSkip 13 (.bulk [1, 3, 5, 7, 9, 15, 21,
  35, 45, 63, 105, 113, 315, 339, 565, 791, 1017, 1695, 2373, 3955, 5085, 7119, 11865, 12769, 35595, 38307,
  63845, 89383, 114921, 191535, 268149, 446915, 574605, 804447, 1340745, 1442897, 4022235, 4328691, 7214485,
  10100279, 12986073, 21643455, 30300837, 50501395, 64930365, 90902511, 151504185, 163047361, 454512555,
  489142083, 815236805, 1141331527, 1467426249, 2445710415, 3423994581, 5706657635, 7337131245, 10271983743,
  17119972905] 17 3)) (.exponentSplit 3 (.compositeSkip 13 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105,
  113, 315, 339, 565, 791, 1017, 1695, 2373, 3955, 5085, 7119, 11865, 12769, 35595, 38307, 63845, 89383,
  114921, 191535, 268149, 446915, 574605, 804447, 1340745, 1442897, 4022235, 4328691, 7214485, 10100279,
  12986073, 21643455, 30300837, 50501395, 64930365, 90902511, 151504185, 163047361, 454512555, 489142083,
  815236805, 1141331527, 1467426249, 2445710415, 3423994581, 5706657635, 7337131245, 10271983743, 17119972905,
  18424351793, 51359918715, 55273055379, 92121758965, 128970462551, 165819166137, 276365276895, 386911387653,
  644852312755, 829095830685, 1160734162959, 1934556938265] 17 3)) (.size)))))))) (.compositeSkip 5
  (.compositeSkip 3 (.compositeSkip 7 (.compositeSkip 11 (.compositeSkip 3 (.compositeSkip 5
  sevenPart34))))))))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private def sevenCertificate : Certificate :=
  .jump 105 0 [] [] (.compositeSkip 3 (.primeSplit (.jump 3745 0 [] [] (.exponentSplit 3 (.bulk [1, 3, 5, 7,
  9, 15, 21, 35, 45, 63, 105, 107, 315, 321, 535, 749, 963, 1605, 2247, 3745, 4815, 6741, 11235] 17 3) (.jump
  5539 0 [] [] (.exponentSplit 3 (.compositeSkip 29 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 107, 315,
  321, 535, 749, 963, 1605, 2247, 3745, 4815, 6741, 11235, 11449, 33705, 34347, 57245, 80143, 103041, 171735,
  240429, 400715, 515205, 721287, 1202145] 17 3)) (.jump 5565 0 [] [] (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9,
  15, 21, 35, 45, 63, 105, 107, 315, 321, 535, 749, 963, 1605, 2247, 3745, 4815, 6741, 11235, 11449, 33705,
  34347, 57245, 80143, 103041, 171735, 240429, 400715, 515205, 721287, 1202145, 1225043, 3606435, 3675129,
  6125215, 8575301, 11025387, 18375645, 25725903, 42876505, 55126935, 77177709, 128629515] 17 3)
  (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 107, 315, 321, 535, 749, 963, 1605, 2247,
  3745, 4815, 6741, 11235, 11449, 33705, 34347, 57245, 80143, 103041, 171735, 240429, 400715, 515205, 721287,
  1202145, 1225043, 3606435, 3675129, 6125215, 8575301, 11025387, 18375645, 25725903, 42876505, 55126935,
  77177709, 128629515, 131079601, 385888545, 393238803, 655398005, 917557207, 1179716409, 1966194015,
  2752671621, 4587786035, 5898582045, 8258014863, 13763358105] 17 3) (.exponentSplit 3 (.bulk [1, 3, 5, 7, 9,
  15, 21, 35, 45, 63, 105, 107, 315, 321, 535, 749, 963, 1605, 2247, 3745, 4815, 6741, 11235, 11449, 33705,
  34347, 57245, 80143, 103041, 171735, 240429, 400715, 515205, 721287, 1202145, 1225043, 3606435, 3675129,
  6125215, 8575301, 11025387, 18375645, 25725903, 42876505, 55126935, 77177709, 128629515, 131079601,
  385888545, 393238803, 655398005, 917557207, 1179716409, 1966194015, 2752671621, 4587786035, 5898582045,
  8258014863, 13763358105, 14025517307, 41290074315, 42076551921, 70127586535, 98178621149, 126229655763,
  210382759605, 294535863447, 490893105745, 631148278815, 883607590341, 1472679317235] 17 3) (.size)))))))))
  sevenPart35))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem sevenClosed : rootSeven.Closed :=
  certOk_closes (by decide) (by decide) (by decide +kernel : certOk sevenCertificate rootSeven = true)

private theorem sevenCase {n : ℕ} (hn : n < 10^21) (ho : Odd n) (ha : n.Abundant)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient) (hc : n.primeFactors.card = 6)
    (h3 : 2 ≤ n.factorization 3) (h5 : 5 ∣ n) (h7 : 7 ∣ n)
    (h7rule : n.factorization 3 = 2 ∧ ¬ 11 ∣ n) : n.Pseudoperfect :=
  close_seven hn ho ha hprim hc h3 h5 h7 h7rule sevenClosed

end Seven

open Seven
open scoped BigOperators

private theorem sorted_three_five {n : ℕ} (ho : Odd n) (h3 : 3 ∣ n) (h5 : 5 ∣ n)
    (hc : n.primeFactors.card = 6) :
    ∃ p q r s, n.primeFactors.sort = [3, 5, p, q, r, s] := by
  obtain ⟨ys, hys⟩ := primeCoordinates_three_five ho h3 h5
  have hlen := primeCoordinates_length n
  rw [hys, hc] at hlen
  have hylen : ys.length = 4 := by
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen
    omega
  obtain ⟨⟨p, ep⟩, ⟨q, eq⟩, ⟨r, er⟩, ⟨s, es⟩, rfl⟩ := List.length_eq_four.mp hylen
  refine ⟨p, q, r, s, ?_⟩
  simpa [primeCoordinates, List.map_map, Function.comp_def] using
    congrArg (List.map Prod.fst) hys

private abbrev PrimeGap (lo hi : ℕ) : Prop :=
  ∀ k ∈ Finset.Ico (lo + 1) hi, ¬ k.Prime

private theorem prime_ge_of_gap {p lo hi : ℕ} (hp : p.Prime) (hlo : lo < p)
    (hgap : PrimeGap lo hi) : hi ≤ p := by
  by_contra! hhi
  exact hgap p (Finset.mem_Ico.mpr ⟨by omega, hhi⟩) hp

private theorem next_three_bounds {p q r s a b c d : ℕ}
    (hp : a ≤ p) (hprimes : q.Prime ∧ r.Prime ∧ s.Prime)
    (horder : p < q ∧ q < r ∧ r < s)
    (hgaps : PrimeGap a b ∧ PrimeGap b c ∧ PrimeGap c d) :
    b ≤ q ∧ c ≤ r ∧ d ≤ s := by
  have hq := prime_ge_of_gap hprimes.1 (hp.trans_lt horder.1) hgaps.1
  have hr := prime_ge_of_gap hprimes.2.1 (hq.trans_lt horder.2.1) hgaps.2.1
  exact ⟨hq, hr, prime_ge_of_gap hprimes.2.2 (hr.trans_lt horder.2.2) hgaps.2.2⟩

private theorem index_mono_exponent {p : ℕ} (hp : 1 < p) : Monotone (index p) := by
  have hp' : (1 : ℚ) < p := by exact_mod_cast hp
  have hpos : (0 : ℚ) < p := by linarith
  apply monotone_nat_of_le_succ
  intro e
  have hs : index p (e + 1) = index p e / (p : ℚ) + 1 := by
    unfold index
    simp only [powerSum, pow_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
    rw [div_div, add_div, div_self (mul_ne_zero (pow_ne_zero _ hpos.ne') hpos.ne')]
  have h := index_le_limitingIndex (e := e) hp
  rw [limitingIndex, le_div_iff₀ (sub_pos.mpr hp')] at h
  rw [hs, ← sub_le_iff_le_add, le_div_iff₀ hpos]
  nlinarith only [h]

/- The exact indices for three and five can be used with geometric ceilings
for the four larger prime powers. -/
private theorem exceeds_bound {n p q r s a b c d : ℕ} {A B : ℚ}
    (ha : n.Abundant) (hs : n.primeFactors.sort = [3, 5, p, q, r, s])
    (hA : index 3 (n.factorization 3) ≤ A) (hB : index 5 (n.factorization 5) ≤ B)
    (hlo : a ≤ p ∧ b ≤ q ∧ c ≤ r ∧ d ≤ s)
    (hmin : 1 < a ∧ 1 < b ∧ 1 < c ∧ 1 < d) :
    2 < A * B * (limitingIndex a * (limitingIndex b * (limitingIndex c * limitingIndex d))) := by
  have hcoords : PrimeCoordinates (primeCoordinates n) :=
    ⟨fun _ hx => (primeCoordinates_prime_pos hx).1, primeCoordinates_pairwise n⟩
  have hi : 2 < (divisorSum (primeCoordinates n) : ℚ) / (number (primeCoordinates n) : ℚ) := by
    rw [divisorSum_eq hcoords, show number (primeCoordinates n) = n from
      primeCoordinates_prod ha.pos.ne']
    exact Nat.abundant_iff_two_lt_abundancyIndex.mp ha
  rw [← coordinate_index_eq] at hi
  simp only [primeCoordinates, hs, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one] at hi
  have upper {u v : ℕ} (hu : 1 < u) (huv : u ≤ v) :
      index v (n.factorization v) ≤ limitingIndex u :=
    (index_le_limitingIndex (hu.trans_le huv)).trans (limitingIndex_antitone hu huv)
  have htail (u v w z : ℕ) :
      0 ≤ index u (n.factorization u) * (index v (n.factorization v) *
        (index w (n.factorization w) * index z (n.factorization z))) :=
    mul_nonneg (index_nonneg _ _) (mul_nonneg (index_nonneg _ _)
      (mul_nonneg (index_nonneg _ _) (index_nonneg _ _)))
  apply hi.trans_le
  rw [mul_assoc A B]
  refine mul_le_mul hA (mul_le_mul hB ?_ (htail p q r s) ((index_nonneg _ _).trans hB))
    (mul_nonneg (index_nonneg _ _) (htail p q r s)) ((index_nonneg _ _).trans hA)
  exact mul_le_mul (upper hmin.1 hlo.1)
    (mul_le_mul (upper hmin.2.1 hlo.2.1)
      (mul_le_mul (upper hmin.2.2.1 hlo.2.2.1) (upper hmin.2.2.2 hlo.2.2.2)
        (index_nonneg _ _) (limitingIndex_nonneg hmin.2.2.1))
      (mul_nonneg (index_nonneg _ _) (index_nonneg _ _)) (limitingIndex_nonneg hmin.2.1))
    (mul_nonneg (index_nonneg _ _) (mul_nonneg (index_nonneg _ _) (index_nonneg _ _)))
    (limitingIndex_nonneg hmin.1)

private theorem size_floor {n p q r s a b u v w z : ℕ} (hn : n ≠ 0)
    (hs : n.primeFactors.sort = [3, 5, p, q, r, s])
    (hA : a ≤ n.factorization 3) (hB : b ≤ n.factorization 5)
    (hlo : u ≤ p ∧ v ≤ q ∧ w ≤ r ∧ z ≤ s) :
    3 ^ a * 5 ^ b * u * v * w * z ≤ n := by
  have pow_lower {k l : ℕ} (hk : k ∈ n.primeFactors.sort) (hl : l ≤ k) :
      l ≤ k ^ n.factorization k := by
    have hm : k ∈ n.primeFactors := Finset.mem_sort _ |>.mp hk
    have hp := Nat.prime_of_mem_primeFactors hm
    have he := hp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hm)
    exact hl.trans (by simpa using Nat.pow_le_pow_right hp.pos (show 1 ≤ _ from he))
  have hnum := primeCoordinates_prod hn
  simp only [primeCoordinates, hs, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one] at hnum
  rw [← hnum]
  simp only [mul_assoc]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hA)
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hB)
      (Nat.mul_le_mul (pow_lower (by simp [hs]) hlo.1)
        (Nat.mul_le_mul (pow_lower (by simp [hs]) hlo.2.1)
          (Nat.mul_le_mul (pow_lower (by simp [hs]) hlo.2.2.1)
            (pow_lower (by simp [hs]) hlo.2.2.2)))))

private theorem forbid_abundant_triple {n p a b c : ℕ} (ha : n.Abundant)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient) (hc : n.primeFactors.card = 6)
    (hp : p.Prime) (hpg : 5 < p) (he : 0 < a ∧ 0 < b ∧ 0 < c)
    (hA : a ≤ n.factorization 3) (hB : b ≤ n.factorization 5)
    (hC : c ≤ n.factorization p)
    (hindex : 2 * number [(3, a), (5, b), (p, c)] < divisorSum [(3, a), (5, b), (p, c)]) :
    False := by
  have hp5 : Nat.Prime 5 := by decide
  have cop35 := Nat.coprime_pow_primes a b Nat.prime_three hp5 (by decide)
  have cop3p := Nat.coprime_pow_primes a c Nat.prime_three hp (by omega)
  have cop5p := Nat.coprime_pow_primes b c hp5 hp (by omega)
  have cop := Nat.coprime_mul_iff_left.mpr ⟨cop3p, cop5p⟩
  have hdiv : 3 ^ a * 5 ^ b * p ^ c ∣ n :=
    cop.mul_dvd_of_dvd_of_dvd
      (cop35.mul_dvd_of_dvd_of_dvd
        ((Nat.prime_three.pow_dvd_iff_le_factorization ha.pos.ne').mpr hA)
        ((hp5.pow_dvd_iff_le_factorization ha.pos.ne').mpr hB))
      ((hp.pow_dvd_iff_le_factorization ha.pos.ne').mpr hC)
  have heq : number [(3, a), (5, b), (p, c)] = 3 ^ a * 5 ^ b * p ^ c := by
    simp [number, mul_assoc]
  have hcoord : PrimeCoordinates [(3, a), (5, b), (p, c)] := by
    simp [PrimeCoordinates, List.pairwise_cons, Nat.prime_three, hp5, hp,
      hpg, show 3 < p by omega]
  have hab : (3 ^ a * 5 ^ b * p ^ c).Abundant := by
    rwa [Nat.abundant_iff_sum_divisors, ← heq, ← divisorSum_eq hcoord]
  have hs : (3 ^ a * 5 ^ b * p ^ c).primeFactors = {3, 5, p} := by
    rw [Nat.primeFactors_mul (by positivity) (pow_ne_zero _ hp.ne_zero),
      Nat.primeFactors_mul (by positivity) (by positivity),
      Nat.primeFactors_prime_pow he.1.ne' Nat.prime_three,
      Nat.primeFactors_prime_pow he.2.1.ne' hp5,
      Nat.primeFactors_prime_pow he.2.2.ne' hp]
    ext x
    simp
  have hsmall : (3 ^ a * 5 ^ b * p ^ c).primeFactors.card ≠ 6 := by
    rw [hs]
    simp [Finset.card_insert_of_notMem, show 3 ≠ p by omega, show 5 ≠ p by omega]
  exact proper_nondef_forbidden ha hprim hc hdiv hsmall hab

/- Four abundant divisors of the form 3^a · 5^b · 13^c restrict the
exponents when thirteen is the third prime. -/
private theorem thirteen_exponents {n : ℕ} (ha : n.Abundant)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient) (hc : n.primeFactors.card = 6)
    (h3 : 3 ≤ n.factorization 3) (h5 : 2 ≤ n.factorization 5) (h13 : 13 ∣ n) :
    n.factorization 3 ≤ 4 ∧ (n.factorization 3 = 4 → n.factorization 5 = 2) ∧
      (n.factorization 3 = 4 ∨ 3 ≤ n.factorization 5 → n.factorization 13 = 1) := by
  have hp13 : Nat.Prime 13 := by decide
  have he13 := hp13.factorization_pos_of_dvd ha.pos.ne' h13
  have forbid {a b c : ℕ} := forbid_abundant_triple (a := a) (b := b) (c := c)
    ha hprim hc hp13 (by decide)
  refine ⟨?_, ?_, ?_⟩
  · by_contra! hlarge
    exact forbid (a := 5) (b := 2) (c := 1) (by decide) hlarge h5 he13
      (by norm_num [number, divisorSum, powerSum])
  · intro he
    by_contra hlarge
    exact forbid (a := 4) (b := 3) (c := 1) (by decide) (by omega) (by omega) he13
      (by norm_num [number, divisorSum, powerSum])
  · intro he
    by_contra hlarge
    have he2 : 2 ≤ n.factorization 13 := by omega
    rcases he with he | he
    · exact forbid (a := 4) (b := 2) (c := 2) (by decide) (by omega) h5 he2
        (by norm_num [number, divisorSum, powerSum])
    · exact forbid (a := 3) (b := 3) (c := 2) (by decide) h3 he he2
        (by norm_num [number, divisorSum, powerSum])

def H1 : Prop :=
  ∀ n p q r s : ℕ, n < 10 ^ 21 → Odd n → n.Abundant →
    (∀ d ∈ n.properDivisors, d.Deficient) → ¬ 7 ∣ n →
    n.primeFactors.sort = [3, 5, p, q, r, s] →
    n.factorization 3 = 2 → n.factorization 5 = 1 → 11 ≤ p → p ≤ 19 → q ≤ 59 →
    n.Pseudoperfect

def H2 : Prop :=
  ∀ n p q r s : ℕ, n < 10 ^ 21 → Odd n → n.Abundant →
    (∀ d ∈ n.properDivisors, d.Deficient) → ¬ 7 ∣ n →
    n.primeFactors.sort = [3, 5, p, q, r, s] →
    n.factorization 3 = 2 → 2 ≤ n.factorization 5 → n.factorization 5 ≤ 22 →
    11 ≤ p → p ≤ 31 → (n.factorization 5 = 2 → p ≤ 29) → n.Pseudoperfect

def H3 : Prop :=
  ∀ n p q r s : ℕ, n < 10 ^ 21 → Odd n → n.Abundant →
    (∀ d ∈ n.properDivisors, d.Deficient) → ¬ 7 ∣ n →
    n.primeFactors.sort = [3, 5, p, q, r, s] →
    3 ≤ n.factorization 3 → n.factorization 3 ≤ 32 → n.factorization 5 = 1 →
    11 ≤ p → p ≤ 31 → (n.factorization 3 ≤ 4 → p ≤ 29) → n.Pseudoperfect

def H4 : Prop :=
  ∀ n p q r s : ℕ, n < 10 ^ 21 → Odd n → n.Abundant →
    (∀ d ∈ n.properDivisors, d.Deficient) → ¬ 7 ∣ n →
    n.primeFactors.sort = [3, 5, p, q, r, s] →
    3 ≤ n.factorization 3 → n.factorization 3 ≤ 30 →
    2 ≤ n.factorization 5 → n.factorization 5 ≤ 20 → 13 ≤ p → p ≤ 53 →
    (n.factorization 3 = 3 → p ≤ 43) →
    (n.factorization 3 = 4 ∨ n.factorization 5 = 2 → p ≤ 47) →
    (n.factorization 3 = 3 → n.factorization 5 = 2 → p ≤ 41) →
    (p = 13 → n.factorization 3 ≤ 4 ∧ (n.factorization 3 = 4 → n.factorization 5 = 2) ∧
      (n.factorization 3 = 4 ∨ 3 ≤ n.factorization 5 → n.factorization 13 = 1)) →
    n.Pseudoperfect

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H1_R1.H2 := by
  intro case1 case2 case3 case4 n hsize ho ha hprim hcard h3 h5 h7rule
  by_cases h7 : 7 ∣ n
  · exact sevenCase hsize ho ha hprim hcard h3 h5 h7 (h7rule h7)
  have h9 : 9 ∣ n := (Nat.prime_three.pow_dvd_iff_le_factorization
    (k := 2) ha.pos.ne').mpr h3
  have h3d : 3 ∣ n := (by decide : 3 ∣ 9).trans h9
  obtain ⟨p, q, r, s, hsort⟩ := sorted_three_five ho h3d h5 hcard
  have support {t : ℕ} (ht : t ∈ n.primeFactors.sort) : t.Prime ∧ t ∣ n := by
    have hm := (Finset.mem_sort _).mp ht
    exact ⟨Nat.prime_of_mem_primeFactors hm, Nat.dvd_of_mem_primeFactors hm⟩
  have hp := support (t := p) (by simp [hsort])
  have hq := support (t := q) (by simp [hsort])
  have hr := support (t := r) (by simp [hsort])
  have hs := support (t := s) (by simp [hsort])
  have hprimes := (show q.Prime ∧ r.Prime ∧ s.Prime from ⟨hq.1, hr.1, hs.1⟩)
  have hsorted := n.primeFactors.sortedLT_sort.pairwise
  rw [hsort] at hsorted
  have h5sort := List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2
  have hp5 := h5sort.1 p (by simp)
  have hp11 : 11 ≤ p := by
    have hp_ne7 : p ≠ 7 := fun he => h7 (he ▸ hp.2)
    by_contra! hp_lt
    interval_cases p <;> first | exact hp_ne7 rfl | norm_num at hp
  have hptail := List.pairwise_cons.mp h5sort.2
  have hqtail := List.pairwise_cons.mp hptail.2
  have horder : p < q ∧ q < r ∧ r < s :=
    ⟨hptail.1 q (by simp), hqtail.1 r (by simp),
      (List.pairwise_cons.mp hqtail.2).1 s (by simp)⟩
  have hmin : 11 ≤ p ∧ 13 ≤ q ∧ 17 ≤ r ∧ 19 ≤ s :=
    ⟨hp11, next_three_bounds hp11 hprimes horder (by decide)⟩
  have third_le (cap a b c d : ℕ) {A B : ℚ}
      (hA : index 3 (n.factorization 3) ≤ A) (hB : index 5 (n.factorization 5) ≤ B)
      (hgaps : PrimeGap cap a ∧ PrimeGap a b ∧ PrimeGap b c ∧ PrimeGap c d)
      (hlow : 1 < a ∧ 1 < b ∧ 1 < c ∧ 1 < d)
      (hcap : A * B * (limitingIndex a * (limitingIndex b * (limitingIndex c * limitingIndex d)))
        ≤ 2) : p ≤ cap := by
    by_contra! hbad
    have hlo := prime_ge_of_gap hp.1 hbad hgaps.1
    exact hcap.not_gt (exceeds_bound ha hsort hA hB
      ⟨hlo, next_three_bounds hlo hprimes horder hgaps.2⟩ hlow)
  have h5pos := (by decide : Nat.Prime 5).factorization_pos_of_dvd ha.pos.ne' h5
  have max3 : index 3 (n.factorization 3) ≤ 3 / 2 := by
    have h := index_le_limitingIndex (e := n.factorization 3) (by decide : 1 < 3)
    norm_num [limitingIndex] at h
    exact h
  have max5 : index 5 (n.factorization 5) ≤ 5 / 4 := by
    have h := index_le_limitingIndex (e := n.factorization 5) (by decide : 1 < 5)
    norm_num [limitingIndex] at h
    exact h
  have three2 (he : n.factorization 3 = 2) : index 3 (n.factorization 3) ≤ 13 / 9 := by
    norm_num [he, index, powerSum]
  have three3 (he : n.factorization 3 = 3) : index 3 (n.factorization 3) ≤ 40 / 27 := by
    norm_num [he, index, powerSum]
  have three4 (he : n.factorization 3 ≤ 4) : index 3 (n.factorization 3) ≤ 121 / 81 :=
    (index_mono_exponent (by decide) he).trans (by norm_num [index, powerSum])
  have five1 (he : n.factorization 5 = 1) : index 5 (n.factorization 5) ≤ 6 / 5 := by
    norm_num [he, index, powerSum]
  have five2 (he : n.factorization 5 = 2) : index 5 (n.factorization 5) ≤ 31 / 25 := by
    norm_num [he, index, powerSum]
  by_cases h3eq : n.factorization 3 = 2
  · by_cases h5eq : n.factorization 5 = 1
    · have hp19 := third_le 19 23 29 31 37 (three2 h3eq) (five1 h5eq)
        (by decide) (by decide) (by norm_num [limitingIndex])
      have hq59 : q ≤ 59 := by
        by_contra! hbad
        have hq61 : 61 ≤ q := prime_ge_of_gap hq.1 hbad (by decide)
        have hr67 : 67 ≤ r := prime_ge_of_gap hr.1 (hq61.trans_lt horder.2.1) (by decide)
        have hs71 : 71 ≤ s := prime_ge_of_gap hs.1 (hr67.trans_lt horder.2.2) (by decide)
        have h := exceeds_bound ha hsort (three2 h3eq) (five1 h5eq)
          ⟨hp11, hq61, hr67, hs71⟩ (by decide)
        norm_num [limitingIndex] at h
      exact case1 n p q r s hsize ho ha hprim h7 hsort h3eq h5eq hp11 hp19 hq59
    · have hb2 : 2 ≤ n.factorization 5 := by omega
      have hb22 : n.factorization 5 ≤ 22 := by
        by_contra! hbad
        have h := size_floor ha.pos.ne' hsort (a := 2) (b := 23) (by omega) hbad hmin
        norm_num at h hsize
        omega
      have hp31 := third_le 31 37 41 43 47 (three2 h3eq) max5
        (by decide) (by decide) (by norm_num [limitingIndex])
      have hp29 (he : n.factorization 5 = 2) := third_le 29 31 37 41 43
        (three2 h3eq) (five2 he) (by decide) (by decide) (by norm_num [limitingIndex])
      exact case2 n p q r s hsize ho ha hprim h7 hsort h3eq hb2 hb22 hp11 hp31 hp29
  · have ha3 : 3 ≤ n.factorization 3 := by omega
    by_cases h5eq : n.factorization 5 = 1
    · have ha32 : n.factorization 3 ≤ 32 := by
        by_contra! hbad
        have h := size_floor ha.pos.ne' hsort (a := 33) (b := 1) hbad (by omega) hmin
        norm_num at h hsize
        omega
      have hp31 := third_le 31 37 41 43 47 max3 (five1 h5eq)
        (by decide) (by decide) (by norm_num [limitingIndex])
      have hp29 (he : n.factorization 3 ≤ 4) := third_le 29 31 37 41 43
        (three4 he) (five1 h5eq) (by decide) (by decide) (by norm_num [limitingIndex])
      exact case3 n p q r s hsize ho ha hprim h7 hsort ha3 ha32 h5eq hp11 hp31 hp29
    · have hb2 : 2 ≤ n.factorization 5 := by omega
      have hp13 : 13 ≤ p := by
        have hp_ne11 : p ≠ 11 := by
          intro he
          have h11 := (by decide : Nat.Prime 11).factorization_pos_of_dvd ha.pos.ne'
            (he ▸ hp.2)
          exact forbid_abundant_triple ha hprim hcard
            (by decide : Nat.Prime 11) (by decide) (a := 3) (b := 2) (c := 1)
            (by decide) ha3 hb2 h11 (by norm_num [number, divisorSum, powerSum])
        exact prime_ge_of_gap hp.1 (by omega : 11 < p) (by decide)
      have hmin' : 13 ≤ p ∧ 17 ≤ q ∧ 19 ≤ r ∧ 23 ≤ s :=
        ⟨hp13, next_three_bounds hp13 hprimes horder (by decide)⟩
      have ha30 : n.factorization 3 ≤ 30 := by
        by_contra! hbad
        have h := size_floor ha.pos.ne' hsort (a := 31) (b := 2) hbad hb2 hmin'
        norm_num at h hsize
        omega
      have hb20 : n.factorization 5 ≤ 20 := by
        by_contra! hbad
        have h := size_floor ha.pos.ne' hsort (a := 3) (b := 21) ha3 hbad hmin'
        norm_num at h hsize
        omega
      have hp53 := third_le 53 59 61 67 71 max3 max5
        (by decide) (by decide) (by norm_num [limitingIndex])
      have hp43 (he : n.factorization 3 = 3) :=
        third_le 43 47 53 59 61 (three3 he) max5
          (by decide) (by decide) (by norm_num [limitingIndex])
      have hp47 (he : n.factorization 3 = 4 ∨ n.factorization 5 = 2) : p ≤ 47 := by
        rcases he with he | he
        · exact third_le 47 53 59 61 67 (three4 he.le) max5
            (by decide) (by decide) (by norm_num [limitingIndex])
        · exact third_le 47 53 59 61 67 max3 (five2 he)
            (by decide) (by decide) (by norm_num [limitingIndex])
      have hp41 (he3 : n.factorization 3 = 3) (he5 : n.factorization 5 = 2) :=
        third_le 41 43 47 53 59 (three3 he3) (five2 he5)
          (by decide) (by decide) (by norm_num [limitingIndex])
      exact case4 n p q r s hsize ho ha hprim h7 hsort ha3 ha30 hb2 hb20 hp13 hp53 hp43 hp47 hp41
        (fun he => thirteen_exponents ha hprim hcard ha3 hb2 (he ▸ hp.2))

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H1_R1_H2_R1
