import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The high-three-exponent, repeated-largest-prime branch is empty.

Write n = 3^a m with 3 not dividing m.  If n is odd primitive abundant,
a >= 20 and n < 10^21, then m < 286797199080 and 4*m < 3*sigma(m), while
3486784400*sigma(m) < 4649045868*m.  The final certificate excludes
all cofactors in this window with at least five distinct prime factors
and a repeated largest prime.  Each certificate chunk is checked in
Lean's kernel and connected to the original H4 assumptions below.

The basic prime-coordinate, divisor-sum and geometric-bound helpers are
adapted from AndrewRegnier's accepted odd_weird_prime_div proof (PR #15985,
commit 7c8768a85c7ce49bcc48a7187455b9b0f8c516a7).  The parent reduction
and H4 statement were contributed by artnoage (PR #97491).
The repeated-tail bounds, cofactor window, certificate checker, generated
certificate and final high-exponent bridge are new formalization here.
-/

namespace HighThreeCertificate

open Finset

abbrev Coordinates := List (ℕ × ℕ)

def powerSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => powerSum p e + p ^ (e + 1)

theorem powerSum_eq_sum (p e : ℕ) : powerSum p e = ∑ i ∈ range (e + 1), p ^ i := by
  induction e with
  | zero => simp [powerSum]
  | succ e ih => rw [powerSum, sum_range_succ, ih]

def number (fs : Coordinates) : ℕ := (fs.map fun (p, e) => p ^ e).prod

def divisorSum (fs : Coordinates) : ℕ := (fs.map fun (p, e) => powerSum p e).prod

def index (p e : ℕ) : ℚ := (powerSum p e : ℚ) / (p : ℚ) ^ e

def limitingIndex (p : ℕ) : ℚ := (p : ℚ) / ((p : ℚ) - 1)

structure Slot where
  prime : ℕ
  exponent : ℕ
  fixed : Bool

def Slot.Fits (s : Slot) (x : ℕ × ℕ) : Prop :=
  x.1.Prime ∧ s.prime = x.1 ∧ s.exponent ≤ x.2 ∧ (s.fixed = true → s.exponent = x.2)

def Slot.upper (s : Slot) : ℚ :=
  if s.fixed then index s.prime s.exponent else limitingIndex s.prime

def Slot.minimum (s : Slot) : ℕ × ℕ := (s.prime, s.exponent)

def TailFits : ℕ → Coordinates → Prop
  | _, [] => True
  | p, (q, e) :: qs => p ≤ q ∧ 2 < q ∧ q.Prime ∧ Odd q ∧ 0 < e ∧ TailFits (q + 2) qs

def tailUpper : ℕ → ℕ → ℚ
  | _, 0 => 1
  | p, r + 1 => limitingIndex p * tailUpper (p + 2) r

theorem index_le_limitingIndex {p e : ℕ} (hp : 1 < p) :
    index p e ≤ limitingIndex p := by
  have hpq : (1 : ℚ) < p := by exact_mod_cast hp
  have hpow : (0 : ℚ) < (p : ℚ) ^ e := pow_pos (by linarith) _
  unfold index limitingIndex
  rw [powerSum_eq_sum]
  push_cast
  rw [div_le_div_iff₀ hpow (sub_pos.mpr hpq), geom_sum_mul, pow_succ]
  linarith

theorem limitingIndex_antitone {p q : ℕ} (hp : 1 < p) (hpq : p ≤ q) :
    limitingIndex q ≤ limitingIndex p := by
  have hp' : (1 : ℚ) < p := by exact_mod_cast hp
  have hpq' : (p : ℚ) ≤ q := by exact_mod_cast hpq
  unfold limitingIndex
  rw [div_le_div_iff₀ (sub_pos.mpr (hp'.trans_le hpq')) (sub_pos.mpr hp')]
  nlinarith

theorem slot_index_le {s : Slot} {x : ℕ × ℕ} (h : s.Fits x) :
    index x.1 x.2 ≤ s.upper := by
  obtain ⟨hp, hs, _, he⟩ := h
  cases hf : s.fixed
  · simpa [Slot.upper, hf, hs] using (index_le_limitingIndex (e := x.2) hp.one_lt)
  · simp [Slot.upper, hf, hs, he hf]

theorem index_nonneg (p e : ℕ) : 0 ≤ index p e := by unfold index; positivity

theorem limitingIndex_nonneg {p : ℕ} (hp : 1 < p) : 0 ≤ limitingIndex p := by
  have hp' : (1 : ℚ) < p := by exact_mod_cast hp
  exact div_nonneg (by positivity) (sub_nonneg.mpr hp'.le)

theorem coordinate_index_eq (xs : Coordinates) :
    (xs.map fun x => index x.1 x.2).prod = (divisorSum xs : ℚ) / (number xs : ℚ) := by
  induction xs with
  | nil => simp [divisorSum, number]
  | cons x xs ih =>
    rcases x with ⟨p, e⟩
    simp only [List.map_cons, List.prod_cons, ih]
    simp only [index, divisorSum, number, List.map_cons, List.prod_cons, Nat.cast_mul,
      Nat.cast_pow, div_mul_div_comm]

theorem coordinate_prod_nonneg (xs : Coordinates) :
    0 ≤ (xs.map fun x => index x.1 x.2).prod := by
  induction xs with
  | nil => norm_num
  | cons x xs ih => exact mul_nonneg (index_nonneg _ _) ih

theorem slot_prod_upper {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) :
    (xs.map fun x => index x.1 x.2).prod ≤ (ss.map Slot.upper).prod := by
  induction h with
  | nil => simp
  | cons h₁ _ ih =>
    simp only [List.map_cons, List.prod_cons]
    refine mul_le_mul (slot_index_le h₁) ih ?_ ((index_nonneg _ _).trans (slot_index_le h₁))
    exact coordinate_prod_nonneg _

theorem tailUpper_nonneg {p : ℕ} (hp : 1 < p) (r : ℕ) : 0 ≤ tailUpper p r := by
  induction r generalizing p with
  | zero => simp [tailUpper]
  | succ r ih => exact mul_nonneg (limitingIndex_nonneg hp) (ih (by omega))

theorem tailUpper_antitone {p q : ℕ} (hp : 1 < p) (hpq : p ≤ q) (r : ℕ) :
    tailUpper q r ≤ tailUpper p r := by
  induction r generalizing p q with
  | zero => simp [tailUpper]
  | succ r ih =>
    exact mul_le_mul (limitingIndex_antitone hp hpq) (ih (by omega) (by omega))
      (tailUpper_nonneg (show 1 < q + 2 by omega) r) (limitingIndex_nonneg hp)

theorem tail_prod_upper {p : ℕ} {xs : Coordinates} (hp : 1 < p) (h : TailFits p xs) :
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

theorem tailFits_of_sorted {xs : Coordinates} {p : ℕ}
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

def PrimeCoordinates (xs : Coordinates) : Prop :=
  (∀ x ∈ xs, x.1.Prime) ∧ xs.Pairwise (fun x y => x.1 < y.1)

theorem number_cons (x : ℕ × ℕ) (xs : Coordinates) :
    number (x :: xs) = x.1 ^ x.2 * number xs := rfl

theorem number_append (xs ys : Coordinates) : number (xs ++ ys) = number xs * number ys := by
  simp [number, List.prod_append]

theorem divisorSum_append (xs ys : Coordinates) :
    divisorSum (xs ++ ys) = divisorSum xs * divisorSum ys := by
  simp [divisorSum, List.prod_append]

theorem number_pos {xs : Coordinates} (h : ∀ x ∈ xs, Nat.Prime x.1) : 0 < number xs := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    rw [number_cons]
    exact Nat.mul_pos (pow_pos (h x (by simp)).pos _)
      (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem divisorSum_eq {xs : Coordinates} (hs : PrimeCoordinates xs) :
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

theorem deficient_iff_divisorSum_lt {xs : Coordinates} (hs : PrimeCoordinates xs) :
    (number xs).Deficient ↔ divisorSum xs < 2 * number xs := by
  rw [divisorSum_eq hs, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  unfold Nat.Deficient
  omega

theorem slot_fits_split {s : Slot} {x : ℕ × ℕ} (h : s.Fits x) (hf : s.fixed = false) :
    ({s with fixed := true} : Slot).Fits x ∨ ({s with exponent := s.exponent + 1} : Slot).Fits x := by
  obtain ⟨hp, hq, he, _⟩ := h
  by_cases eq : s.exponent = x.2
  · exact Or.inl ⟨hp, hq, he, fun _ => eq⟩
  · exact Or.inr ⟨hp, hq, by dsimp; omega, by simp [hf]⟩

theorem minimum_dvd {ss : List Slot} {xs : Coordinates} (h : List.Forall₂ Slot.Fits ss xs) :
    number (ss.map Slot.minimum) ∣ number xs := by
  induction h with
  | nil => exact dvd_rfl
  | @cons s x ss xs hfit _ ih =>
    simp only [List.map_cons, number_cons, Slot.minimum, hfit.2.1]
    exact Nat.mul_dvd_mul (pow_dvd_pow _ hfit.2.2.1) ih

theorem exists_fit_of_mem {s : Slot} {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) (hm : s ∈ ss) : ∃ x ∈ xs, s.Fits x := by
  induction h with
  | nil => simp at hm
  | @cons t x ts xs hfit ht ih =>
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨x, by simp, hfit⟩
    · obtain ⟨y, hy, hsy⟩ := ih hm
      exact ⟨y, List.mem_cons_of_mem _ hy, hsy⟩

theorem minimum_valid {ss : List Slot} {xs : Coordinates}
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


end HighThreeCertificate

namespace HighThreeCertificate

open Finset

def LastRepeated : Coordinates → Prop
  | [] => True
  | [x] => 2 ≤ x.2
  | _ :: y :: ys => LastRepeated (y :: ys)

def tailMinimum : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, 1 => p * p
  | p, r + 2 => p * tailMinimum (p + 2) (r + 1)

theorem tailMinimum_mono {p q : ℕ} (h : p ≤ q) (r : ℕ) :
    tailMinimum p r ≤ tailMinimum q r := by
  induction r using Nat.twoStepInduction generalizing p q with
  | zero => simp [tailMinimum]
  | one => exact Nat.mul_le_mul h h
  | more r ih₁ ih₂ =>
    exact Nat.mul_le_mul h (ih₂ (by omega))

theorem tailMinimum_le_number {p : ℕ} {xs : Coordinates}
    (h : TailFits p xs) (rep : LastRepeated xs) : tailMinimum p xs.length ≤ number xs := by
  induction xs generalizing p with
  | nil => simp [tailMinimum,number]
  | cons x xs ih =>
    rcases x with ⟨q,e⟩
    obtain ⟨hpq,hq,hprime,hodd,he,ht⟩ := h
    cases xs with
    | nil =>
      have hx : p^2 ≤ q^e :=
        (Nat.pow_le_pow_left hpq 2).trans (Nat.pow_le_pow_right (by omega) rep)
      simpa [tailMinimum, number, pow_two] using hx
    | cons y ys =>
      have first : p ≤ q^e := hpq.trans (Nat.le_self_pow he.ne' q)
      have rest := (tailMinimum_mono (p:=p+2) (q:=q+2) (by omega) (y::ys).length).trans (ih ht rep)
      exact Nat.mul_le_mul first rest

theorem powerSum_ge_pow (p e : ℕ) : p^e ≤ powerSum p e := by
  cases e with
  | zero => simp [powerSum]
  | succ e => rw [powerSum]; omega

theorem index_one_le {p : ℕ} (hp : 0<p) (e : ℕ) : (1:ℚ) ≤ index p e := by
  have pos : (0:ℚ)<(p:ℚ)^e := pow_pos (by exact_mod_cast hp) _
  rw [index,le_div_iff₀ pos,one_mul]
  exact_mod_cast powerSum_ge_pow p e

theorem coordinate_one_le {xs : Coordinates} (h : ∀ x ∈ xs, 0<x.1) :
    (1:ℚ) ≤ (xs.map fun x => index x.1 x.2).prod := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simpa only [List.map_cons,List.prod_cons,one_mul] using
      mul_le_mul (index_one_le (h x (by simp)) x.2)
        (ih (fun y hy => h y (by simp [hy]))) (by norm_num : (0:ℚ)≤1)
        (index_nonneg x.1 x.2)

theorem tail_primes {p : ℕ} {xs : Coordinates} (h : TailFits p xs) :
    ∀ x ∈ xs, x.1.Prime := by
  induction xs generalizing p with
  | nil => simp
  | cons x xs ih =>
    rcases x with ⟨q,e⟩
    obtain ⟨_,_,hq,_,_,ht⟩ := h
    simpa using And.intro hq (ih ht)

theorem powerSum_succ_mul (p e : ℕ) : powerSum p (e+1)=p*powerSum p e+1 := by
  induction e with
  | zero => simp [powerSum,Nat.add_comm]
  | succ e ih =>
    calc
      powerSum p (e+1+1)=powerSum p (e+1)+p^(e+1+1) := rfl
      _=p*powerSum p e+1+p^(e+1)*p := by rw [ih,pow_succ]
      _=p*(powerSum p e+p^(e+1))+1 := by ring
      _=p*powerSum p (e+1)+1 := rfl

theorem index_mono_exponent {p : ℕ} (hp : 0<p) : Monotone (index p) := by
  apply monotone_nat_of_le_succ
  intro e
  have hpow : (0:ℚ)<(p:ℚ)^e := pow_pos (by exact_mod_cast hp) _
  have hpq : (0:ℚ)<p := by exact_mod_cast hp
  rw [index,index,powerSum_succ_mul]
  push_cast
  rw [pow_succ,div_le_div_iff₀ hpow (mul_pos hpow hpq)]
  nlinarith

theorem index_antitone_base {p q e : ℕ} (hp : 0<p) (hpq : p≤q) :
    index q e ≤ index p e := by
  have hpq' : (p:ℚ)≤q := by exact_mod_cast hpq
  have pp : (0:ℚ)<p := by exact_mod_cast hp
  have qq : (0:ℚ)<q := lt_of_lt_of_le pp hpq'
  have asSum (p e : ℕ) (hp : (0:ℚ)<p) :
      index p e = ∑ j ∈ range (e+1), (1/(p:ℚ))^j := by
    induction e with
    | zero => simp [index,powerSum]
    | succ e ih =>
      rw [sum_range_succ,←ih]
      dsimp [index]
      rw [powerSum_succ_mul]
      push_cast
      have hp0 : (p:ℚ)≠0 := ne_of_gt hp
      rw [one_div_pow,pow_succ]
      field_simp
  rw [asSum p e pp,asSum q e qq]
  apply sum_le_sum
  intro j hj
  exact pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le pp hpq') _

def tailNum : ℕ → ℕ → ℕ
  | _,0 => 1
  | p,r+1 => p*tailNum (p+2) r

def tailDen : ℕ → ℕ → ℕ
  | _,0 => 1
  | p,r+1 => (p-1)*tailDen (p+2) r

theorem tailDen_pos {p : ℕ} (hp : 1<p) (r : ℕ) : 0<tailDen p r := by
  induction r generalizing p with
  | zero => simp [tailDen]
  | succ r ih => exact Nat.mul_pos (by omega) (ih (by omega))

theorem tailUpper_eq {p : ℕ} (hp : 1<p) (r : ℕ) :
    tailUpper p r = (tailNum p r:ℚ)/(tailDen p r:ℚ) := by
  induction r generalizing p with
  | zero => simp [tailUpper,tailNum,tailDen]
  | succ r ih =>
    rw [tailUpper,ih (by omega)]
    simp only [limitingIndex,tailNum,tailDen,Nat.cast_mul,Nat.cast_sub (by omega : 1≤p),Nat.cast_one,
      div_mul_div_comm]

def Admissible (n s : ℕ) : Prop :=
  0<n ∧ n<286797199080 ∧ 4*n<3*s ∧ 3486784400*s<4649045868*n

theorem admissible_bounds {n s : ℕ} (h : Admissible n s) :
    (4:ℚ)/3 < (s:ℚ)/n ∧ (s:ℚ)/n < (4649045868:ℚ)/3486784400 := by
  have np : (0:ℚ)<n := by exact_mod_cast h.1
  constructor
  · rw [div_lt_div_iff₀ (by norm_num) np]
    exact_mod_cast (by simpa [Nat.mul_comm] using h.2.2.1 : 4*n < s*3)
  · rw [div_lt_div_iff₀ np (by norm_num)]
    exact_mod_cast (by simpa [Nat.mul_comm] using h.2.2.2 : s*3486784400 < 4649045868*n)

inductive State where
  | search (n s p r : ℕ)
  | power (n s p e r : ℕ)
  deriving DecidableEq

def State.Closed : State → Prop
  | .search n s p r => ∀ xs, 1<p → TailFits p xs → xs.length=r → LastRepeated xs →
      ¬Admissible (n*number xs) (s*divisorSum xs)
  | .power n s p e r => ∀ a xs, 1<p → e≤a → TailFits (p+2) xs → xs.length=r →
      LastRepeated ((p,a)::xs) → ¬Admissible (n*p^a*number xs) (s*powerSum p a*divisorSum xs)

theorem prefix_ratio (n s : ℕ) (xs : Coordinates) :
    (s*divisorSum xs:ℕ)/((n*number xs:ℕ):ℚ) =
      (s:ℚ)/n * (xs.map fun x => index x.1 x.2).prod := by
  rw [coordinate_index_eq]
  push_cast
  rw [div_mul_div_comm]

theorem power_ratio (n s p a : ℕ) (xs : Coordinates) :
    (s*powerSum p a*divisorSum xs:ℕ)/((n*p^a*number xs:ℕ):ℚ) =
      (s:ℚ)/n * index p a * (xs.map fun x => index x.1 x.2).prod := by
  rw [coordinate_index_eq]
  simp only [index,Nat.cast_mul,Nat.cast_pow,div_mul_div_comm]

theorem ratio_high {n s : ℕ} (hn : 0<n) (h : 4649045868*n ≤ 3486784400*s) :
    (4649045868:ℚ)/3486784400 ≤ (s:ℚ)/n := by
  rw [div_le_div_iff₀ (by norm_num) (by exact_mod_cast hn)]
  exact_mod_cast (by simpa [Nat.mul_comm] using h : 4649045868*n ≤ s*3486784400)

theorem ratio_low {n s : ℕ} (hn : 0<n) (h : 3*s≤4*n) :
    (s:ℚ)/n ≤ (4:ℚ)/3 := by
  rw [div_le_div_iff₀ (by exact_mod_cast hn) (by norm_num)]
  exact_mod_cast (by simpa [Nat.mul_comm] using h : s*3 ≤ 4*n)

theorem close_search_size {n s p r : ℕ} (h : 286797199080≤n*tailMinimum p r) :
    (State.search n s p r).Closed := by
  intro xs hp ht hr hl ha
  have bound := Nat.mul_le_mul_left n (tailMinimum_le_number ht hl)
  rw [hr] at bound
  exact ha.2.1.not_ge (h.trans bound)

theorem close_power_size {n s p e r : ℕ} (h : 286797199080≤n*p^e*tailMinimum (p+2) r) :
    (State.power n s p e r).Closed := by
  intro a xs hp he ht hr hl ha
  have hl' : LastRepeated xs := by cases xs <;> simp_all [LastRepeated]
  have bound := Nat.mul_le_mul
    (Nat.mul_le_mul_left n (Nat.pow_le_pow_right (show 0<p by omega) he)) (tailMinimum_le_number ht hl')
  rw [hr] at bound
  exact ha.2.1.not_ge (h.trans bound)

theorem close_search_high {n s p r : ℕ} (h : 4649045868*n≤3486784400*s) :
    (State.search n s p r).Closed := by
  intro xs hp ht hr hl ha
  have np : 0<n := Nat.pos_of_mul_pos_right ha.1
  have one := coordinate_one_le (fun x hx => (tail_primes ht x hx).pos)
  have bound : (s:ℚ)/n ≤ (s*divisorSum xs:ℕ)/((n*number xs:ℕ):ℚ) := by
    rw [prefix_ratio]
    simpa using mul_le_mul_of_nonneg_left one (show 0≤(s:ℚ)/n by positivity)
  exact (admissible_bounds ha).2.not_ge ((ratio_high np h).trans bound)

theorem close_power_high {n s p e r : ℕ}
    (h : 4649045868*(n*p^e)≤3486784400*(s*powerSum p e)) :
    (State.power n s p e r).Closed := by
  intro a xs hp he ht hr hl ha
  have np : 0<n := Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right ha.1)
  have one := coordinate_one_le (fun x hx => (tail_primes ht x hx).pos)
  have npp : 0<n*p^e := Nat.mul_pos np (pow_pos (by omega) _)
  have hhigh := ratio_high npp h
  have bound : (s*powerSum p e:ℕ)/((n*p^e:ℕ):ℚ) ≤
      (s*powerSum p a*divisorSum xs:ℕ)/((n*p^a*number xs:ℕ):ℚ) := by
    rw [power_ratio]
    push_cast
    change (s:ℚ)*powerSum p e / ((n:ℚ)*(p:ℚ)^e) ≤ _
    rw [←div_mul_div_comm]
    change (s:ℚ)/n*index p e ≤ _
    have m := mul_le_mul_of_nonneg_left (index_mono_exponent (by omega : 0<p) he)
      (show 0≤(s:ℚ)/n by positivity)
    have htail : (s:ℚ)/n*index p a ≤ (s:ℚ)/n*index p a*(xs.map fun x => index x.1 x.2).prod := by
      simpa using (mul_le_mul_of_nonneg_left one (mul_nonneg (show 0≤(s:ℚ)/n by positivity) (index_nonneg p a)))
    exact m.trans htail
  exact (admissible_bounds ha).2.not_ge (hhigh.trans bound)

theorem close_search_low {n s p r : ℕ} (h : 3*(s*tailNum p r)≤4*(n*tailDen p r)) :
    (State.search n s p r).Closed := by
  intro xs hp ht hr hl ha
  have np : 0<n := Nat.pos_of_mul_pos_right ha.1
  have dp : 0<n*tailDen p r := Nat.mul_pos np (tailDen_pos hp r)
  have low := ratio_low dp h
  have bound : (s*divisorSum xs:ℕ)/((n*number xs:ℕ):ℚ) ≤
      (s*tailNum p r:ℕ)/((n*tailDen p r:ℕ):ℚ) := by
    rw [prefix_ratio]
    have tail := tail_prod_upper hp ht
    rw [hr,tailUpper_eq hp] at tail
    simpa only [div_mul_div_comm,Nat.cast_mul] using
      mul_le_mul_of_nonneg_left tail (show 0≤(s:ℚ)/n by positivity)
  exact (admissible_bounds ha).1.not_ge (bound.trans low)

theorem close_power_low {n s p e r : ℕ}
    (h : 3*(s*p*tailNum (p+2) r)≤4*(n*(p-1)*tailDen (p+2) r)) :
    (State.power n s p e r).Closed := by
  intro a xs hp he ht hr hl ha
  have np : 0<n := Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right ha.1)
  have dp : 0<n*(p-1)*tailDen (p+2) r :=
    Nat.mul_pos (Nat.mul_pos np (by omega)) (tailDen_pos (by omega) r)
  have low := ratio_low dp h
  have bound : (s*powerSum p a*divisorSum xs:ℕ)/((n*p^a*number xs:ℕ):ℚ) ≤
      (s*p*tailNum (p+2) r:ℕ)/((n*(p-1)*tailDen (p+2) r:ℕ):ℚ) := by
    rw [power_ratio]
    have tail := tail_prod_upper (show 1<p+2 by omega) ht
    rw [hr] at tail
    have m := mul_le_mul (index_le_limitingIndex (e:=a) hp) tail
      (coordinate_prod_nonneg xs) (limitingIndex_nonneg hp)
    have full := mul_le_mul_of_nonneg_left m (show 0≤(s:ℚ)/n by positivity)
    rw [tailUpper_eq (by omega)] at full
    simpa only [limitingIndex,mul_assoc,div_mul_div_comm,Nat.cast_mul,
      Nat.cast_sub (by omega : 1≤p),Nat.cast_one] using full
  exact (admissible_bounds ha).1.not_ge (bound.trans low)

theorem close_power_split {n s p e r : ℕ}
    (fix : (State.search (n*p^e) (s*powerSum p e) (p+2) r).Closed)
    (more : (State.power n s p (e+1) r).Closed) :
    (State.power n s p e r).Closed := by
  intro a xs hp he ht hr hl ha
  by_cases eq : e=a
  · subst a
    have hl' : LastRepeated xs := by cases xs <;> simp_all [LastRepeated]
    exact fix xs (by omega) ht hr hl' ha
  · exact more a xs hp (by omega) ht hr hl ha

theorem close_search_split {n s p r : ℕ} (po : Odd p)
    (skip : (State.search n s (p+2) (r+1)).Closed)
    (take : p.Prime → (State.power n s p (if r=0 then 2 else 1) r).Closed) :
    (State.search n s p (r+1)).Closed := by
  intro xs hp ht hr hl ha
  cases xs with
  | nil => simp at hr
  | cons x xs =>
    rcases x with ⟨q,a⟩
    obtain ⟨hpq,hq,hprime,ho,he,hrest⟩ := ht
    have hr' : xs.length=r := by simpa using hr
    by_cases eq : q=p
    · subst q
      have emin : (if r=0 then 2 else 1)≤a := by
        split
        next h => have : xs=[] := List.eq_nil_iff_length_eq_zero.mpr (hr'.trans h); simpa [this,LastRepeated] using hl
        next _ => omega
      have closed := take hprime a xs hp emin hrest hr' hl
      apply closed
      simpa only [number_cons,divisorSum,List.map_cons,List.prod_cons,mul_assoc] using ha
    · have next : p+2≤q := by
        obtain ⟨u,hu⟩ := po
        obtain ⟨v,hv⟩ := ho
        omega
      exact skip ((q,a)::xs) (by omega) ⟨next,hq,hprime,ho,he,hrest⟩ hr hl ha

theorem close_search_jump {n s p r B : ℕ} (po : Odd B) (_pb : p≤B)
    (bound : 4649045868*(n*B^(if r=0 then 2 else 1)) ≤
      3486784400*(s*powerSum B (if r=0 then 2 else 1)))
    (after : (State.search n s (B+2) (r+1)).Closed) :
    (State.search n s p (r+1)).Closed := by
  intro xs hp ht hr hl ha
  cases xs with
  | nil => simp at hr
  | cons x xs =>
    rcases x with ⟨q,a⟩
    obtain ⟨hpq,hq,hprime,ho,he,hrest⟩ := ht
    have hr' : xs.length=r := by simpa using hr
    by_cases small : q≤B
    · have emin : (if r=0 then 2 else 1)≤a := by
        split
        next h => have : xs=[] := List.eq_nil_iff_length_eq_zero.mpr (hr'.trans h); simpa [this,LastRepeated] using hl
        next _ => omega
      have ha' : Admissible (n*q^a*number xs) (s*powerSum q a*divisorSum xs) := by
        simpa only [number_cons,divisorSum,List.map_cons,List.prod_cons,mul_assoc] using ha
      have np : 0<n := Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right ha'.1)
      have bp : 0<B := by omega
      have high := ratio_high (Nat.mul_pos np (pow_pos bp _)) bound
      have mono := (index_antitone_base hprime.pos small (e:=if r=0 then 2 else 1)).trans
        (index_mono_exponent hprime.pos emin)
      have one := coordinate_one_le (fun x hx => (tail_primes hrest x hx).pos)
      have lower : (s*powerSum B (if r=0 then 2 else 1):ℕ)/((n*B^(if r=0 then 2 else 1):ℕ):ℚ) ≤
          (s*powerSum q a*divisorSum xs:ℕ)/((n*q^a*number xs:ℕ):ℚ) := by
        rw [power_ratio]
        push_cast
        rw [←div_mul_div_comm]
        change (s:ℚ)/n*index B (if r=0 then 2 else 1) ≤ _
        have m := mul_le_mul_of_nonneg_left mono (show 0≤(s:ℚ)/n by positivity)
        have t : (s:ℚ)/n*index q a ≤ (s:ℚ)/n*index q a*(xs.map fun x => index x.1 x.2).prod := by
          simpa using (mul_le_mul_of_nonneg_left one (mul_nonneg (show 0≤(s:ℚ)/n by positivity) (index_nonneg q a)))
        exact m.trans t
      exact (admissible_bounds ha').2.not_ge (high.trans lower)
    · have next : B+2≤q := by
        obtain ⟨u,hu⟩ := po
        obtain ⟨v,hv⟩ := ho
        omega
      exact after ((q,a)::xs) (by omega) ⟨next,hq,hprime,ho,he,hrest⟩ hr hl ha

inductive Certificate where
  | done
  | exponent (fixed higher : Certificate)
  | prime (skip take : Certificate)
  | jump (bound : ℕ) (rest : Certificate)
  | solved (state : State) (proof : state.Closed)

def checkBounds : State → Bool
  | .search n s p r =>
      decide (286797199080≤n*tailMinimum p r) ||
      decide (4649045868*n≤3486784400*s) ||
      decide (3*(s*tailNum p r)≤4*(n*tailDen p r))
  | .power n s p e r =>
      decide (286797199080≤n*p^e*tailMinimum (p+2) r) ||
      decide (4649045868*(n*p^e)≤3486784400*(s*powerSum p e)) ||
      decide (3*(s*p*tailNum (p+2) r)≤4*(n*(p-1)*tailDen (p+2) r))

def checkCertificate : State → Certificate → Bool
  | st, .done => checkBounds st
  | st, .solved other _ => decide (st=other)
  | .power n s p e r, .exponent fixed higher =>
      checkCertificate (.search (n*p^e) (s*powerSum p e) (p+2) r) fixed &&
      checkCertificate (.power n s p (e+1) r) higher
  | .search n s p (r+1), .prime skip take =>
      decide (Odd p) && checkCertificate (.search n s (p+2) (r+1)) skip &&
      (if p.Prime then checkCertificate (.power n s p (if r=0 then 2 else 1) r) take else true)
  | .search n s p (r+1), .jump B rest =>
      decide (Odd B) && decide (p≤B) &&
      decide (4649045868*(n*B^(if r=0 then 2 else 1)) ≤
        3486784400*(s*powerSum B (if r=0 then 2 else 1))) &&
      checkCertificate (.search n s (B+2) (r+1)) rest
  | _, _ => false

theorem checkBounds_sound {st : State} (h : checkBounds st = true) : st.Closed := by
  cases st with
  | search n s p r =>
    simp only [checkBounds,Bool.or_eq_true,decide_eq_true_eq] at h
    rcases h with (h|h)|h
    · exact close_search_size h
    · exact close_search_high h
    · exact close_search_low h
  | power n s p e r =>
    simp only [checkBounds,Bool.or_eq_true,decide_eq_true_eq] at h
    rcases h with (h|h)|h
    · exact close_power_size h
    · exact close_power_high h
    · exact close_power_low h

theorem checkCertificate_sound (cert : Certificate) (st : State)
    (h : checkCertificate st cert = true) : st.Closed := by
  induction cert generalizing st with
  | done => exact checkBounds_sound h
  | solved other proof =>
    simp only [checkCertificate,decide_eq_true_eq] at h
    exact h ▸ proof
  | exponent fixed higher ih₁ ih₂ =>
    cases st with
    | search n s p r => simp [checkCertificate] at h
    | power n s p e r =>
      simp only [checkCertificate,Bool.and_eq_true] at h
      exact close_power_split (ih₁ _ h.1) (ih₂ _ h.2)
  | prime skip take ih₁ ih₂ =>
    cases st with
    | power n s p e r => simp [checkCertificate] at h
    | search n s p r =>
      cases r with
      | zero => simp [checkCertificate] at h
      | succ r =>
        simp only [checkCertificate,Bool.and_eq_true,decide_eq_true_eq] at h
        apply close_search_split h.1.1 (ih₁ _ h.1.2)
        intro pp
        exact ih₂ _ (by simpa only [if_pos pp] using h.2)
  | jump B rest ih =>
    cases st with
    | power n s p e r => simp [checkCertificate] at h
    | search n s p r =>
      cases r with
      | zero => simp [checkCertificate] at h
      | succ r =>
        simp only [checkCertificate,Bool.and_eq_true,decide_eq_true_eq] at h
        exact close_search_jump h.1.1.1 h.1.1.2 h.1.2 (ih _ h.2)

end HighThreeCertificate

namespace HighThreeCertificate
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk0 : Certificate := (P (P (P D (E (P D (E (P (P D (E D (E (J 25 D) D))) D) (E (P (P D (E (J 25 D) (E (J 27 D) D))) D) (E (P (P D (E (J 25 D) D)) D) D)))) (E (P (P D D) (E (P (P D (E (J 25 D) (E (J 27 D) D))) D) (E (P (P D (E (J 27 D) D)) D) D))) (E (P (P D D) (E (P (P D (E (J 25 D) D)) D) D)) D)))) D) (E (P (P (P (P (P D (E (P D D) (E (P D D) D))) D) (E (P (P (P (P (P D (E D (E (J 31 D) D))) D) D) (E (J 39 D) (E (J 43 D) (E (J 43 D) D)))) D) (E (P (P (P (P (P D (E (J 31 D) D)) D) D) (E (J 43 D) (E (J 47 D) D))) D) (E (P (P (P (P D D) D) (E (J 45 D) D)) D) D)))) (E (P (P (P (P (P (P (P D (E (J 33 D) (E (J 33 D) D))) (E (J 35 D) (E (J 37 D) D))) D) D) (E (J 51 D) (E (J 57 D) (E (J 57 D) D)))) D) (E (J 95 D) (E (J 125 D) (E (J 127 D) D)))) (E (P (P (P (P (P (P (P (P D D) (E (J 37 D) D)) (E (J 39 D) D)) D) D) (E (J 61 D) (E (J 69 D) D))) D) (E (J 137 D) (E (J 213 D) D))) (E (P (P (P (P (P (P (P D (E (J 37 D) D)) (E (J 41 D) D)) D) D) (E (J 63 D) D)) D) (E (J 141 D) D)) D)))) D) (E (P (P (P (P (P (P D D) (E (P (P D D) D) (E (P (P D D) D) D))) D) (E (P (P (P (P (P (P D (E (J 33 D) D)) (E (J 35 D) D)) D) D) (E (J 51 D) (E (J 55 D) D))) D) (E (P (P (P (P (P (P D (E (J 35 D) D)) (E (J 39 D) D)) D) D) (E (J 59 D) D)) D) D))) (E (P (P (P (P (P (P (P (P (P D D) D) (E (J 41 D) D)) (E (J 43 D) (E (J 47 D) D))) D) D) (E (J 71 D) (E (J 83 D) D))) D) (E (J 197 D) (E (J 407 D) D))) (E (P (P (P (P (P (P (P (P (P D D) D) (E (J 47 D) D)) (E (J 51 D) D)) D) D) (E (J 95 D) D)) D) (E (J 549 D) D)) D))) D) (E (P (P (P (P (P (P D D) (E (P (P D D) D) D)) D) (E (P (P (P (P (P (P D (E (J 33 D) D)) (E (J 35 D) D)) D) D) (E (J 51 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P D D) D) (E (J 41 D) D)) (E (J 45 D) D)) D) D) (E (J 75 D) D)) D) (E (J 213 D) D)) D)) D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk0 : (State.search 121 133 13 4).Closed :=
  checkCertificate_sound cert_chunk0 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1 : Certificate := (P (P (P D (E (P D (E (P D D) (E (P D D) (E (P D D) (E (P D D) D))))) (E (P D (E (P D D) (E (P D D) (E (P D D) D)))) (E (P D (E (P D D) (E (P D D) D))) (E (P D (E (P D D) D)) D))))) D) (E (P (P (P (P D D) (E (P (P (P D D) (E (J 31 D) (E (J 31 D) (E (J 31 D) D)))) D) (E (P (P (P (P D D) D) (E (J 33 D) (E (J 35 D) D))) D) (E (P (P (P (P D D) D) (E (J 33 D) D)) D) (E (P (P D (E (J 33 D) D)) D) D))))) (E (P (P (P (P (P D D) D) (E (J 37 D) (E (J 39 D) (E (J 39 D) D)))) D) (E (J 55 D) (E (J 65 D) (E (J 65 D) (E (J 65 D) D))))) (E (P (P (P (P (P (P D (E (J 31 D) (E (J 31 D) D))) D) D) (E (J 41 D) (E (J 45 D) D))) D) (E (J 67 D) (E (J 81 D) (E (J 83 D) D)))) (E (P (P (P (P (P (P D (E (J 31 D) D)) D) D) (E (J 43 D) (E (J 45 D) D))) D) (E (J 67 D) (E (J 83 D) D))) (E (P (P (P (P (P D D) D) (E (J 43 D) D)) D) (E (J 67 D) D)) D))))) D) (E (P (P (P (P (P D (E (P D D) (E (P D D) D))) D) (E (P (P (P (P D D) D) (E (J 37 D) (E (J 39 D) (E (J 39 D) D)))) D) (E (P (P (P (P (P D (E D D)) D) D) (E (J 41 D) (E (J 43 D) D))) D) (E (P (P (P D D) (E (J 41 D) D)) D) D)))) (E (P (P (P (P (P (P D (E (J 33 D) (E (J 35 D) D))) D) D) (E (J 47 D) (E (J 51 D) (E (J 51 D) D)))) D) (E (J 79 D) (E (J 99 D) (E (J 101 D) D)))) (E (P (P (P (P (P (P (P D (E (J 35 D) D)) (E (J 37 D) D)) D) D) (E (J 55 D) (E (J 61 D) D))) D) (E (J 107 D) (E (J 147 D) D))) (E (P (P (P (P (P (P D (E (J 37 D) D)) D) D) (E (J 55 D) D)) D) (E (J 109 D) D)) D)))) D) (E (P (P (P (P (P D (E (P D D) (E (P D D) D))) D) (E (P (P (P (P D D) D) (E (J 37 D) (E (J 39 D) D))) D) (E (P (P (P (P (P D (E D D)) D) D) (E (J 41 D) D)) D) D))) (E (P (P (P (P (P (P (P D (E D D)) (E (J 33 D) D)) D) D) (E (J 47 D) (E (J 51 D) D))) D) (E (J 81 D) (E (J 103 D) D))) (E (P (P (P (P (P (P (P D (E (J 35 D) D)) (E (J 37 D) D)) D) D) (E (J 57 D) D)) D) (E (J 111 D) D)) D))) D) (E (P (P (P (P (P D (E (P D D) D)) D) (E (P (P (P (P D D) D) (E (J 37 D) D)) D) D)) (E (P (P (P (P (P (P (P D (E D D)) (E (J 33 D) D)) D) D) (E (J 47 D) D)) D) (E (J 81 D) D)) D)) D) D)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1 : (State.search 11 12 13 4).Closed :=
  checkCertificate_sound cert_chunk1 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk2 : Certificate := (P (P (P (P (P (P D (E (P D (E D (E (J 33 D) (E (J 33 D) D)))) (E (P D (E (J 33 D) (E (J 33 D) D))) (E (P D (E (J 33 D) D)) D)))) D) D) (E (P (P (P (P (P (P D D) D) (E (J 43 D) (E (J 45 D) (E (J 45 D) D)))) (E (J 49 D) (E (J 51 D) (E (J 51 D) D)))) D) D) (E (P (P (P (P (P (P (P D (E (J 39 D) (E (J 39 D) D))) D) D) (E (J 47 D) (E (J 49 D) D))) (E (J 53 D) (E (J 57 D) D))) D) D) (E (P (P (P (P (P (P (P D (E (J 39 D) D)) D) D) (E (J 47 D) D)) (E (J 53 D) D)) D) D) D)))) D) (E (J 21 (P (P (P (P (P (P (P (P (P (P (P D (E D (E (J 45 D) D))) (E (J 45 D) (E (J 47 D) D))) D) (E (J 53 D) (E (J 55 D) (E (J 55 D) D)))) D) D) (E (J 71 D) (E (J 77 D) (E (J 77 D) D)))) (E (J 85 D) (E (J 93 D) (E (J 93 D) D)))) D) D) (E (J 319 D) (E (J 751 D) (E (J 799 D) D))))) (E (J 21 (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 49 D) (E (J 51 D) D))) (E (J 53 D) (E (J 53 D) D))) D) (E (J 61 D) (E (J 63 D) D))) D) D) (E (J 87 D) (E (J 97 D) D))) (E (J 109 D) (E (J 125 D) D))) D) D) (E (J 1955 D) D))) (E (J 21 (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 49 D) D)) (E (J 53 D) D)) D) (E (J 61 D) D)) D) D) (E (J 89 D) D)) (E (J 111 D) D)) D) D) (E (J 2679 D) D))) (E (J 21 (P (P D D) (E (J 2733 D) D))) D)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk2 : (State.search 119 144 19 3).Closed :=
  checkCertificate_sound cert_chunk2 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk3 : Certificate := (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 45 D) (E (J 47 D) (E (J 47 D) D)))) D) D) (E (P (P (P (P (P D (E (J 43 D) (E (J 43 D) D))) D) (E (J 47 (P D D)) (E (J 49 D) D))) D) D) (E (P (P (P (P (P D (E (J 43 D) D)) D) (E (J 49 D) D)) D) D) D)))) (E (P (P (P (P (P (P D (E (J 45 D) (E (J 47 D) D))) D) (E (J 51 D) (E (J 53 D) (E (J 53 D) D)))) D) D) (E (J 69 D) (E (J 75 D) (E (J 75 D) D)))) (E (P (P (P (P (P (P (P D (E (J 45 D) (E (J 47 D) D))) (E (J 47 D) (E (J 49 D) D))) D) (E (J 55 D) (E (J 57 D) D))) D) D) (E (J 75 D) (E (J 81 D) D))) (E (P (P (P (P (P (P (P D (E (J 45 D) D)) (E (J 47 D) D)) D) (E (J 55 D) D)) D) D) (E (J 75 D) D)) D)))) D) D) (E (J 25 (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 61 D) (E (J 63 D) D))) D) (E (J 69 D) (E (J 71 D) D))) (E (J 75 D) (E (J 77 D) (E (J 77 D) D)))) D) (E (J 91 D) (E (J 99 D) (E (J 99 D) D)))) D) D) (E (J 173 D) (E (J 211 D) (E (J 213 D) D)))) (E (J 279 D) (E (J 411 D) (E (J 417 D) D)))) D)) (E (J 27 (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 59 D) D)) D) D) (E (J 67 D) (E (J 71 D) D))) D) (E (J 79 D) (E (J 81 D) D))) (E (J 85 D) (E (J 91 D) D))) D) (E (J 111 D) (E (J 121 D) D))) D) D) (E (J 255 D) (E (J 343 D) D))) (E (J 563 D) (E (J 1605 D) D)))) (E (J 27 (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 59 D) D)) D) D) (E (J 69 D) D)) D) (E (J 79 D) D)) (E (J 87 D) D)) D) (E (J 111 D) D)) D) D) (E (J 259 D) D)) (E (J 591 D) D))) D)))) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk3 : (State.search 91 112 21 3).Closed :=
  checkCertificate_sound cert_chunk3 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk4 : Certificate := (P (P (P (P (P (P (P (P (P (P D (E (P (P D (E D (E (J 43 D) D))) D) (E (P (P D (E (J 43 D) D)) D) D))) D) D) (E (P (P (P (P (P (P (P D D) (E (J 49 D) (E (J 51 D) D))) (E (J 53 D) (E (J 55 D) D))) D) (E (J 61 D) (E (J 65 D) D))) D) D) (E (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 53 D) D)) (E (J 55 D) D)) D) (E (J 65 D) D)) D) D) D))) (E (P (P (P (P (P (P (P (P (P D (E (J 51 D) (E (J 51 D) D))) D) (E (J 57 D) (E (J 57 D) D))) (E (J 59 D) (E (J 63 D) D))) D) (E (J 71 D) (E (J 75 D) D))) D) D) (E (J 111 D) (E (J 125 D) D))) (E (P (P (P (P (P (P (P (P (P (P D D) (E (J 53 D) D)) D) (E (J 61 D) D)) (E (J 65 D) D)) D) (E (J 77 D) D)) D) D) (E (J 129 D) D)) D))) D) D) (E (J 29 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 63 D) D)) (E (J 65 D) D)) D) D) (E (J 75 D) (E (J 77 D) D))) D) D) (E (J 91 D) (E (J 95 D) D))) D) (E (J 111 D) (E (J 117 D) D))) (E (J 125 D) (E (J 137 D) D))) D) (E (J 187 D) (E (J 215 D) D))) D) D) (E (J 3923 D) D))) (E (J 31 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 71 D) D)) (E (J 75 D) D)) D) D) (E (J 87 D) D)) D) D) (E (J 109 D) D)) D) (E (J 139 D) D)) (E (J 163 D) D)) D) (E (J 283 D) D)) D) D)) (E (J 31 D) D)))) D) (E (J 41 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 89 D) D)) D) (E (J 93 D) D)) D) D) (E (J 103 D) D)) (E (J 107 D) D)) D) (E (J 117 D) D)) D) D) (E (J 143 D) D)) (E (J 155 D) D)) D) D) (E (J 217 D) (E (J 235 D) D))) D) D) (E (J 451 D) (E (J 563 D) D))) D) (E (J 3565 D) D))) (E (J 47 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 115 D) D)) D) (E (J 123 D) D)) D) D) (E (J 141 D) D)) (E (J 149 D) D)) D) (E (J 171 D) D)) D) D) (E (J 227 D) D)) (E (J 261 D) D)) D) D) (E (J 513 D) D)) D) D)) (E (J 47 D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk4 : (State.search 1183 1464 19 3).Closed :=
  checkCertificate_sound cert_chunk4 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk5 : Certificate := (E (P (P (S (State.search 1183 1464 19 3) chunk4) (E (J 55 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 115 D) D)) D) (E (J 121 D) D)) (E (J 123 D) D)) D) (E (J 129 D) D)) (E (J 131 D) D)) D) (E (J 139 D) D)) D) D) D) (E (J 159 D) D)) D) D) (E (J 183 D) D)) D) (E (J 207 D) D)) D) D) (E (J 263 D) D)) (E (J 293 D) D)) D) (E (J 385 D) D)) D) D) (E (J 873 D) D)) (E (J 1673 D) (E (J 3171 D) D))) D)) (E (J 69 (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 337 D) D)) D) D) (E (J 461 D) D)) D) (E (J 639 D) D)) D) D) (E (J 1863 D) D)) (E (J 6413 D) D))) (E (J 71 D) D)))) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D (E (J 43 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P D D) (E (J 51 D) D)) (E (J 55 D) D)) D) (E (J 63 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P D D) (E (J 51 D) D)) D) (E (J 57 D) D)) (E (J 61 D) D)) D) (E (J 73 D) D)) D) D) (E (J 117 D) D)) D)) D) D) (E (J 31 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 65 D) D)) (E (J 67 D) D)) D) D) (E (J 77 D) D)) D) D) (E (J 95 D) D)) D) (E (J 115 D) D)) (E (J 133 D) D)) D) (E (J 203 D) D)) D) D)) (E (J 33 D) D))) D) (E (J 43 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 91 D) D)) D) (E (J 97 D) D)) D) D) (E (J 107 D) D)) (E (J 113 D) D)) D) (E (J 123 D) D)) D) D) (E (J 151 D) D)) (E (J 165 D) D)) D) D) (E (J 241 D) D)) D) D) (E (J 557 D) D)) D)) (E (J 47 D) D))) (E (J 57 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 139 D) D)) D) (E (J 149 D) D)) D) D) D) (E (J 171 D) D)) D) D) (E (J 199 D) D)) D) (E (J 227 D) D)) D) D) (E (J 295 D) D)) (E (J 333 D) D)) D) (E (J 461 D) D)) D) D) (E (J 1381 D) D)) (E (J 5635 D) D))) (E (J 71 D) D))) D) (E (P (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P (P D D) D) (E (J 117 D) D)) D)) D) D) (E (J 31 (P (P (P D (E (J 205 D) D)) D) D)) D)) D) (E (J 43 D) D)) (E (J 57 D) D)) D) (E (P D D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk5 : (State.power 7 8 13 2 3).Closed :=
  checkCertificate_sound cert_chunk5 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk6 : Certificate := (E (P (P (P (S (State.search 91 112 21 3) chunk3) (E (J 33 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 71 D) (E (J 73 D) D))) D) D) (E (J 79 D) (E (J 81 D) D))) (E (J 83 D) (E (J 85 D) D))) D) D) (E (J 99 D) (E (J 103 D) D))) D) D) (E (J 129 D) (E (J 137 D) D))) D) (E (J 173 D) (E (J 191 D) (E (J 191 D) D)))) (E (J 215 D) (E (J 245 D) (E (J 245 D) D)))) D) (E (J 479 D) (E (J 729 D) (E (J 739 D) D)))) D)) (E (J 37 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 79 D) D)) (E (J 81 D) D)) D) (E (J 87 D) D)) D) D) (E (J 101 D) D)) (E (J 107 D) D)) D) D) (E (J 135 D) (E (J 141 D) D))) D) D) (E (J 197 D) (E (J 215 D) D))) D) (E (J 319 D) (E (J 383 D) D))) (E (J 493 D) (E (J 693 D) D))) D)) (E (J 37 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 81 D) D)) (E (J 83 D) D)) D) (E (J 89 D) D)) D) D) (E (J 103 D) D)) (E (J 109 D) D)) D) D) (E (J 137 D) D)) D) D) (E (J 203 D) D)) D) (E (J 333 D) D)) (E (J 529 D) D)) D)) (E (J 37 D) D))))) (E (J 43 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 91 D) (E (J 93 D) D))) D) (E (J 97 D) (E (J 99 D) D))) D) D) (E (J 107 D) (E (J 109 D) D))) (E (J 111 D) (E (J 115 D) D))) D) (E (J 123 D) (E (J 127 D) D))) D) D) (E (J 151 D) (E (J 157 D) D))) (E (J 165 D) (E (J 173 D) D))) D) D) (E (J 239 D) (E (J 259 D) D))) D) D) (E (J 545 D) (E (J 721 D) D))) D)) (E (J 49 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 107 D) D)) D) D) D) (E (J 117 D) D)) D) D) (E (J 131 D) D)) D) (E (J 141 D) D)) D) D) (E (J 165 D) D)) (E (J 177 D) D)) D) (E (J 207 D) D)) D) D) (E (J 297 D) D)) (E (J 355 D) D)) D) D) (E (J 1075 D) (E (J 1723 D) D))) D)) (E (J 49 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 133 D) D)) D) (E (J 145 D) D)) D) D) (E (J 171 D) D)) (E (J 183 D) D)) D) (E (J 217 D) D)) D) D) (E (J 315 D) D)) (E (J 381 D) D)) D) D) (E (J 1355 D) D)) D)) (E (J 49 D) D))))) D) (S (State.power 7 8 13 2 3) chunk5))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk6 : (State.power 7 8 13 1 3).Closed :=
  checkCertificate_sound cert_chunk6 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk7 : Certificate := (P (P (P (P (P (P (P (P (P (P D (E D (E (P D D) D))) (E (P (P D D) (E (J 49 D) (E (J 51 D) D))) (E (P (P D D) (E (J 51 D) D)) D))) D) (E (P (P (P (P (P D (E (J 51 D) (E (J 53 D) D))) D) (E (J 57 D) (E (J 59 D) D))) (E (J 61 D) (E (J 63 D) D))) D) (E (P (P (P (P (P (P D D) (E (J 53 D) D)) D) (E (J 59 D) D)) (E (J 63 D) D)) D) (E (P D D) D)))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 59 D) (E (J 61 D) D))) D) D) (E (J 69 D) (E (J 71 D) D))) D) (E (J 81 D) (E (J 83 D) D))) (E (J 89 D) (E (J 93 D) D))) D) (E (J 115 D) (E (J 125 D) (E (J 125 D) D)))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 63 D) D)) D) D) (E (J 75 D) D)) D) (E (J 87 D) (E (J 91 D) D))) (E (J 97 D) (E (J 103 D) D))) D) (E (J 129 D) (E (J 143 D) D))) D) D) (E (P (P (P (P (P (P (P (P D (E (J 75 D) D)) D) (E (J 87 D) D)) (E (J 97 D) D)) D) (E (J 129 D) D)) D) D) D)))) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 61 D) (E (J 61 D) D))) D) D) (E (J 69 D) (E (J 69 D) D))) D) D) (E (J 81 D) (E (J 85 D) D))) D) (E (J 97 D) (E (J 103 D) D))) (E (J 109 D) (E (J 117 D) (E (J 117 D) D)))) D) (E (J 151 D) (E (J 171 D) (E (J 171 D) D)))) D) D) (E (J 671 D) (E (J 2077 D) (E (J 2227 D) D)))) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 63 D) D)) (E (J 65 D) D)) D) D) (E (J 75 D) D)) D) D) (E (J 91 D) D)) D) (E (J 109 D) (E (J 117 D) D))) (E (J 125 D) (E (J 135 D) D))) D) (E (J 183 D) (E (J 211 D) D))) D) D) (E (J 2939 D) D)) (E (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 91 D) D)) D) (E (J 109 D) D)) (E (J 125 D) D)) D) (E (J 185 D) D)) D) D) (E (J 3325 D) D)) D)))) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk7 : (State.search 77 96 25 3).Closed :=
  checkCertificate_sound cert_chunk7 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk8 : Certificate := (P (P (P (S (State.search 77 96 25 3) chunk7) (E (J 39 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 83 D) (E (J 83 D) D))) D) D) (E (J 91 D) (E (J 93 D) D))) (E (J 93 D) (E (J 95 D) D))) D) (E (J 101 D) (E (J 105 D) D))) D) D) (E (J 119 D) (E (J 123 D) D))) (E (J 129 D) (E (J 133 D) D))) D) D) (E (J 169 D) (E (J 181 D) D))) D) D) (E (J 283 D) (E (J 323 D) D))) D) (E (J 629 D) (E (J 941 D) (E (J 953 D) D)))) (E (J 2073 D) D))) (E (J 43 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 93 D) D)) D) (E (J 97 D) D)) D) D) (E (J 109 D) D)) (E (J 113 D) D)) D) (E (J 125 D) D)) D) D) (E (J 153 D) D)) (E (J 167 D) D)) D) D) (E (J 245 D) D)) D) D) (E (J 583 D) (E (J 785 D) D))) D)) (E (J 43 (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 155 D) D)) (E (J 169 D) D)) D) D) (E (J 249 D) D)) D) D) (E (J 611 D) D)) D)) D)))) D) (E (J 61 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) D) (E (J 141 D) (E (J 143 D) D))) D) (E (J 149 D) (E (J 151 D) D))) (E (J 153 D) (E (J 155 D) D))) D) (E (J 161 D) (E (J 163 D) D))) (E (J 167 D) (E (J 169 D) D))) D) (E (J 179 D) (E (J 181 D) D))) D) D) D) (E (J 213 D) (E (J 219 D) D))) D) D) (E (J 257 D) (E (J 267 D) D))) D) (E (J 305 D) (E (J 321 D) D))) D) D) (E (J 445 D) (E (J 487 D) D))) (E (J 537 D) (E (J 601 D) D))) D) (E (J 969 D) (E (J 1231 D) D))) D) D)) (E (J 75 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 153 D) D)) D) D) D) D) (E (J 165 D) D)) (E (J 167 D) D)) D) D) (E (J 177 D) D)) D) (E (J 185 D) D)) D) D) D) D) D) D) (E (J 227 D) D)) D) (E (J 245 D) D)) (E (J 255 D) D)) D) (E (J 281 D) D)) (E (J 297 D) D)) D) (E (J 337 D) D)) D) D) D) (E (J 489 D) D)) D) D) (E (J 805 D) D)) D) (E (J 1565 D) D)) D)) (E (J 75 (P (P D (E (J 1995 D) D)) D)) (E (J 75 D) D)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk8 : (State.search 77 96 19 3).Closed :=
  checkCertificate_sound cert_chunk8 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk9 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P D (E (P (P D D) D) (E (P (P D D) D) D))) D) (E (P (P (P (P (P D (E (J 55 D) D)) D) D) (E (J 63 D) (E (J 65 D) D))) D) (E (P (P (P (P (P D (E (J 57 D) D)) D) D) (E (J 67 D) D)) D) D))) (E (P (P (P (P (P (P (P D D) (E (J 59 D) D)) D) D) (E (J 69 D) (E (J 71 D) D))) D) (E (J 79 D) (E (J 83 D) D))) (E (P (P (P (P (P (P (P D D) (E (J 61 D) D)) D) D) (E (J 71 D) D)) D) (E (J 83 D) D)) D))) D) (E (P (P (P (P (P (P (P (P (P (P (P D (E (J 61 D) D)) D) D) (E (J 69 D) (E (J 71 D) D))) D) D) (E (J 83 D) (E (J 87 D) D))) D) (E (J 101 D) (E (J 105 D) D))) (E (J 113 D) (E (J 121 D) D))) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 63 D) D)) (E (J 65 D) D)) D) D) (E (J 73 D) D)) D) D) (E (J 89 D) D)) D) (E (J 107 D) D)) (E (J 123 D) D)) D) D))) D) D) (E (J 35 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 77 D) D)) D) D) (E (J 85 D) D)) (E (J 91 D) D)) D) D) (E (J 109 D) (E (J 113 D) D))) D) D) (E (J 147 D) (E (J 157 D) D))) D) (E (J 205 D) (E (J 231 D) D))) (E (J 267 D) (E (J 315 D) D))) D) (E (J 851 D) (E (J 2153 D) D)))) (E (J 35 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 83 D) D)) D) D) (E (J 95 D) D)) (E (J 99 D) D)) D) D) (E (J 123 D) D)) D) D) (E (J 173 D) D)) D) (E (J 259 D) D)) (E (J 365 D) D)) D) (E (J 5967 D) D))) D))) (E (J 37 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 83 D) D)) (E (J 85 D) D)) D) (E (J 91 D) D)) D) D) (E (J 105 D) D)) (E (J 113 D) D)) D) D) (E (J 143 D) (E (J 149 D) D))) D) D) (E (J 215 D) (E (J 237 D) D))) D) (E (J 369 D) (E (J 459 D) D))) (E (J 627 D) (E (J 987 D) D))) D)) (E (J 39 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 95 D) D)) D) (E (J 103 D) D)) D) D) (E (J 121 D) D)) (E (J 129 D) D)) D) D) (E (J 171 D) D)) D) D) (E (J 287 D) D)) D) (E (J 643 D) D)) (E (J 2251 D) D))) D))) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk9 : (State.search 847 1064 25 3).Closed :=
  checkCertificate_sound cert_chunk9 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk10 : Certificate := (E (J 15 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) D) (E (P (P (P (P (P (P D D) (E (J 57 D) D)) D) D) (E (J 67 D) D)) D) D)) (E (P (P (P (P (P (P (P D D) (E (J 61 D) D)) D) D) (E (J 73 D) D)) D) (E (J 85 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 63 D) D)) (E (J 65 D) D)) D) D) (E (J 73 D) D)) D) D) (E (J 89 D) D)) D) (E (J 107 D) D)) (E (J 123 D) D)) D) D)) D) D) (E (J 35 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) (E (J 75 D) D)) D) (E (J 81 D) D)) D) D) (E (J 91 D) D)) (E (J 97 D) D)) D) D) (E (J 117 D) D)) D) D) (E (J 163 D) D)) D) (E (J 239 D) D)) (E (J 327 D) D)) D) (E (J 2033 D) D))) D)) (E (J 39 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (J 87 D) D)) (E (J 91 D) D)) D) (E (J 97 D) D)) D) D) (E (J 113 D) D)) (E (J 121 D) D)) D) D) (E (J 157 D) D)) D) D) (E (J 253 D) D)) D) (E (J 495 D) D)) (E (J 1099 D) D))) (E (J 41 D) D))) D) D) (E (J 59 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 141 D) D)) D) (E (J 149 D) D)) (E (J 153 D) D)) D) (E (J 163 D) D)) D) D) D) (E (J 193 D) D)) D) D) (E (J 229 D) D)) D) (E (J 265 D) D)) D) D) (E (J 363 D) D)) (E (J 423 D) D)) D) (E (J 651 D) D)) D) D) (E (J 11277 D) D))) (E (J 67 D) D))) D) (E (J 129 D) (E (J 199 D) D))) (E (J 569 D) D))) (E (J 15 (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (J 35 (P (P (P (P D (E (J 243 D) D)) (E (J 333 D) D)) D) (E (J 2327 D) D))) D)) (E (J 39 (P (P D (E (J 511 D) D)) (E (J 1179 D) D))) D)) D) D) (E (J 59 D) D)) D) (E (J 131 D) D)) (E (J 591 D) D))) (E (J 15 (P (P D (E (J 131 D) D)) (E (J 593 D) D))) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk10 : (State.power 7 8 11 3 3).Closed :=
  checkCertificate_sound cert_chunk10 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk11 : Certificate := (E (J 15 (P (P (P (P (S (State.search 847 1064 25 3) chunk9) (E (J 57 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 121 D) D)) D) (E (J 127 D) D)) (E (J 129 D) D)) D) (E (J 135 D) D)) (E (J 139 D) D)) D) (E (J 147 D) D)) D) D) D) (E (J 171 D) D)) D) D) (E (J 197 D) D)) D) (E (J 225 D) D)) D) D) (E (J 291 D) D)) (E (J 327 D) D)) D) (E (J 451 D) D)) D) D) (E (J 1295 D) D)) (E (J 4437 D) D))) (E (J 65 (P (P (P (P (P (P (P (P (P D (E (J 307 D) D)) D) (E (J 377 D) D)) D) D) (E (J 617 D) D)) (E (J 809 D) D)) D) (E (J 2453 D) D))) (E (J 65 D) D)))) D) (E (J 119 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 243 D) D)) D) D) (E (J 249 D) D)) D) (E (J 253 D) D)) (E (J 255 D) D)) D) (E (J 261 D) D)) D) D) D) D) D) (E (J 279 D) D)) D) D) D) D) D) (E (J 303 D) D)) (E (J 309 D) D)) D) (E (J 319 D) D)) (E (J 325 D) D)) D) D) D) D) (E (J 359 D) D)) (E (J 367 D) D)) D) D) (E (J 393 D) D)) D) D) (E (J 429 D) D)) D) (E (J 457 D) D)) D) D) (E (J 513 D) D)) D) D) (E (J 589 D) D)) (E (J 621 D) D)) D) D) D) D) (E (J 885 D) D)) (E (J 975 D) D)) D) D) (E (J 1439 D) D)) D) (E (J 2195 D) D)) D) D) D)) (E (J 175 D) (E (J 179 D) D)))) (E (J 409 D) D))) (S (State.power 7 8 11 3 3) chunk10))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk11 : (State.power 7 8 11 2 3).Closed :=
  checkCertificate_sound cert_chunk11 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk12 : Certificate := (P (P (P (P (P (P D (E (P D D) (E (P D D) (E (P D D) D)))) D) (E (P (P (P (P D D) D) (E (P (P (P (P D (E (J 35 D) (E (J 35 D) (E (J 35 D) D)))) (E (J 37 D) (E (J 39 D) (E (J 39 D) D)))) D) D) (E (P (P (P (P (P D D) (E (J 37 D) (E (J 39 D) D))) (E (J 41 D) (E (J 43 D) D))) D) D) (E (P (P (P (P (P D D) (E (J 37 D) D)) (E (J 41 D) D)) D) D) D)))) D) (E (P (P (P (P D D) D) (E (P (P (P (P (P D D) (E (J 39 D) (E (J 39 D) D))) (E (J 41 D) (E (J 43 D) D))) D) D) (E (P (P (P (P (P (P D D) D) (E (J 41 D) D)) (E (J 45 D) D)) D) D) D))) D) (E (P (P (P (P D D) D) (E (P (P (P (P (P D D) (E (J 39 D) D)) (E (J 41 D) D)) D) D) D)) D) (E (P D D) D))))) (E (S (State.search 119 144 19 3) chunk2) (E (P (P (P (P (P (P D (E (P D (E (J 35 D) (E (J 37 D) D))) (E (P (P D D) (E (J 37 D) D)) D))) D) D) (E (P (P (P (P (P (P (P D (E (J 41 D) (E (J 41 D) D))) D) D) (E (J 51 D) (E (J 53 D) D))) (E (J 57 D) (E (J 61 D) D))) D) D) (E (P (P (P (P (P (P (P (P D D) (E (J 43 D) D)) D) D) (E (J 57 D) D)) (E (J 65 D) D)) D) D) D))) D) (E (J 23 (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 51 D) (E (J 53 D) D))) (E (J 55 D) (E (J 55 D) D))) D) (E (J 63 D) (E (J 65 D) D))) D) D) (E (J 93 D) (E (J 103 D) D))) (E (J 117 D) (E (J 135 D) D))) D) D)) (E (J 23 (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 53 D) D)) D) (E (J 59 D) D)) (E (J 63 D) D)) D) (E (J 75 D) D)) D) D) (E (J 123 D) D)) (E (J 169 D) D)) D) D)) (E (J 23 (P D D)) D)))) (E (P (P (P (P (P (P D (E (P (P D D) (E (J 35 D) D)) D)) D) D) (E (P (P (P (P (P (P (P D (E (J 41 D) D)) D) D) (E (J 51 D) D)) (E (J 59 D) D)) D) D) D)) D) (E (J 23 (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 51 D) D)) (E (J 55 D) D)) D) (E (J 63 D) D)) D) D) (E (J 95 D) D)) (E (J 119 D) D)) D) D)) (E (J 23 (P (P D D) D)) D))) (E (P (P (P D (E (P D D) D)) D) (E (J 23 (P (P D D) D)) D)) D))))) D) (S (State.power 7 8 13 1 3) chunk6))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk12 : (State.search 7 8 13 4).Closed :=
  checkCertificate_sound cert_chunk12 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk13 : Certificate := (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P (P D (E (J 43 D) (E (J 43 D) D))) D) (E (J 47 D) (E (J 49 D) D))) D) D) (E (P (P (P (P (P D (E (J 45 D) D)) D) (E (J 49 D) D)) D) D) D))) (E (P (P (P (P (P (P (P D (E (J 45 D) (E (J 45 D) D))) (E (J 47 D) (E (J 47 D) D))) D) (E (J 53 D) (E (J 55 D) D))) D) D) (E (J 73 D) (E (J 79 D) D))) (E (P (P (P (P (P (P (P D (E (J 47 D) D)) (E (J 49 D) D)) D) (E (J 57 D) D)) D) D) (E (J 79 D) D)) D))) D) D) (E (J 25 (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 55 D) (E (J 57 D) D))) D) D) (E (J 63 D) (E (J 65 D) D))) D) (E (J 73 D) (E (J 75 D) D))) (E (J 79 D) (E (J 83 D) D))) D) (E (J 99 D) (E (J 107 D) D))) D) D) (E (J 201 D) (E (J 251 D) D))) (E (J 353 D) (E (J 593 D) D))) D)) (E (J 27 (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 61 D) D)) D) D) (E (J 71 D) D)) D) (E (J 83 D) D)) (E (J 91 D) D)) D) (E (J 121 D) D)) D) D) (E (J 315 D) D)) (E (J 979 D) D))) (E (J 27 (P D (E (J 1061 D) D))) D)))) D) (E (J 35 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 75 D) D)) D) D) (E (J 85 D) (E (J 87 D) D))) (E (J 89 D) (E (J 91 D) D))) D) D) (E (J 107 D) (E (J 111 D) D))) D) D) (E (J 143 D) (E (J 153 D) D))) D) (E (J 199 D) (E (J 223 D) D))) (E (J 255 D) (E (J 301 D) D))) D) (E (J 751 D) (E (J 1611 D) D)))) (E (J 37 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 85 D) D)) (E (J 87 D) D)) D) (E (J 95 D) D)) D) D) (E (J 109 D) D)) (E (J 117 D) D)) D) D) (E (J 149 D) D)) D) D) (E (J 231 D) D)) D) (E (J 419 D) D)) (E (J 785 D) D)) D)) (E (J 39 D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk13 : (State.search 833 1026 19 3).Closed :=
  checkCertificate_sound cert_chunk13 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk14 : Certificate := (P (P (P (P D D) (E (P (P (P D (E (P D (E (J 35 D) (E (J 37 D) D))) (E (P (P D D) (E (J 37 D) D)) D))) D) D) (E (P (P (P (P D (E D D)) (E (P (P D D) (E (J 37 D) D)) D)) D) D) D))) D) (E (P (P (P (P (P (P (P D D) (E (P (P D D) D) (E (P (P (P D (E (J 39 D) D)) D) D) D))) (E (P (P (P (P D (E (J 41 D) (E (J 41 D) D))) D) D) (E (J 51 D) (E (J 53 D) D))) (E (P (P (P (P (P D D) (E (J 43 D) D)) D) D) (E (J 53 D) D)) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 51 D) (E (J 51 D) D))) (E (J 53 D) (E (J 55 D) D))) D) (E (J 63 D) (E (J 65 D) D))) D) D) (E (J 91 D) (E (J 101 D) D))) (E (J 115 D) (E (J 131 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 51 D) D)) D) (E (J 55 D) D)) (E (J 59 D) D)) D) (E (J 71 D) D)) D) D) (E (J 111 D) D)) (E (J 145 D) D)) D) D) (E (P (P D D) D) D)))) D) (E (P (P (P (P (P (P (P D D) (E (P (P (P D (E (J 41 D) D)) D) D) D)) (E (P (P (P (P (P D D) (E (J 45 D) D)) D) D) (E (J 59 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 53 D) D)) D) (E (J 59 D) D)) (E (J 63 D) D)) D) (E (J 75 D) D)) D) D) (E (J 121 D) D)) (E (J 165 D) D)) D) D) (E (J 25 (P (P D (E (J 235 D) D)) D)) D))) D) (E (P (P (P (P D D) D) (E (P (P (P (P D (E (J 123 D) D)) (E (J 169 D) D)) D) D) D)) D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk14 : (State.search 49 57 19 4).Closed :=
  checkCertificate_sound cert_chunk14 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk15 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D D) (E (J 55 D) (E (J 55 D) D))) D) (E (P (P (P (P D D) D) (E (J 55 D) D)) D) D))) (E (P (P (P (P (P D D) D) (E (J 57 D) (E (J 59 D) D))) D) (E (J 65 D) (E (J 67 D) D))) (E (P (P (P (P (P D D) D) (E (J 59 D) D)) D) (E (J 67 D) D)) D))) D) (E (P (P (P (P (P (P (P (P (P D D) (E (J 59 D) (E (J 59 D) D))) D) D) (E (J 67 D) (E (J 71 D) D))) D) (E (J 79 D) (E (J 81 D) D))) (E (J 85 D) (E (J 91 D) D))) D) (E (P (P (P (P (P (P (P (P (P D D) (E (J 61 D) D)) D) D) (E (J 71 D) D)) D) (E (J 83 D) D)) (E (J 91 D) D)) D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 69 D) D)) (E (J 73 D) (E (J 73 D) D))) D) D) (E (J 83 D) (E (J 87 D) D))) D) D) (E (J 105 D) (E (J 109 D) D))) D) (E (J 131 D) (E (J 141 D) D))) (E (J 153 D) (E (J 169 D) D))) D) (E (J 255 D) (E (J 311 D) D))) D) D) (E (J 33 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (J 75 D) D)) (E (J 77 D) D)) D) D) (E (J 91 D) D)) D) D) (E (J 117 D) D)) D) (E (J 151 D) D)) (E (J 181 D) D)) D) (E (J 343 D) D)) D)) D))) (E (J 33 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 73 D) D)) D) D) (E (J 81 D) (E (J 83 D) D))) (E (J 85 D) (E (J 87 D) D))) D) D) (E (J 103 D) (E (J 105 D) D))) D) D) (E (J 135 D) (E (J 143 D) D))) D) (E (J 183 D) (E (J 203 D) D))) (E (J 229 D) (E (J 265 D) D))) D) (E (J 563 D) (E (J 941 D) D))) D)) (E (J 35 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 75 D) D)) D) (E (J 79 D) D)) D) D) (E (J 91 D) D)) (E (J 95 D) D)) D) D) (E (J 115 D) D)) D) D) (E (J 159 D) D)) D) (E (J 231 D) D)) (E (J 313 D) D)) D) (E (J 1601 D) D))) D))) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk15 : (State.search 637 798 25 3).Closed :=
  checkCertificate_sound cert_chunk15 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk16 : Certificate := (J 15 (P (P (P (P (S (State.search 637 798 25 3) chunk15) (E (J 49 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 105 D) D)) D) D) D) (E (J 115 D) D)) D) D) (E (J 127 D) D)) D) (E (J 139 D) D)) D) D) (E (J 161 D) D)) (E (J 171 D) D)) D) (E (J 201 D) D)) D) D) (E (J 283 D) (E (J 307 D) D))) (E (J 335 D) (E (J 371 D) D))) D) D) (E (J 915 D) (E (J 1347 D) D))) D)) (E (J 55 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 147 D) D)) D) D) (E (J 167 D) D)) D) (E (J 185 D) D)) D) D) (E (J 229 D) D)) (E (J 251 D) D)) D) (E (J 317 D) D)) D) D) (E (J 583 D) D)) (E (J 857 D) D)) D)) (E (J 55 D) D)))) D) (E (J 89 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 183 D) D)) D) D) (E (J 189 D) D)) D) D) (E (J 197 D) D)) D) (E (J 203 D) D)) D) D) (E (J 213 D) D)) D) D) (E (J 225 D) D)) (E (J 229 D) D)) D) D) D) D) (E (J 257 D) D)) (E (J 265 D) D)) D) D) (E (J 289 D) D)) D) (E (J 311 D) D)) D) D) D) D) D) D) (E (J 447 D) D)) D) (E (J 521 D) D)) (E (J 571 D) D)) D) (E (J 719 D) D)) (E (J 835 D) D)) D) (E (J 1259 D) D)) D) D) D)) (E (J 117 D) (E (J 119 D) D)))) (E (J 191 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 563 D) D)) D) D) D) D) (E (J 603 D) D)) (E (J 613 D) D)) D) (E (J 631 D) D)) D) D) (E (J 665 D) D)) (E (J 677 D) D)) D) D) (E (J 719 D) D)) D) D) (E (J 769 D) D)) D) D) (E (J 827 D) D)) D) D) D) D) (E (J 957 D) D)) (E (J 991 D) D)) D) D) (E (J 1109 D) D)) D) (E (J 1209 D) D)) (E (J 1267 D) D)) D) (E (J 1407 D) D)) D) D) D) D) D) (E (J 2189 D) D)) D) D) D) D) D) (E (J 5807 D) D)) (E (J 8235 D) D)) D) (E (J 59713 D) D))) (E (J 519 D) (E (J 577 D) D)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk16 : (State.search 637 798 15 3).Closed :=
  checkCertificate_sound cert_chunk16 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk17 : Certificate := (E (S (State.search 637 798 15 3) chunk16) (E (J 17 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 57 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P D D) D) (E (J 65 D) D)) D) D) (E (J 77 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P D (E (J 63 D) D)) D) D) (E (J 71 D) D)) D) D) (E (J 85 D) D)) D) (E (J 101 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 71 D) D)) (E (J 75 D) D)) D) D) (E (J 87 D) D)) D) D) (E (J 109 D) D)) D) (E (J 139 D) D)) (E (J 163 D) D)) D) D)) D) D) (E (J 39 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (J 87 D) D)) (E (J 89 D) D)) D) (E (J 97 D) D)) D) D) (E (J 113 D) D)) (E (J 119 D) D)) D) D) (E (J 155 D) D)) D) D) (E (J 245 D) D)) D) (E (J 469 D) D)) (E (J 983 D) D))) D)) (E (J 43 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 91 D) D)) D) (E (J 95 D) D)) D) D) (E (J 107 D) D)) (E (J 111 D) D)) D) (E (J 123 D) D)) D) D) (E (J 149 D) D)) (E (J 161 D) D)) D) D) (E (J 233 D) D)) D) D) (E (J 523 D) D)) D)) (E (J 45 D) D))) D) D) (E (J 69 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 181 D) D)) D) (E (J 193 D) D)) (E (J 199 D) D)) D) (E (J 215 D) D)) (E (J 225 D) D)) D) (E (J 247 D) D)) D) D) D) (E (J 319 D) D)) D) D) (E (J 429 D) D)) D) (E (J 579 D) D)) D) D) (E (J 1431 D) D)) (E (J 3147 D) D))) (E (J 79 D) D))) D) (E (J 179 D) (E (J 339 D) D)))) (E (J 17 (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (J 39 (P D (E (J 1675 D) D))) D)) (E (J 43 D) D)) D) D) (E (J 71 D) D)) D) (E (J 193 D) D))) (E (J 17 D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk17 : (State.power 49 57 13 1 3).Closed :=
  checkCertificate_sound cert_chunk17 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk18 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (P (P (P (P (P D D) (E (J 69 D) D)) (E (J 71 D) D)) D) D) (E (P D D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 73 D) D)) D) D) (E (J 81 D) D)) (E (J 85 D) D)) D) D) (E (J 103 D) (E (J 107 D) D))) D) D) (E (P (P (P (P (P (P D (E (J 89 D) D)) D) D) (E (J 107 D) D)) D) D) D))) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 77 D) D)) (E (J 79 D) D)) D) (E (J 85 D) D)) D) D) (E (J 97 D) D)) (E (J 103 D) D)) D) D) (E (J 129 D) (E (J 135 D) D))) D) D) (E (J 185 D) (E (J 201 D) D))) D) (E (P (P (P (P (P (P (P (P (P (P D D) (E (J 103 D) D)) (E (J 109 D) D)) D) D) (E (J 137 D) D)) D) D) (E (J 205 D) D)) D) D))) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 85 D) D)) (E (J 87 D) D)) D) (E (J 95 D) D)) D) D) (E (J 109 D) D)) (E (J 117 D) (E (J 121 D) D))) D) D) (E (J 149 D) (E (J 159 D) D))) D) D) (E (J 233 D) (E (J 259 D) D))) D) (E (J 425 D) (E (J 547 D) D))) (E (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 117 D) D)) (E (J 125 D) D)) D) D) (E (J 165 D) D)) D) D) (E (J 269 D) D)) D) (E (J 563 D) D)) D))) D) (E (J 43 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 93 D) D)) D) (E (J 97 D) D)) D) D) (E (J 109 D) D)) (E (J 113 D) D)) D) (E (J 125 D) D)) D) D) (E (J 153 D) D)) (E (J 167 D) (E (J 175 D) D))) D) D) (E (J 245 D) (E (J 267 D) D))) D) D) (E (J 581 D) (E (J 783 D) D))) D)) (E (J 43 (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 123 D) D)) D) (E (J 137 D) D)) D) D) (E (J 171 D) D)) (E (J 189 D) D)) D) D) (E (J 297 D) D)) D) D) (E (J 993 D) D)) D)) D))) D) D) (E (J 55 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 117 D) D)) (E (J 119 D) D)) D) (E (J 125 D) D)) (E (J 127 D) D)) D) (E (J 135 D) D)) D) D) D) (E (J 153 D) D)) D) D) (E (J 175 D) D)) D) (E (J 195 D) D)) D) D) (E (J 245 D) D)) (E (J 269 D) D)) D) (E (J 347 D) D)) D) D) (E (J 699 D) (E (J 857 D) D))) (E (J 1131 D) (E (J 1663 D) D))) D)) (E (J 59 (P (P (P (P (P (P (P (P (P (P D (E (J 243 D) D)) D) D) (E (J 325 D) D)) (E (J 371 D) D)) D) (E (J 535 D) D)) D) D) (E (J 2363 D) D))) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk18 : (State.search 539 684 31 3).Closed :=
  checkCertificate_sound cert_chunk18 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk19 : Certificate := (E (J 23 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E D D)) (E (J 75 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P D D) D) (E (J 83 D) D)) (E (J 85 D) D)) D) (E (J 91 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (J 87 D) D)) (E (J 89 D) D)) D) (E (J 97 D) D)) D) D) (E (J 113 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 89 D) D)) D) (E (J 93 D) D)) D) D) (E (J 103 D) D)) (E (J 109 D) D)) D) (E (J 119 D) D)) D) D) (E (J 143 D) D)) (E (J 155 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 103 D) D)) D) D) (E (J 113 D) D)) D) (E (J 121 D) D)) D) D) (E (J 137 D) D)) (E (J 145 D) D)) D) (E (J 165 D) D)) D) D) (E (J 217 D) D)) (E (J 247 D) D)) D) D) (E (J 465 D) D)) D) D) D)) D) (E (J 51 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 109 D) D)) D) (E (J 115 D) D)) D) D) D) (E (J 129 D) D)) D) D) (E (J 143 D) D)) D) (E (J 157 D) D)) D) D) (E (J 189 D) D)) (E (J 203 D) D)) D) (E (J 245 D) D)) D) D) (E (J 377 D) D)) (E (J 477 D) D)) D) D) (E (J 4741 D) D))) D)) (E (J 55 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 123 D) D)) (E (J 125 D) D)) D) (E (J 133 D) D)) D) D) D) (E (J 151 D) D)) D) D) (E (J 171 D) D)) D) (E (J 191 D) D)) D) D) (E (J 239 D) D)) (E (J 263 D) D)) D) (E (J 335 D) D)) D) D) (E (J 651 D) D)) (E (J 1011 D) D)) D)) D)) D) (E (J 65 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 169 D) D)) D) (E (J 179 D) D)) (E (J 185 D) D)) D) (E (J 201 D) D)) D) D) D) (E (J 247 D) D)) D) D) (E (J 307 D) D)) D) (E (J 377 D) D)) D) D) (E (J 617 D) D)) (E (J 807 D) D)) D) (E (J 2443 D) D))) D)) D) D) (E (J 97 (P (P (P (P (P (P (P (P D (E (J 749 D) D)) D) (E (J 989 D) D)) (E (J 1187 D) D)) D) (E (J 2075 D) D)) (E (J 3429 D) D)) D)) (E (J 107 D) D))) (E (J 123 D) (E (J 145 D) D))) D) D)) (E (J 23 (P (P (P (P (P (P (P (P (P (P D (E (J 53 D) D)) (E (J 57 D) D)) D) (E (J 67 D) D)) D) D) (E (J 105 D) D)) (E (J 135 D) D)) D) D)) (E (J 23 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk19 : (State.power 49 57 11 2 3).Closed :=
  checkCertificate_sound cert_chunk19 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk20 : Certificate := (E (J 19 (P (P (P (P (P (S (State.search 539 684 31 3) chunk18) (E (J 63 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 129 D) D)) D) D) D) D) D) D) (E (J 149 D) D)) D) (E (J 155 D) D)) (E (J 159 D) D)) D) (E (J 169 D) D)) (E (J 175 D) D)) D) (E (J 189 D) D)) D) D) D) (E (J 229 D) D)) D) D) (E (J 281 D) D)) D) (E (J 337 D) D)) D) D) (E (J 517 D) D)) (E (J 643 D) D)) D) (E (J 1383 D) D)) D)) (E (J 67 (P (P (P (P (P (P (P (P D (E (J 413 D) D)) D) (E (J 551 D) D)) D) D) (E (J 1275 D) D)) (E (J 2479 D) D)) D)) D))) D) D) (E (J 143 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 297 D) D)) (E (J 301 D) D)) D) (E (J 305 D) D)) D) D) (E (J 313 D) D)) (E (J 315 D) D)) D) D) (E (J 323 D) D)) D) D) (E (J 333 D) D)) D) D) (E (J 343 D) D)) D) D) D) D) (E (J 365 D) D)) (E (J 369 D) D)) D) D) (E (J 385 D) D)) D) (E (J 395 D) D)) (E (J 401 D) D)) D) (E (J 415 D) D)) D) D) D) D) D) (E (J 465 D) D)) D) D) D) D) D) (E (J 535 D) D)) (E (J 549 D) D)) D) (E (J 583 D) D)) (E (J 603 D) D)) D) D) D) D) (E (J 729 D) D)) (E (J 763 D) D)) D) D) (E (J 895 D) D)) D) D) (E (J 1099 D) D)) D) (E (J 1309 D) D)) D) D) (E (J 1883 D) D)) D) D) (E (J 3579 D) D)) (E (J 5231 D) D)) D) D)) (E (J 195 D) (E (J 199 D) D)))) D)) (S (State.power 49 57 11 2 3) chunk19))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk20 : (State.power 49 57 11 1 3).Closed :=
  checkCertificate_sound cert_chunk20 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk21 : Certificate := (E (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P (P D (E (J 45 D) D)) (E (J 47 D) D)) D) (E (J 53 D) D)) D) D) (E (P (P D D) D) D))) (E (P (P (P (P (P (P (P (P D D) (E (J 49 D) D)) (E (J 53 D) D)) D) (E (J 61 D) D)) D) D) (E (J 89 D) (E (J 99 D) D))) (E (P (P (P (P D (E (J 65 D) D)) D) D) (E (J 99 D) D)) D))) D) D) (E (J 27 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 63 D) D)) D) D) (E (J 75 D) D)) D) (E (J 89 D) D)) (E (J 99 D) D)) D) (E (J 131 D) (E (J 145 D) D))) D) D) (E (J 403 D) (E (J 679 D) D))) (E (J 3045 D) D))) (E (J 29 (P (P (P (P (P (P (P D (E (J 105 D) D)) (E (J 119 D) D)) D) (E (J 173 D) D)) D) D) (E (J 1489 D) D))) D))) D) (E (J 37 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 83 D) D)) (E (J 87 D) D)) D) (E (J 93 D) D)) D) D) (E (J 107 D) D)) (E (J 115 D) D)) D) D) (E (J 147 D) D)) D) D) (E (J 225 D) D)) D) (E (J 399 D) D)) (E (J 715 D) D)) D)) (E (J 43 (P (P (P D D) (E (J 551 D) D)) D)) D))) (E (P (P (P (P (P (P (P (P (P (P D (E (P (P D (E (J 43 D) D)) D) D)) D) D) (E (P (P (P (P (P (P D (E (J 53 D) D)) (E (J 57 D) D)) D) (E (J 65 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P D D) (E (J 59 D) D)) (E (J 63 D) D)) D) (E (J 77 D) D)) D) D) (E (J 127 D) D)) D)) D) D) (E (J 31 (P (P (P (P (P (P (P (P D (E (J 101 D) D)) D) (E (J 125 D) D)) (E (J 145 D) D)) D) (E (J 233 D) D)) D) D)) D)) D) (E (J 43 (P (P (P (P D D) D) (E (J 847 D) D)) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk21 : (State.power 343 400 17 1 3).Closed :=
  checkCertificate_sound cert_chunk21 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk22 : Certificate := (E (J 15 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P (P D D) D) D)) D) (E (P (P (P (P (P D (E (J 55 D) D)) D) D) (E (J 63 D) D)) D) D)) (E (P (P (P (P (P (P (P D D) (E (J 59 D) D)) D) D) (E (J 67 D) D)) D) (E (J 77 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P D (E (J 61 D) D)) D) D) (E (J 69 D) D)) D) D) (E (J 83 D) D)) D) (E (J 97 D) D)) (E (J 109 D) D)) D) D)) D) D) (E (J 35 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 75 D) D)) D) D) (E (J 85 D) D)) (E (J 89 D) D)) D) D) (E (J 105 D) D)) D) D) (E (J 141 D) D)) D) (E (J 195 D) D)) (E (J 249 D) D)) D) (E (J 703 D) D))) (E (J 35 (P (P D D) (E (J 2407 D) D))) D))) (E (J 37 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 81 D) D)) (E (J 83 D) D)) D) (E (J 89 D) D)) D) D) (E (J 103 D) D)) (E (J 109 D) D)) D) D) (E (J 137 D) D)) D) D) (E (J 205 D) D)) D) (E (J 339 D) D)) (E (J 543 D) D)) D)) (E (J 39 (P D (E (J 1445 D) D))) D))) D) D) (E (J 57 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 117 D) D)) D) (E (J 123 D) D)) (E (J 125 D) D)) D) (E (J 131 D) D)) (E (J 135 D) D)) D) (E (J 141 D) D)) D) D) D) (E (J 163 D) D)) D) D) (E (J 189 D) D)) D) (E (J 213 D) D)) D) D) (E (J 271 D) D)) (E (J 303 D) D)) D) (E (J 405 D) D)) D) D) (E (J 981 D) D)) (E (J 2113 D) D))) (E (J 63 D) D))) D) (E (J 115 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 725 D) D)) (E (J 785 D) D)) D) D) (E (J 1061 D) D)) D) (E (J 1421 D) D)) D) D) D) D) D)) (E (J 167 D) D))) (E (J 371 D) D))) (E (J 17 (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P (P D (E (J 97 D) D)) D) D)) (E (P (P (P D (E (J 109 D) D)) D) (E (J 137 D) D)) D)) D) (E (P (P (P (P (P (P D D) (E (J 151 D) D)) D) (E (J 213 D) D)) (E (J 277 D) D)) D) D)) D) D) (E (J 43 (P (P (P (P D D) D) (E (J 641 D) D)) D)) D)) (E (J 47 (P (P (P D (E (J 565 D) D)) D) D)) D)) D) D) (E (J 83 D) D)) D) (E (J 325 D) (E (J 2275 D) D)))) (E (J 17 (P (P D D) (E (J 377 D) D))) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk22 : (State.power 343 400 13 1 3).Closed :=
  checkCertificate_sound cert_chunk22 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk23 : Certificate := (J 19 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P (P D D) D) (E (J 71 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P D D) (E (J 73 D) D)) D) D) (E (J 83 D) D)) (E (J 87 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 81 D) D)) (E (J 83 D) D)) D) (E (J 89 D) D)) D) D) (E (J 103 D) D)) (E (J 109 D) D)) D) D) (E (J 139 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 87 D) D)) D) D) (E (J 97 D) D)) (E (J 99 D) D)) D) (E (J 109 D) D)) D) D) (E (J 129 D) D)) (E (J 139 D) D)) D) D) (E (J 189 D) D)) D) D) (E (J 345 D) D)) D) D)) (E (J 43 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 91 D) D)) D) (E (J 97 D) D)) D) D) (E (J 107 D) D)) (E (J 113 D) D)) D) (E (J 125 D) D)) D) D) (E (J 151 D) D)) (E (J 165 D) D)) D) D) (E (J 241 D) D)) D) D) (E (J 559 D) D)) D)) D)) D) (E (J 47 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 99 D) D)) D) D) D) (E (J 109 D) D)) D) D) (E (J 121 D) D)) D) (E (J 129 D) D)) D) D) (E (J 149 D) D)) (E (J 159 D) D)) D) (E (J 183 D) D)) D) D) (E (J 249 D) D)) (E (J 289 D) D)) D) D) (E (J 633 D) D)) D) D)) D)) D) D) (E (J 65 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 135 D) D)) D) D) D) D) D) D) (E (J 157 D) D)) D) (E (J 165 D) D)) (E (J 169 D) D)) D) (E (J 181 D) D)) (E (J 187 D) D)) D) (E (J 203 D) D)) D) D) D) (E (J 249 D) D)) D) D) (E (J 311 D) D)) D) (E (J 383 D) D)) D) D) (E (J 631 D) D)) (E (J 831 D) D)) D) (E (J 2681 D) D))) (E (J 69 D) D))) (E (J 75 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 183 D) D)) D) (E (J 193 D) D)) D) D) D) D) D) D) (E (J 237 D) D)) D) (E (J 255 D) D)) (E (J 267 D) D)) D) (E (J 295 D) D)) (E (J 313 D) D)) D) (E (J 359 D) D)) D) D) D) (E (J 537 D) D)) D) D) (E (J 943 D) D)) D) (E (J 2191 D) D)) D)) (E (J 83 D) D))) D) D) (E (J 227 D) (E (J 389 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk23 : (State.search 3773 4800 13 3).Closed :=
  checkCertificate_sound cert_chunk23 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk24 : Certificate := (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (J 39 D) D)) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 41 D) D)) D) D) D)) (E (P (P (P (P (P D D) (E (J 45 D) D)) D) D) (E (J 59 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 53 D) D)) D) (E (J 59 D) D)) (E (J 63 D) D)) D) (E (J 77 D) D)) D) D) (E (J 125 D) D)) (E (J 171 D) D)) D) D) D)) D) (E (P D D) D))) (E (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P (P D (E (J 45 D) D)) (E (J 49 D) D)) D) (E (J 55 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P D D) (E (J 51 D) D)) (E (J 53 D) D)) D) (E (J 63 D) D)) D) D) (E (J 93 D) D)) D)) D) D) (E (J 29 (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 65 D) D)) D) D) (E (J 77 D) D)) D) (E (J 91 D) D)) (E (J 101 D) D)) D) (E (J 139 D) D)) D) D) (E (J 471 D) D))) D)) D) (E (J 39 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 97 D) D)) D) D) (E (J 113 D) D)) (E (J 119 D) D)) D) D) (E (J 155 D) D)) D) D) (E (J 245 D) D)) D) (E (J 465 D) D)) (E (J 959 D) D))) (E (J 43 D) D))) (E (P (P D D) (E (J 45 D) D)) D))) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk24 : (State.search 2401 2801 15 4).Closed :=
  checkCertificate_sound cert_chunk24 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk25 : Certificate := (P (P (P (S (State.search 2401 2801 15 4) chunk24) (E (J 15 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P (P D D) D) D)) D) (E (P (P (P (P (P D (E (J 55 D) D)) D) D) (E (J 65 D) D)) D) D)) (E (P (P (P (P (P (P (P D D) (E (J 59 D) D)) D) D) (E (J 69 D) D)) D) (E (J 81 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P D (E (J 61 D) D)) D) D) (E (J 71 D) D)) D) D) (E (J 85 D) D)) D) (E (J 101 D) D)) (E (J 115 D) D)) D) D)) D) D) (E (J 35 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 87 D) D)) (E (J 91 D) D)) D) D) (E (J 111 D) D)) D) D) (E (J 149 D) D)) D) (E (J 211 D) D)) (E (J 275 D) D)) D) (E (J 937 D) D))) D)) (E (J 37 (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 107 D) D)) (E (J 113 D) D)) D) D) (E (J 145 D) D)) D) D) (E (J 221 D) D)) D) (E (J 385 D) D)) (E (J 673 D) D)) D)) D)) D) D) (E (J 57 (P (P (P (P (P (P (P D (E (J 339 D) D)) D) (E (J 473 D) D)) D) D) (E (J 1509 D) D)) (E (J 8607 D) D))) D)) D) (E (J 121 D) (E (J 179 D) D))) (E (J 429 D) D))) (E (J 17 (P (P (P (P D D) (E (J 85 D) D)) D) (E (J 367 D) D))) D))) (E (J 19 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P (P D D) D) D)) D) D) (E (P (P (P (P (P (P D (E (J 115 D) D)) D) D) (E (J 145 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P D (E (J 135 D) D)) (E (J 147 D) D)) D) D) (E (J 203 D) D)) D) D) (E (J 393 D) D)) D) D)) (E (J 43 (P (P (P (P (P (P (P (P (P D (E (J 161 D) D)) (E (J 175 D) D)) D) D) (E (J 263 D) D)) D) D) (E (J 699 D) D)) D)) D)) D) (E (J 49 (P (P (P (P (P (P (P (P D D) D) (E (J 273 D) D)) (E (J 321 D) D)) D) D) (E (J 819 D) D)) D)) D)) D) D) (E (J 65 (P (P D D) (E (J 63561 D) D))) D)) (E (J 77 D) D)) D) D) (E (J 247 D) (E (J 451 D) D))) D)) (E (J 25 (P (P D (E (J 193 D) D)) D)) (E (J 25 D) D)))) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk25 : (State.search 2401 2801 9 4).Closed :=
  checkCertificate_sound cert_chunk25 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk26 : Certificate := (E (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (J 39 D) (E (J 39 D) D))) (E (P (P D D) (E (J 41 D) D)) D))) D) D) (E (P (P (P (P D (E (P D D) D)) (E (P (P (P D D) D) (E (J 41 D) D)) D)) D) D) D))) D) (E (P (P (P (P (P (P (P D D) (E (P (P (P D (E (J 41 D) D)) D) D) (E (P D D) D))) (E (P (P (P (P (P D D) (E (J 45 D) D)) D) D) (E (J 59 D) (E (J 61 D) D))) (E (P (P (P D D) D) (E (J 63 D) D)) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 51 (P D (E D D))) D)) D) (E (J 57 D) D)) (E (J 61 (P D D)) D)) D) (E (J 73 D) D)) D) D) (E (J 119 D) (E (J 135 D) D))) (E (J 161 D) (E (J 197 D) D))) D) D) (E (J 25 (P (P (P (P (P (P (P (P D (E (J 69 D) D)) D) (E (J 85 D) D)) D) D) (E (J 153 D) D)) (E (J 227 D) D)) D)) D))) D) (E (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 45 D) D)) D) D) D)) (E (P (P (P (P (P (P D (E (J 45 D) D)) D) (E (J 51 D) D)) D) D) (E (J 69 D) D)) D)) D) D) (E (J 25 (P (P (P (P (P (P (P (P (P (P D D) (E (J 69 D) D)) (E (J 75 D) D)) D) (E (J 93 D) D)) D) D) (E (J 175 D) D)) (E (J 279 D) D)) D)) D)) D) D))) (S (State.power 343 400 17 1 3) chunk21)) D) (S (State.power 343 400 13 1 3) chunk22)) (E (S (State.search 3773 4800 13 3) chunk23) (E (J 23 (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 53 D) D)) D) (E (J 59 D) D)) (E (J 63 D) D)) D) (E (J 77 D) D)) D) D) (E (J 129 D) D)) (E (J 181 D) D)) D) D)) (E (J 25 D) (E (J 25 D) D))))) D) (E (S (State.search 2401 2801 9 4) chunk25) (E (P (P (P (P (P (P (P (P D (E (P D D) D)) D) (E (P (P (P (P D D) D) (E (P (P (P (P D (E (J 125 D) D)) (E (J 173 D) D)) D) D) D)) D) D)) (E (P (P (P (P (P (P D (E (P D (E (J 93 D) D)) D)) D) D) (E (J 29 (P (P D D) (E (J 481 D) D))) D)) D) (E (J 39 D) D)) D)) D) (E (J 15 (P (P (P (P (P (P (P (P D (E (J 35 D) D)) (E (J 37 D) D)) D) D) (E (J 57 D) D)) D) (E (J 121 D) D)) (E (J 439 D) D))) (E (J 17 D) D))) (E (J 19 (P (P (P (P (P (P D (E (J 67 D) D)) (E (J 77 D) D)) D) D) (E (J 251 D) D)) D)) (E (J 25 D) D))) D) (E (P (P (P (P D D) (E (J 15 (P D (E (J 439 D) D))) D)) (E (J 19 D) D)) D) (E (P D D) D)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk26 : (State.power 1 1 7 3 4).Closed :=
  checkCertificate_sound cert_chunk26 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk27 : Certificate := (P (P (S (State.search 7 8 13 4) chunk12) (E (J 13 (P (P (S (State.search 77 96 19 3) chunk8) (E (J 99 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 201 D) D)) (E (J 203 D) D)) D) (E (J 207 D) D)) (E (J 209 D) D)) D) D) D) D) (E (J 223 D) D)) (E (J 227 D) D)) D) D) (E (J 237 D) D)) D) D) (E (J 249 D) D)) D) (E (J 259 D) D)) D) D) (E (J 275 D) D)) D) D) (E (J 295 D) D)) (E (J 303 D) D)) D) D) D) D) (E (J 355 D) D)) (E (J 369 D) D)) D) D) (E (J 421 D) D)) D) (E (J 467 D) D)) D) D) D) D) D) D) (E (J 855 D) (E (J 915 D) D))) D) (E (J 1179 D) (E (J 1307 D) D))) (E (J 1473 D) (E (J 1689 D) D))) D) (E (J 3135 D) (E (J 4431 D) D))) (E (J 7775 D) (E (J 31717 D) D)))) (E (J 147 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 411 D) D)) D) (E (J 423 D) D)) (E (J 431 D) D)) D) (E (J 445 D) D)) D) D) D) D) D) (E (J 501 D) D)) D) D) D) D) D) (E (J 585 D) D)) (E (J 603 D) D)) D) (E (J 645 D) D)) (E (J 667 D) D)) D) D) D) D) (E (J 827 D) D)) (E (J 871 D) D)) D) D) (E (J 1047 D) D)) D) D) (E (J 1337 D) D)) D) (E (J 1661 D) D)) D) D) (E (J 2709 D) D)) D) D) (E (J 8505 D) D)) (E (J 34181 D) D))) (E (J 151 D) (E (J 151 D) D))))) D)) (S (State.power 7 8 11 2 3) chunk11))) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk27 : (State.search 7 8 9 4).Closed :=
  checkCertificate_sound cert_chunk27 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk28 : Certificate := (P (P (P D (E (P D D) (E (P D D) (E (P (P D (E D (E (P D (E D D)) D))) D) (E (P (P D (E D D)) D) D))))) (E (S (State.search 11 12 13 4) chunk1) (E (S (State.search 121 133 13 4) chunk0) (E (P (P (P D (E (P D (E (P (P D (E D (E (J 25 D) D))) D) (E (P (P D (E (J 25 D) D)) D) D))) (E (P (P D D) (E (P (P D (E (J 25 D) D)) D) D)) D))) D) (E (P (P (P (P (P D (E (P D D) (E (P D D) D))) D) (E (P (P (P (P (P D (E D (E (J 31 D) D))) D) D) (E (J 41 D) (E (J 43 D) D))) D) (E (P (P (P (P (P D (E (J 33 D) D)) D) D) (E (J 45 D) D)) D) D))) (E (P (P (P (P (P (P (P D (E (J 33 D) D)) (E (J 37 D) (E (J 37 D) D))) D) D) (E (J 53 D) (E (J 59 D) D))) D) (E (J 101 D) (E (J 137 D) D))) (E (P (P (P (P (P (P (P (P D D) (E (J 37 D) D)) (E (J 41 D) D)) D) D) (E (J 65 D) D)) D) (E (J 151 D) D)) D))) D) (E (P (P (P (P (P (P D D) (E (P (P D D) D) D)) D) (E (P (P (P (P (P (P D (E (J 33 D) D)) (E (J 35 D) D)) D) D) (E (J 53 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P D D) D) (E (J 41 D) D)) (E (J 45 D) D)) D) D) (E (J 75 D) D)) D) (E (J 227 D) D)) D)) D) (E (P D D) D)))) (E (P (P (P D (E (P D (E (P (P D (E D D)) D) D)) D)) D) (E (P (P (P (P (P D (E (P D D) D)) D) (E (P (P (P (P (P D (E D D)) D) D) (E (J 41 D) D)) D) D)) (E (P (P (P (P (P (P (P D (E (J 33 D) D)) (E (J 37 D) D)) D) D) (E (J 53 D) D)) D) (E (J 101 D) D)) D)) D) (E (P D D) D))) (E (P D (E (P D D) D)) D)))))) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk28 : (State.search 1 1 9 5).Closed :=
  checkCertificate_sound cert_chunk28 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk29 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D D) (E (J 53 D) (E (J 55 D) D))) D) (E (P (P (P D D) (E (J 55 D) D)) D) D))) (E (P (P (P (P (P D D) D) (E (J 57 D) (E (J 57 D) D))) D) (E (J 63 D) (E (J 65 D) D))) (E (P (P (P (P (P D D) D) (E (J 59 D) D)) D) (E (J 65 D) D)) D))) D) (E (P (P (P (P (P (P (P (P D (E (J 57 D) (E (J 57 (P D (E D D))) D))) D) D) (E (J 65 D) (E (J 67 D) D))) D) (E (J 75 D) (E (J 79 D) D))) (E (J 83 D) (E (J 87 D) D))) D) (E (P (P (P (P (P (P (P (P (P D D) (E (J 59 D) D)) D) D) (E (J 69 D) D)) D) (E (J 79 D) D)) (E (J 87 D) D)) D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 67 D) (E (J 69 D) D))) (E (J 69 D) (E (J 71 D) D))) D) D) (E (J 81 D) (E (J 83 D) D))) D) D) (E (J 99 D) (E (J 105 D) D))) D) (E (J 123 D) (E (J 133 D) D))) (E (J 143 D) (E (J 157 D) D))) D) (E (J 227 D) (E (J 271 D) (E (J 273 D) D)))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 73 D) D)) (E (J 75 D) D)) D) D) (E (J 87 D) D)) D) D) (E (J 111 D) D)) D) (E (J 141 D) D)) (E (J 167 D) D)) D) (E (J 295 D) (E (J 375 D) D))) D) D) (E (P (P (P (P (P D (E (J 169 D) D)) D) (E (J 299 D) D)) D) D) D)))) (E (J 33 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 71 D) (E (J 71 D) D))) D) D) (E (J 79 D) (E (J 81 D) D))) (E (J 83 D) (E (J 85 D) D))) D) D) (E (J 97 D) (E (J 101 D) D))) D) D) (E (J 127 D) (E (J 135 D) D))) D) (E (J 169 D) (E (J 185 D) D))) (E (J 207 D) (E (J 237 D) D))) D) (E (J 447 D) (E (J 657 D) (E (J 665 D) D)))) D)) (E (J 35 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 73 D) D)) D) (E (J 77 D) D)) D) D) (E (J 87 D) D)) (E (J 91 D) D)) D) D) (E (J 109 D) D)) D) D) (E (J 149 D) D)) D) (E (J 209 D) D)) (E (J 273 D) D)) D) (E (J 923 D) (E (J 2693 D) D)))) (E (J 35 (P (P (P (P (P D D) (E (J 211 D) D)) (E (J 277 D) D)) D) (E (J 959 D) D))) D)))) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk29 : (State.search 115 144 25 3).Closed :=
  checkCertificate_sound cert_chunk29 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk30 : Certificate := (E (S (State.search 115 144 25 3) chunk29) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) (E (P (P (P (P D D) D) (E (J 59 D) D)) D) D)) (E (P (P (P (P (P (P D (E (J 55 D) D)) D) D) (E (J 63 D) D)) D) (E (J 71 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 63 D) D)) D) D) (E (J 75 D) D)) D) (E (J 87 D) D)) (E (J 97 D) D)) D) (E (P (P D (E (J 105 D) D)) D) D))) D) D) (E (J 33 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 69 D) D)) D) D) (E (J 77 D) D)) (E (J 79 D) D)) D) D) (E (J 95 D) D)) D) D) (E (J 121 D) D)) D) (E (J 159 D) D)) (E (J 193 D) (E (J 219 D) D))) D) (E (J 387 D) (E (J 537 D) D))) D)) (E (J 33 (P (P (P (P (P (P D D) (E (J 191 D) D)) (E (J 241 D) D)) D) (E (J 637 D) D)) D)) D))) (E (J 35 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) (E (J 75 D) D)) D) (E (J 81 D) D)) D) D) (E (J 91 D) D)) (E (J 97 D) D)) D) D) (E (J 119 D) D)) D) D) (E (J 165 D) D)) D) (E (J 243 D) D)) (E (J 333 D) (E (J 415 D) D))) D) (E (J 2373 D) D))) (E (J 37 (P (P (P (P (P (P D D) (E (J 205 D) D)) D) (E (J 339 D) D)) (E (J 543 D) D)) D)) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P (P D (E (J 63 D) D)) D) (E (J 71 D) D)) D)) D) (E (P (P (P (P (P D (E (J 75 D) D)) D) (E (J 89 D) D)) (E (J 99 D) D)) D) D)) D) D) (E (J 33 (P (P (P (P (P (P (P (P (P D D) D) (E (J 123 D) D)) D) (E (J 161 D) D)) (E (J 197 D) D)) D) (E (J 401 D) D)) D)) D)) (E (J 35 (P (P (P (P (P (P (P (P (P D (E (J 119 D) D)) D) D) (E (J 167 D) D)) D) (E (J 249 D) D)) (E (J 343 D) D)) D) (E (J 2919 D) D))) D)) D) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk30 : (State.power 5 6 23 1 3).Closed :=
  checkCertificate_sound cert_chunk30 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk31 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) (E (P D D) D))) D) D) (E (P (P (P (P (P (P D (E (J 61 D) (E (J 63 D) D))) D) D) (E (J 69 D) (E (J 71 D) D))) D) D) (E (P (P (P (P (P (P D (E (J 63 D) D)) D) D) (E (J 71 D) D)) D) D) D))) D) (E (P (P (P (P (P (P (P (P (P (P D D) (E (J 67 D) (E (J 69 D) D))) (E (J 69 D) (E (J 71 D) D))) D) D) (E (J 81 D) (E (J 83 D) D))) D) D) (E (J 99 D) (E (J 103 D) D))) D) (E (P (P (P (P (P (P (P (P (P (P D D) (E (J 69 D) D)) (E (J 73 D) D)) D) D) (E (J 83 D) D)) D) D) (E (J 105 D) D)) D) D))) (E (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 73 D) (E (J 73 D) D))) (E (J 75 D) (E (J 77 D) D))) D) D) (E (J 89 D) (E (J 91 D) D))) D) D) (E (J 111 D) (E (J 117 D) D))) D) (E (J 143 D) (E (J 155 D) D))) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 69 D) D)) D) D) (E (J 75 D) D)) (E (J 79 D) D)) D) D) (E (J 93 D) D)) D) D) (E (J 119 D) D)) D) (E (J 155 D) D)) D))) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 75 D) (E (J 75 D) D))) D) (E (J 79 D) (E (J 81 D) D))) D) D) (E (J 89 D) (E (J 91 D) D))) (E (J 93 D) (E (J 97 D) D))) D) D) (E (J 115 D) (E (J 119 D) D))) D) D) (E (J 157 D) (E (J 169 D) D))) D) (E (J 227 D) (E (J 257 D) D))) (E (J 303 D) (E (J 367 D) D))) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 75 D) D)) (E (J 79 D) D)) D) (E (J 83 D) D)) D) D) (E (J 95 D) D)) (E (J 101 D) D)) D) D) (E (J 125 D) D)) D) D) (E (J 177 D) D)) D) (E (J 269 D) D)) (E (J 385 D) D)) D) D))) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk31 : (State.search 95 120 33 3).Closed :=
  checkCertificate_sound cert_chunk31 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk32 : Certificate := (P (P (P (P (S (State.search 95 120 33 3) chunk31) (E (J 43 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D (E (J 91 D) D))) D) D) (E (J 97 D) (E (J 97 D) D))) D) (E (J 103 D) (E (J 103 D) D))) D) D) (E (J 115 D) (E (J 117 D) D))) (E (J 119 D) (E (J 123 D) D))) D) (E (J 133 D) (E (J 137 D) D))) D) D) (E (J 165 D) (E (J 173 D) D))) (E (J 181 D) (E (J 191 D) D))) D) D) (E (J 275 D) (E (J 305 D) D))) D) D) (E (J 789 D) (E (J 1217 D) D))) D)) (E (J 45 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 99 D) D)) D) D) (E (J 107 D) D)) D) (E (J 115 D) D)) D) D) (E (J 129 D) D)) (E (J 137 D) D)) D) (E (J 153 D) D)) D) D) (E (J 197 D) D)) (E (J 221 D) D)) D) D) (E (J 381 D) D)) D) D) (E (J 3883 D) D))) (E (J 45 D) D)))) (E (J 49 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 101 D) (E (J 101 D) D))) D) D) D) (E (J 111 D) (E (J 113 D) D))) D) D) (E (J 121 D) (E (J 123 D) D))) D) (E (J 131 D) (E (J 135 D) D))) D) D) (E (J 151 D) (E (J 157 D) D))) (E (J 161 D) (E (J 167 D) D))) D) (E (J 187 D) (E (J 195 D) D))) D) D) (E (J 255 D) (E (J 275 D) D))) (E (J 297 D) (E (J 325 D) D))) D) D) (E (J 679 D) (E (J 889 D) D))) D)) (E (J 51 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 107 D) D)) (E (J 109 D) D)) D) (E (J 113 D) D)) D) D) D) (E (J 127 D) D)) D) D) (E (J 141 D) D)) D) (E (J 155 D) D)) D) D) (E (J 185 D) D)) (E (J 199 D) D)) D) (E (J 237 D) D)) D) D) (E (J 363 D) D)) (E (J 453 D) D)) D) D) (E (J 3079 D) D))) (E (J 51 D) D)))) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk32 : (State.search 95 120 25 3).Closed :=
  checkCertificate_sound cert_chunk32 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk33 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E (J 63 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P D D) D) (E (J 71 D) D)) (E (J 73 D) D)) D) D) (E (J 85 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 73 D) D)) D) D) (E (J 81 D) D)) (E (J 85 D) D)) D) D) (E (J 101 D) D)) D) D) (E (J 135 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 75 D) D)) D) (E (J 79 D) D)) D) D) (E (J 89 D) D)) (E (J 95 D) D)) D) D) (E (J 115 D) D)) D) D) (E (J 159 D) D)) D) (E (J 229 D) (E (J 261 D) D))) (E (P D (E (J 265 D) D)) D))) D) (E (J 39 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 81 D) D)) D) D) (E (J 89 D) D)) (E (J 93 D) D)) D) (E (J 99 D) D)) D) D) (E (J 117 D) D)) (E (J 125 D) D)) D) D) (E (J 165 D) D)) D) D) (E (J 269 D) D)) D) (E (J 561 D) (E (J 797 D) D))) (E (J 1485 D) (E (J 10781 D) D)))) (E (J 41 (P (P (P D (E (J 333 D) D)) D) (E (J 933 D) D))) D))) D) D) (E (J 49 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 105 D) D)) D) D) D) (E (J 117 D) D)) D) D) (E (J 129 D) D)) D) (E (J 141 D) D)) D) D) (E (J 163 D) D)) (E (J 175 D) D)) D) (E (J 205 D) D)) D) D) (E (J 291 D) D)) (E (J 347 D) D)) D) D) (E (J 1001 D) D)) D)) (E (J 53 D) D))) (E (J 55 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 115 D) D)) D) (E (J 119 D) D)) (E (J 121 D) D)) D) (E (J 127 D) D)) (E (J 129 D) D)) D) (E (J 137 D) D)) D) D) D) (E (J 157 D) D)) D) D) (E (J 179 D) D)) D) (E (J 201 D) D)) D) D) (E (J 253 D) D)) (E (J 281 D) D)) D) (E (J 367 D) D)) D) D) (E (J 783 D) D)) (E (J 1369 D) D)) D)) (E (J 59 D) D))) D) D) (E (J 111 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 297 D) D)) (E (J 301 D) D)) D) D) (E (J 321 D) D)) D) D) (E (J 343 D) D)) D) (E (J 361 D) D)) D) D) (E (J 395 D) D)) D) D) (E (J 439 D) D)) (E (J 457 D) D)) D) D) D) D) (E (J 583 D) D)) (E (J 621 D) D)) D) D) (E (J 783 D) D)) D) (E (J 965 D) D)) D) D) D) D) D) D) (E (J 14523 D) D))) (E (J 139 D) D))) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk33 : (State.search 1805 2286 21 3).Closed :=
  checkCertificate_sound cert_chunk33 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk34 : Certificate := (E (P (P (S (State.search 95 120 25 3) chunk32) (E (J 85 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (J 181 D) D)) D) (E (J 185 D) D)) D) D) (E (J 193 D) D)) D) D) (E (J 203 D) D)) (E (J 207 D) D)) D) D) D) D) (E (J 229 D) D)) (E (J 235 D) D)) D) D) (E (J 255 D) D)) D) (E (J 273 D) D)) D) D) D) D) D) D) (E (J 371 D) D)) D) (E (J 421 D) D)) (E (J 453 D) D)) D) (E (J 541 D) (E (J 571 D) D))) (E (J 603 D) (E (J 641 D) D))) D) (E (J 799 D) (E (J 873 D) D))) D) D) D) (E (J 2991 D) (E (J 4773 D) D))) D)) (E (J 101 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 253 D) D)) D) D) (E (J 267 D) D)) D) (E (J 279 D) D)) D) D) (E (J 299 D) D)) D) D) (E (J 323 D) D)) (E (J 331 D) D)) D) D) D) D) (E (J 395 D) D)) (E (J 411 D) D)) D) D) (E (J 477 D) D)) D) (E (J 539 D) D)) D) D) D) D) D) D) (E (J 1127 D) D)) D) (E (J 1769 D) D)) (E (J 2529 D) D)) D) (E (J 27979 D) D))) (E (J 103 D) D)))) D) (E (S (State.search 1805 2286 21 3) chunk33) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P D (E (J 87 D) D)) D) D) D)) D) (E (P (P (P (P (P (P D D) (E (J 103 D) D)) D) D) (E (J 137 D) D)) D) D)) (E (P (P (P (P (P (P (P (P D D) D) (E (J 117 D) D)) D) D) (E (J 163 D) D)) D) (E (J 237 D) D)) D)) D) (E (J 39 (P (P (P (P (P (P (P (P (P (P D (E (J 127 D) D)) D) D) (E (J 167 D) D)) D) D) (E (J 279 D) D)) D) (E (J 609 D) D)) (E (J 1869 D) D))) D)) D) D) (E (J 49 (P (P (P (P (P (P (P D D) (E (J 303 D) D)) (E (J 363 D) D)) D) D) (E (J 1163 D) D)) D)) D)) (E (J 55 (P (P (P (P D D) (E (J 877 D) D)) (E (J 1687 D) D)) D)) D)) D) D) (E (J 113 D) D)) D) (E (P (P D (E (J 113 D) D)) D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk34 : (State.power 5 6 19 1 3).Closed :=
  checkCertificate_sound cert_chunk34 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk35 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D (E (P (P D D) (E (J 65 D) (E (J 67 D) D))) (E (P (P D D) (E (J 67 D) D)) D))) D) D) (E (P (P (P (P (P (P (P D (E D (E (J 69 D) D))) D) D) (E (J 75 D) (E (J 77 D) D))) (E (J 79 D) (E (J 81 D) D))) D) D) (E (P (P (P (P (P (P (P D (E (J 69 D) D)) D) D) (E (J 77 D) D)) (E (J 81 D) D)) D) D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D (E (J 75 D) D))) (E (J 75 D) (E (J 77 D) D))) D) (E (J 81 D) (E (J 83 D) D))) D) D) (E (J 91 D) (E (J 93 D) D))) (E (J 97 D) (E (J 99 D) D))) D) D) (E (J 117 D) (E (J 123 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 75 D) D)) (E (J 79 D) D)) D) (E (J 83 D) D)) D) D) (E (J 95 D) D)) (E (J 101 D) D)) D) D) (E (J 125 D) D)) D) D) D))) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 85 D) (E (J 87 D) D))) (E (J 89 D) (E (J 91 D) D))) D) (E (J 95 D) (E (J 97 D) D))) D) D) (E (J 111 D) (E (J 115 D) D))) (E (J 119 D) (E (J 123 D) D))) D) D) (E (J 153 D) (E (J 161 D) D))) D) D) (E (J 239 D) (E (J 269 D) D))) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 83 D) D)) D) D) (E (J 89 D) D)) (E (J 93 D) D)) D) (E (J 101 D) D)) D) D) (E (J 119 D) D)) (E (J 127 D) D)) D) D) (E (J 167 D) D)) D) D) (E (J 275 D) D)) D) D))) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 87 D) (E (J 87 D) D))) D) D) (E (J 95 D) (E (J 97 D) D))) (E (J 99 D) (E (J 101 D) D))) D) (E (J 107 D) (E (J 109 D) D))) D) D) (E (J 127 D) (E (J 131 D) D))) (E (J 137 D) (E (J 143 D) D))) D) D) (E (J 185 D) (E (J 197 D) D))) D) D) (E (J 327 D) (E (J 383 D) D))) D) (E (J 897 D) (E (J 1705 D) D))) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 87 D) D)) D) (E (J 91 D) D)) D) D) (E (J 101 D) D)) (E (J 105 D) D)) D) (E (J 115 D) D)) D) D) (E (J 137 D) D)) (E (J 149 D) D)) D) D) (E (J 207 D) D)) D) D) (E (J 405 D) D)) D) (E (J 1871 D) D)) D))) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk35 : (State.search 85 108 39 3).Closed :=
  checkCertificate_sound cert_chunk35 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk36 : Certificate := (P (P (P (P (S (State.search 85 108 39 3) chunk35) (E (J 45 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 97 D) (E (J 97 D) D))) D) D) (E (J 105 D) (E (J 105 D) D))) D) (E (J 111 D) (E (J 113 D) D))) D) D) (E (J 125 D) (E (J 129 D) D))) (E (J 131 D) (E (J 135 D) D))) D) (E (J 149 D) (E (J 153 D) D))) D) D) (E (J 189 D) (E (J 199 D) D))) (E (J 211 D) (E (J 225 D) D))) D) D) (E (J 351 D) (E (J 401 D) D))) D) D) (E (J 2081 D) (E (J 26823 D) D)))) (E (J 47 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 103 D) D)) D) D) (E (J 113 D) D)) D) (E (J 121 D) D)) D) D) (E (J 139 D) D)) (E (J 145 D) D)) D) (E (J 165 D) D)) D) D) (E (J 219 D) D)) (E (J 249 D) D)) D) D) (E (J 469 D) D)) D) D)) (E (J 47 D) D)))) D) D) (E (J 59 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 131 D) D)) D) (E (J 137 D) D)) (E (J 139 D) D)) D) (E (J 147 D) D)) (E (J 151 D) (E (J 153 D) D))) D) (E (J 161 D) (E (J 163 D) D))) D) D) D) (E (J 189 D) (E (J 193 D) D))) D) D) (E (J 223 D) (E (J 231 D) D))) D) (E (J 257 D) (E (J 269 D) D))) D) D) (E (J 351 D) (E (J 375 D) D))) (E (J 405 D) (E (J 439 D) D))) D) (E (J 609 D) (E (J 705 D) D))) D) D) (E (J 5183 D) D))) (E (J 63 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 131 D) D)) D) D) D) D) D) D) (E (J 151 D) D)) D) (E (J 157 D) D)) (E (J 163 D) D)) D) (E (J 173 D) D)) (E (J 179 D) D)) D) (E (J 193 D) D)) D) D) D) (E (J 233 D) D)) D) D) (E (J 287 D) D)) D) (E (J 349 D) D)) D) D) (E (J 543 D) D)) (E (J 685 D) D)) D) (E (J 1585 D) D)) D)) (E (J 63 D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk36 : (State.search 85 108 31 3).Closed :=
  checkCertificate_sound cert_chunk36 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk37 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 71 D) D)) D) D) D)) (E (P (P (P (P (P D D) (E (J 75 D) D)) D) D) (E (J 83 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 79 D) D)) (E (J 81 D) D)) D) (E (J 87 D) D)) D) D) (E (J 99 D) D)) (E (J 105 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 87 D) D)) D) D) (E (J 97 D) D)) (E (J 101 D) D)) D) (E (J 109 D) D)) D) D) (E (J 131 D) D)) (E (J 141 D) D)) D) D) (E (J 193 D) D)) D) D) D)) D) (E (J 45 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 93 D) D)) D) D) (E (J 99 D) D)) D) (E (J 107 D) D)) D) D) (E (J 119 D) D)) (E (J 125 D) D)) D) (E (J 139 D) D)) D) D) (E (J 175 D) D)) (E (J 193 D) D)) D) D) (E (J 307 D) D)) D) D) (E (J 1115 D) D))) (E (J 45 D) D))) (E (J 47 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 103 D) D)) D) D) (E (J 113 D) D)) D) (E (J 121 D) D)) D) D) (E (J 137 D) D)) (E (J 145 D) D)) D) (E (J 165 D) D)) D) D) (E (J 217 D) D)) (E (J 247 D) D)) D) D) (E (J 465 D) D)) D) D)) (E (J 47 D) D))) D) (E (J 53 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 111 D) D)) D) (E (J 115 D) D)) (E (J 119 D) D)) D) (E (J 125 D) D)) D) D) D) (E (J 141 D) D)) D) D) (E (J 159 D) D)) D) (E (J 175 D) D)) D) D) (E (J 213 D) D)) (E (J 233 D) D)) D) (E (J 289 D) D)) D) D) (E (J 497 D) D)) (E (J 683 D) D)) D) D)) (E (J 55 D) D))) D) D) (E (J 75 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) (E (J 153 D) D)) D) D) D) D) (E (J 165 D) D)) (E (J 169 D) D)) D) D) (E (J 179 D) D)) D) (E (J 187 D) D)) D) D) D) D) D) D) (E (J 227 D) D)) D) (E (J 245 D) D)) (E (J 257 D) D)) D) (E (J 283 D) D)) (E (J 299 D) D)) D) (E (J 341 D) D)) D) D) D) (E (J 495 D) D)) D) D) (E (J 823 D) D)) D) (E (J 1633 D) D)) D)) (E (J 81 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk37 : (State.search 1445 1842 31 3).Closed :=
  checkCertificate_sound cert_chunk37 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk38 : Certificate := (J 19 (P (P (P (P (P (S (State.search 85 108 31 3) chunk36) (E (J 69 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) (E (J 141 D) D)) D) D) (E (J 149 D) D)) D) (E (J 155 D) D)) D) D) D) D) D) D) (E (J 181 D) D)) D) (E (J 193 D) D)) (E (J 199 D) D)) D) (E (J 215 D) D)) (E (J 225 D) (E (J 229 D) D))) D) (E (J 247 D) (E (J 253 D) D))) D) D) D) (E (J 319 D) (E (J 333 D) D))) D) D) (E (J 429 D) (E (J 459 D) D))) D) (E (J 581 D) (E (J 639 D) D))) D) D) (E (J 1439 D) (E (J 1961 D) D))) (E (J 3181 D) (E (J 8423 D) D)))) (E (J 75 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 153 D) D)) (E (J 155 D) D)) D) D) D) D) (E (J 167 D) D)) (E (J 169 D) D)) D) D) (E (J 179 D) D)) D) (E (J 187 D) D)) D) D) D) D) D) D) (E (J 229 D) D)) D) (E (J 249 D) D)) (E (J 259 D) D)) D) (E (J 287 D) D)) (E (J 303 D) D)) D) (E (J 345 D) D)) D) D) D) (E (J 505 D) D)) D) D) (E (J 851 D) D)) D) (E (J 1745 D) D)) D)) (E (J 75 D) D)))) D) D) (E (J 175 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 355 D) D)) D) (E (J 359 D) D)) (E (J 361 D) D)) D) D) D) D) (E (J 373 D) D)) D) D) (E (J 381 D) D)) D) D) D) D) D) D) (E (J 401 D) D)) D) (E (J 407 D) D)) (E (J 411 D) D)) D) (E (J 417 D) D)) D) D) D) D) D) D) (E (J 447 D) D)) D) D) D) D) (E (J 473 D) D)) (E (J 477 D) D)) D) (E (J 489 D) D)) D) D) (E (J 509 D) D)) (E (J 517 D) D)) D) D) (E (J 541 D) D)) D) D) (E (J 569 D) D)) D) D) (E (J 599 D) D)) D) D) D) D) (E (J 665 D) D)) (E (J 681 D) D)) D) D) (E (J 735 D) D)) D) (E (J 777 D) D)) (E (J 801 D) D)) D) (E (J 855 D) D)) D) D) D) D) D) (E (J 1093 D) D)) D) D) D) D) D) (E (J 1587 D) D)) (E (J 1727 D) D)) D) (E (J 2107 D) D)) (E (J 2377 D) D)) D) D) D) D) (E (J 7527 D) D)) (E (J 13997 D) D)) D)) (E (J 259 D) (E (J 265 D) D)))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk38 : (State.search 85 108 19 3).Closed :=
  checkCertificate_sound cert_chunk38 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk39 : Certificate := (E (S (State.search 85 108 19 3) chunk38) (E (J 21 (P (P (P (P (S (State.search 1445 1842 31 3) chunk37) (E (J 89 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 183 D) D)) D) D) (E (J 189 D) D)) D) D) (E (J 197 D) D)) D) (E (J 203 D) D)) D) D) (E (J 213 D) D)) D) D) (E (J 225 D) D)) (E (J 229 D) D)) D) D) D) D) (E (J 257 D) D)) (E (J 265 D) D)) D) D) (E (J 291 D) D)) D) (E (J 313 D) D)) D) D) D) D) D) D) (E (J 449 D) D)) D) (E (J 525 D) D)) (E (J 575 D) D)) D) (E (J 727 D) D)) (E (J 843 D) D)) D) (E (J 1279 D) D)) D) D) D)) (E (J 99 D) D))) D) D) (E (J 419 D) (E (J 1753 D) D)))) (E (J 21 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E (J 107 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P D (E (J 135 D) D)) (E (J 145 D) D)) D) D) (E (J 199 D) D)) D) D) D)) D) (E (J 45 (P (P (P (P (P (P (P (P (P D D) (E (J 181 D) D)) (E (J 201 D) D)) D) D) (E (J 325 D) D)) D) D) (E (J 1419 D) D))) D)) (E (J 47 (P (P (P (P (P (P (P (P D D) (E (J 227 D) D)) (E (J 259 D) D)) D) D) (E (J 511 D) D)) D) D)) D)) D) (E (J 53 (P (P (P (P (P (P D D) D) (E (J 549 D) D)) (E (J 785 D) D)) D) D)) D)) D) D) (E (J 75 D) D)) (E (J 91 D) D)) D) D) (E (J 455 D) (E (J 2641 D) D)))) (E (J 21 (P (P D D) (E (J 457 D) D))) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk39 : (State.power 5 6 17 1 3).Closed :=
  checkCertificate_sound cert_chunk39 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk40 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P (P D D) (E (J 101 D) D)) D) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P D (E D D)) (E (J 105 D) D)) D) (E (J 111 D) D)) D) D) D) (E (J 123 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 111 D) D)) (E (J 113 D) D)) D) (E (J 119 D) D)) D) D) D) (E (J 133 D) D)) D) D) (E (J 149 D) (E (J 153 D) D))) D) (E (P (P (P (P D D) D) (E (J 153 D) D)) D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 117 D) D)) (E (J 119 D) D)) D) (E (J 125 D) D)) (E (J 127 D) D)) D) (E (J 135 D) D)) D) D) D) (E (J 153 D) D)) D) D) (E (J 175 D) (E (J 181 D) D))) D) (E (J 197 D) (E (J 203 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P D D) (E (J 159 D) D)) D) D) (E (J 181 D) D)) D) (E (J 205 D) D)) D) D) D))) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 117 D) D)) D) (E (J 123 D) D)) (E (J 125 D) D)) D) (E (J 131 D) D)) (E (J 135 D) D)) D) (E (J 143 D) D)) D) D) D) (E (J 163 D) D)) D) D) (E (J 189 D) (E (J 193 D) D))) D) (E (J 213 D) (E (J 221 D) D))) D) D) (E (J 273 D) (E (J 287 D) D))) (E (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 169 D) D)) D) D) (E (J 195 D) D)) D) (E (J 223 D) D)) D) D) (E (J 289 D) D)) D))) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 131 D) D)) D) (E (J 137 D) D)) (E (J 139 D) D)) D) (E (J 147 D) D)) (E (J 151 D) D)) D) (E (J 161 D) D)) D) D) D) (E (J 189 D) (E (J 195 D) D))) D) D) (E (J 223 D) (E (J 231 D) D))) D) (E (J 259 D) (E (J 269 D) D))) D) D) (E (J 353 D) (E (J 377 D) D))) (E (J 407 D) (E (J 443 D) D))) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 167 D) D)) D) D) D) (E (J 197 D) D)) D) D) (E (J 235 D) D)) D) (E (J 275 D) D)) D) D) (E (J 383 D) D)) (E (J 447 D) D)) D) D))) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk40 : (State.search 65 84 63 3).Closed :=
  checkCertificate_sound cert_chunk40 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk41 : Certificate := (P (P (P (P (P (P (P (S (State.search 65 84 63 3) chunk40) (E (J 65 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 135 D) D)) D) (E (J 139 D) D)) D) D) D) D) D) D) (E (J 161 D) D)) D) (E (J 171 D) D)) (E (J 175 D) D)) D) (E (J 187 D) D)) (E (J 195 D) D)) D) (E (J 211 D) D)) D) D) D) (E (J 261 D) (E (J 271 D) D))) D) D) (E (J 331 D) (E (J 347 D) D))) D) (E (J 413 D) (E (J 443 D) D))) D) D) (E (J 721 D) (E (J 831 D) D))) (E (J 993 D) (E (J 1233 D) D))) D) (E (J 5651 D) D))) (E (J 67 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 197 D) D)) (E (J 205 D) D)) D) (E (J 223 D) D)) D) D) D) (E (J 281 D) D)) D) D) (E (J 363 D) D)) D) (E (J 465 D) D)) D) D) (E (J 891 D) D)) (E (J 1349 D) D)) D)) D))) (E (J 67 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 139 D) D)) D) D) (E (J 145 D) D)) D) (E (J 151 D) D)) D) D) D) D) D) D) (E (J 177 D) D)) D) (E (J 187 D) D)) (E (J 193 D) D)) D) (E (J 209 D) D)) (E (J 217 D) D)) D) (E (J 239 D) D)) D) D) D) (E (J 305 D) (E (J 317 D) D))) D) D) (E (J 405 D) (E (J 429 D) D))) D) (E (J 535 D) (E (J 585 D) D))) D) D) (E (J 1191 D) (E (J 1527 D) D))) (E (J 2177 D) (E (J 3793 D) D))) D)) (E (J 69 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 221 D) D)) (E (J 231 D) D)) D) (E (J 255 D) D)) D) D) D) (E (J 333 D) D)) D) D) (E (J 457 D) D)) D) (E (J 631 D) D)) D) D) (E (J 1793 D) D)) (E (J 5657 D) D))) D))) D) D) (E (J 79 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 161 D) D)) D) D) (E (J 167 D) D)) (E (J 169 D) D)) D) D) D) D) (E (J 185 D) D)) (E (J 189 D) D)) D) D) (E (J 201 D) D)) D) (E (J 211 D) D)) D) D) D) D) D) D) (E (J 267 D) D)) D) (E (J 291 D) D)) (E (J 307 D) D)) D) (E (J 345 D) D)) (E (J 369 D) D)) D) (E (J 433 D) D)) D) D) D) (E (J 721 D) (E (J 791 D) D))) D) D) (E (J 1711 D) (E (J 2269 D) D))) D)) (E (J 81 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 293 D) D)) D) (E (J 325 D) D)) (E (J 343 D) D)) D) (E (J 391 D) D)) (E (J 423 D) D)) D) (E (J 511 D) D)) D) D) D) (E (J 963 D) D)) D) D) (E (J 4257 D) D))) D))) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk41 : (State.search 65 84 49 3).Closed :=
  checkCertificate_sound cert_chunk41 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk42 : Certificate := (P (P (P (S (State.search 65 84 49 3) chunk41) (E (J 97 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 199 D) D)) (E (J 201 D) D)) D) D) D) D) (E (J 213 D) D)) (E (J 215 D) D)) D) D) (E (J 225 D) D)) D) D) (E (J 235 D) D)) D) (E (J 245 D) D)) D) D) (E (J 259 D) D)) D) D) (E (J 277 D) D)) (E (J 285 D) D)) D) D) D) D) (E (J 329 D) D)) (E (J 341 D) D)) D) D) (E (J 385 D) D)) D) (E (J 423 D) D)) D) D) D) D) D) D) (E (J 719 D) D)) D) (E (J 937 D) D)) (E (J 1115 D) D)) D) (E (J 1861 D) D)) (E (J 2883 D) D)) D)) (E (J 101 (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 1057 D) D)) D) (E (J 1603 D) D)) (E (J 2205 D) D)) D) (E (J 10631 D) D))) D))) D) (E (J 119 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 243 D) D)) (E (J 245 D) D)) D) D) (E (J 251 D) D)) D) (E (J 255 D) D)) (E (J 259 D) D)) D) (E (J 263 D) D)) D) D) D) D) D) (E (J 283 D) D)) D) D) D) D) D) (E (J 307 D) D)) (E (J 313 D) D)) D) (E (J 323 D) D)) (E (J 329 D) D)) D) D) D) D) (E (J 363 D) D)) (E (J 371 D) D)) D) D) (E (J 399 D) D)) D) D) (E (J 435 D) D)) D) (E (J 465 D) D)) D) D) (E (J 523 D) D)) D) D) (E (J 601 D) D)) (E (J 635 D) D)) D) D) D) D) (E (J 913 D) D)) (E (J 1009 D) D)) D) D) (E (J 1519 D) D)) D) (E (J 2381 D) D)) D) D) D)) (E (J 127 (P (P D (E (J 7691 D) D)) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk42 : (State.search 65 84 43 3).Closed :=
  checkCertificate_sound cert_chunk42 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk43 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P (P D D) D) D)) D) (E (P (P (P (P (P D D) D) D) (E (J 127 D) D)) D) D)) (E (P (P (P (P (P (P D D) D) D) (E (J 131 D) D)) D) (E (J 135 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 137 D) D)) D) (E (J 143 D) D)) (E (J 147 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) D) (E (J 141 D) D)) D) (E (J 147 D) D)) (E (J 151 D) D)) D) (E (J 159 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 129 D) D)) D) D) D) D) D) D) (E (J 149 D) D)) D) (E (J 157 D) D)) (E (J 161 D) D)) D) (E (J 171 D) D)) (E (J 177 D) D)) D) D)) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 143 D) D)) D) (E (J 147 D) D)) D) D) D) D) D) D) (E (J 173 D) D)) D) (E (J 183 D) D)) (E (J 189 D) D)) D) (E (J 203 D) D)) (E (J 211 D) D)) D) (E (J 229 D) D)) D) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 151 D) D)) (E (J 153 D) D)) D) D) (E (J 161 D) D)) D) (E (J 167 D) D)) D) D) D) D) D) D) (E (J 201 D) D)) D) (E (J 213 D) D)) (E (J 221 D) D)) D) (E (J 241 D) D)) (E (J 253 D) D)) D) (E (J 281 D) D)) D) D) D) (E (J 381 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) (E (J 153 D) D)) D) D) D) D) (E (J 165 D) D)) (E (J 169 D) D)) D) D) (E (J 179 D) D)) D) (E (J 187 D) D)) D) D) D) D) D) D) (E (J 227 D) D)) D) (E (J 245 D) D)) (E (J 257 D) D)) D) (E (J 283 D) D)) (E (J 299 D) D)) D) (E (J 339 D) D)) D) D) D) (E (J 495 D) D)) D) D) (E (J 821 D) D)) D) D)) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk43 : (State.search 845 1098 75 3).Closed :=
  checkCertificate_sound cert_chunk43 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk44 : Certificate := (P (P (P (P (P (P (P (S (State.search 845 1098 75 3) chunk43) (E (J 81 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 165 D) D)) D) D) (E (J 171 D) D)) D) D) (E (J 179 D) D)) (E (J 183 D) D)) D) D) D) D) (E (J 199 D) D)) (E (J 203 D) D)) D) D) (E (J 219 D) D)) D) (E (J 231 D) D)) D) D) D) D) D) D) (E (J 297 D) D)) D) (E (J 329 D) D)) (E (J 349 D) D)) D) (E (J 399 D) D)) (E (J 431 D) D)) D) (E (J 523 D) D)) D) D) D) (E (J 1005 D) D)) D) D) (E (J 5229 D) D))) D)) (E (J 83 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 171 D) D)) D) (E (J 175 D) D)) D) D) (E (J 183 D) D)) D) D) (E (J 193 D) D)) (E (J 195 D) D)) D) D) D) D) (E (J 217 D) D)) (E (J 221 D) D)) D) D) (E (J 239 D) D)) D) (E (J 253 D) D)) D) D) D) D) D) D) (E (J 335 D) D)) D) (E (J 377 D) D)) (E (J 403 D) D)) D) (E (J 471 D) D)) (E (J 517 D) D)) D) (E (J 653 D) D)) D) D) D) (E (J 1629 D) D)) D) D)) D)) D) (E (J 89 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 199 D) D)) D) (E (J 207 D) D)) D) D) (E (J 217 D) D)) D) D) (E (J 229 D) D)) (E (J 233 D) D)) D) D) D) D) (E (J 263 D) D)) (E (J 271 D) D)) D) D) (E (J 297 D) D)) D) (E (J 321 D) D)) D) D) D) D) D) D) (E (J 465 D) D)) D) (E (J 547 D) D)) (E (J 603 D) D)) D) (E (J 771 D) D)) (E (J 903 D) D)) D) (E (J 1425 D) D)) D) D) D)) D)) D) D) (E (J 103 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 267 D) D)) D) D) (E (J 281 D) D)) D) (E (J 293 D) D)) D) D) (E (J 315 D) D)) D) D) (E (J 343 D) D)) (E (J 353 D) D)) D) D) D) D) (E (J 427 D) D)) (E (J 445 D) D)) D) D) (E (J 523 D) D)) D) (E (J 599 D) D)) D) D) D) D) D) D) (E (J 1425 D) D)) D) (E (J 2631 D) D)) (E (J 4757 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk44 : (State.search 845 1098 61 3).Closed :=
  checkCertificate_sound cert_chunk44 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk45 : Certificate := (J 31 (P (P (P (P (P (S (State.search 65 84 43 3) chunk42) (E (J 139 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 281 D) D)) D) D) (E (J 287 D) D)) (E (J 289 D) D)) D) D) (E (J 297 D) D)) D) D) (E (J 305 D) D)) D) D) (E (J 315 D) D)) D) D) D) D) (E (J 331 D) D)) (E (J 335 D) D)) D) D) (E (J 347 D) D)) D) (E (J 357 D) D)) (E (J 361 D) D)) D) (E (J 373 D) D)) D) D) D) D) D) (E (J 411 D) D)) D) D) D) D) D) (E (J 467 D) D)) (E (J 477 D) D)) D) (E (J 503 D) D)) (E (J 517 D) D)) D) D) D) D) (E (J 607 D) D)) (E (J 631 D) D)) D) D) (E (J 719 D) D)) D) D) (E (J 843 D) D)) D) (E (J 963 D) D)) D) D) (E (J 1241 D) D)) D) D) (E (J 1803 D) D)) (E (J 2145 D) D)) D) D) D) D)) (E (J 151 D) D))) D) (E (J 217 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 439 D) D)) (E (J 441 D) D)) D) D) D) D) (E (J 451 D) D)) (E (J 453 D) D)) D) D) D) D) (E (J 467 D) D)) D) D) D) (E (J 477 D) D)) D) (E (J 483 D) D)) D) D) D) (E (J 495 D) D)) D) D) (E (J 505 D) D)) D) (E (J 513 D) D)) D) D) (E (J 523 D) D)) D) D) (E (J 537 D) D)) D) D) D) (E (J 555 D) D)) D) D) (E (J 569 D) D)) D) (E (J 579 D) D)) (E (J 585 D) D)) D) D) D) D) (E (J 617 D) D)) D) D) (E (J 637 D) D)) D) D) D) D) D) D) (E (J 697 D) D)) D) (E (J 717 D) D)) (E (J 727 D) D)) D) (E (J 751 D) D)) D) D) D) D) D) D) (E (J 849 D) D)) D) D) D) D) (E (J 945 D) D)) (E (J 969 D) D)) D) (E (J 1019 D) D)) D) D) (E (J 1109 D) D)) (E (J 1145 D) D)) D) D) (E (J 1267 D) D)) D) D) (E (J 1427 D) D)) D) D) (E (J 1643 D) D)) D) D) D) D) (E (J 2255 D) D)) (E (J 2445 D) D)) D) D) (E (J 3315 D) D)) D) (E (J 4405 D) D)) (E (J 5299 D) D)) D) (E (J 9089 D) D)) D) D)) (E (J 257 D) (E (J 257 D) D)))) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk45 : (State.search 65 84 15 3).Closed :=
  checkCertificate_sound cert_chunk45 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk46 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (P (P D (E (J 43 D) (E (J 45 D) D))) D) (E (P (P D (E (J 45 D) D)) D) D))) D) D) (E (P (P (P (P D D) (E (P (P (P D (E D D)) (E (J 45 D) D)) D) D)) D) D) (E (P D D) D)))) (E (P (P (P (P (P D D) (E (P (P (P D (E (J 45 D) (E (J 47 D) D))) (E (J 47 D) (E (J 49 D) D))) D) (E (P (P (P D (E (J 47 D) D)) (E (J 49 D) D)) D) D))) D) D) (E (P (P (P (P (P (P (P (P (P D D) (E (J 53 D) (E (J 55 D) D))) D) (E (J 59 D) (E (J 61 D) D))) (E (J 63 D) (E (J 67 D) D))) D) (E (J 77 D) (E (J 81 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 57 D) D)) D) (E (J 63 D) D)) (E (J 67 D) D)) D) (E (J 83 D) D)) D) D) (E (P (P (P (P D D) (E (J 83 D) D)) D) D) D)))) (E (P (P (P (P (P (P D (E D D)) D) (E (P (P (P (P D D) (E (J 47 D) D)) (E (J 51 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 57 D) D)) D) (E (J 63 D) D)) (E (J 69 D) D)) D) (E (J 83 D) (E (J 89 D) D))) D) D) (E (P (P (P (P D D) (E (J 91 D) D)) D) D) D))) (E (P (P (P D D) D) (E (P (P (P (P (P D (E (J 69 D) D)) D) (E (J 83 D) D)) D) D) D)) D)))) D) D) (S (State.power 5 6 23 1 3) chunk30)) D) (S (State.power 5 6 19 1 3) chunk34)) (S (State.power 5 6 17 1 3) chunk39)) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk46 : (State.search 5 6 15 4).Closed :=
  checkCertificate_sound cert_chunk46 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk47 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 169 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P D D) (E (J 173 D) D)) D) (E (J 177 D) D)) D) D) (E (J 185 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 175 D) D)) D) (E (J 179 D) D)) D) D) (E (J 187 D) D)) D) D) (E (J 197 D) D)) D)) D) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 185 D) D)) D) D) (E (J 191 D) D)) D) (E (J 197 D) D)) D) D) (E (J 207 D) D)) D) D) (E (J 217 D) D)) (E (J 223 D) D)) D) D) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 181 D) D)) D) D) (E (J 187 D) D)) D) D) (E (J 195 D) D)) D) (E (J 201 D) D)) D) D) (E (J 211 D) D)) D) D) (E (J 223 D) D)) (E (J 227 D) D)) D) D) D) D) (E (J 255 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 191 D) D)) (E (J 193 D) D)) D) D) (E (J 201 D) D)) D) D) (E (J 209 D) D)) D) (E (J 215 D) D)) D) D) (E (J 227 D) D)) D) D) (E (J 241 D) D)) (E (J 247 D) D)) D) D) D) D) (E (J 279 D) D)) (E (J 287 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 199 D) D)) (E (J 203 D) D)) D) D) (E (J 211 D) D)) D) D) (E (J 219 D) D)) D) (E (J 227 D) D)) D) D) (E (J 241 D) D)) D) D) (E (J 255 D) D)) (E (J 261 D) D)) D) D) D) D) (E (J 299 D) D)) (E (J 309 D) D)) D) D) (E (J 345 D) D)) D) D)) D) D) D) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 221 D) D)) (E (J 223 D) D)) D) (E (J 229 D) D)) (E (J 231 D) D)) D) D) D) D) (E (J 247 D) D)) (E (J 251 D) D)) D) D) (E (J 265 D) D)) D) D) (E (J 279 D) D)) D) (E (J 291 D) D)) D) D) (E (J 313 D) D)) D) D) (E (J 339 D) D)) (E (J 351 D) D)) D) D) D) D) (E (J 421 D) D)) (E (J 441 D) D)) D) D) (E (J 517 D) D)) D) (E (J 589 D) D)) D) D) D) D) D) D) D)) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk47 : (State.search 55 72 111 3).Closed :=
  checkCertificate_sound cert_chunk47 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk48 : Certificate := (P (P (P (P (S (State.search 55 72 111 3) chunk47) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 223 D) D)) D) D) D) D) D) (E (J 237 D) D)) (E (J 241 D) D)) D) (E (J 247 D) D)) (E (J 249 D) D)) D) D) D) D) (E (J 269 D) D)) (E (J 273 D) D)) D) D) (E (J 289 D) D)) D) D) (E (J 307 D) D)) D) (E (J 323 D) D)) D) D) (E (J 349 D) D)) D) D) (E (J 381 D) D)) (E (J 395 D) D)) D) D) D) D) (E (J 487 D) D)) (E (J 513 D) D)) D) D) (E (J 619 D) D)) D) (E (J 727 D) D)) D) D) D) D) D) D) (E (J 2463 D) D)) D) D)) (E (J 109 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 231 D) D)) D) D) D) D) D) (E (J 247 D) D)) (E (J 251 D) D)) D) (E (J 257 D) D)) (E (J 261 D) D)) D) D) D) D) (E (J 283 D) D)) (E (J 287 D) D)) D) D) (E (J 305 D) D)) D) D) (E (J 325 D) D)) D) (E (J 341 D) D)) D) D) (E (J 371 D) D)) D) D) (E (J 409 D) D)) (E (J 423 D) D)) D) D) D) D) (E (J 531 D) D)) (E (J 563 D) D)) D) D) (E (J 693 D) D)) D) (E (J 831 D) D)) D) D) D) D) D) D) (E (J 4235 D) D)) D)) D)) D) (E (J 113 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 231 D) D)) (E (J 233 D) D)) D) (E (J 237 D) D)) D) D) D) D) D) (E (J 253 D) D)) D) D) D) D) D) (E (J 271 D) D)) (E (J 275 D) D)) D) (E (J 283 D) D)) (E (J 289 D) D)) D) D) D) D) (E (J 315 D) D)) (E (J 321 D) D)) D) D) (E (J 341 D) D)) D) D) (E (J 367 D) D)) D) (E (J 389 D) D)) D) D) (E (J 427 D) D)) D) D) (E (J 479 D) D)) (E (J 499 D) D)) D) D) D) D) (E (J 657 D) D)) (E (J 707 D) D)) D) D) (E (J 923 D) D)) D) (E (J 1185 D) D)) D) D) D) D) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk48 : (State.search 55 72 103 3).Closed :=
  checkCertificate_sound cert_chunk48 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk49 : Certificate := (P (P (P (P (P (P (S (State.search 55 72 103 3) chunk48) (E (J 117 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 237 D) D)) D) (E (J 241 D) D)) (E (J 243 D) D)) D) (E (J 249 D) D)) D) D) D) D) D) (E (J 265 D) D)) D) D) D) D) D) (E (J 287 D) D)) (E (J 291 D) D)) D) (E (J 299 D) D)) (E (J 305 D) D)) D) D) D) D) (E (J 335 D) D)) (E (J 341 D) D)) D) D) (E (J 365 D) D)) D) D) (E (J 395 D) D)) D) (E (J 419 D) D)) D) D) (E (J 465 D) D)) D) D) (E (J 527 D) D)) (E (J 553 D) D)) D) D) D) D) (E (J 753 D) D)) (E (J 817 D) D)) D) D) (E (J 1121 D) D)) D) (E (J 1529 D) D)) D) D) D) D)) D)) D) (E (J 123 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 253 D) D)) (E (J 255 D) D)) D) D) (E (J 261 D) D)) D) (E (J 267 D) D)) (E (J 269 D) D)) D) (E (J 275 D) D)) D) D) D) D) D) (E (J 297 D) D)) D) D) D) D) D) (E (J 325 D) D)) (E (J 329 D) D)) D) (E (J 341 D) D)) (E (J 347 D) D)) D) D) D) D) (E (J 387 D) D)) (E (J 397 D) D)) D) D) (E (J 429 D) D)) D) D) (E (J 471 D) D)) D) (E (J 505 D) D)) D) D) (E (J 573 D) D)) D) D) (E (J 669 D) D)) (E (J 711 D) D)) D) D) D) D) (E (J 1081 D) D)) (E (J 1219 D) D)) D) D) (E (J 2049 D) D)) D) (E (J 4009 D) D)) D)) D)) D) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk49 : (State.search 55 72 91 3).Closed :=
  checkCertificate_sound cert_chunk49 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk50 : Certificate := (P (P (P (P (P (S (State.search 55 72 91 3) chunk49) (E (J 137 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 279 D) D)) D) D) (E (J 285 D) D)) (E (J 289 D) D)) D) D) (E (J 295 D) D)) D) D) (E (J 303 D) D)) D) D) (E (J 313 D) D)) D) D) D) D) (E (J 329 D) D)) (E (J 333 D) D)) D) D) (E (J 345 D) D)) D) (E (J 355 D) D)) (E (J 359 D) D)) D) (E (J 369 D) D)) D) D) D) D) D) (E (J 409 D) D)) D) D) D) D) D) (E (J 461 D) D)) (E (J 473 D) D)) D) (E (J 497 D) D)) (E (J 511 D) D)) D) D) D) D) (E (J 599 D) D)) (E (J 623 D) D)) D) D) (E (J 707 D) D)) D) D) (E (J 829 D) D)) D) (E (J 943 D) D)) D) D) (E (J 1209 D) D)) D) D) (E (J 1739 D) D)) (E (J 2053 D) D)) D) D) D) D) (E (J 136075 D) D))) D)) D) D) (E (J 155 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) (E (J 315 D) D)) D) (E (J 319 D) D)) D) D) D) D) D) D) (E (J 337 D) D)) D) D) D) D) (E (J 351 D) D)) (E (J 355 D) D)) D) (E (J 361 D) D)) D) D) (E (J 371 D) D)) (E (J 375 D) D)) D) D) (E (J 387 D) D)) D) D) (E (J 401 D) D)) D) D) (E (J 417 D) D)) D) D) D) D) (E (J 447 D) D)) (E (J 455 D) D)) D) D) (E (J 477 D) D)) D) (E (J 495 D) D)) (E (J 505 D) D)) D) (E (J 527 D) D)) D) D) D) D) D) (E (J 607 D) D)) D) D) D) D) D) (E (J 735 D) D)) (E (J 763 D) D)) D) (E (J 829 D) D)) (E (J 869 D) D)) D) D) D) D) (E (J 1157 D) D)) (E (J 1247 D) D)) D) D) (E (J 1641 D) D)) D) D) (E (J 2483 D) D)) D) (E (J 3895 D) D)) D) D) (E (J 42157 D) D))) (E (J 159 D) D))) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk50 : (State.search 55 72 81 3).Closed :=
  checkCertificate_sound cert_chunk50 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk51 : Certificate := (P (P (P (P (S (State.search 55 72 81 3) chunk50) (E (J 171 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 355 D) D)) D) D) (E (J 363 D) D)) D) D) D) D) D) D) (E (J 381 D) D)) D) (E (J 387 D) D)) (E (J 391 D) D)) D) (E (J 397 D) D)) D) D) D) D) D) D) (E (J 423 D) D)) D) D) D) D) (E (J 445 D) D)) (E (J 451 D) D)) D) (E (J 461 D) D)) D) D) (E (J 479 D) D)) (E (J 485 D) D)) D) D) (E (J 505 D) D)) D) D) (E (J 529 D) D)) D) D) (E (J 557 D) D)) D) D) D) D) (E (J 613 D) D)) (E (J 627 D) D)) D) D) (E (J 671 D) D)) D) (E (J 707 D) D)) (E (J 727 D) D)) D) (E (J 771 D) D)) D) D) D) D) D) (E (J 959 D) D)) D) D) D) D) D) (E (J 1319 D) D)) (E (J 1413 D) D)) D) (E (J 1659 D) D)) (E (J 1823 D) D)) D) D) D) D) (E (J 3835 D) D)) (E (J 5017 D) D)) D) D) (E (J 150329 D) D))) (E (J 177 D) D))) D) D) (E (J 209 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 435 D) D)) D) D) D) (E (J 443 D) D)) D) (E (J 449 D) D)) D) D) D) (E (J 459 D) D)) D) D) (E (J 467 D) D)) D) (E (J 473 D) D)) D) D) (E (J 483 D) D)) D) D) (E (J 493 D) D)) D) D) D) (E (J 509 D) D)) D) D) (E (J 521 D) D)) D) (E (J 531 D) D)) (E (J 535 D) D)) D) D) D) D) (E (J 561 D) D)) D) D) (E (J 579 D) D)) D) D) D) D) D) D) (E (J 627 D) D)) D) (E (J 643 D) D)) (E (J 651 D) D)) D) (E (J 669 D) D)) D) D) D) D) D) D) (E (J 747 D) D)) D) D) D) D) (E (J 821 D) D)) (E (J 839 D) D)) D) (E (J 877 D) D)) D) D) (E (J 943 D) D)) (E (J 967 D) D)) D) D) (E (J 1053 D) D)) D) D) (E (J 1163 D) D)) D) D) (E (J 1303 D) D)) D) D) D) D) (E (J 1659 D) D)) (E (J 1759 D) D)) D) D) (E (J 2169 D) D)) D) (E (J 2589 D) D)) (E (J 2875 D) D)) D) (E (J 3715 D) D)) D) D) D) D) D) (E (J 65165 D) D))) (E (J 217 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk51 : (State.search 55 72 73 3).Closed :=
  checkCertificate_sound cert_chunk51 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk52 : Certificate := (J 53 (P (P (P (P (P (P (P (P (P (S (State.search 55 72 73 3) chunk51) (E (J 227 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 521 D) D)) D) D) D) (E (J 533 D) D)) D) (E (J 541 D) D)) D) D) D) (E (J 557 D) D)) D) D) (E (J 569 D) D)) D) (E (J 579 D) D)) D) D) (E (J 593 D) D)) D) D) (E (J 609 D) D)) D) D) D) (E (J 631 D) D)) D) D) (E (J 651 D) D)) D) (E (J 665 D) D)) (E (J 673 D) D)) D) D) D) D) (E (J 713 D) D)) D) D) (E (J 743 D) D)) D) D) D) D) D) D) (E (J 823 D) D)) D) (E (J 851 D) D)) (E (J 867 D) D)) D) (E (J 899 D) D)) D) D) D) D) D) D) (E (J 1045 D) D)) D) D) D) D) (E (J 1197 D) D)) (E (J 1233 D) D)) D) (E (J 1317 D) D)) D) D) (E (J 1471 D) D)) (E (J 1533 D) D)) D) D) (E (J 1761 D) D)) D) D) (E (J 2085 D) D)) D) D) (E (J 2585 D) D)) D) D) D) D) (E (J 4501 D) D)) (E (J 5333 D) D)) D) D) (E (J 12463 D) D)) D) (E (J 178839 D) D))) (E (J 239 D) D))) D) (E (J 281 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 861 D) D)) (E (J 869 D) D)) D) D) D) D) (E (J 915 D) D)) D) D) D) (E (J 957 D) D)) D) (E (J 981 D) D)) D) D) D) (E (J 1033 D) D)) D) D) (E (J 1079 D) D)) D) (E (J 1111 D) D)) D) D) (E (J 1167 D) D)) D) D) (E (J 1229 D) D)) D) D) D) (E (J 1329 D) D)) D) D) (E (J 1417 D) D)) D) (E (J 1485 D) D)) (E (J 1523 D) D)) D) D) D) D) (E (J 1751 D) D)) D) D) (E (J 1933 D) D)) D) D) D) D) D) D) (E (J 2601 D) D)) D) (E (J 2905 D) D)) (E (J 3089 D) D)) D) (E (J 3545 D) D)) D) D) D) D) D) D) (E (J 7881 D) D)) D) D) D) D) (E (J 148971 D) D))) (E (J 301 D) D))) D) D) (E (J 477 D) (E (J 547 D) D))) (E (J 647 D) (E (J 793 D) D))) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk52 : (State.search 55 72 13 3).Closed :=
  checkCertificate_sound cert_chunk52 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk53 : Certificate := (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) (E (P (P (P (P D (E (J 69 D) D)) D) D) (E (J 77 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P D (E D D)) (E (J 75 D) D)) D) (E (J 81 D) D)) D) D) (E (J 91 D) D)) (E (J 95 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 81 D) D)) D) D) (E (J 89 D) D)) (E (J 91 D) D)) D) (E (J 99 D) D)) D) D) (E (J 115 D) D)) (E (J 123 D) D)) D) D) (E (J 161 D) D)) D) D) (E (P D D) D))) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 91 D) D)) D) (E (J 97 D) D)) D) D) (E (J 107 D) D)) (E (J 111 D) D)) D) (E (J 123 D) D)) D) D) (E (J 149 D) D)) (E (J 163 D) D)) D) D) (E (J 237 D) D)) D) D) (E (J 537 D) (E (J 705 D) D))) D) (E (P (P (P (P (P D (E (J 271 D) D)) D) D) (E (J 751 D) D)) D) D))) (E (J 45 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 93 D) D)) D) D) (E (J 101 D) D)) D) (E (J 107 D) D)) D) D) (E (J 121 D) D)) (E (J 127 D) D)) D) (E (J 143 D) D)) D) D) (E (J 179 D) D)) (E (J 199 D) D)) D) D) (E (J 321 D) D)) D) D) (E (J 1331 D) (E (J 3243 D) D)))) (E (J 45 (P (P (P (P (P D D) (E (J 395 D) D)) D) D) (E (J 5849 D) D))) D))) D) (E (P (P (P (P (P (P (P D D) D) (E (P (P (P D (E (J 183 D) D)) D) D) D)) D) (E (P (P (P (P (P (P D D) (E (J 285 D) D)) D) D) (E (J 871 D) D)) D) D)) (E (J 45 (P (P (P (P (P (P D D) D) (E (J 415 D) D)) D) D) (E (J 24691 D) D))) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk53 : (State.power 25 31 37 1 3).Closed :=
  checkCertificate_sound cert_chunk53 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk54 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D (E (J 75 D) D)) D)) D) (E (P (P (P (P D D) (E (J 81 D) D)) (E (J 83 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P D (E (J 83 D) D)) D) D) (E (J 91 D) D)) (E (J 95 D) D)) D) (E (J 103 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 87 D) D)) D) D) (E (J 95 D) D)) (E (J 99 D) D)) D) (E (J 109 D) D)) D) D) (E (J 129 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 91 D) D)) D) D) (E (J 97 D) D)) D) (E (J 105 D) D)) D) D) (E (J 117 D) D)) (E (J 123 D) D)) D) (E (J 137 D) D)) D) D) (E (J 169 D) D)) (E (J 187 D) D)) D) D) D)) D) D) (E (J 49 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 105 D) D)) D) D) D) (E (J 115 D) D)) D) D) (E (J 127 D) D)) D) (E (J 139 D) D)) D) D) (E (J 161 D) D)) (E (J 173 D) D)) D) (E (J 201 D) D)) D) D) (E (J 285 D) D)) (E (J 337 D) D)) D) D) (E (J 929 D) D)) D)) (E (J 51 (P D (E (J 1579 D) D))) D))) D) (E (J 55 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 115 D) D)) (E (J 117 D) D)) D) (E (J 121 D) D)) (E (J 125 D) D)) D) (E (J 131 D) D)) D) D) D) (E (J 149 D) D)) D) D) (E (J 171 D) D)) D) (E (J 189 D) D)) D) D) (E (J 237 D) D)) (E (J 259 D) D)) D) (E (J 331 D) D)) D) D) (E (J 635 D) D)) (E (J 975 D) D)) D)) (E (J 57 D) D))) (E (J 59 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 125 D) D)) D) (E (J 131 D) D)) (E (J 135 D) D)) D) (E (J 141 D) D)) (E (J 145 D) D)) D) (E (J 155 D) D)) D) D) D) (E (J 179 D) D)) D) D) (E (J 211 D) D)) D) (E (J 241 D) D)) D) D) (E (J 321 D) D)) (E (J 365 D) D)) D) (E (J 523 D) D)) D) D) (E (J 2155 D) D))) (E (J 61 D) D))) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk54 : (State.search 775 992 39 3).Closed :=
  checkCertificate_sound cert_chunk54 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk55 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E D D)) D) D) D)) (E (P (P (P (P D (E (J 83 D) D)) D) D) (E (J 89 D) D)) D)) D) (E (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 89 D) D)) D) D) (E (J 97 D) D)) (E (J 101 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 95 D) D)) D) (E (J 101 D) D)) D) D) (E (J 113 D) D)) (E (J 119 D) D)) D) (E (J 131 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 93 D) D)) D) D) (E (J 101 D) D)) D) (E (J 107 D) D)) D) D) (E (J 121 D) D)) (E (J 127 D) D)) D) (E (J 141 D) D)) D) D) (E (J 179 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 103 D) D)) D) D) D) (E (J 113 D) D)) D) D) (E (J 125 D) D)) D) (E (J 135 D) D)) D) D) (E (J 157 D) D)) (E (J 167 D) D)) D) (E (J 193 D) D)) D) D) (E (J 269 D) D)) (E (J 315 D) D)) D) D) D)) D) D) (E (J 55 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 117 D) D)) (E (J 119 D) D)) D) (E (J 125 D) D)) (E (J 129 D) D)) D) (E (J 135 D) D)) D) D) D) (E (J 155 D) D)) D) D) (E (J 177 D) D)) D) (E (J 199 D) D)) D) D) (E (J 249 D) D)) (E (J 275 D) D)) D) (E (J 357 D) D)) D) D) (E (J 737 D) D)) (E (J 1237 D) D)) D)) (E (J 57 D) D))) D) (E (J 63 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) D) D) D) D) (E (J 145 D) D)) D) (E (J 153 D) D)) (E (J 157 D) D)) D) (E (J 165 D) D)) (E (J 171 D) D)) D) (E (J 183 D) D)) D) D) D) (E (J 221 D) D)) D) D) (E (J 269 D) D)) D) (E (J 321 D) D)) D) D) (E (J 481 D) D)) (E (J 591 D) D)) D) (E (J 1157 D) D)) D)) (E (J 65 D) D))) (E (J 67 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 143 D) D)) D) (E (J 149 D) D)) D) D) D) D) D) D) (E (J 173 D) D)) D) (E (J 183 D) D)) (E (J 189 D) D)) D) (E (J 203 D) D)) (E (J 211 D) D)) D) (E (J 231 D) D)) D) D) D) (E (J 293 D) D)) D) D) (E (J 385 D) D)) D) (E (J 501 D) D)) D) D) (E (J 1035 D) D)) (E (J 1707 D) D)) D)) (E (J 69 D) D))) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk55 : (State.search 725 930 39 3).Closed :=
  checkCertificate_sound cert_chunk55 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk56 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (P (P (P D (E (J 61 D) D)) D) D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (P (P (P (P (P D D) (E (J 67 D) D)) (E (J 71 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 73 D) D)) D) D) (E (J 81 D) D)) (E (J 85 D) D)) D) D) (E (J 101 D) D)) D) D) D)) D) (E (P (P D (E (P D D) D)) D) D))) (E (P (P (P (P (P (P (P (P (P D (E (P D (E (J 65 D) D)) D)) D) D) (E (P (P (P (P (P (P D D) D) (E (J 73 D) D)) (E (J 77 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 73 D) D)) D) (E (J 79 D) D)) D) D) (E (J 89 D) D)) (E (J 93 D) D)) D) D) (E (J 115 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 83 D) D)) (E (J 87 D) D)) D) (E (J 93 D) D)) D) D) (E (J 107 D) D)) (E (J 115 D) D)) D) D) (E (J 147 D) D)) D) D) (E (J 225 D) (E (J 251 D) D))) D) (E (P (P (P (P D D) D) (E (J 255 D) D)) D) D))) (E (P (P (P D (E (P (P D D) D) D)) D) (E (P (P (P (P D D) D) (E (J 259 D) D)) D) D)) D))) D) (S (State.power 25 31 37 1 3) chunk53)) D) D) (E (P (P (P (S (State.search 775 992 39 3) chunk54) (E (J 69 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 143 D) D)) (E (J 145 D) D)) D) D) (E (J 153 D) D)) D) (E (J 157 D) D)) D) D) D) D) D) D) (E (J 187 D) D)) D) (E (J 199 D) D)) (E (J 205 D) D)) D) (E (J 223 D) D)) (E (J 231 D) D)) D) (E (J 257 D) D)) D) D) D) (E (J 335 D) D)) D) D) (E (J 459 D) D)) D) (E (J 635 D) D)) D) D) (E (J 1823 D) D)) (E (J 5969 D) D))) (E (J 73 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E (J 231 D) D)) D) D) D)) D) D) (E (J 51 (P (P (P (P (P D (E (J 399 D) D)) (E (J 511 D) D)) D) D) (E (J 14515 D) D))) D)) D) (E (J 57 (P (P (P D D) (E (J 1771 D) D)) (E (J 56175 D) D))) D)) (E (J 63 D) D)) D) (E (J 75 D) D)) D) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk56 : (State.search 25 31 31 4).Closed :=
  checkCertificate_sound cert_chunk56 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk57 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) D) (E (P (P (P (P (P (P (P (P D D) (E (J 109 D) D)) (E (J 111 D) D)) D) (E (J 117 D) D)) D) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 111 D) D)) (E (J 115 D) D)) D) (E (J 119 D) D)) (E (J 121 D) D)) D) (E (J 129 D) D)) D) D) D) (E (J 145 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 115 D) D)) D) (E (J 119 D) D)) (E (J 123 D) D)) D) (E (J 129 D) D)) (E (J 131 D) D)) D) (E (J 139 D) D)) D) D) D) (E (J 159 D) D)) D) D) (E (J 183 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 131 D) D)) D) (E (J 137 D) D)) (E (J 141 D) D)) D) (E (J 147 D) D)) (E (J 153 D) D)) D) (E (J 163 D) D)) D) D) D) (E (J 191 D) D)) D) D) (E (J 225 D) D)) D) (E (J 261 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 139 D) D)) D) (E (J 145 D) D)) (E (J 149 D) D)) D) (E (J 157 D) D)) (E (J 161 D) D)) D) (E (J 173 D) D)) D) D) D) (E (J 205 D) D)) D) D) (E (J 247 D) D)) D) (E (J 289 D) D)) D) D) (E (J 413 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 135 D) D)) D) D) D) D) D) D) (E (J 157 D) D)) D) (E (J 165 D) D)) (E (J 169 D) D)) D) (E (J 181 D) D)) (E (J 187 D) D)) D) (E (J 201 D) D)) D) D) D) (E (J 249 D) D)) D) D) (E (J 311 D) D)) D) (E (J 381 D) D)) D) D) (E (J 629 D) D)) (E (J 827 D) D)) D) D)) D) D) (E (J 71 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 151 D) D)) (E (J 153 D) D)) D) D) (E (J 163 D) D)) D) (E (J 169 D) D)) D) D) D) D) D) D) (E (J 201 D) D)) D) (E (J 217 D) D)) (E (J 225 D) D)) D) (E (J 245 D) D)) (E (J 257 D) D)) D) (E (J 285 D) D)) D) D) D) (E (J 387 D) D)) D) D) (E (J 563 D) D)) D) (E (J 853 D) D)) D) D) (E (J 6901 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk57 : (State.search 575 744 61 3).Closed :=
  checkCertificate_sound cert_chunk57 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk58 : Certificate := (P (P (P (P (P (P (P (P (P (S (State.search 575 744 61 3) chunk57) (E (J 75 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 153 D) D)) D) D) D) D) (E (J 165 D) D)) (E (J 169 D) D)) D) D) (E (J 179 D) D)) D) (E (J 187 D) D)) D) D) D) D) D) D) (E (J 227 D) D)) D) (E (J 245 D) D)) (E (J 255 D) D)) D) (E (J 281 D) D)) (E (J 297 D) D)) D) (E (J 339 D) D)) D) D) D) (E (J 491 D) D)) D) D) (E (J 813 D) D)) D) (E (J 1599 D) D)) D)) D)) D) D) (E (J 87 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 179 D) D)) D) D) (E (J 187 D) D)) D) (E (J 191 D) D)) D) D) (E (J 201 D) D)) D) D) (E (J 211 D) D)) (E (J 215 D) D)) D) D) D) D) (E (J 241 D) D)) (E (J 247 D) D)) D) D) (E (J 269 D) D)) D) (E (J 287 D) D)) D) D) D) D) D) D) (E (J 399 D) D)) D) (E (J 457 D) D)) (E (J 495 D) D)) D) (E (J 603 D) D)) (E (J 681 D) D)) D) (E (J 941 D) D)) D) D) D) (E (J 6865 D) D))) D)) D) D) (E (J 111 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 235 D) D)) D) D) D) D) D) (E (J 253 D) D)) (E (J 257 D) D)) D) (E (J 263 D) D)) (E (J 267 D) D)) D) D) D) D) (E (J 289 D) D)) (E (J 295 D) D)) D) D) (E (J 313 D) D)) D) D) (E (J 335 D) D)) D) (E (J 351 D) D)) D) D) (E (J 383 D) D)) D) D) (E (J 423 D) D)) (E (J 441 D) D)) D) D) D) D) (E (J 559 D) D)) (E (J 593 D) D)) D) D) (E (J 739 D) D)) D) (E (J 897 D) D)) D) D) D) D) D) D) (E (J 6801 D) D))) (E (J 115 D) D))) D) (E (J 141 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 393 D) D)) D) D) D) D) D) (E (J 435 D) D)) D) D) D) D) D) (E (J 497 D) D)) (E (J 511 D) D)) D) (E (J 539 D) D)) (E (J 555 D) D)) D) D) D) D) (E (J 661 D) D)) (E (J 689 D) D)) D) D) (E (J 795 D) D)) D) D) (E (J 951 D) D)) D) (E (J 1105 D) D)) D) D) (E (J 1487 D) D)) D) D) (E (J 2375 D) D)) (E (J 3007 D) D)) D) D) D)) (E (J 153 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk58 : (State.search 575 744 43 3).Closed :=
  checkCertificate_sound cert_chunk58 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk59 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (J 145 D) D)) D)) D) D) (E (P (P (P (P (P (P (P D D) D) D) (E (J 153 D) D)) (E (J 155 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 159 D) D)) (E (J 161 D) D)) D) D) (E (J 171 D) D)) D) D)) D) D) D) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 163 D) D)) D) D) (E (J 169 D) D)) (E (J 173 D) D)) D) D) D) D) (E (J 189 D) D)) (E (J 193 D) D)) D) D) (E (J 205 D) D)) D) (E (J 215 D) D)) D) D) D) D) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 165 D) D)) D) D) (E (J 173 D) D)) D) D) (E (J 179 D) D)) (E (J 183 D) D)) D) D) D) D) (E (J 201 D) D)) (E (J 205 D) D)) D) D) (E (J 219 D) D)) D) (E (J 231 D) D)) D) D) D) D) D) D) (E (J 299 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 171 D) D)) D) D) (E (J 177 D) D)) D) D) (E (J 185 D) D)) (E (J 189 D) D)) D) D) D) D) (E (J 207 D) D)) (E (J 213 D) D)) D) D) (E (J 229 D) D)) D) (E (J 241 D) D)) D) D) D) D) D) D) (E (J 315 D) D)) D) (E (J 351 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 177 D) D)) D) (E (J 181 D) D)) D) D) (E (J 189 D) D)) D) D) (E (J 199 D) D)) (E (J 203 D) D)) D) D) D) D) (E (J 225 D) D)) (E (J 229 D) D)) D) D) (E (J 249 D) D)) D) (E (J 265 D) D)) D) D) D) D) D) D) (E (J 357 D) D)) D) (E (J 403 D) D)) (E (J 431 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 177 D) D)) D) D) (E (J 183 D) D)) D) (E (J 187 D) D)) D) D) (E (J 197 D) D)) D) D) (E (J 207 D) D)) (E (J 211 D) D)) D) D) D) D) (E (J 235 D) D)) (E (J 241 D) D)) D) D) (E (J 261 D) D)) D) (E (J 279 D) D)) D) D) D) D) D) D) (E (J 381 D) D)) D) (E (J 435 D) D)) (E (J 471 D) D)) D) (E (J 567 D) D)) D)) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk59 : (State.search 475 620 99 3).Closed :=
  checkCertificate_sound cert_chunk59 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk60 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 475 620 99 3) chunk59) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 183 D) D)) D) D) (E (J 189 D) D)) D) D) (E (J 197 D) D)) D) (E (J 203 D) D)) D) D) (E (J 213 D) D)) D) D) (E (J 225 D) D)) (E (J 231 D) D)) D) D) D) D) (E (J 259 D) D)) (E (J 267 D) D)) D) D) (E (J 293 D) D)) D) (E (J 315 D) D)) D) D) D) D) D) D) (E (J 451 D) D)) D) (E (J 529 D) D)) (E (J 581 D) D)) D) (E (J 735 D) D)) (E (J 855 D) D)) D) D)) D) D) D) (E (J 97 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 217 D) D)) (E (J 221 D) D)) D) D) (E (J 229 D) D)) D) D) (E (J 241 D) D)) D) (E (J 251 D) D)) D) D) (E (J 265 D) D)) D) D) (E (J 285 D) D)) (E (J 293 D) D)) D) D) D) D) (E (J 341 D) D)) (E (J 353 D) D)) D) D) (E (J 399 D) D)) D) (E (J 441 D) D)) D) D) D) D) D) D) (E (J 773 D) D)) D) (E (J 1029 D) D)) (E (J 1247 D) D)) D) (E (J 2261 D) D)) (E (J 3971 D) D)) D)) D)) D) D) (E (J 107 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 245 D) D)) D) D) D) D) (E (J 263 D) D)) (E (J 267 D) D)) D) D) (E (J 283 D) D)) D) D) (E (J 299 D) D)) D) (E (J 313 D) D)) D) D) (E (J 339 D) D)) D) D) (E (J 369 D) D)) (E (J 383 D) D)) D) D) D) D) (E (J 469 D) D)) (E (J 493 D) D)) D) D) (E (J 589 D) D)) D) (E (J 685 D) D)) D) D) D) D) D) D) (E (J 2037 D) D)) D) (E (J 5927 D) D))) D)) D) (E (J 113 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 283 D) D)) (E (J 287 D) D)) D) D) D) D) (E (J 313 D) D)) (E (J 319 D) D)) D) D) (E (J 341 D) D)) D) D) (E (J 367 D) D)) D) (E (J 387 D) D)) D) D) (E (J 425 D) D)) D) D) (E (J 477 D) D)) (E (J 497 D) D)) D) D) D) D) (E (J 653 D) D)) (E (J 701 D) D)) D) D) (E (J 913 D) D)) D) (E (J 1169 D) D)) D) D) D) D) D) D)) D)) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk60 : (State.search 475 620 75 3).Closed :=
  checkCertificate_sound cert_chunk60 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk61 : Certificate := (P (P (P (P (P (S (State.search 25 31 31 4) chunk56) (E (P (P (P (P (S (State.search 725 930 39 3) chunk55) (E (J 81 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 169 D) D)) D) D) (E (J 177 D) D)) D) D) (E (J 185 D) D)) (E (J 187 D) D)) D) D) D) D) (E (J 207 D) D)) (E (J 211 D) D)) D) D) (E (J 227 D) D)) D) (E (J 241 D) D)) D) D) D) D) D) D) (E (J 313 D) D)) D) (E (J 349 D) D)) (E (J 371 D) D)) D) (E (J 427 D) D)) (E (J 465 D) D)) D) (E (J 573 D) D)) D) D) D) (E (J 1207 D) D)) D) D) (E (J 40479 D) D))) (E (J 87 D) D))) D) D) (E (J 143 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 389 D) D)) (E (J 395 D) D)) D) (E (J 409 D) D)) D) D) D) D) D) (E (J 455 D) D)) D) D) D) D) D) (E (J 523 D) D)) (E (J 537 D) D)) D) (E (J 571 D) D)) (E (J 589 D) D)) D) D) D) D) (E (J 709 D) D)) (E (J 741 D) D)) D) D) (E (J 863 D) D)) D) D) (E (J 1051 D) D)) D) (E (J 1243 D) D)) D) D) (E (J 1751 D) D)) D) D) (E (J 3127 D) D)) (E (J 4319 D) D)) D) D)) (E (J 167 D) D))) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D (E (J 389 D) D)) (E (J 495 D) D)) D) D) D)) D) D) (E (J 59 (P (P D D) (E (J 4843 D) D))) D)) D) (E (J 67 D) D)) (E (J 73 D) D)) D) (E (J 91 D) D)) D) D) (E (J 171 D) D)) D))) D) D) (E (J 31 (P (P (P (P (P (S (State.search 575 744 43 3) chunk58) (E (J 167 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 659 D) D)) D) (E (J 695 D) D)) D) D) D) D) D) (E (J 843 D) D)) D) D) D) D) D) (E (J 1109 D) D)) (E (J 1175 D) D)) D) (E (J 1341 D) D)) (E (J 1445 D) D)) D) D) D) D) (E (J 2475 D) D)) (E (J 2919 D) D)) D) D) (E (J 6675 D) D)) D) D)) (E (J 187 D) D))) D) (E (J 297 D) (E (J 379 D) D))) D) D)) (E (J 33 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 83 D) D)) (E (J 87 D) D)) D) D) (E (J 103 D) D)) D) D) (E (J 139 D) D)) D) (E (J 191 D) D)) (E (J 243 D) D)) D) (E (J 651 D) D)) D)) (E (J 35 D) D)))) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk61 : (State.search 25 31 21 4).Closed :=
  checkCertificate_sound cert_chunk61 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk62 : Certificate := (E (J 63 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P (P D D) D) D)) D) D) (E (P (P (P (P (P (P D (E (J 371 D) D)) D) D) (E (J 405 D) D)) D) D) D)) (E (P (P (P (P (P (P (P D (E (J 383 D) D)) D) D) (E (J 421 D) D)) D) D) (E (J 471 D) D)) D)) D) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 439 D) D)) D) (E (J 469 D) D)) D) D) (E (J 527 D) D)) D) D) (E (J 609 D) D)) (E (J 643 D) D)) D) D) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 461 D) D)) D) (E (J 493 D) D)) D) D) (E (J 559 D) D)) D) D) (E (J 649 D) D)) (E (J 689 D) D)) D) D) D) D) (E (J 1029 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 543 D) D)) D) (E (J 591 D) D)) D) D) (E (J 685 D) D)) D) D) (E (J 829 D) D)) (E (J 893 D) D)) D) D) D) D) (E (J 1563 D) D)) (E (J 1869 D) D)) D) D) D)) D) (E (J 131 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 553 D) D)) D) D) (E (J 625 D) D)) D) (E (J 687 D) D)) D) D) (E (J 819 D) D)) D) D) (E (J 1033 D) D)) (E (J 1135 D) D)) D) D) D) D) (E (J 2495 D) D)) (E (J 3373 D) D)) D) D)) D)) D) D) D) D) D) D) (E (J 149 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 969 D) D)) D) D) (E (J 1193 D) D)) D) D) (E (J 1583 D) D)) D) (E (J 2059 D) D)) D) D) (E (J 3961 D) D)) D) D) (E (J 1035659 D) D))) D)) D) (E (J 157 (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 1297 D) D)) (E (J 1411 D) D)) D) D) (E (J 1937 D) D)) D) D) (E (J 3229 D) D)) D) (E (J 6113 D) D)) D) D)) D)) (E (J 163 (P (P (P (P (P (P (P (P (P (P D D) (E (J 1665 D) D)) (E (J 1855 D) D)) D) D) (E (J 2889 D) D)) D) D) (E (J 7157 D) D)) D)) D)) D) (E (J 173 (P (P (P (P (P (P D D) D) (E (J 4153 D) D)) (E (J 5577 D) D)) D) D)) D)) (E (J 179 (P (P (P (P D D) D) D) (E (J 19869 D) D))) D)) D) (E (J 193 D) D)) D) D) D) (E (J 235 D) D)) D) D) (E (J 289 D) D)) D) (E (J 351 D) D)) D) D) (E (J 553 D) D)) (E (J 699 D) D)) D) (E (J 1673 D) D)) D)) (E (J 81 D) (E (J 83 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk62 : (State.power 25 31 17 1 3).Closed :=
  checkCertificate_sound cert_chunk62 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk63 : Certificate := (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (J 69 D) D)) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P D (E (J 71 D) D)) D) D) D)) (E (P (P (P (P (P D D) (E (J 73 D) D)) D) D) (E (J 83 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 77 D) D)) (E (J 81 D) D)) D) (E (J 85 D) D)) D) D) (E (J 99 D) D)) (E (J 103 D) D)) D) D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P (P D (E (J 75 D) D)) (E (J 77 D) D)) D) (E (J 83 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P D D) (E (J 77 (P D (E D D))) D)) (E (J 81 D) D)) D) (E (J 87 D) D)) D) D) (E (J 99 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 83 D) D)) D) D) (E (J 91 D) D)) (E (J 95 D) D)) D) (E (J 103 D) D)) D) D) (E (J 121 D) D)) (E (J 131 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 91 D) D)) D) D) (E (J 99 D) D)) D) (E (J 105 D) D)) D) D) (E (J 117 D) D)) (E (J 123 D) D)) D) (E (J 137 D) D)) D) D) (E (J 171 D) D)) (E (J 189 D) D)) D) D) (E (J 293 D) D)) D) D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk63 : (State.search 125 156 43 4).Closed :=
  checkCertificate_sound cert_chunk63 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk64 : Certificate := (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P (P D D) D) (E (J 83 D) D)) D)) D) (E (P (P (P (P (P (P D (E (J 83 D) D)) D) D) (E (J 89 D) D)) (E (J 93 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 89 D) D)) D) (E (J 93 D) D)) D) D) (E (J 103 D) D)) (E (J 107 D) D)) D) (E (J 119 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 93 D) D)) D) (E (J 99 D) D)) D) D) (E (J 109 D) D)) (E (J 115 D) D)) D) (E (J 127 D) D)) D) D) (E (J 155 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 103 D) D)) D) D) (E (J 113 D) D)) D) (E (J 121 D) D)) D) D) (E (J 139 D) D)) (E (J 147 D) D)) D) (E (J 167 D) D)) D) D) (E (J 221 D) D)) (E (J 251 D) D)) D) D) D)) D) D) (E (J 53 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 109 D) D)) D) (E (J 113 D) D)) (E (J 117 D) D)) D) (E (J 123 D) D)) D) D) D) (E (J 137 D) D)) D) D) (E (J 155 D) D)) D) (E (J 171 D) D)) D) D) (E (J 207 D) D)) (E (J 225 D) D)) D) (E (J 277 D) D)) D) D) (E (J 463 D) D)) (E (J 621 D) D)) D) D)) D)) D) (E (J 59 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 135 D) D)) (E (J 139 D) D)) D) (E (J 147 D) D)) (E (J 151 D) D)) D) (E (J 161 D) D)) D) D) D) (E (J 187 D) D)) D) D) (E (J 221 D) D)) D) (E (J 255 D) D)) D) D) (E (J 347 D) D)) (E (J 401 D) D)) D) (E (J 599 D) D)) D) D) (E (J 4513 D) D))) D)) (E (J 63 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 151 D) D)) D) (E (J 159 D) D)) (E (J 165 D) D)) D) (E (J 175 D) D)) (E (J 181 D) D)) D) (E (J 195 D) D)) D) D) D) (E (J 237 D) D)) D) D) (E (J 293 D) D)) D) (E (J 357 D) D)) D) D) (E (J 565 D) D)) (E (J 721 D) D)) D) (E (J 1789 D) D)) D)) D)) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk64 : (State.power 125 156 37 1 3).Closed :=
  checkCertificate_sound cert_chunk64 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk65 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) D) (E (P (P (P (P (P (P D D) (E (J 93 D) D)) D) D) (E (J 101 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 103 D) D)) D) D) (E (J 113 D) D)) D) (E (J 121 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 99 D) D)) D) D) D) (E (J 107 D) D)) D) D) (E (J 119 D) D)) D) (E (J 127 D) D)) D) D) (E (J 147 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 103 D) D)) D) (E (J 107 D) D)) D) D) D) (E (J 119 D) D)) D) D) (E (J 131 D) D)) D) (E (J 143 D) D)) D) D) (E (J 167 D) D)) (E (J 179 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 117 D) D)) (E (J 121 D) D)) D) (E (J 127 D) D)) D) D) D) (E (J 143 D) D)) D) D) (E (J 161 D) D)) D) (E (J 179 D) D)) D) D) (E (J 221 D) D)) (E (J 241 D) D)) D) (E (J 301 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 125 D) D)) (E (J 129 D) D)) D) (E (J 135 D) D)) D) D) D) (E (J 155 D) D)) D) D) (E (J 177 D) D)) D) (E (J 199 D) D)) D) D) (E (J 251 D) D)) (E (J 277 D) D)) D) (E (J 361 D) D)) D) D) (E (J 755 D) D)) D)) D) D) (E (J 63 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 151 D) D)) (E (J 155 D) D)) D) (E (J 165 D) D)) (E (J 171 D) D)) D) (E (J 183 D) D)) D) D) D) (E (J 221 D) D)) D) D) (E (J 269 D) D)) D) (E (J 319 D) D)) D) D) (E (J 477 D) D)) (E (J 583 D) D)) D) (E (J 1131 D) D)) D)) D)) D) D) (E (J 73 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 221 D) D)) D) (E (J 237 D) D)) (E (J 247 D) D)) D) (E (J 271 D) D)) (E (J 287 D) D)) D) (E (J 325 D) D)) D) D) D) (E (J 461 D) D)) D) D) (E (J 733 D) D)) D) (E (J 1317 D) D)) D) D)) D)) D) (E (J 87 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 385 D) D)) D) (E (J 441 D) D)) (E (J 475 D) D)) D) (E (J 575 D) D)) (E (J 645 D) D)) D) (E (J 873 D) D)) D) D) D) (E (J 4379 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk65 : (State.search 3875 4992 43 3).Closed :=
  checkCertificate_sound cert_chunk65 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk66 : Certificate := (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) D) D) (E (P (P (P (P (P (P (P D (E (J 99 D) D)) D) D) D) (E (J 109 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P D (E (J 105 D) D)) D) D) D) (E (J 117 D) D)) D) D) (E (J 129 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 113 D) D)) D) (E (J 119 D) D)) D) D) D) (E (J 133 D) D)) D) D) (E (J 149 D) D)) D) (E (J 165 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 119 D) D)) D) (E (J 125 D) D)) D) D) D) (E (J 141 D) D)) D) D) (E (J 159 D) D)) D) (E (J 175 D) D)) D) D) (E (J 215 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 129 D) D)) (E (J 131 D) D)) D) (E (J 139 D) D)) D) D) D) (E (J 159 D) D)) D) D) (E (J 183 D) D)) D) (E (J 205 D) D)) D) D) (E (J 261 D) D)) (E (J 291 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 149 D) D)) D) (E (J 157 D) D)) (E (J 163 D) D)) D) (E (J 175 D) D)) D) D) D) (E (J 207 D) D)) D) D) (E (J 249 D) D)) D) (E (J 293 D) D)) D) D) (E (J 421 D) D)) (E (J 501 D) D)) D) (E (J 859 D) D)) D) D) D)) (E (J 63 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 163 D) D)) D) (E (J 173 D) D)) (E (J 179 D) D)) D) (E (J 193 D) D)) D) D) D) (E (J 235 D) D)) D) D) (E (J 289 D) D)) D) (E (J 351 D) D)) D) D) (E (J 547 D) D)) (E (J 691 D) D)) D) (E (J 1623 D) D)) D)) D)) D) D) (E (J 73 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 227 D) D)) (E (J 235 D) D)) D) (E (J 257 D) D)) (E (J 271 D) D)) D) (E (J 303 D) D)) D) D) D) (E (J 421 D) D)) D) D) (E (J 637 D) D)) D) (E (J 1033 D) D)) D) D)) D)) D) D) (E (J 87 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 421 D) D)) D) (E (J 487 D) D)) (E (J 531 D) D)) D) (E (J 657 D) D)) (E (J 749 D) D)) D) (E (J 1077 D) D)) D) D) D) (E (J 86645 D) D))) D)) D) (E (J 107 (P (P (P (P (P (P (P D D) D) D) D) (E (J 2283 D) D)) D) (E (J 8601 D) D))) D)) (E (J 121 (P D D)) D)) D) (E (J 179 D) D)) D) D) (E (J 2041 D) D)) (E (J 31 (P (P (P D (E (J 225 D) D)) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk66 : (State.power 125 156 29 1 3).Closed :=
  checkCertificate_sound cert_chunk66 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk67 : Certificate := (P (P (P (P (P (P (P (P (P (S (State.search 125 156 43 4) chunk63) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D (E (J 75 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P D D) D) (E (J 81 D) D)) (E (J 85 D) D)) D) (E (J 91 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P D D) D) (E (J 85 D) D)) (E (J 89 D) D)) D) (E (J 95 D) D)) D) D) (E (J 111 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 87 D) D)) D) (E (J 93 D) D)) D) D) (E (J 103 D) D)) (E (J 107 D) D)) D) (E (J 117 D) D)) D) D) (E (J 141 D) D)) (E (J 153 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 101 D) D)) D) D) (E (J 111 D) D)) D) (E (J 119 D) D)) D) D) (E (J 135 D) D)) (E (J 143 D) D)) D) (E (J 161 D) D)) D) D) (E (J 211 D) D)) (E (J 239 D) D)) D) D) (E (J 435 D) D)) D) D) D)) D) (E (J 51 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 105 D) D)) (E (J 109 D) D)) D) (E (J 113 D) D)) D) D) D) (E (J 127 D) D)) D) D) (E (J 141 D) D)) D) (E (J 153 D) D)) D) D) (E (J 183 D) D)) (E (J 197 D) D)) D) (E (J 235 D) D)) D) D) (E (J 357 D) D)) (E (J 445 D) D)) D) D) (E (J 2773 D) D))) D)) D)) D) (S (State.power 125 156 37 1 3) chunk64)) D) D) (E (P (P (P (P (P (S (State.search 3875 4992 43 3) chunk65) (E (J 95 (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 673 D) D)) D) (E (J 861 D) D)) (E (J 1009 D) D)) D) (E (J 1583 D) D)) (E (J 2265 D) D)) D) (E (J 26989 D) D))) D)) D) (E (J 127 D) D)) D) D) (E (P (P D D) D) D))) (S (State.power 125 156 29 1 3) chunk66)) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk67 : (State.search 125 156 25 4).Closed :=
  checkCertificate_sound cert_chunk67 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk68 : Certificate := (E (J 13 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E (P D D) D)) D) D) D)) D) (E (P (P (P (P (P D (E (P (P D D) D) D)) D) D) (E (P (P (P (P (P (P D (E (J 249 D) D)) D) D) (E (J 471 D) D)) D) D) D)) D) D)) (E (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) D) D) (E (J 49 (P (P (P (P (P D (E (J 345 D) D)) D) D) (E (J 985 D) D)) D)) D)) D) (E (J 55 (P (P (P D (E (J 661 D) D)) (E (J 1037 D) D)) D)) D)) D)) D) (E (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E (J 371 D) D)) D) D) D)) D) D) (E (J 57 (P (P D (E (J 1141 D) D)) (E (J 3031 D) D))) D)) D) (E (J 65 D) D)) (E (J 69 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D (E (J 23677 D) D)) D)) D) D) (E (J 67 D) D)) D) D) (E (J 81 D) D)) D) (E (J 97 D) D)) (E (J 109 D) D)) D) (E (J 153 D) D)) D) D) D)) (E (J 31 (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 69 D) D)) D) D) (E (J 81 D) D)) D) D) (E (J 99 D) D)) D) (E (J 125 D) D)) (E (J 145 D) D)) D) (E (J 231 D) D)) D) D)) D)) D) D) (E (J 43 (P (P (P (P (P (P (P (P (P (P D D) (E (J 165 D) D)) (E (J 181 D) D)) D) D) (E (J 275 D) D)) D) D) (E (J 801 D) D)) D)) (E (J 47 D) D))) D) (E (J 73 D) (E (J 89 D) D))) (E (J 129 D) (E (J 223 D) D))) D)) (E (J 13 (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 161 D) D)) D) D) D)) (E (J 31 (P (P (P (P D D) (E (J 247 D) D)) D) D)) D)) D) D) (E (J 43 D) D)) D) (E (J 73 D) D)) (E (J 133 D) (E (J 237 D) D))) D)) (E (J 13 (P (P (P (P (P D (E (J 43 D) D)) D) (E (J 73 D) D)) (E (J 133 D) D)) D)) (E (J 13 (P (P D (E (J 133 D) D)) D)) (E (J 13 D) (E (J 13 D) D))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk68 : (State.power 1 1 5 4 4).Closed :=
  checkCertificate_sound cert_chunk68 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk69 : Certificate := (J 13 (P (P (P (S (State.search 25 31 21 4) chunk61) (E (J 45 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 475 620 75 3) chunk60) (E (J 129 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 375 D) D)) (E (J 383 D) D)) D) (E (J 399 D) D)) (E (J 407 D) D)) D) D) D) D) (E (J 463 D) D)) (E (J 475 D) D)) D) D) (E (J 523 D) D)) D) D) (E (J 587 D) D)) D) (E (J 643 D) D)) D) D) (E (J 755 D) D)) D) D) (E (J 933 D) D)) (E (J 1017 D) D)) D) D) D) D) (E (J 1987 D) D)) (E (J 2505 D) D)) D) D) (E (J 14893 D) D))) D)) (E (J 135 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 439 D) D)) (E (J 449 D) D)) D) (E (J 471 D) D)) (E (J 483 D) D)) D) D) D) D) (E (J 561 D) D)) (E (J 581 D) D)) D) D) (E (J 655 D) D)) D) D) (E (J 757 D) D)) D) (E (J 851 D) D)) D) D) (E (J 1061 D) D)) D) D) (E (J 1447 D) D)) (E (J 1661 D) D)) D) D) D) D) (E (J 8151 D) D)) (E (J 54355 D) D))) D)) D) (E (J 153 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 689 D) D)) (E (J 715 D) D)) D) (E (J 773 D) D)) (E (J 805 D) D)) D) D) D) D) (E (J 1049 D) D)) (E (J 1121 D) D)) D) D) (E (J 1431 D) D)) D) D) (E (J 2031 D) D)) D) (E (J 2889 D) D)) D) D) (E (J 8843 D) D)) D)) D)) D) D) (E (J 197 (P (P (P (P (P (P (P (P D D) (E (J 3463 D) D)) D) D) D) D) D) (E (J 230625 D) D))) D)) (E (J 223 D) D)) D) D) (E (J 385 D) (E (J 445 D) D))) D) D) (E (J 4463 D) D))) (E (J 53 (P (P (P (P (P (P (P (P (P D (E (J 213 D) D)) D) (E (J 259 D) D)) D) D) (E (J 417 D) D)) (E (J 541 D) D)) D) D)) (E (J 53 D) D)))) (S (State.power 25 31 17 1 3) chunk62)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk69 : (State.search 25 31 7 4).Closed :=
  checkCertificate_sound cert_chunk69 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk70 : Certificate := (J 7 (P (P (P (S (State.search 5 6 15 4) chunk46) (E (S (State.search 65 84 15 3) chunk45) (E (J 37 (P (P (P (P (P (P (P (P (P (P (P (S (State.search 845 1098 61 3) chunk44) (E (J 111 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 311 D) D)) D) D) (E (J 333 D) D)) D) (E (J 351 D) D)) D) D) (E (J 381 D) D)) D) D) (E (J 423 D) D)) (E (J 439 D) D)) D) D) D) D) (E (J 555 D) D)) (E (J 591 D) D)) D) D) (E (J 735 D) D)) D) (E (J 891 D) D)) D) D) D) D) D) D) (E (J 6437 D) D))) D)) D) D) (E (J 139 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 635 D) D)) (E (J 661 D) D)) D) D) (E (J 759 D) D)) D) D) (E (J 899 D) D)) D) (E (J 1037 D) D)) D) D) (E (J 1367 D) D)) D) D) (E (J 2081 D) D)) (E (J 2551 D) D)) D) D) D) D)) D)) D) D) (E (J 211 D) (E (J 233 D) D))) D) (E (J 357 D) (E (J 441 D) D))) (E (J 595 D) (E (J 911 D) D))) D)) (E (J 37 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 93 D) D)) D) D) (E (J 109 D) D)) (E (J 115 D) D)) D) D) (E (J 149 D) D)) D) D) (E (J 231 D) D)) D) (E (J 421 D) D)) (E (J 795 D) D)) D)) (E (J 37 D) (E (J 37 D) D)))))) (E (S (State.search 55 72 13 3) chunk52) (E (J 91 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 273 D) D)) (E (J 281 D) D)) D) D) (E (J 311 D) D)) D) (E (J 337 D) D)) D) D) D) D) D) D) (E (J 501 D) D)) D) (E (J 597 D) D)) (E (J 665 D) D)) D) (E (J 875 D) D)) (E (J 1051 D) D)) D) (E (J 1831 D) D)) D) D)) (E (J 97 D) (E (J 97 D) (E (J 97 D) D)))))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk70 : (State.search 5 6 7 4).Closed :=
  checkCertificate_sound cert_chunk70 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_no_admissible5 : Certificate := (P (P (S (State.search 1 1 9 5) chunk28) (E (S (State.search 7 8 9 4) chunk27) (E (P (P (P (P (P (S (State.search 49 57 19 4) chunk14) (E (S (State.search 833 1026 19 3) chunk13) (E (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P (P D (E (J 47 D) D)) (E (J 49 D) D)) D) (E (J 57 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P D D) (E (J 51 D) D)) (E (J 55 D) D)) D) (E (J 65 D) D)) D) D) (E (J 95 D) D)) D)) D) D) (E (J 29 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (J 67 D) D)) D) D) (E (J 81 D) D)) D) (E (J 95 D) D)) (E (J 107 D) D)) D) (E (J 147 D) D)) D) D) (E (J 581 D) D))) (E (J 31 D) D))) D) (E (J 39 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 81 D) D)) D) D) (E (J 89 D) D)) (E (J 93 D) D)) D) (E (J 101 D) D)) D) D) (E (J 117 D) D)) (E (J 125 D) D)) D) D) (E (J 165 D) D)) D) D) (E (J 271 D) D)) D) (E (J 571 D) D)) (E (J 1563 D) D))) (E (J 43 D) D))) (E (P (P (P (P (P (P D (E (P (P D D) (E (J 97 D) D)) D)) D) D) (E (J 29 (P (P (P D D) D) (E (J 653 D) D))) D)) D) (E (J 39 D) D)) D)))) D) (S (State.power 49 57 13 1 3) chunk17)) (S (State.power 49 57 11 1 3) chunk20)) D) (S (State.power 1 1 7 3 4) chunk26)))) (E (S (State.search 5 6 7 4) chunk70) (E (S (State.search 25 31 7 4) chunk69) (E (J 13 (P (P (P (P (P (S (State.search 125 156 25 4) chunk67) (E (J 41 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) D) (E (P (P (P (P (P (P D (E (J 391 D) D)) D) (E (J 465 D) D)) D) D) D) D)) D) D) (E (J 85 (P (P (P (P (P (P (P (P (P D (E (J 515 D) D)) (E (J 571 D) D)) D) (E (J 741 D) D)) D) D) D) (E (J 2321 D) D)) D)) D)) D) (E (J 89 (P (P (P (P (P (P (P (P D D) (E (J 747 D) D)) (E (J 869 D) D)) D) (E (J 1341 D) D)) D) D) D)) D)) D) D) (E (J 99 (P (P (P (P (P D (E (J 1187 D) D)) (E (J 1487 D) D)) D) (E (J 3199 D) D)) (E (J 8181 D) D))) D)) (E (J 103 (P (P (P D (E (J 2167 D) D)) (E (J 3429 D) D)) D)) D)) D) (E (J 113 D) D)) D) D) (E (J 135 D) D)) (E (J 147 D) D)) D) D) (E (J 203 D) D)) D) D) (E (J 395 D) D)) D) (E (J 1691 D) D))) (E (J 45 D) D))) D) (E (J 65 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 199 D) D)) D) (E (J 217 D) D)) D) D) D) (E (J 271 D) D)) D) D) (E (J 347 D) D)) D) (E (J 439 D) D)) D) D) (E (J 805 D) D)) (E (J 1161 D) D)) D) (E (J 31823 D) D))) (E (J 81 D) (E (J 81 D) D)))) (E (J 109 D) (E (J 173 D) (E (J 179 D) D)))) D)) (S (State.power 1 1 5 4 4) chunk68)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no_admissible5 : (State.search 1 1 5 5).Closed :=
  checkCertificate_sound cert_no_admissible5 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk72 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D (E (J 45 D) D)) D)) D) (E (P (P (P (P D D) (E (J 51 D) D)) (E (J 53 D) (E (J 55 D) D))) D) (E (P (P D (E (J 55 D) D)) D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 59 D) D)) D) (E (J 67 D) (E (J 71 D) D))) (E (J 73 D) (E (J 77 D) D))) D) (E (J 91 D) (E (J 97 D) D))) D) D) (E (P (P (P (P (P (P (P (P D (E (J 63 D) D)) D) (E (J 73 D) D)) (E (J 79 D) D)) D) (E (J 99 D) D)) D) D) D))) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 59 D) D)) D) D) (E (J 69 D) D)) D) (E (J 79 D) (E (J 83 D) D))) (E (J 87 D) (E (J 91 D) D))) D) (E (J 113 D) (E (J 123 D) D))) D) D) (E (J 265 D) (E (J 363 D) D))) (E (P (P (P (P (P (P (P (P (P (P D D) (E (J 75 D) D)) D) (E (J 87 D) D)) (E (J 97 D) D)) D) (E (J 129 D) D)) D) D) (E (J 383 D) D)) D))) D) D) (E (J 35 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 75 D) D)) (E (J 77 D) D)) D) (E (J 83 D) D)) D) D) (E (J 93 D) D)) (E (J 99 D) D)) D) D) (E (J 123 D) D)) D) D) (E (J 173 D) D)) D) (E (J 259 D) (E (J 301 D) D))) (E (J 363 D) (E (J 461 D) D))) D) (E (J 5667 D) D))) (E (J 39 (P (P (P (P (P (P (P (P (P (P D (E (J 121 D) D)) D) D) (E (J 157 D) D)) D) D) (E (J 251 D) D)) D) (E (J 489 D) D)) (E (J 1067 D) D))) D))) D) (E (J 53 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 111 D) D)) (E (J 113 D) D)) D) (E (J 117 D) D)) (E (J 121 D) D)) D) (E (J 127 D) D)) D) D) D) (E (J 143 D) D)) D) D) (E (J 163 D) D)) D) (E (J 181 D) D)) D) D) (E (J 221 D) D)) (E (J 241 D) D)) D) (E (J 303 D) D)) D) D) (E (J 539 D) D)) (E (J 767 D) D)) D) D)) (E (J 63 (P (P D (E (J 1497 D) D)) D)) (E (J 63 D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk72 : (State.search 2431 3024 19 3).Closed :=
  checkCertificate_sound cert_chunk72 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk73 : Certificate := (P (P (P (P (P (P D (E D (E (P D (E D D)) D))) D) D) (E (P (P (P (P (P D D) (E (P (P (P D (E (J 39 D) (E (J 39 D) D))) D) D) (E (P (P (P D (E (J 41 D) D)) D) D) D))) (E (P (P (P (P (P D D) (E (J 43 D) (E (J 43 D) D))) D) D) (E (J 53 D) (E (J 57 D) D))) (E (P (P (P (P (P D D) (E (J 45 D) D)) D) D) (E (J 57 D) D)) D))) D) D) (E (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 41 D) D)) D) D) D)) (E (P (P (P (P (P D D) (E (J 45 D) D)) D) D) (E (J 59 D) D)) D)) D) D) D))) D) (E (P (P (P (P (P (P (P (P (P D (E (P D D) (E (P (P D (E D D)) D) D))) D) D) (E (P (P (P (P (P (P (P D D) (E (J 49 D) D)) (E (J 51 D) (E (J 53 D) D))) D) (E (J 59 D) (E (J 61 D) D))) D) D) (E (P (P (P (P (P (P (P D D) (E (J 51 D) D)) (E (J 53 D) D)) D) (E (J 63 D) D)) D) D) D))) (E (P (P (P (P (P (P (P (P (P D (E (J 49 D) D)) D) (E (J 53 D) D)) (E (J 57 D) (E (J 59 D) D))) D) (E (J 67 D) (E (J 71 D) D))) D) D) (E (J 103 D) (E (J 115 D) D))) (E (P (P (P (P (P (P (P (P (P D (E (J 51 D) D)) D) (E (J 57 D) D)) (E (J 61 D) D)) D) (E (J 73 D) D)) D) D) (E (J 117 D) D)) D))) D) D) (E (J 29 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 63 D) D)) D) D) (E (J 71 D) D)) D) D) (E (J 85 D) D)) D) (E (J 103 D) (E (J 109 D) D))) (E (J 115 D) (E (J 123 D) D))) D) (E (J 165 D) (E (J 187 D) D))) D) D) (E (J 1039 D) D))) (E (J 31 (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 81 D) D)) D) D) (E (J 101 D) D)) D) (E (J 125 D) D)) (E (J 147 D) D)) D) (E (J 235 D) D)) D) D)) D))) D) (E (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E D D)) (E (J 45 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P D (E (J 49 D) D)) D) (E (J 55 D) D)) (E (J 59 D) D)) D) (E (J 69 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 57 D) D)) D) (E (J 63 D) D)) (E (J 67 D) D)) D) (E (J 83 D) D)) D) D) (E (J 143 D) D)) D)) D) D) (E (J 31 (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 75 D) D)) D) D) (E (J 87 D) D)) D) D) (E (J 111 D) D)) D) (E (J 141 D) D)) (E (J 167 D) D)) D) (E (J 293 D) D)) D) D)) D)) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk73 : (State.search 143 168 19 4).Closed :=
  checkCertificate_sound cert_chunk73 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk74 : Certificate := (E (P (P (P (P (P (P (P (P D (E (P D (E (P (P D D) D) D)) D)) D) D) (E (P (P (P (P (P (P D D) D) (E (P (P (P (P (P D (E (J 43 D) D)) D) (E (J 49 D) D)) D) D) D)) (E (P (P (P (P (P (P (P D (E (J 45 D) D)) (E (J 49 D) D)) D) (E (J 55 D) D)) D) D) (E (J 77 D) D)) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P D (E (P D (E D D)) D)) D) (E (P (P (P (P D D) (E (J 49 D) D)) (E (J 53 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 59 D) D)) D) (E (J 65 D) D)) (E (J 71 D) D)) D) (E (J 87 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 57 D) D)) D) D) (E (J 67 D) D)) D) (E (J 77 D) D)) (E (J 85 D) D)) D) (E (J 107 D) D)) D) D) (E (J 241 D) D)) D)) D) D) (E (J 35 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 81 D) D)) D) D) (E (J 91 D) D)) (E (J 95 D) D)) D) D) (E (J 117 D) D)) D) D) (E (J 161 D) D)) D) (E (J 235 D) D)) (E (J 319 D) D)) D) (E (J 1779 D) D))) D)) D) (E (P (P D (E (J 39 D) D)) D) D))) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D (E (J 49 D) D)) D) D)) (E (P (P (P (P D D) (E (J 53 D) D)) D) (E (J 59 D) D)) D)) D) (E (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (J 61 D) D)) D) (E (J 69 D) D)) (E (J 75 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 63 D) D)) (E (J 65 D) D)) D) D) (E (J 73 D) D)) D) D) (E (J 89 D) D)) D) (E (J 109 D) D)) (E (J 123 D) D)) D) (E (J 181 D) D)) D) D) D)) (E (J 31 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 73 D) D)) (E (J 75 D) D)) D) D) (E (J 87 D) D)) D) D) (E (J 111 D) D)) D) (E (J 141 D) D)) (E (J 169 D) D)) D) (E (J 297 D) D)) D) D)) D)) D) D) (E (J 45 (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 135 D) D)) D) (E (J 153 D) D)) D) D) (E (J 195 D) D)) (E (J 219 D) D)) D) D) (E (J 373 D) D)) D) D) (E (J 3207 D) D))) D)) D) (E (J 77 D) (E (J 99 D) D))) (E (P (P (P D (E (J 53 D) D)) D) (E (J 105 D) D)) D))) D) (E (P (P (P (P D D) (E (P (P (P D D) (E (J 35 D) D)) D) D)) (E (P (P (P (P D D) (E (J 47 D) D)) D) (E (J 81 D) D)) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk74 : (State.power 11 12 13 2 4).Closed :=
  checkCertificate_sound cert_chunk74 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk75 : Certificate := (P (P (P (P (P (P (P D (E D D)) (E (P (P D D) (E (P (P (P D (E D D)) D) D) D)) D)) D) D) (E (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P (P D (E (J 45 D) D)) (E (J 49 D) D)) D) (E (J 55 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P D D) (E (J 51 D) D)) (E (J 53 D) D)) D) (E (J 63 D) D)) D) D) (E (J 93 D) D)) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P D (E (P (P D D) (E (J 47 D) D)) D)) D) (E (P (P (P (P (P D (E (J 49 D) D)) D) (E (J 55 D) D)) (E (J 59 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 57 D) D)) D) D) (E (J 67 D) D)) D) (E (J 77 D) D)) (E (J 83 D) D)) D) (E (J 107 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 65 D) D)) D) D) (E (J 77 D) D)) D) (E (J 91 D) D)) (E (J 103 D) D)) D) (E (J 139 D) D)) D) D) (E (J 483 D) D)) D)) D) D) (E (J 39 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 87 D) D)) (E (J 89 D) D)) D) (E (J 97 D) D)) D) D) (E (J 111 D) D)) (E (J 119 D) D)) D) D) (E (J 155 D) D)) D) D) (E (J 243 D) D)) D) (E (J 459 D) D)) (E (J 939 D) D))) D)) D) (E (P (P D (E (J 43 D) D)) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk75 : (State.search 1573 1862 19 4).Closed :=
  checkCertificate_sound cert_chunk75 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk76 : Certificate := (E (P (P (P (P (P D D) (E (P (P (P D D) (E (P (P D D) D) D)) D) D)) (E (P (P (P (P (P D D) D) (E (P (P (P D (E (P (P D D) (E (J 35 D) D)) D)) D) D) D)) D) (E (P (P (P (P (P (P (P D D) (E (P (P (P D (E D D)) D) D) D)) (E (P (P (P (P D (E (J 41 D) D)) D) D) (E (J 53 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 51 D) D)) (E (J 55 D) D)) D) (E (J 65 D) D)) D) D) (E (J 95 D) D)) (E (J 121 D) D)) D) D) D)) D) (E (P D D) D))) (E (P D (E (P (P D (E (J 25 D) D)) D) D)) D))) D) (E (P (P (S (State.search 1573 1862 19 4) chunk75) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (P (P (P D D) (E (J 55 D) D)) D) D)) (E (P (P (P (P (P D D) D) (E (J 59 D) D)) D) (E (J 67 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P D D) (E (J 61 D) D)) D) D) (E (J 71 D) D)) D) (E (J 81 D) D)) (E (J 89 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 71 D) D)) (E (J 75 D) D)) D) D) (E (J 87 D) D)) D) D) (E (J 109 D) D)) D) (E (J 139 D) D)) (E (J 165 D) D)) D) (E (J 291 D) D)) D) D) D)) (E (J 35 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 75 D) D)) D) D) (E (J 85 D) D)) (E (J 89 D) D)) D) D) (E (J 107 D) D)) D) D) (E (J 145 D) D)) D) (E (J 201 D) D)) (E (J 259 D) D)) D) (E (J 777 D) D))) D)) D) D) (E (J 51 (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 175 D) D)) (E (J 187 D) D)) D) (E (J 223 D) D)) D) D) (E (J 329 D) D)) (E (J 401 D) D)) D) D) (E (J 1651 D) D))) (E (J 55 D) D))) D) (E (J 93 D) (E (J 125 D) D))) (E (P (P (P (P D D) (E (J 61 D) D)) D) (E (J 135 D) D)) D))) D) (E (P (P (P (P (P D (E (P D D) D)) D) (E (P (P (P D D) (E (J 49 D) D)) D) D)) (E (P (P (P (P (P D D) D) (E (J 71 D) D)) D) (E (J 195 D) D)) D)) D) D))) (E (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (P (P (P D D) (E (P (P (P D (E (J 133 D) D)) D) D) D)) D) D)) D)) D) (E (P (P (P (P (P D (E (P D D) D)) D) (E (P (P (P (P D D) D) (E (J 39 D) D)) D) D)) (E (P (P (P (P (P D D) D) (E (J 53 D) D)) D) (E (J 99 D) D)) D)) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk76 : (State.power 1 1 11 2 5).Closed :=
  checkCertificate_sound cert_chunk76 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk77 : Certificate := (E (P (P (P (P (P D D) (E (P (P D (E (P D D) (E (P (P D D) D) D))) D) (E (P (P D (E (P (P D D) D) D)) D) D))) (E (P (P (P (P D D) (E (P (P D D) D) (E (P (P D D) D) D))) D) (E (P (P (P (P (P (P D (E D (E (P D D) D))) (E (P (P D D) (E (J 37 D) (E (J 39 D) D))) (E (P (P D D) (E (J 39 D) D)) D))) D) D) (E (P (P (P (P (P (P (P (P D D) (E (J 43 D) (E (J 45 D) D))) D) D) (E (J 55 D) (E (J 59 D) D))) (E (J 63 D) (E (J 67 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 47 D) D)) D) D) (E (J 61 D) D)) (E (J 71 D) D)) D) D) D))) D) (E (P (P (P (P (P (P D (E (P D D) D)) (E (P (P (P D D) D) (E (J 41 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P D (E (J 43 D) D)) D) (E (J 49 D) D)) D) D) (E (J 65 D) D)) (E (J 75 D) D)) D) D) D)) D) D))) (E (P (P (P (P D D) (E (P (P (P D (E D D)) D) D) D)) D) (E (P (P (P (P (P (P D (E (P D D) D)) (E (P (P (P D D) D) (E (J 43 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P D (E (J 45 D) D)) D) (E (J 51 D) D)) D) D) (E (J 67 D) D)) (E (J 79 D) D)) D) D) D)) D) D)) D))) D) (E (P (P (S (State.search 143 168 19 4) chunk73) (E (S (State.search 2431 3024 19 3) chunk72) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P (P D (E D D)) D) (E (J 51 D) D)) D)) D) (E (P (P (P (P (P (P D D) (E (J 53 D) D)) D) (E (J 61 D) D)) (E (J 65 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 63 D) D)) D) D) (E (J 75 D) D)) D) (E (J 87 D) D)) (E (J 97 D) D)) D) (E (J 129 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 65 D) D)) D) D) (E (J 73 D) D)) D) D) (E (J 89 D) D)) D) (E (J 107 D) D)) (E (J 123 D) D)) D) (E (J 179 D) D)) D) D) (E (J 2035 D) D)) D)) D) D) (E (J 41 (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 137 D) D)) (E (J 147 D) D)) D) D) (E (J 203 D) D)) D) D) (E (J 395 D) D)) D) (E (J 1687 D) D))) D)) D) (E (J 65 (P (P D D) (E (J 30045 D) D))) (E (J 81 D) D))) (E (P (P D D) (E (J 67 D) D)) D)))) D) (S (State.power 11 12 13 2 4) chunk74))) (S (State.power 1 1 11 2 5) chunk76))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk77 : (State.power 1 1 11 1 5).Closed :=
  checkCertificate_sound cert_chunk77 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk78 : Certificate := (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (P (P (P D (E (J 47 D) D)) (E (J 49 D) D)) D) D)) D) D) (E (P (P D D) D) D))) (E (P (P (P (P (P (P D (E (P D (E (J 45 D) D)) D)) D) (E (P (P (P (P D D) (E (J 51 D) D)) (E (J 55 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (J 61 D) D)) D) (E (J 69 D) D)) (E (J 75 D) D)) D) (E (J 95 D) (E (J 101 D) D))) D) D) (E (P (P (P (P (P D (E (J 83 D) D)) D) (E (J 105 D) D)) D) D) D))) (E (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P D (E (J 83 D) D)) D) (E (J 105 D) D)) D) D) D)) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) (E (P (P (P (P (P D (E D D)) D) D) (E (J 61 D) D)) D) D)) (E (P (P (P (P (P (P D (E (J 57 D) D)) D) D) (E (J 65 D) D)) D) (E (J 75 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 67 D) D)) D) D) (E (J 79 D) D)) D) (E (J 93 D) D)) (E (J 105 D) D)) D) (E (P D D) D))) D) D) (E (J 33 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 73 D) D)) D) D) (E (J 81 D) D)) (E (J 85 D) D)) D) D) (E (J 101 D) D)) D) D) (E (J 133 D) D)) D) (E (J 179 D) D)) (E (J 225 D) D)) D) (E (J 531 D) (E (J 855 D) D))) D)) (E (J 35 (P (P (P (P D (E (J 219 D) D)) (E (J 289 D) D)) D) (E (J 1145 D) D))) D))) (E (J 37 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 77 D) D)) (E (J 81 D) D)) D) (E (J 85 D) D)) D) D) (E (J 99 D) D)) (E (J 103 D) D)) D) D) (E (J 129 D) D)) D) D) (E (J 187 D) D)) D) (E (J 293 D) D)) (E (J 435 D) (E (J 581 D) D))) D)) (E (J 39 (P (P (P D D) (E (J 443 D) D)) (E (J 869 D) D))) D))) D) D) (E (P (P (P (P (P (P (P (P (P D (E (P (P D D) (E (J 87 D) D)) D)) D) (E (P (P (P (P D D) (E (J 113 D) D)) (E (J 129 D) D)) D) D)) D) D) (E (J 35 (P (P (P (P (P (P (P D D) (E (J 175 D) D)) D) (E (J 267 D) D)) (E (J 379 D) D)) D) (E (J 14109 D) D))) D)) (E (J 39 (P (P (P (P (P D D) (E (J 283 D) D)) D) (E (J 625 D) D)) (E (J 2045 D) D))) D)) D) D) D))) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk78 : (State.search 133 160 21 4).Closed :=
  checkCertificate_sound cert_chunk78 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk79 : Certificate := (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P (P D (E D D)) D) D) (E (J 67 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P D D) (E (J 65 D) D)) (E (J 67 D) D)) D) D) (E (J 77 D) D)) D) D) (E (J 95 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 71 D) D)) (E (J 73 D) D)) D) D) (E (J 85 D) D)) D) D) (E (J 107 D) D)) D) (E (J 135 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 73 D) D)) D) (E (J 77 D) D)) D) D) (E (J 87 D) D)) (E (J 91 D) D)) D) D) (E (J 109 D) D)) D) D) (E (J 149 D) D)) D) (E (J 209 D) D)) (E (J 273 D) D)) D) (E (P (P D (E (J 337 D) D)) D) D))) D) D) (E (J 43 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 93 D) D)) D) (E (J 99 D) D)) D) D) (E (J 109 D) D)) (E (J 115 D) D)) D) (E (J 127 D) D)) D) D) (E (J 155 D) D)) (E (J 169 D) D)) D) D) (E (J 251 D) D)) D) D) (E (J 613 D) D)) D)) (E (J 45 D) D))) (E (J 47 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 107 D) D)) D) D) (E (J 117 D) D)) D) (E (J 125 D) D)) D) D) (E (J 143 D) D)) (E (J 153 D) D)) D) (E (J 175 D) D)) D) D) (E (J 233 D) D)) (E (J 269 D) D)) D) D) (E (J 543 D) D)) D) D)) (E (J 51 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (J 181 D) D)) D)) D) (E (P (P (P (P (P D (E (J 203 D) D)) D) (E (J 337 D) D)) (E (J 539 D) D)) D) D)) D) D) (E (J 47 (P (P D D) D)) D)) (E (J 51 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk79 : (State.power 119 144 23 1 3).Closed :=
  checkCertificate_sound cert_chunk79 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk80 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E D D)) D) D) D)) (E (P (P (P (P D (E (J 71 D) D)) D) D) (E (J 79 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P D (E (J 75 D) D)) (E (J 77 D) D)) D) (E (J 81 D) D)) D) D) (E (J 93 D) D)) (E (J 97 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 83 D) D)) D) D) (E (J 91 D) D)) (E (J 93 D) D)) D) (E (J 101 D) D)) D) D) (E (J 119 D) D)) (E (J 127 D) D)) D) D) (E (J 167 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 93 D) D)) D) (E (J 99 D) D)) D) D) (E (J 109 D) D)) (E (J 115 D) D)) D) (E (J 127 D) D)) D) D) (E (J 155 D) D)) (E (J 169 D) D)) D) D) (E (J 249 D) D)) D) D) (E (J 603 D) D)) D) D)) (E (J 45 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 95 D) D)) D) D) (E (J 103 D) D)) D) (E (J 111 D) D)) D) D) (E (J 125 D) D)) (E (J 131 D) D)) D) (E (J 147 D) D)) D) D) (E (J 187 D) D)) (E (J 209 D) D)) D) D) (E (J 343 D) D)) D) D) (E (J 1825 D) D))) D)) D) (E (J 51 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 107 D) D)) (E (J 109 D) D)) D) (E (J 113 D) D)) D) D) D) (E (J 127 D) D)) D) D) (E (J 141 D) D)) D) (E (J 155 D) D)) D) D) (E (J 183 D) D)) (E (J 197 D) D)) D) (E (J 237 D) D)) D) D) (E (J 361 D) D)) (E (J 449 D) D)) D) D) (E (J 2953 D) D))) (E (J 53 D) D))) D) D) (E (J 71 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 147 D) D)) (E (J 149 D) D)) D) D) (E (J 157 D) D)) D) (E (J 163 D) D)) D) D) D) D) D) D) (E (J 195 D) D)) D) (E (J 207 D) D)) (E (J 215 D) D)) D) (E (J 233 D) D)) (E (J 243 D) D)) D) (E (J 271 D) D)) D) D) D) (E (J 359 D) D)) D) D) (E (J 507 D) D)) D) (E (J 729 D) D)) D) D) (E (J 2901 D) D))) (E (J 75 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk80 : (State.search 2261 2880 31 3).Closed :=
  checkCertificate_sound cert_chunk80 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk81 : Certificate := (P (P (P (P (P (P (P (P (P (P D (E (P (P D (E D D)) D) D)) D) D) (E (P (P (P (P (P (P D (E (P D D) D)) (E (P (P (P D (E (J 49 D) D)) D) (E (J 55 D) D)) D)) D) (E (P (P (P (P (P (P (P D D) D) (E (J 57 D) D)) D) (E (J 63 D) D)) (E (J 69 D) D)) D) D)) D) D) (E (P (P (P D (E (P D D) D)) D) D) D))) (E (P (P (P (P (P (P (P (P D D) (E (P (P (P D D) (E (J 51 (P D (E D D))) D)) D) D)) (E (P (P (P (P D D) (E (J 55 D) D)) D) (E (J 61 D) D)) D)) D) (E (P (P (P (P (P (P (P (P D (E (J 55 D) D)) D) D) (E (J 65 D) D)) D) (E (J 73 D) D)) (E (J 81 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 65 D) D)) (E (J 69 D) D)) D) D) (E (J 79 D) D)) D) D) (E (J 97 D) D)) D) (E (J 119 D) D)) (E (J 137 D) D)) D) (E (J 213 D) (E (J 251 D) D))) D) D) (E (P (P (P (P (P D (E (J 159 D) D)) D) (E (J 273 D) D)) D) D) D))) (E (P (P (P (P D (E (P (P D (E (J 89 D) D)) D) D)) D) D) (E (P (P (P (P (P (P D (E (J 139 D) D)) (E (J 163 D) D)) D) (E (J 283 D) D)) D) D) D)) D))) D) D) (S (State.power 119 144 23 1 3) chunk79)) D) (E (J 21 (P (P (P (P (S (State.search 2261 2880 31 3) chunk80) (E (J 83 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 183 D) D)) D) D) (E (J 191 D) D)) (E (J 195 D) D)) D) D) D) D) (E (J 215 D) D)) (E (J 221 D) D)) D) D) (E (J 237 D) D)) D) (E (J 253 D) D)) D) D) D) D) D) D) (E (J 335 D) D)) D) (E (J 375 D) D)) (E (J 401 D) D)) D) (E (J 467 D) D)) (E (J 513 D) D)) D) (E (J 649 D) D)) D) D) D) (E (J 1601 D) D)) D) D)) (E (J 93 D) D))) D) D) (E (J 317 D) (E (J 751 D) D)))) (E (J 21 (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) (E (J 49 (P D D)) D)) (E (J 51 (P D (E (J 3557 D) D))) D)) D) (E (J 59 D) D)) D) D) (E (J 87 D) D)) (E (J 107 D) D)) D) D) (E (J 1955 D) D))) (E (J 21 D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk81 : (State.search 119 144 19 4).Closed :=
  checkCertificate_sound cert_chunk81 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk82 : Certificate := (P (P (P (P (P (P D (E D D)) D) D) (E (P (P (P (P (P D D) (E (P (P D D) D) (E (P D D) D))) (E (P (P (P (P D (E D D)) D) D) (E (P (P (P (P (P (P D (E D D)) (E (J 45 D) D)) D) (E (J 51 D) D)) D) D) (E (P (P (P D (E (J 55 D) D)) D) D) D))) (E (P (P (P D D) D) (E (P (P (P (P D D) (E (J 55 D) D)) D) D) D)) D))) D) D) (E (P (P (P (P (P D D) (E (P (P (P D (E D D)) D) D) D)) (E (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P D (E (J 49 D) D)) D) (E (J 57 D) D)) D) D) D)) D)) D) D) D))) D) (E (S (State.search 133 160 21 4) chunk78) (E (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P D (E (P D (E (J 47 D) D)) D)) D) (E (P (P (P D (E (J 53 D) D)) (E (J 55 D) D)) D) D)) D) D) D)) (E (P (P (P (P (P (P D (E (P D (E (J 51 D) D)) D)) D) (E (P (P (P (P D D) (E (J 59 D) D)) (E (J 63 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P D (E (J 73 D) D)) D) (E (J 85 D) D)) (E (J 95 D) D)) D) (E (J 125 D) D)) D) D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P D (E (P (P D (E (J 73 D) D)) D) D)) (E (P (P (P D (E (J 79 D) D)) D) (E (J 93 D) D)) D)) D) (E (P (P (P (P (P (P D D) (E (J 101 D) D)) D) (E (J 125 D) D)) (E (J 145 D) D)) D) D)) D) D) (E (J 37 (P (P (P (P (P (P (P D D) D) (E (J 205 D) D)) D) (E (J 341 D) D)) (E (J 547 D) D)) D)) D)) (E (J 41 (P (P (P (P (P (P D (E (J 197 D) D)) D) D) (E (J 367 D) D)) D) (E (J 1283 D) D))) D)) D) D) D)) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk82 : (State.search 7 8 19 5).Closed :=
  checkCertificate_sound cert_chunk82 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk83 : Certificate := (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) (E (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 57 D) D)) D) D) D)) D) D)) (E (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 61 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P D (E (J 61 D) D)) D) D) (E (J 69 D) D)) D) D) (E (J 83 D) D)) D) D)) D)) D) (E (P (P (P (P (P (P (P (P D (E (P (P D D) D) D)) D) D) (E (P (P (P (P (P (P (P D (E D D)) (E (J 63 D) D)) D) D) (E (J 73 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 71 D) D)) (E (J 73 D) D)) D) D) (E (J 85 D) D)) D) D) (E (J 107 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 69 D) D)) D) D) (E (J 77 D) D)) (E (J 79 D) D)) D) D) (E (J 93 D) D)) D) D) (E (J 121 D) D)) D) (E (J 159 D) D)) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P (P D D) (E (J 65 D) D)) D)) D) D) (E (P (P (P (P (P (P (P D (E D D)) D) D) (E (J 75 D) D)) (E (J 77 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 75 D) D)) D) (E (J 79 D) D)) D) D) (E (J 91 D) D)) (E (J 95 D) D)) D) D) (E (J 117 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 85 D) D)) (E (J 87 D) D)) D) (E (J 95 D) D)) D) D) (E (J 111 D) D)) (E (J 117 D) D)) D) D) (E (J 151 D) D)) D) D) (E (J 235 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 85 D) D)) D) D) (E (J 93 D) D)) (E (J 97 D) D)) D) (E (J 107 D) D)) D) D) (E (J 125 D) D)) (E (J 135 D) D)) D) D) (E (J 181 D) D)) D) D) (E (J 317 D) D)) D) (E (J 829 D) D)) D)) D) (E (J 45 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 95 D) D)) D) D) (E (J 103 D) D)) D) (E (J 111 D) D)) D) D) (E (J 125 D) D)) (E (J 131 D) D)) D) (E (J 147 D) D)) D) D) (E (J 185 D) D)) (E (J 207 D) D)) D) D) (E (J 341 D) D)) D) D) (E (J 1747 D) D))) (E (J 47 D) D))) D) D) (E (P (P (P (P D D) (E (J 47 D) D)) D) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk83 : (State.search 91 112 31 4).Closed :=
  checkCertificate_sound cert_chunk83 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk84 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P (P D (E D D)) D) (E (J 87 (P D (E D D))) D)) D) D) D)) (E (P (P (P (P (P (P D (E (J 87 D) D)) D) (E (J 91 D) D)) D) D) (E (J 101 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 93 D) D)) D) (E (J 99 D) D)) D) D) (E (J 109 D) D)) (E (J 115 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 99 D) D)) D) D) (E (J 107 D) D)) D) (E (J 115 D) D)) D) D) (E (J 131 D) D)) (E (J 137 D) D)) D) (E (J 155 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 105 D) D)) D) D) (E (J 115 D) D)) D) (E (J 123 D) D)) D) D) (E (J 141 D) D)) (E (J 149 D) D)) D) (E (J 171 D) D)) D) D) (E (J 225 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 109 D) D)) (E (J 111 D) D)) D) (E (J 117 D) D)) D) D) D) (E (J 131 D) D)) D) D) (E (J 147 D) D)) D) (E (J 161 D) D)) D) D) (E (J 193 D) D)) (E (J 207 D) D)) D) (E (J 251 D) D)) D) D) (E (J 395 D) D)) (E (J 503 D) D)) D) D) D)) D) D) (E (J 59 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 131 D) D)) D) (E (J 137 D) D)) (E (J 139 D) D)) D) (E (J 147 D) D)) (E (J 151 D) D)) D) (E (J 161 D) D)) D) D) D) (E (J 189 D) D)) D) D) (E (J 225 D) D)) D) (E (J 259 D) D)) D) D) (E (J 353 D) D)) (E (J 409 D) D)) D) (E (J 619 D) D)) D) D) (E (J 5911 D) D))) D)) D) (E (J 67 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (J 145 D) D)) D) (E (J 149 D) D)) D) D) D) D) D) D) (E (J 175 D) D)) D) (E (J 187 D) D)) (E (J 193 D) D)) D) (E (J 207 D) D)) (E (J 215 D) D)) D) (E (J 235 D) D)) D) D) D) (E (J 301 D) D)) D) D) (E (J 397 D) D)) D) (E (J 521 D) D)) D) D) (E (J 1125 D) D)) (E (J 1971 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk84 : (State.search 2093 2688 43 3).Closed :=
  checkCertificate_sound cert_chunk84 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk85 : Certificate := (P (P (P (S (State.search 91 112 31 4) chunk83) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) (E (P (P (P (P D (E (J 69 D) D)) D) D) (E (J 75 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P D (E (J 73 D) D)) D) (E (J 79 D) D)) D) D) (E (J 89 D) D)) (E (J 93 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (J 87 D) D)) (E (J 89 D) D)) D) (E (J 97 D) D)) D) D) (E (J 113 D) D)) (E (J 121 D) D)) D) D) (E (J 155 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 89 D) D)) D) (E (J 95 D) D)) D) D) (E (J 105 D) D)) (E (J 109 D) D)) D) (E (J 119 D) D)) D) D) (E (J 145 D) D)) (E (J 157 D) D)) D) D) (E (J 223 D) D)) D) D) (E (J 477 D) D)) D) D)) (E (J 43 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 91 D) D)) D) D) (E (J 99 D) D)) D) (E (J 105 D) D)) D) D) (E (J 119 D) D)) (E (J 123 D) D)) D) (E (J 137 D) D)) D) D) (E (J 173 D) D)) (E (J 191 D) D)) D) D) (E (J 297 D) D)) D) D) (E (J 1009 D) D)) D)) D)) D) (E (J 49 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 103 D) D)) D) (E (J 107 (P D (E D D))) D)) D) D) D) (E (J 119 D) D)) D) D) (E (J 133 D) D)) D) (E (J 145 D) D)) D) D) (E (J 169 D) D)) (E (J 181 D) D)) D) (E (J 215 D) D)) D) D) (E (J 311 D) D)) (E (J 375 D) D)) D) D) (E (J 1281 D) D)) D)) (E (J 51 D) D))) D) D) (E (J 67 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 139 D) D)) D) D) (E (J 147 D) D)) D) (E (J 153 D) D)) D) D) D) D) D) D) (E (J 179 D) D)) D) (E (J 189 D) D)) (E (J 195 D) D)) D) (E (J 211 D) D)) (E (J 219 D) D)) D) (E (J 241 D) D)) D) D) D) (E (J 311 D) D)) D) D) (E (J 413 D) D)) D) (E (J 551 D) D)) D) D) (E (J 1271 D) D)) (E (J 2461 D) D)) D)) (E (J 73 D) D))) (E (P (P (P (P (P (P D (E (J 47 D) D)) D) (E (J 53 D) D)) D) D) (E (J 75 D) D)) D))) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk85 : (State.search 91 112 25 4).Closed :=
  checkCertificate_sound cert_chunk85 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk86 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P (P D D) (E (J 107 D) D)) D)) D) (E (P (P (P (P (P D (E (J 109 D) D)) D) (E (J 113 D) D)) (E (J 115 D) D)) D) D)) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 117 D) D)) (E (J 121 D) D)) D) (E (J 125 D) D)) (E (J 129 D) D)) D) (E (J 137 D) D)) D) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 125 D) D)) D) (E (J 131 D) D)) (E (J 133 D) D)) D) (E (J 141 D) D)) (E (J 143 D) D)) D) (E (J 153 D) D)) D) D) D) (E (J 179 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 135 D) D)) D) (E (J 141 D) D)) (E (J 145 D) D)) D) (E (J 153 D) D)) (E (J 157 D) D)) D) (E (J 169 D) D)) D) D) D) (E (J 199 D) D)) D) D) (E (J 237 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 137 D) D)) D) D) D) D) D) D) (E (J 157 D) D)) D) (E (J 165 D) D)) (E (J 171 D) D)) D) (E (J 181 D) D)) (E (J 189 D) D)) D) (E (J 205 D) D)) D) D) D) (E (J 251 D) D)) D) D) (E (J 315 D) D)) D) (E (J 389 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 139 D) D)) D) (E (J 145 D) D)) D) D) D) D) D) D) (E (J 167 D) D)) D) (E (J 177 D) D)) (E (J 183 D) D)) D) (E (J 195 D) D)) (E (J 203 D) D)) D) (E (J 221 D) D)) D) D) D) (E (J 279 D) D)) D) D) (E (J 359 D) D)) D) (E (J 457 D) D)) D) D) (E (J 863 D) D)) D)) D) (E (J 71 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 157 D) D)) D) (E (J 163 D) D)) D) D) D) D) D) D) (E (J 195 D) D)) D) (E (J 207 D) D)) (E (J 215 D) D)) D) (E (J 233 D) D)) (E (J 245 D) D)) D) (E (J 271 D) D)) D) D) D) (E (J 361 D) D)) D) D) (E (J 511 D) D)) D) (E (J 737 D) D)) D) D) (E (J 3043 D) D))) D)) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk86 : (State.search 1729 2240 63 3).Closed :=
  checkCertificate_sound cert_chunk86 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk87 : Certificate := (E (J 33 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 1729 2240 63 3) chunk86) (E (J 79 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 191 D) D)) D) D) (E (J 205 D) D)) D) (E (J 215 D) D)) D) D) D) D) D) D) (E (J 271 D) D)) D) (E (J 297 D) D)) (E (J 313 D) D)) D) (E (J 353 D) D)) (E (J 379 D) D)) D) (E (J 447 D) D)) D) D) D) (E (J 759 D) D)) D) D) (E (J 1949 D) D)) D)) D)) (E (J 83 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 209 D) D)) (E (J 213 D) D)) D) D) (E (J 231 D) D)) D) (E (J 243 D) D)) D) D) D) D) D) D) (E (J 319 D) D)) D) (E (J 355 D) D)) (E (J 379 D) D)) D) (E (J 439 D) D)) (E (J 477 D) D)) D) (E (J 593 D) D)) D) D) D) (E (J 1299 D) D)) D) D)) D)) D) D) (E (J 97 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 345 D) D)) (E (J 359 D) D)) D) D) (E (J 407 D) D)) D) (E (J 451 D) D)) D) D) D) D) D) D) (E (J 801 D) D)) D) (E (J 1081 D) D)) (E (J 1325 D) D)) D) (E (J 2529 D) D)) (E (J 4877 D) D)) D)) D)) D) D) (E (J 129 (P (P (P (P (P (P (P (P (P (P D (E (J 993 D) D)) D) D) D) D) (E (J 1895 D) D)) (E (J 2363 D) D)) D) D) (E (J 10939 D) D))) D)) D) (E (J 173 D) D)) (E (J 213 D) (E (J 245 D) D))) D) (E (J 479 D) (E (J 729 D) D))) D)) (E (J 37 (P (P (P (P (P (P (P D D) D) (E (J 195 D) D)) D) (E (J 317 D) D)) (E (J 493 D) D)) D)) (E (J 37 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk87 : (State.power 91 112 19 1 3).Closed :=
  checkCertificate_sound cert_chunk87 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk88 : Certificate := (E (J 43 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) (E (P (P (P (P D D) D) (E (J 201 D) D)) D) D)) (E (P (P (P (P (P D D) D) (E (J 209 D) D)) D) (E (J 225 D) D)) D)) D) (E (P (P (P (P (P (P (P (P D D) D) D) (E (J 227 D) D)) D) (E (J 245 D) D)) (E (J 255 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 237 D) D)) D) (E (J 255 D) D)) (E (J 267 D) D)) D) (E (J 297 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 261 D) D)) D) (E (J 285 D) D)) (E (J 301 D) D)) D) (E (J 337 D) D)) (E (J 359 D) D)) D) D)) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) D) (E (J 345 D) D)) D) (E (J 387 D) D)) (E (J 415 D) D)) D) (E (J 487 D) D)) (E (J 537 D) D)) D) (E (J 687 D) D)) D) D) D) D)) D) D) (E (J 91 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 325 D) D)) D) D) D) D) D) D) (E (J 477 D) D)) D) (E (J 563 D) D)) (E (J 623 D) D)) D) (E (J 801 D) D)) (E (J 947 D) D)) D) (E (J 1535 D) D)) D) D)) D)) D) (E (J 95 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 369 D) D)) D) (E (J 405 D) D)) D) D) D) D) D) D) (E (J 669 D) D)) D) (E (J 851 D) D)) (E (J 997 D) D)) D) (E (J 1553 D) D)) (E (J 2205 D) D)) D) (E (J 20403 D) D))) D)) D) D) (E (J 107 (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 597 D) D)) D) (E (J 697 D) D)) D) D) D) D) D) D) (E (J 2137 D) D)) D) (E (J 6841 D) D))) D)) (E (J 111 (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 773 D) D)) D) (E (J 947 D) D)) D) D) D) D) D) D) (E (J 11439 D) D))) D)) D) (E (J 123 (P (P (P (P (P (P (P (P D (E (J 1109 D) D)) (E (J 1255 D) D)) D) D) (E (J 2151 D) D)) D) (E (J 4423 D) D)) D)) D)) D) D) (E (J 149 D) D)) (E (J 163 D) D)) D) D) (E (J 237 D) D)) D) D) (E (J 545 D) D)) D)) (E (J 49 (P (P D (E (J 1075 D) D)) D)) (E (J 49 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk88 : (State.power 91 112 17 1 3).Closed :=
  checkCertificate_sound cert_chunk88 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk89 : Certificate := (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (P (P (P D D) (E (J 155 D) D)) D) D)) D)) D) (E (P (P (P (P (P D (E (P D D) D)) D) (E (P (P (P (P D D) D) (E (J 259 D) D)) D) D)) (E (P (P (P (P (P D D) D) (E (J 363 D) D)) D) (E (J 1237 D) D)) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E (J 325 D) D)) D) D) D)) D) (E (J 49 (P (P (P D D) (E (J 883 D) D)) D)) D)) (E (J 51 (P (P D D) (E (J 40225 D) D))) D)) D) (E (J 61 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 49 (P (P D (E (J 1091 D) D)) D)) D)) D) (E (J 55 D) D)) (E (J 59 D) D)) D) (E (J 69 D) D)) D) D) (E (J 111 D) D)) D)) D) D) (E (J 29 (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 73 D) D)) D) D) (E (J 89 D) D)) D) (E (J 109 D) D)) (E (J 125 D) D)) D) (E (J 185 D) D)) D) D) (E (J 3921 D) D))) D)) D) (E (J 41 (P (P (P (P (P (P (P (P D D) D) (E (J 217 D) D)) D) D) (E (J 449 D) D)) D) (E (J 3565 D) D))) (E (J 47 D) D))) (E (J 55 (P D D)) (E (J 69 D) D))) D) (E (P (P (P (P (P D (E (J 31 D) D)) D) (E (J 43 D) D)) (E (J 57 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk89 : (State.power 7 8 13 2 4).Closed :=
  checkCertificate_sound cert_chunk89 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk90 : Certificate := (P (P (S (State.search 7 8 19 5) chunk82) (E (S (State.search 119 144 19 4) chunk81) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D (E (P D (E (J 49 D) D)) D)) D) D)) D) D) (E (P (P (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (J 67 D) D)) D)) D) (E (P (P (P (P (P D (E (J 69 D) D)) D) (E (J 81 D) D)) (E (J 89 D) D)) D) D)) D) D) D)) (E (P (P (P (P (P (P (P D (E (P (P D (E (J 63 D) D)) D) D)) (E (P (P (P D (E (J 67 D) D)) D) (E (J 77 D) D)) D)) D) (E (P (P (P (P (P (P D D) (E (J 83 D) D)) D) (E (J 97 D) D)) (E (J 109 D) D)) D) D)) D) D) (E (J 35 (P (P (P (P (P (P (P (P D D) D) (E (J 141 D) D)) D) (E (J 195 D) D)) (E (J 251 D) D)) D) (E (J 709 D) D))) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) (E (P (P (P (P D D) D) (E (J 139 D) D)) D) D)) (E (P (P (P (P (P D D) D) (E (J 165 D) D)) D) (E (J 245 D) D)) D)) D) (E (J 39 (P (P (P (P (P (P (P D (E (J 171 D) D)) D) D) (E (J 289 D) D)) D) (E (J 661 D) D)) (E (J 2473 D) D))) D)) D) D) (E (J 49 (P (P (P (P D D) D) (E (J 1371 D) D)) D)) D)) (E (J 57 D) D)) D) D) D)) D) (E (J 23 (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) D) (E (J 49 (P (P D (E (J 1325 D) D)) D)) D)) (E (J 53 (P D D)) D)) D) (E (J 61 D) D)) D) D) (E (J 93 D) D)) (E (J 115 D) D)) D) D)) (E (J 23 D) D))) (E (P D (E (J 23 D) D)) D)))) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk90 : (State.search 7 8 15 5).Closed :=
  checkCertificate_sound cert_chunk90 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk91 : Certificate := (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P D (E (P D (E (J 65 D) D)) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) (E (P (P (P (P D (E (J 69 D) D)) D) D) (E (J 77 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P D (E (J 75 D) D)) D) (E (J 79 D) D)) D) D) (E (J 89 D) D)) (E (J 93 D) D)) D) D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P (P D (E D D)) D) (E (J 75 D) D)) D) D) D)) (E (P (P (P (P (P (P D (E (J 75 D) D)) D) (E (J 79 D) D)) D) D) (E (J 89 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 83 D) D)) (E (J 87 D) D)) D) (E (J 93 D) D)) D) D) (E (J 109 D) D)) (E (J 115 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 89 D) D)) D) (E (J 95 D) D)) D) D) (E (J 105 D) D)) (E (J 109 D) D)) D) (E (J 121 D) D)) D) D) (E (J 145 D) D)) (E (J 159 D) D)) D) D) (E (J 227 D) D)) D) D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P (P D (E (J 75 D) D)) (E (J 77 D) D)) D) (E (J 83 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P D D) (E (J 79 D) D)) (E (J 81 D) D)) D) (E (J 87 D) D)) D) D) (E (J 99 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 85 D) D)) D) D) (E (J 93 D) D)) (E (J 95 D) D)) D) (E (J 105 D) D)) D) D) (E (J 123 D) D)) (E (J 133 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 91 D) D)) D) D) (E (J 99 D) D)) D) (E (J 105 D) D)) D) D) (E (J 119 D) D)) (E (J 125 D) D)) D) (E (J 139 D) D)) D) D) (E (J 175 D) D)) (E (J 193 D) D)) D) D) (E (J 303 D) D)) D) D) D)) D) (E (J 49 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 101 D) D)) D) D) D) (E (J 113 D) D)) D) D) (E (J 123 D) D)) D) (E (J 133 D) D)) D) D) (E (J 155 D) D)) (E (J 165 D) D)) D) (E (J 191 D) D)) D) D) (E (J 263 D) D)) (E (J 307 D) D)) D) D) (E (J 735 D) D)) D)) D)) D)) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk91 : (State.search 77 96 39 4).Closed :=
  checkCertificate_sound cert_chunk91 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk92 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (P (P (P (P D D) D) (E (J 91 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P D D) (E (J 93 D) D)) D) D) (E (J 101 D) D)) D) (E (J 109 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P D D) (E (J 97 D) D)) D) D) (E (J 105 D) D)) D) (E (J 113 D) D)) D) D) (E (J 127 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 105 D) D)) D) D) (E (J 115 D) D)) D) (E (J 125 D) D)) D) D) (E (J 143 D) D)) (E (J 151 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 105 D) D)) (E (J 107 D) D)) D) (E (J 113 D) D)) D) D) D) (E (J 125 D) D)) D) D) (E (J 139 D) D)) D) (E (J 153 D) D)) D) D) (E (J 181 D) D)) (E (J 193 D) D)) D) (E (J 231 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 111 D) D)) (E (J 115 D) D)) D) (E (J 119 D) D)) D) D) D) (E (J 135 D) D)) D) D) (E (J 151 D) D)) D) (E (J 167 D) D)) D) D) (E (J 201 D) D)) (E (J 217 D) D)) D) (E (J 265 D) D)) D) D) (E (J 429 D) D)) D)) D) D) (E (J 59 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 127 D) D)) D) (E (J 131 D) D)) (E (J 135 D) D)) D) (E (J 141 D) D)) (E (J 145 D) D)) D) (E (J 155 D) D)) D) D) D) (E (J 181 D) D)) D) D) (E (J 211 D) D)) D) (E (J 243 D) D)) D) D) (E (J 323 D) D)) (E (J 369 D) D)) D) (E (J 531 D) D)) D) D) (E (J 2283 D) D))) D)) D) D) (E (J 69 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 149 D) D)) D) (E (J 153 D) D)) D) D) D) D) D) D) (E (J 181 D) D)) D) (E (J 191 D) D)) (E (J 199 D) D)) D) (E (J 213 D) D)) (E (J 223 D) D)) D) (E (J 245 D) D)) D) D) D) (E (J 315 D) D)) D) D) (E (J 423 D) D)) D) (E (J 569 D) D)) D) D) (E (J 1367 D) D)) (E (J 2849 D) D))) D)) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk92 : (State.search 2387 3072 45 3).Closed :=
  checkCertificate_sound cert_chunk92 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk93 : Certificate := (P (P (P (S (State.search 77 96 39 4) chunk91) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P (P D D) (E (J 77 D) D)) D)) D) (E (P (P (P (P (P D D) D) (E (J 83 D) D)) (E (J 85 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P D D) (E (J 85 D) D)) D) D) (E (J 93 D) D)) (E (J 97 D) D)) D) (E (J 105 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 85 D) D)) D) (E (J 89 D) D)) D) D) (E (J 99 D) D)) (E (J 103 D) D)) D) (E (J 113 D) D)) D) D) (E (J 135 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 93 D) D)) D) D) (E (J 101 D) D)) D) (E (J 109 D) D)) D) D) (E (J 121 D) D)) (E (J 127 D) D)) D) (E (J 143 D) D)) D) D) (E (J 181 D) D)) (E (J 201 D) D)) D) D) D)) D) D) (E (J 51 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 105 D) D)) D) (E (J 109 D) D)) D) D) D) (E (J 121 D) D)) D) D) (E (J 133 D) D)) D) (E (J 145 D) D)) D) D) (E (J 171 D) D)) (E (J 183 D) D)) D) (E (J 217 D) D)) D) D) (E (J 317 D) D)) (E (J 383 D) D)) D) D) (E (J 1377 D) D))) D)) D) (E (J 55 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 115 D) D)) D) (E (J 119 D) D)) (E (J 121 D) D)) D) (E (J 127 D) D)) (E (J 131 D) D)) D) (E (J 137 D) D)) D) D) D) (E (J 159 D) D)) D) D) (E (J 181 D) D)) D) (E (J 203 D) D)) D) D) (E (J 257 D) D)) (E (J 285 D) D)) D) (E (J 375 D) D)) D) D) (E (J 819 D) D)) (E (J 1483 D) D)) D)) D)) (E (J 59 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 131 D) D)) D) (E (J 137 D) D)) (E (J 141 D) D)) D) (E (J 149 D) D)) (E (J 153 D) D)) D) (E (J 163 D) D)) D) D) D) (E (J 191 D) D)) D) D) (E (J 227 D) D)) D) (E (J 263 D) D)) D) D) (E (J 361 D) D)) (E (J 419 D) D)) D) (E (J 641 D) D)) D) D) (E (J 8851 D) D))) D)) D) D)) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk93 : (State.search 77 96 33 4).Closed :=
  checkCertificate_sound cert_chunk93 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk94 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P (P D D) D) (E (J 99 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P D D) D) D) (E (J 105 D) D)) D) D) (E (J 115 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 107 D) D)) D) D) D) (E (J 117 D) D)) D) D) (E (J 131 D) D)) D) (E (J 141 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) (E (J 105 D) D)) D) (E (J 111 D) D)) D) D) D) (E (J 123 D) D)) D) D) (E (J 137 D) D)) D) (E (J 149 D) D)) D) D) (E (J 177 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 109 D) D)) D) (E (J 113 D) D)) (E (J 117 D) D)) D) (E (J 121 D) D)) D) D) D) (E (J 137 D) D)) D) D) (E (J 155 D) D)) D) (E (J 171 D) D)) D) D) (E (J 207 D) D)) (E (J 225 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 121 D) D)) D) (E (J 127 D) D)) (E (J 129 D) D)) D) (E (J 137 D) D)) (E (J 139 D) D)) D) (E (J 149 D) D)) D) D) D) (E (J 171 D) D)) D) D) (E (J 199 D) D)) D) (E (J 227 D) D)) D) D) (E (J 297 D) D)) (E (J 333 D) D)) D) (E (J 463 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 131 D) D)) D) (E (J 137 D) D)) (E (J 139 D) D)) D) (E (J 147 D) D)) (E (J 151 D) D)) D) (E (J 161 D) D)) D) D) D) (E (J 189 D) D)) D) D) (E (J 223 D) D)) D) (E (J 259 D) D)) D) D) (E (J 353 D) D)) (E (J 409 D) D)) D) (E (J 619 D) D)) D) D) (E (J 5877 D) D)) D)) D) D) (E (J 67 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 143 D) D)) D) (E (J 149 D) D)) D) D) D) D) D) D) (E (J 173 D) D)) D) (E (J 185 D) D)) (E (J 191 D) D)) D) (E (J 205 D) D)) (E (J 213 D) D)) D) (E (J 233 D) D)) D) D) D) (E (J 297 D) D)) D) D) (E (J 389 D) D)) D) (E (J 507 D) D)) D) D) (E (J 1063 D) D)) (E (J 1787 D) D)) D)) D)) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk94 : (State.search 2233 2880 49 3).Closed :=
  checkCertificate_sound cert_chunk94 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk95 : Certificate := (J 39 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P (P D (E (J 155 D) D)) D) (E (J 163 D) D)) D)) D) (E (P (P (P (P (P D (E (J 163 D) D)) D) (E (J 173 D) D)) (E (J 177 D) D)) D) D)) (E (P (P (P (P (P (P (P D D) (E (J 169 D) D)) D) (E (J 179 D) D)) (E (J 183 D) D)) D) (E (J 197 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 181 D) D)) D) (E (J 193 D) D)) (E (J 199 D) D)) D) (E (J 215 D) D)) (E (J 223 D) D)) D) D)) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 217 D) D)) D) (E (J 233 D) D)) (E (J 243 D) D)) D) (E (J 267 D) D)) (E (J 281 D) D)) D) (E (J 317 D) D)) D) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 263 D) D)) D) (E (J 287 D) D)) (E (J 303 D) D)) D) (E (J 339 D) D)) (E (J 363 D) D)) D) (E (J 425 D) D)) D) D) D) (E (J 699 D) D)) D) D) D)) D) (E (J 81 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) D) (E (J 313 D) D)) D) (E (J 349 D) D)) (E (J 371 D) D)) D) (E (J 427 D) D)) (E (J 465 D) D)) D) (E (J 573 D) D)) D) D) D) (E (J 1207 D) D)) D) D) (E (J 40461 D) D))) D)) D) D) (E (J 89 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 319 D) D)) D) D) D) D) D) D) (E (J 461 D) D)) D) (E (J 543 D) D)) (E (J 597 D) D)) D) (E (J 761 D) D)) (E (J 891 D) D)) D) (E (J 1393 D) D)) D) D) D)) D)) (E (J 93 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 363 D) D)) D) D) D) D) D) D) (E (J 561 D) D)) D) (E (J 683 D) D)) (E (J 775 D) D)) D) (E (J 1073 D) D)) (E (J 1349 D) D)) D) (E (J 2967 D) D)) D)) D)) D) (E (J 101 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 463 D) D)) D) (E (J 519 D) D)) D) D) D) D) D) D) (E (J 1047 D) D)) D) (E (J 1581 D) D)) (E (J 2163 D) D)) D) (E (J 9737 D) D))) D)) D) D) (E (J 119 (P (P (P (P (P (P (P (P (P D (E (J 955 D) D)) D) D) (E (J 1399 D) D)) D) (E (J 2101 D) D)) D) D) D)) D)) (E (J 127 (P (P (P (P (P D (E (J 2001 D) D)) D) D) (E (J 5953 D) D)) D)) D)) D) D) (E (J 169 D) D)) D) D) (E (J 283 D) D)) D) (E (J 627 D) D)) (E (J 2073 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk95 : (State.search 1771 2304 25 3).Closed :=
  checkCertificate_sound cert_chunk95 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk96 : Certificate := (P (P (P (P (P (P (S (State.search 77 96 33 4) chunk93) (E (P (P (P (P (P (P (S (State.search 2387 3072 45 3) chunk92) (E (J 79 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 191 D) D)) (E (J 195 D) D)) D) D) (E (J 207 D) D)) D) (E (J 219 D) D)) D) D) D) D) D) D) (E (J 279 D) D)) D) (E (J 305 D) D)) (E (J 323 D) D)) D) (E (J 365 D) D)) (E (J 391 D) D)) D) (E (J 465 D) D)) D) D) D) (E (J 813 D) D)) D) D) (E (J 2353 D) D)) D)) D)) (E (J 87 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 241 D) D)) (E (J 249 D) D)) D) D) (E (J 271 D) D)) D) (E (J 289 D) D)) D) D) D) D) D) D) (E (J 403 D) D)) D) (E (J 463 D) D)) (E (J 501 D) D)) D) (E (J 613 D) D)) (E (J 693 D) D)) D) (E (J 965 D) D)) D) D) D) (E (J 8351 D) D))) D)) D) (E (J 113 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 643 D) D)) (E (J 689 D) D)) D) D) (E (J 895 D) D)) D) (E (J 1137 D) D)) D) D) D) D) D) D)) (E (J 123 D) D))) D) D) (E (P (P (P (P (P D (E (J 95 D) D)) D) (E (J 129 D) D)) D) D) D))) (E (P (P (P (P (P (P (P (P (P (S (State.search 2233 2880 49 3) chunk94) (E (J 81 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 203 D) D)) D) D) (E (J 217 D) D)) D) (E (J 229 D) D)) D) D) D) D) D) D) (E (J 295 D) D)) D) (E (J 327 D) D)) (E (J 347 D) D)) D) (E (J 395 D) D)) (E (J 429 D) D)) D) (E (J 519 D) D)) D) D) D) (E (J 989 D) D)) D) D) (E (J 4803 D) D))) D)) D) (E (J 97 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 325 D) D)) (E (J 335 D) D)) D) D) (E (J 377 D) D)) D) (E (J 415 D) D)) D) D) D) D) D) D) (E (J 695 D) D)) D) (E (J 895 D) D)) (E (J 1057 D) D)) D) (E (J 1705 D) D)) (E (J 2525 D) D)) D)) D)) (E (J 107 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 507 D) D)) (E (J 535 D) D)) D) D) (E (J 651 D) D)) D) (E (J 771 D) D)) D) D) D) D) D) D) (E (J 3033 D) D)) D) (E (J 129595 D) D))) D)) D) (E (J 151 D) (E (J 169 D) D))) D) D) (E (J 671 D) (E (J 2075 D) D))) (E (P (P (P (P (P (P (P D (E (J 109 D) D)) (E (J 123 D) D)) D) (E (J 183 D) D)) D) D) (E (J 2937 D) D)) D))) D) D) (E (S (State.search 1771 2304 25 3) chunk95) (E (J 43 (P (P (P D D) (E (J 581 D) D)) D)) D))) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk96 : (State.search 77 96 21 4).Closed :=
  checkCertificate_sound cert_chunk96 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk97 : Certificate := (E (J 13 (P (P (P (S (State.search 77 96 21 4) chunk96) (E (J 61 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 141 D) D)) D) (E (J 147 D) D)) (E (J 151 D) D)) D) (E (J 161 D) D)) (E (J 165 D) D)) D) (E (J 177 D) D)) D) D) D) (E (J 213 D) D)) D) D) (E (J 257 D) D)) D) (E (J 305 D) D)) D) D) (E (J 445 D) D)) (E (J 537 D) D)) D) (E (J 969 D) D)) D) D)) (E (J 75 D) (E (J 75 D) D)))) (E (J 99 (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 853 D) D)) D) (E (J 1177 D) D)) (E (J 1473 D) D)) D) (E (J 3133 D) D)) (E (J 7775 D) D))) (E (J 147 D) (E (J 151 D) D)))) D)) (E (J 15 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) (E (P (P (P D D) (E (J 63 D) D)) D) D)) (E (P (P (P (P (P D D) D) (E (J 67 D) D)) D) (E (J 79 D) D)) D)) D) (E (P (P (P (P (P (P (P D D) D) (E (J 83 D) D)) D) (E (J 99 D) D)) (E (J 111 D) D)) D) D)) D) D) (E (J 35 (P (P (P (P (P (P (P (P (P (P D D) (E (J 107 D) D)) D) D) (E (J 145 D) D)) D) (E (J 205 D) D)) (E (J 265 D) D)) D) (E (J 849 D) D))) D)) (E (J 37 (P (P (P (P (P (P (P (P (P D D) (E (J 141 D) D)) D) D) (E (J 215 D) D)) D) (E (J 369 D) D)) (E (J 627 D) D)) D)) D)) D) D) (E (J 57 (P D (E (J 4435 D) D))) (E (J 65 D) D))) D) (E (J 119 D) (E (J 175 D) D))) (E (J 409 D) D))) (E (J 15 (P (P (P (P (P (P D D) D) (E (J 59 D) D)) D) (E (J 129 D) D)) (E (J 569 D) D))) (E (J 15 D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk97 : (State.power 7 8 11 1 4).Closed :=
  checkCertificate_sound cert_chunk97 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk98 : Certificate := (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P (P D (E (P D D) D)) D) (E (P (P (P (P D D) D) (E (J 59 D) D)) D) D)) D)) D) (E (P (P (P (P (P (P D D) (E (P (P D D) D) D)) D) (E (P (P (P (P (P (P D D) (E (J 59 D) D)) D) D) (E (J 69 D) D)) D) D)) (E (P (P (P (P (P (P (P (P D D) D) (E (J 63 D) D)) D) D) (E (J 75 D) D)) D) (E (J 87 D) D)) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P D D) D) (E (J 73 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P D (E (J 73 D) D)) D) D) (E (J 85 D) D)) D) D) (E (J 107 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P D (E (J 77 D) D)) (E (J 79 D) D)) D) D) (E (J 93 D) D)) D) D) (E (J 121 D) D)) D) (E (J 157 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 95 D) D)) (E (J 101 D) D)) D) D) (E (J 123 D) D)) D) D) (E (J 175 D) D)) D) (E (J 267 D) D)) (E (J 377 D) D)) D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (P (P D D) D) D)) D) D) (E (P (P (P (P (P (P D (E (J 75 D) D)) D) D) (E (J 87 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P D (E (J 83 D) D)) (E (J 87 D) D)) D) D) (E (J 103 D) D)) D) D) (E (J 139 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P D (E (J 91 D) D)) (E (J 97 D) D)) D) D) (E (J 117 D) D)) D) D) (E (J 163 D) D)) D) (E (J 239 D) D)) D)) D) (E (J 39 (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 119 D) D)) (E (J 129 D) D)) D) D) (E (J 169 D) D)) D) D) (E (J 283 D) D)) D) (E (J 625 D) D)) (E (J 2039 D) D))) D)) D) D) (E (J 49 (P (P (P (P (P (P (P (P (P D (E (J 213 D) D)) D) D) (E (J 307 D) D)) (E (J 369 D) D)) D) D) (E (J 1225 D) D)) D)) D)) D)) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk98 : (State.search 931 1140 25 4).Closed :=
  checkCertificate_sound cert_chunk98 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk99 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) (E (P (P (P D D) (E (P (P (P D (E (J 59 D) D)) D) D) D)) D) D)) (E (P (P (P (P (P D D) D) (E (P (P (P D (E (J 65 D) D)) D) D) D)) D) (E (P (P (P (P (P (P D D) (E (J 73 D) D)) D) D) (E (J 89 D) D)) D) D)) D)) D) (E (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 77 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P D D) D) (E (J 91 D) D)) D) D) (E (J 117 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P D (E (J 85 D) D)) D) D) (E (J 101 D) D)) D) D) (E (J 133 D) D)) D) (E (J 181 D) D)) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) D) D) (E (P (P (P (P (P (P D (E (J 103 D) D)) D) D) (E (J 127 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P D (E (J 121 D) D)) (E (J 129 D) D)) D) D) (E (J 171 D) D)) D) D) (E (J 285 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 139 D) D)) (E (J 151 D) D)) D) D) (E (J 209 D) D)) D) D) (E (J 417 D) D)) D) (E (J 2189 D) D)) D)) D) (E (J 47 (P (P (P (P (P (P (P (P (P D D) D) (E (J 217 D) D)) (E (J 245 D) D)) D) D) (E (J 457 D) D)) D) D)) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E (J 101 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P D (E (J 123 D) D)) (E (J 133 D) D)) D) D) (E (J 177 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P D D) (E (J 163 D) D)) (E (J 179 D) D)) D) D) (E (J 269 D) D)) D) D) (E (J 741 D) D)) D) D)) (E (J 45 (P (P (P (P (P (P (P (P (P D D) (E (J 199 D) D)) (E (J 223 D) D)) D) D) (E (J 383 D) D)) D) D) (E (J 4163 D) D))) D)) D) (E (J 51 (P (P (P (P (P (P (P (P D (E (J 255 D) D)) D) D) (E (J 405 D) D)) (E (J 521 D) D)) D) D) (E (J 32511 D) D))) D)) D) D) (E (J 71 D) D)) D)) D) D) (E (J 25 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D (E (J 273 D) D)) D)) D) D) (E (P (P (P (P (P D D) (E (J 561 D) D)) (E (J 809 D) D)) D) D) D)) D) D) (E (J 63 (P D D)) D)) D) (E (J 71 D) D)) (E (J 77 D) D)) D) (E (J 97 D) D)) D) D) (E (J 199 D) D)) (E (J 351 D) D)) D)) (E (J 27 D) D))) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk99 : (State.search 833 1026 21 4).Closed :=
  checkCertificate_sound cert_chunk99 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk100 : Certificate := (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) (E (P (P (P D D) D) (E (P (P (P (P D D) (E (P (P (P D (E (J 47 D) D)) (E (J 49 D) D)) D) D)) D) D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E D D)) (E (P (P D D) (E (J 49 D) D)) D)) D) D)) D) D) (E (P (P (P (P (P (P (P D D) (E (P (P (P D D) (E (J 55 D) D)) D) D)) (E (P (P (P (P (P D D) D) (E (J 59 D) D)) D) (E (J 65 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P D D) (E (J 59 D) D)) D) D) (E (J 69 D) D)) D) (E (J 79 D) D)) (E (J 87 D) D)) D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) (E (P (P (P (P (P D (E (J 55 D) D)) D) D) (E (J 63 D) D)) D) D)) (E (P (P (P (P (P (P (P D D) (E (J 57 D) D)) D) D) (E (J 67 D) D)) D) (E (J 77 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P D (E (J 61 D) D)) D) D) (E (J 67 D) D)) D) D) (E (J 81 D) D)) D) (E (J 97 D) D)) (E (J 107 D) D)) D) D)) D) D) (E (J 33 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 83 D) D)) (E (J 87 D) D)) D) D) (E (J 105 D) D)) D) D) (E (J 139 D) D)) D) (E (J 189 D) D)) (E (J 241 D) D)) D) (E (J 635 D) D)) D)) D)) D)) D) D) D)) D) (E (P (P (S (State.search 931 1140 25 4) chunk98) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D (E (J 131 D) D)) (E (J 141 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P D D) (E (J 189 D) D)) (E (J 211 D) D)) D) D) (E (J 351 D) D)) D) D) D)) D) (E (J 49 (P (P (P (P (P (P (P (P D D) D) (E (J 299 D) D)) (E (J 357 D) D)) D) D) (E (J 1091 D) D)) D)) D)) (E (J 53 (P (P (P (P (P (P (P D (E (J 271 D) D)) D) D) (E (J 445 D) D)) (E (J 589 D) D)) D) D)) D)) D) (E (J 61 (P (P (P (P D D) (E (J 897 D) D)) D) D)) D)) D) D) (E (J 91 D) D)) (E (J 113 D) D)) D) D) (E (P D D) D))) D) (E (P (P D (E (P D D) D)) D) D))) (E (P (S (State.search 833 1026 21 4) chunk99) (E (J 35 (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 83 D) D)) (E (J 87 D) D)) D) D) (E (J 105 D) D)) D) D) (E (J 143 D) D)) D) (E (J 199 D) D)) (E (J 255 D) D)) D) (E (J 749 D) D))) (E (J 37 D) D))) (E (P (P (P (P D D) (E (J 29 D) D)) D) (E (J 39 D) D)) D))) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk100 : (State.search 49 57 15 5).Closed :=
  checkCertificate_sound cert_chunk100 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk101 : Certificate := (P (P (P (S (State.search 49 57 15 5) chunk100) (E (J 15 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E (P D D) D)) D) D) D)) D) (E (P (P (P (P (P D (E (P D D) D)) D) D) (E (J 53 (P (P (P D (E (J 669 D) D)) D) D)) D)) D) D)) (E (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) D) D) (E (J 57 (P D (E (J 2597 D) D))) D)) D) (E (J 65 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P D D) (E (J 57 (P D (E (J 5693 D) D))) D)) D) D) (E (J 67 D) D)) D) (E (J 77 D) D)) (E (J 85 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 71 D) D)) D) D) (E (J 83 D) D)) D) D) (E (J 103 D) D)) D) (E (J 129 D) D)) (E (J 153 D) D)) D) (E (J 253 D) D)) D) D) D)) (E (J 33 (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 85 D) D)) D) D) (E (J 101 D) D)) D) D) (E (J 133 D) D)) D) (E (J 181 D) D)) (E (J 229 D) D)) D) (E (J 563 D) D)) D)) D)) D) D) (E (J 49 (P (P (P (P (P (P (P D D) (E (J 283 D) D)) (E (J 335 D) D)) D) D) (E (J 915 D) D)) D)) (E (J 55 D) D))) D) (E (J 89 D) (E (J 117 D) D))) (E (J 191 D) (E (J 519 D) D)))) (E (J 17 (P (P (P (P (P D D) D) (E (J 69 D) D)) D) (E (J 179 D) D))) (E (J 17 D) D)))) (E (J 19 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 101 D) D)) D) D) D)) D) (E (P (P (P (P (P (P D D) (E (J 127 D) D)) D) D) (E (J 183 D) D)) D) D)) (E (P (P (P (P (P (P (P (P D D) D) (E (J 149 D) D)) D) D) (E (J 231 D) D)) D) (E (J 423 D) D)) D)) D) (E (J 43 (P (P (P (P (P (P (P (P D (E (J 167 D) D)) D) D) (E (J 243 D) D)) D) D) (E (J 581 D) D)) D)) D)) D) D) (E (J 55 (P (P (P D (E (J 697 D) D)) (E (J 1129 D) D)) D)) D)) (E (J 63 D) D)) D) D) (E (J 143 D) (E (J 195 D) D))) D)) (E (J 23 (P (P (P D (E (J 123 D) D)) D) D)) (E (J 23 D) D)))) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk101 : (State.search 49 57 9 5).Closed :=
  checkCertificate_sound cert_chunk101 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk102 : Certificate := (E (P (P (P (S (State.search 7 8 15 5) chunk90) (E (P (P (P (P (P (S (State.search 91 112 25 4) chunk85) (E (J 25 (P (P (P (P (P (P (P (P (S (State.search 2093 2688 43 3) chunk84) (E (J 73 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 161 D) D)) (E (J 163 D) D)) D) D) (E (J 173 D) D)) D) (E (J 179 D) D)) D) D) D) D) D) D) (E (J 219 D) D)) D) (E (J 235 D) D)) (E (J 245 D) D)) D) (E (J 269 D) D)) (E (J 283 D) D)) D) (E (J 319 D) D)) D) D) D) (E (J 451 D) D)) D) D) (E (J 709 D) D)) D) (E (J 1239 D) D)) D) D)) D)) D) (E (J 91 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 237 D) D)) (E (J 241 D) D)) D) D) D) D) (E (J 273 D) D)) (E (J 281 D) D)) D) D) (E (J 311 D) D)) D) (E (J 337 D) D)) D) D) D) D) D) D) (E (J 499 D) D)) D) (E (J 593 D) D)) (E (J 661 D) D)) D) (E (J 867 D) D)) (E (J 1039 D) D)) D) (E (J 1791 D) D)) D) D)) (E (J 97 D) D))) D) D) (E (J 173 D) (E (J 211 D) D))) (E (J 277 D) (E (J 409 D) D))) D)) (E (J 27 (P (P (P (P (P (P (P (P (P D D) (E (J 77 D) D)) (E (J 85 D) D)) D) (E (J 109 D) D)) D) D) (E (J 253 D) D)) (E (J 563 D) D))) D))) D) (S (State.power 91 112 19 1 3) chunk87)) (S (State.power 91 112 17 1 3) chunk88)) D) (S (State.power 7 8 13 2 4) chunk89))) (S (State.power 7 8 11 1 4) chunk97)) D) (E (S (State.search 49 57 9 5) chunk101) (E (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E (P D (E (J 37 D) D)) D)) D) D) D)) D) (E (P (P (P (P (P D (E (P D (E (J 57 D) D)) D)) D) D) (E (P (P (P (P (P D D) (E (J 119 D) D)) (E (J 159 D) D)) D) D) D)) D) D)) (E (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (J 89 D) D)) D)) D) D) (E (J 27 (P (P (P (P D D) D) (E (J 401 D) D)) (E (J 3043 D) D))) D)) D) (E (J 37 D) D)) D)) D) (E (J 15 (P (P (P (P (P (P (P (P D (E (J 35 D) D)) (E (J 37 D) D)) D) D) (E (J 57 D) D)) D) (E (J 115 D) D)) (E (J 371 D) D))) (E (J 17 D) D))) (E (J 19 (P (P (P (P (P (P (P D D) (E (J 65 D) D)) (E (J 75 D) D)) D) D) (E (J 227 D) D)) D)) (E (J 23 D) D))) D) (E (P (P (P (P (P D (E (P D (E (J 39 D) D)) D)) D) (E (J 15 (P (P (P D D) (E (J 121 D) D)) (E (J 429 D) D))) D)) (E (J 19 (P D D)) D)) D) (E (P (P D (E (J 19 D) D)) D) D)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk102 : (State.power 1 1 7 1 5).Closed :=
  checkCertificate_sound cert_chunk102 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk103 : Certificate := (E (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (P (P D D) D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D (E (J 63 D) D)) (E (J 65 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (J 75 D) D)) (E (J 77 D) D)) D) D) (E (J 91 D) D)) D) D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (P (P (P (P (P D D) (E (J 69 D) D)) (E (J 71 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 73 D) D)) D) D) (E (J 81 D) D)) (E (J 85 D) D)) D) D) (E (J 101 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 77 D) D)) (E (J 79 D) D)) D) (E (J 85 D) D)) D) D) (E (J 97 D) D)) (E (J 103 D) D)) D) D) (E (J 127 D) D)) D) D) (E (J 183 D) D)) D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P (P D D) D) (E (J 71 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P D D) (E (J 73 D) D)) D) D) (E (J 83 D) D)) (E (J 87 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 81 D) D)) (E (J 83 D) D)) D) (E (J 89 D) D)) D) D) (E (J 103 D) D)) (E (J 109 D) D)) D) D) (E (J 139 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 87 D) D)) D) D) (E (J 97 D) D)) (E (J 99 D) D)) D) (E (J 109 D) D)) D) D) (E (J 129 D) D)) (E (J 139 D) D)) D) D) (E (J 189 D) D)) D) D) (E (J 345 D) D)) D) D)) (E (J 43 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 91 D) D)) D) (E (J 97 D) D)) D) D) (E (J 107 D) D)) (E (J 113 D) D)) D) (E (J 125 D) D)) D) D) (E (J 151 D) D)) (E (J 165 D) D)) D) D) (E (J 241 D) D)) D) D) (E (J 557 D) D)) D)) D)) D) D)) D) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk103 : (State.power 5 6 31 1 4).Closed :=
  checkCertificate_sound cert_chunk103 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk104 : Certificate := (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 73 D) D)) D) D) D)) (E (P (P (P (P (P D D) (E (J 75 D) D)) D) D) (E (J 85 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 79 D) D)) (E (J 83 D) D)) D) (E (J 89 D) D)) D) D) (E (J 101 D) D)) (E (J 107 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 85 D) D)) D) (E (J 89 D) D)) D) D) (E (J 99 D) D)) (E (J 103 D) D)) D) (E (J 111 D) D)) D) D) (E (J 133 D) D)) (E (J 143 D) D)) D) D) (E (J 197 D) D)) D) D) D)) D) (E (J 45 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 93 D) D)) D) D) (E (J 101 D) D)) D) (E (J 107 D) D)) D) D) (E (J 121 D) D)) (E (J 127 D) D)) D) (E (J 143 D) D)) D) D) (E (J 179 D) D)) (E (J 199 D) D)) D) D) (E (J 321 D) D)) D) D) (E (J 1337 D) D))) D)) (E (J 47 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 105 D) D)) D) D) (E (J 115 D) D)) D) (E (J 123 D) D)) D) D) (E (J 141 D) D)) (E (J 149 D) D)) D) (E (J 169 D) D)) D) D) (E (J 225 D) D)) (E (J 257 D) D)) D) D) (E (J 499 D) D)) D) D)) D)) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk104 : (State.power 145 180 37 1 3).Closed :=
  checkCertificate_sound cert_chunk104 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk105 : Certificate := (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P (P D D) D) (E (J 83 D) D)) D)) D) (E (P (P (P (P (P (P D (E (J 81 D) D)) D) D) (E (J 89 D) D)) (E (J 91 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D (E (J 87 D) D)) D) (E (J 91 D) D)) D) D) (E (J 101 D) D)) (E (J 105 D) D)) D) (E (J 115 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 91 D) D)) D) (E (J 97 D) D)) D) D) (E (J 107 D) D)) (E (J 111 D) D)) D) (E (J 123 D) D)) D) D) (E (J 151 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 101 D) D)) D) D) (E (J 111 D) D)) D) (E (J 117 D) D)) D) D) (E (J 135 D) D)) (E (J 141 D) D)) D) (E (J 161 D) D)) D) D) (E (J 209 D) D)) (E (J 237 D) D)) D) D) D)) D) D) (E (J 53 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 111 D) D)) (E (J 113 D) D)) D) (E (J 119 D) D)) D) D) D) (E (J 133 D) D)) D) D) (E (J 149 D) D)) D) (E (J 165 D) D)) D) D) (E (J 197 D) D)) (E (J 213 D) D)) D) (E (J 259 D) D)) D) D) (E (J 417 D) D)) (E (J 541 D) D)) D) D)) D)) D) (E (J 59 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 131 D) D)) (E (J 135 D) D)) D) (E (J 141 D) D)) (E (J 145 D) D)) D) (E (J 155 D) D)) D) D) D) (E (J 179 D) D)) D) D) (E (J 211 D) D)) D) (E (J 241 D) D)) D) D) (E (J 321 D) D)) (E (J 365 D) D)) D) (E (J 525 D) D)) D) D) (E (J 2173 D) D))) D)) (E (J 63 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 147 D) D)) D) (E (J 153 D) D)) (E (J 157 D) D)) D) (E (J 167 D) D)) (E (J 173 D) D)) D) (E (J 187 D) D)) D) D) D) (E (J 225 D) D)) D) D) (E (J 275 D) D)) D) (E (J 329 D) D)) D) D) (E (J 497 D) D)) (E (J 615 D) D)) D) (E (J 1253 D) D)) D)) D)) D) (E (J 75 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 235 D) D)) D) (E (J 255 D) D)) (E (J 267 D) D)) D) (E (J 295 D) D)) (E (J 313 D) D)) D) (E (J 359 D) D)) D) D) D) (E (J 535 D) D)) D) D) (E (J 937 D) D)) D) (E (J 2159 D) D)) D)) D)) D) D) (E (P (P D D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk105 : (State.power 145 180 31 1 3).Closed :=
  checkCertificate_sound cert_chunk105 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk106 : Certificate := (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (P (P D D) D) D)) D)) D) D) (E (P (P (P (P (P (P D D) D) (E (P (P (P (P (P D (E D D)) D) (E (J 77 D) D)) D) D) D)) (E (P (P (P (P (P (P D (E (J 75 D) D)) D) (E (J 79 D) D)) D) D) (E (J 91 D) D)) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E (J 75 D) D)) (E (J 77 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P D D) D) (E (J 83 D) D)) (E (J 87 D) D)) D) (E (J 93 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P D (E (J 81 D) D)) D) D) (E (J 87 D) D)) (E (J 91 D) D)) D) (E (J 99 D) D)) D) D) (E (J 115 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 89 D) D)) D) (E (J 95 D) D)) D) D) (E (J 105 D) D)) (E (J 109 D) D)) D) (E (J 121 D) D)) D) D) (E (J 147 D) D)) (E (J 159 D) D)) D) D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (J 81 D) D)) D)) D) (E (P (P (P (P (P (P D (E (J 81 D) D)) D) D) (E (J 87 D) D)) (E (J 91 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D (E (J 85 D) D)) D) (E (J 91 D) D)) D) D) (E (J 101 D) D)) (E (J 105 D) D)) D) (E (J 113 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 91 D) D)) D) (E (J 95 D) D)) D) D) (E (J 105 D) D)) (E (J 111 D) D)) D) (E (J 121 D) D)) D) D) (E (J 147 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 101 D) D)) D) D) (E (J 109 D) D)) D) (E (J 117 D) D)) D) D) (E (J 133 D) D)) (E (J 139 D) D)) D) (E (J 159 D) D)) D) D) (E (J 205 D) D)) (E (J 231 D) D)) D) D) D)) D) D) (E (J 51 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 109 D) D)) (E (J 111 D) D)) D) (E (J 117 D) D)) D) D) D) (E (J 131 D) D)) D) D) (E (J 147 D) D)) D) (E (J 161 D) D)) D) D) (E (J 193 D) D)) (E (J 209 D) D)) D) (E (J 253 D) D)) D) D) (E (J 399 D) D)) (E (J 513 D) D)) D) D) (E (J 15187 D) D))) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk106 : (State.search 115 144 43 4).Closed :=
  checkCertificate_sound cert_chunk106 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk107 : Certificate := (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D (E (J 85 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P D D) D) (E (J 95 D) D)) D) (E (J 101 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P D (E (J 91 D) D)) D) D) (E (J 97 D) D)) D) (E (J 105 D) D)) D) D) (E (J 117 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 99 D) D)) D) D) (E (J 107 D) D)) D) (E (J 113 D) D)) D) D) (E (J 129 D) D)) (E (J 135 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 103 D) D)) D) D) D) (E (J 115 D) D)) D) D) (E (J 127 D) D)) D) (E (J 137 D) D)) D) D) (E (J 159 D) D)) (E (J 169 D) D)) D) (E (J 197 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) (E (J 105 D) D)) D) (E (J 109 D) D)) D) D) D) (E (J 123 D) D)) D) D) (E (J 135 D) D)) D) (E (J 147 D) D)) D) D) (E (J 175 D) D)) (E (J 187 D) D)) D) (E (J 221 D) D)) D) D) (E (J 325 D) D)) D)) D) D) (E (J 55 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 123 D) D)) D) (E (J 129 D) D)) (E (J 131 D) D)) D) (E (J 139 D) D)) D) D) D) (E (J 159 D) D)) D) D) (E (J 183 D) D)) D) (E (J 205 D) D)) D) D) (E (J 261 D) D)) (E (J 289 D) D)) D) (E (J 381 D) D)) D) D) (E (J 847 D) D)) (E (J 1579 D) D)) D)) D)) D) D) (E (J 65 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 167 D) D)) (E (J 173 D) D)) D) (E (J 185 D) D)) (E (J 191 D) D)) D) (E (J 207 D) D)) D) D) D) (E (J 255 D) D)) D) D) (E (J 321 D) D)) D) (E (J 399 D) D)) D) D) (E (J 679 D) D)) (E (J 915 D) D)) D) (E (J 3785 D) D))) D)) D) (E (J 75 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 231 D) D)) D) (E (J 249 D) D)) (E (J 259 D) D)) D) (E (J 287 D) D)) (E (J 303 D) D)) D) (E (J 345 D) D)) D) D) D) (E (J 507 D) D)) D) D) (E (J 857 D) D)) D) (E (J 1771 D) D)) D)) D)) (E (J 81 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 309 D) D)) D) (E (J 345 D) D)) (E (J 365 D) D)) D) (E (J 421 D) D)) (E (J 457 D) D)) D) (E (J 561 D) D)) D) D) D) (E (J 1159 D) D)) D) D) (E (J 16975 D) D))) D)) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk107 : (State.power 115 144 37 1 3).Closed :=
  checkCertificate_sound cert_chunk107 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk108 : Certificate := (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D D) D) D) D)) D) D) (E (P (P (P (P (P (P (P D (E (J 113 D) D)) D) D) D) (E (J 127 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P D D) (E (J 121 D) D)) D) D) D) (E (J 137 D) D)) D) D) (E (J 153 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 131 D) D)) D) (E (J 139 D) D)) D) D) D) (E (J 159 D) D)) D) D) (E (J 183 D) D)) D) (E (J 205 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 139 D) D)) D) (E (J 147 D) D)) D) D) D) (E (J 169 D) D)) D) D) (E (J 195 D) D)) D) (E (J 223 D) D)) D) D) (E (J 289 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 151 D) D)) (E (J 157 D) D)) D) (E (J 167 D) D)) D) D) D) (E (J 197 D) D)) D) D) (E (J 235 D) D)) D) (E (J 273 D) D)) D) D) (E (J 379 D) D)) (E (J 443 D) D)) D) D)) D) D) (E (J 67 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 181 D) D)) D) (E (J 195 D) D)) (E (J 201 D) D)) D) (E (J 219 D) D)) D) D) D) (E (J 275 D) D)) D) D) (E (J 355 D) D)) D) (E (J 451 D) D)) D) D) (E (J 843 D) D)) (E (J 1241 D) D)) D)) D)) (E (J 69 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 195 D) D)) (E (J 201 D) D)) D) (E (J 217 D) D)) (E (J 227 D) D)) D) (E (J 251 D) D)) D) D) D) (E (J 325 D) D)) D) D) (E (J 441 D) D)) D) (E (J 599 D) D)) D) D) (E (J 1563 D) D)) (E (J 3863 D) D))) D)) D) D) (E (J 79 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 281 D) D)) D) (E (J 309 D) D)) (E (J 327 D) D)) D) (E (J 371 D) D)) (E (J 399 D) D)) D) (E (J 475 D) D)) D) D) D) (E (J 843 D) D)) D) D) (E (J 2605 D) D)) D)) D)) D) D) (E (J 99 (P (P (P (P (P (P (P (P (P D D) D) (E (J 841 D) D)) D) (E (J 1153 D) D)) (E (J 1435 D) D)) D) (E (J 2967 D) D)) (E (J 6825 D) D))) D)) D) (E (J 123 D) D)) (E (J 143 D) D)) D) (E (J 227 D) D)) D) D) (E (P (P (P D (E (J 295 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk108 : (State.power 115 144 31 1 3).Closed :=
  checkCertificate_sound cert_chunk108 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk109 : Certificate := (E (J 33 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D (E (J 133 D) D)) D) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P D D) (E (J 149 D) D)) D) D) D) (E (J 173 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P D (E (J 155 D) D)) D) (E (J 165 D) D)) D) D) D) (E (J 193 D) D)) D) D) (E (J 229 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 177 D) D)) (E (J 183 D) D)) D) (E (J 199 D) D)) D) D) D) (E (J 243 D) D)) D) D) (E (J 301 D) D)) D) (E (J 367 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 189 D) D)) (E (J 197 D) D)) D) (E (J 215 D) D)) D) D) D) (E (J 267 D) D)) D) D) (E (J 339 D) D)) D) (E (J 427 D) D)) D) D) (E (J 765 D) D)) D)) D) (E (J 69 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 209 D) D)) D) (E (J 225 D) D)) (E (J 235 D) D)) D) (E (J 261 D) D)) D) D) D) (E (J 343 D) D)) D) D) (E (J 473 D) D)) D) (E (J 663 D) D)) D) D) (E (J 2089 D) D)) (E (J 10201 D) D))) D)) D) D) (E (J 77 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 285 D) D)) (E (J 299 D) D)) D) (E (J 335 D) D)) (E (J 359 D) D)) D) (E (J 419 D) D)) D) D) D) (E (J 681 D) D)) D) D) (E (J 1509 D) D)) D) (E (J 16653 D) D))) D)) (E (J 81 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 337 D) D)) (E (J 357 D) D)) D) (E (J 411 D) D)) (E (J 445 D) D)) D) (E (J 545 D) D)) D) D) D) (E (J 1087 D) D)) D) D) (E (J 8617 D) D))) D)) D) D) (E (J 97 (P (P (P (P (P (P (P (P (P D D) (E (J 715 D) D)) D) (E (J 929 D) D)) (E (J 1105 D) D)) D) (E (J 1833 D) D)) (E (J 2817 D) D)) D)) D)) D) D) (E (J 125 D) D)) D) (E (J 167 D) D)) (E (J 207 D) D)) D) (E (J 447 D) D)) D)) (E (J 35 (P (P D D) (E (J 923 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk109 : (State.power 115 144 29 1 3).Closed :=
  checkCertificate_sound cert_chunk109 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk110 : Certificate := (E (P (P (P (P (P (P (P (P (P (S (State.search 115 144 43 4) chunk106) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E D D)) D) D) D)) (E (P (P (P (P D (E (J 81 D) D)) D) D) (E (J 89 D) D)) D)) D) (E (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 87 D) D)) D) D) (E (J 97 D) D)) (E (J 101 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 95 D) D)) D) (E (J 101 D) D)) D) D) (E (J 113 D) D)) (E (J 117 D) D)) D) (E (J 131 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 93 D) D)) D) D) (E (J 101 D) D)) D) (E (J 107 D) D)) D) D) (E (J 121 D) D)) (E (J 125 D) D)) D) (E (J 141 D) D)) D) D) (E (J 177 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 103 D) D)) D) D) D) (E (J 113 D) D)) D) D) (E (J 123 D) D)) D) (E (J 135 D) D)) D) D) (E (J 155 D) D)) (E (J 165 D) D)) D) (E (J 191 D) D)) D) D) (E (J 267 D) D)) (E (J 311 D) D)) D) D) D)) D) D) (E (J 55 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 119 D) D)) D) (E (J 125 D) D)) (E (J 127 D) D)) D) (E (J 135 D) D)) D) D) D) (E (J 153 D) D)) D) D) (E (J 175 D) D)) D) (E (J 197 D) D)) D) D) (E (J 247 D) D)) (E (J 273 D) D)) D) (E (J 353 D) D)) D) D) (E (J 719 D) D)) (E (J 1185 D) D)) D)) D)) D) (E (J 63 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 151 D) D)) (E (J 155 D) D)) D) (E (J 165 D) D)) (E (J 171 D) D)) D) (E (J 183 D) D)) D) D) D) (E (J 219 D) D)) D) D) (E (J 267 D) D)) D) (E (J 319 D) D)) D) D) (E (J 473 D) D)) (E (J 579 D) D)) D) (E (J 1113 D) D)) D)) D)) D)) D) (S (State.power 115 144 37 1 3) chunk107)) D) D) (S (State.power 115 144 31 1 3) chunk108)) (S (State.power 115 144 29 1 3) chunk109)) D) D) (E (P (P (P (P (P (P D D) D) (E (J 33 (P (P (P D D) (E (J 387 D) D)) D)) D)) (E (J 35 (P (P (P D (E (J 333 D) D)) D) (E (J 2373 D) D))) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk110 : (State.power 5 6 23 1 4).Closed :=
  checkCertificate_sound cert_chunk110 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk111 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D (E (P D D) D)) D)) D) (E (P (P (P D (E (P (P D D) D) D)) (E (P (P (P D D) D) (E (J 85 D) D)) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 85 D) D)) D) D) D)) (E (P (P (P (P (P (P D (E D D)) D) (E (J 89 D) D)) D) D) (E (J 97 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P D D) (E (J 91 D) D)) D) (E (J 95 D) D)) D) D) (E (J 107 D) D)) (E (J 111 D) D)) D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (P (P (P (P (P D (E (J 85 D) D)) D) (E (J 89 D) D)) D) D) D)) (E (P (P (P (P (P (P (P D D) (E (J 89 D) D)) D) (E (J 93 D) D)) D) D) (E (J 103 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 95 D) D)) D) (E (J 101 D) D)) D) D) (E (J 113 D) D)) (E (J 117 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 101 D) D)) D) D) (E (J 111 D) D)) D) (E (J 119 D) D)) D) D) (E (J 135 D) D)) (E (J 143 D) D)) D) (E (J 161 D) D)) D) D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (P (P (P (P D D) D) (E (J 91 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P D (E (J 93 D) D)) D) D) (E (J 101 D) D)) D) (E (J 109 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P D D) (E (J 97 D) D)) D) D) (E (J 105 D) D)) D) (E (J 113 D) D)) D) D) (E (J 127 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 107 D) D)) D) D) (E (J 115 D) D)) D) (E (J 125 D) D)) D) D) (E (J 143 D) D)) (E (J 151 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 125 D) D)) D) D) (E (J 139 D) D)) D) (E (J 153 D) D)) D) D) (E (J 181 D) D)) (E (J 195 D) D)) D) (E (J 233 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 119 D) D)) D) D) D) (E (J 135 D) D)) D) D) (E (J 151 D) D)) D) (E (J 167 D) D)) D) D) (E (J 201 D) D)) (E (J 217 D) D)) D) (E (J 265 D) D)) D) D) (E (J 433 D) D)) D)) D) D) D)) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk111 : (State.search 95 120 49 4).Closed :=
  checkCertificate_sound cert_chunk111 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk112 : Certificate := (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P D D) D) (E (J 125 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P D D) D) (E (J 137 D) D)) D) D) (E (J 153 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 139 D) D)) D) D) D) (E (J 159 D) D)) D) D) (E (J 181 D) D)) D) (E (J 203 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 145 D) D)) D) D) D) (E (J 169 D) D)) D) D) (E (J 195 D) D)) D) (E (J 221 D) D)) D) D) (E (J 287 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 165 D) D)) D) D) D) (E (J 195 D) D)) D) D) (E (J 233 D) D)) D) (E (J 271 D) D)) D) D) (E (J 375 D) D)) (E (J 439 D) D)) D) D)) D) D) (E (J 65 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 193 D) D)) (E (J 201 D) D)) D) (E (J 219 D) D)) D) D) D) (E (J 273 D) D)) D) D) (E (J 351 D) D)) D) (E (J 447 D) D)) D) D) (E (J 825 D) D)) (E (J 1203 D) D)) D) (E (J 476945 D) D))) D)) (E (J 69 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 217 D) D)) (E (J 225 D) D)) D) (E (J 249 D) D)) D) D) D) (E (J 323 D) D)) D) D) (E (J 435 D) D)) D) (E (J 591 D) D)) D) D) (E (J 1503 D) D)) (E (J 3517 D) D))) D)) D) D) (E (J 79 (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 323 D) D)) D) (E (J 367 D) D)) (E (J 395 D) D)) D) (E (J 469 D) D)) D) D) D) (E (J 825 D) D)) D) D) (E (J 2443 D) D)) D)) D)) D) D) (E (J 99 (P (P (P (P (P (P D D) (E (J 1121 D) D)) (E (J 1385 D) D)) D) (E (J 2759 D) D)) (E (J 5813 D) D))) D)) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk112 : (State.power 95 120 43 1 3).Closed :=
  checkCertificate_sound cert_chunk112 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk113 : Certificate := (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P D D) D) (E (J 147 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P D D) D) D) (E (J 161 D) D)) D) D) (E (J 185 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 163 D) D)) D) D) D) (E (J 193 D) D)) D) D) (E (J 227 D) D)) D) (E (J 263 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 175 D) D)) D) D) D) (E (J 207 D) D)) D) D) (E (J 249 D) D)) D) (E (J 293 D) D)) D) D) (E (J 421 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 189 D) D)) D) (E (J 203 D) D)) D) D) D) (E (J 251 D) D)) D) D) (E (J 315 D) D)) D) (E (J 387 D) D)) D) D) (E (J 645 D) D)) (E (J 855 D) D)) D) D)) D) D) (E (J 71 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 247 D) D)) (E (J 259 D) D)) D) (E (J 289 D) D)) D) D) D) (E (J 393 D) D)) D) D) (E (J 577 D) D)) D) (E (J 885 D) D)) D) D) (E (J 9661 D) D))) D)) (E (J 75 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 285 D) D)) (E (J 301 D) D)) D) (E (J 343 D) D)) D) D) D) (E (J 503 D) D)) D) D) (E (J 843 D) D)) D) (E (J 1713 D) D)) D)) D)) D) D) (E (J 87 (P (P (P (P (P (P (P (P (P (P (P D (E (J 465 D) D)) (E (J 505 D) D)) D) (E (J 619 D) D)) (E (J 701 D) D)) D) (E (J 979 D) D)) D) D) D) (E (J 9593 D) D))) D)) D) D) (E (J 111 (P D (E (J 9467 D) D))) D)) D) (E (J 141 D) D)) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk113 : (State.power 95 120 41 1 3).Closed :=
  checkCertificate_sound cert_chunk113 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk114 : Certificate := (P (P (P (P (P (S (State.search 95 120 49 4) chunk111) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P D (E (J 101 D) D)) D) D) D)) D) (E (P (P (P (P (P (P D D) (E (J 107 D) D)) D) D) (E (J 117 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 121 D) D)) D) D) (E (J 135 D) D)) D) (E (J 145 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 127 D) D)) D) D) (E (J 141 D) D)) D) (E (J 155 D) D)) D) D) (E (J 183 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 125 D) D)) D) D) D) (E (J 141 D) D)) D) D) (E (J 161 D) D)) D) (E (J 177 D) D)) D) D) (E (J 217 D) D)) (E (J 237 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 153 D) D)) D) D) D) (E (J 179 D) D)) D) D) (E (J 209 D) D)) D) (E (J 239 D) D)) D) D) (E (J 317 D) D)) (E (J 361 D) D)) D) (E (J 515 D) D)) D) D) D)) (E (J 61 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 157 D) D)) D) (E (J 167 D) D)) D) D) D) (E (J 199 D) D)) D) D) (E (J 235 D) D)) D) (E (J 275 D) D)) D) D) (E (J 383 D) D)) (E (J 449 D) D)) D) (E (J 719 D) D)) D) D)) D)) D) D) (E (J 69 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 215 D) D)) (E (J 223 D) D)) D) (E (J 245 D) D)) D) D) D) (E (J 317 D) D)) D) D) (E (J 425 D) D)) D) (E (J 573 D) D)) D) D) (E (J 1397 D) D)) (E (J 2981 D) D))) D)) D) D) D)) D) (S (State.power 95 120 43 1 3) chunk112)) (S (State.power 95 120 41 1 3) chunk113)) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk114 : (State.search 95 120 39 4).Closed :=
  checkCertificate_sound cert_chunk114 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk115 : Certificate := (P (P (P (P (P (P (P (S (State.search 95 120 39 4) chunk114) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D D) D) D) D)) D) D) (E (P (P (P (P (P (P (P D (E (J 193 D) D)) D) D) D) (E (J 235 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P D D) (E (J 219 D) D)) D) D) D) (E (J 273 D) D)) D) D) (E (J 351 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 253 D) D)) D) (E (J 283 D) D)) D) D) D) (E (J 381 D) D)) D) D) (E (J 549 D) D)) D) (E (J 823 D) D)) D) D) D)) (E (J 73 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 267 D) D)) (E (J 281 D) D)) D) (E (J 317 D) D)) D) D) D) (E (J 447 D) D)) D) D) (E (J 695 D) D)) D) (E (J 1199 D) D)) D) D)) D)) D) (E (J 77 (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 341 D) D)) (E (J 365 D) D)) D) (E (J 429 D) D)) D) D) D) (E (J 709 D) D)) D) D) (E (J 1645 D) D)) D) (E (J 195829 D) D))) D)) D) D) (E (J 89 (P (P (P (P (P (P (P (P (P D (E (J 545 D) D)) D) (E (J 677 D) D)) (E (J 777 D) D)) D) (E (J 1133 D) D)) D) D) D)) D)) (E (J 93 (P (P (P (P (P (P (P (P D (E (J 685 D) D)) (E (J 775 D) D)) D) (E (J 1075 D) D)) (E (J 1351 D) D)) D) (E (J 2981 D) D)) D)) D)) D) D) (E (J 113 D) D)) D) D) (E (J 157 D) D)) D) (E (J 225 D) D)) (E (J 301 D) D)) D) D)) D) D) (E (J 43 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (P (P (P (P (P (P D (E (J 773 D) D)) D) (E (J 1125 D) D)) D) D) D) D)) D) D) (E (J 95 (P (P (P (P D (E (J 1469 D) D)) (E (J 2041 D) D)) D) (E (J 11651 D) D))) D)) D) (E (J 101 (P (P D D) (E (J 12847 D) D))) D)) D) D) (E (J 113 D) D)) (E (J 119 D) D)) D) (E (J 131 D) D)) D) D) (E (J 163 D) D)) (E (J 179 D) D)) D) D) (E (J 275 D) D)) D) D) (E (J 789 D) D)) D)) (E (J 45 D) D))) (E (J 49 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 99 (P D (E (J 17583 D) D))) D)) D) D) D) (E (J 109 D) D)) D) D) (E (J 121 D) D)) D) (E (J 131 D) D)) D) D) (E (J 151 D) D)) (E (J 161 D) D)) D) (E (J 185 D) D)) D) D) (E (J 255 D) D)) (E (J 297 D) D)) D) D) (E (J 677 D) D)) D)) (E (J 51 D) D))) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk115 : (State.search 95 120 25 4).Closed :=
  checkCertificate_sound cert_chunk115 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk116 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E (P D D) D)) D) D) D)) (E (P (P (P (P D (E (P (P D (E (J 103 D) D)) D) D)) D) D) (E (P (P (P (P (P (P D D) (E (J 115 D) D)) D) (E (J 125 D) D)) D) D) D)) D)) D) (E (P (P (P (P (P (P (P D D) (E (P (P D (E (J 113 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P D D) D) (E (J 127 D) D)) D) (E (J 139 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P D D) D) (E (J 135 D) D)) D) (E (J 147 D) D)) D) D) (E (J 173 D) D)) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) (E (P (P (P (P D D) D) (E (J 135 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P D (E (J 139 D) D)) D) D) (E (J 157 D) D)) D) (E (J 173 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P D (E (J 147 D) D)) D) D) (E (J 167 D) D)) D) (E (J 185 D) D)) D) D) (E (J 229 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 167 D) D)) D) D) (E (J 193 D) D)) D) (E (J 219 D) D)) D) D) (E (J 283 D) D)) (E (J 317 D) D)) D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) (E (P (P (P (P D D) D) (E (J 145 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P D (E (J 151 D) D)) D) D) (E (J 171 D) D)) D) (E (J 191 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P D D) (E (J 159 D) D)) D) D) (E (J 183 D) D)) D) (E (J 207 D) D)) D) D) (E (J 263 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 185 D) D)) D) D) (E (J 217 D) D)) D) (E (J 249 D) D)) D) D) (E (J 335 D) D)) (E (J 385 D) D)) D) D)) D) D) (E (J 65 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 251 D) D)) D) D) (E (J 317 D) D)) D) (E (J 391 D) D)) D) D) (E (J 653 D) D)) (E (J 871 D) D)) D) (E (J 3131 D) D))) D)) D)) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk116 : (State.search 85 108 55 4).Closed :=
  checkCertificate_sound cert_chunk116 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk117 : Certificate := (P (P (P (P (P (S (State.search 85 108 55 4) chunk116) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E (J 157 D) D)) D) D) D)) D) (E (P (P (P (P (P (P D D) (E (J 173 D) D)) D) D) (E (J 201 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 211 D) D)) D) D) (E (J 255 D) D)) D) (E (J 301 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 229 D) D)) D) D) (E (J 281 D) D)) D) (E (J 339 D) D)) D) D) (E (J 521 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 283 D) D)) D) D) (E (J 367 D) D)) D) (E (J 473 D) D)) D) D) (E (J 917 D) D)) (E (J 1411 D) D)) D) D)) D) D) (E (J 73 (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 333 D) D)) D) D) D) (E (J 481 D) D)) D) D) (E (J 785 D) D)) D) (E (J 1491 D) D)) D) D)) D)) (E (J 77 (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 351 D) D)) D) (E (J 409 D) D)) D) D) D) (E (J 653 D) D)) D) D) (E (J 1375 D) D)) D) (E (J 8059 D) D))) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P D D) D) (E (J 249 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P D D) D) D) (E (J 293 D) D)) D) D) (E (J 385 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 303 D) D)) D) D) D) (E (J 421 D) D)) D) D) (E (J 637 D) D)) D) (E (J 1037 D) D)) D) D) D)) (E (J 75 (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 343 D) D)) D) D) D) (E (J 503 D) D)) D) D) (E (J 843 D) D)) D) (E (J 1713 D) D)) D)) D)) D) (E (J 79 (P (P (P (P (P (P (P (P (P (P D D) (E (J 481 D) D)) D) D) D) (E (J 861 D) D)) D) D) (E (J 2797 D) D)) D)) D)) D) D) (E (J 91 (P (P (P (P (P (P D (E (J 815 D) D)) (E (J 965 D) D)) D) (E (J 1583 D) D)) D) D)) D)) (E (J 95 (P (P (P (P (P D D) (E (J 1471 D) D)) (E (J 2043 D) D)) D) (E (J 11753 D) D))) D)) D) D) (E (J 117 D) D)) D) D) D)) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk117 : (State.search 85 108 45 4).Closed :=
  checkCertificate_sound cert_chunk117 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk118 : Certificate := (J 19 (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 85 108 45 4) chunk117) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) D) D) (E (P (P (P (P (P (P D D) D) D) (E (J 485 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P D (E (J 421 D) D)) D) D) D) (E (J 685 D) D)) D) D) (E (J 1521 D) D)) D) D)) D) D) (E (J 85 (P (P (P (P (P (P (P (P D (E (J 569 D) D)) D) (E (J 741 D) D)) D) D) D) (E (J 2305 D) D)) D)) D)) (E (J 87 (P (P (P (P (P (P (P D (E (J 727 D) D)) D) (E (J 1031 D) D)) D) D) D) (E (J 18853 D) D))) D)) D) (E (J 95 (P (P (P (P D (E (J 1359 D) D)) (E (J 1833 D) D)) D) (E (J 7091 D) D))) D)) D) D) (E (J 111 D) D)) (E (J 117 D) D)) D) D) (E (J 151 D) D)) D) D) (E (J 239 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D D) D) D) D)) D) D) (E (P (P (P (P (P (P (P D (E (J 533 D) D)) D) D) D) (E (J 1047 D) D)) D) D) D)) D) (E (J 85 (P (P (P (P (P (P (P D D) (E (J 787 D) D)) D) D) D) (E (J 2837 D) D)) D)) D)) D) D) (E (J 93 (P (P (P (P D (E (J 1547 D) D)) D) (E (J 4125 D) D)) D)) D)) (E (J 97 (P (P (P D (E (J 2191 D) D)) (E (J 3759 D) D)) D)) D)) D) (E (J 107 D) D)) D) D) (E (J 125 D) D)) (E (J 135 D) D)) D) D) (E (J 183 D) D)) D) D) (E (J 327 D) D)) D) (E (J 895 D) D)) D)) D) (E (J 45 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 95 (P (P D D) (E (J 9609 D) D))) D)) D) D) (E (J 103 D) D)) D) (E (J 111 D) D)) D) D) (E (J 125 D) D)) (E (J 131 D) D)) D) (E (J 147 D) D)) D) D) (E (J 189 D) D)) (E (J 211 D) D)) D) D) (E (J 351 D) D)) D) D) (E (J 2079 D) D))) D)) D) D) (E (J 59 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 159 D) D)) D) D) D) (E (J 187 D) D)) D) D) (E (J 221 D) D)) D) (E (J 257 D) D)) D) D) (E (J 349 D) D)) (E (J 403 D) D)) D) (E (J 609 D) D)) D) D) (E (J 5183 D) D))) (E (J 63 D) D))) (E (J 69 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 223 D) D)) D) (E (J 245 D) D)) D) D) D) (E (J 319 D) D)) D) D) (E (J 429 D) D)) D) (E (J 579 D) D)) D) D) (E (J 1437 D) D)) (E (J 3181 D) D))) (E (J 75 D) D))) D) D) (E (J 175 D) (E (J 259 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk118 : (State.search 85 108 19 4).Closed :=
  checkCertificate_sound cert_chunk118 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk119 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (P (P (P D D) (E (P (P (P D (E D D)) D) D) D)) D) D)) D)) D) (E (P (P (P (P (P D (E (P D D) D)) D) (E (P (P (P (P D D) D) (E (P (P (P (P (P D D) D) (E (J 63 D) D)) D) D) D)) D) D)) (E (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P (P D (E D D)) D) D) (E (J 67 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P D (E (J 65 D) D)) (E (J 67 D) D)) D) D) (E (J 77 D) D)) D) D) (E (J 95 D) D)) D) D)) D)) D) D)) D) D) (S (State.power 5 6 31 1 4) chunk103)) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P D D) D) (E (P (P (P (P D (E (J 65 D) D)) (E (J 67 D) D)) D) D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P D (E (P D (E (J 65 D) D)) D)) D) D) (E (P (P (P (P (P (P D D) D) (E (J 73 D) D)) (E (J 77 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 73 D) D)) D) (E (J 79 D) D)) D) D) (E (J 89 D) D)) (E (J 93 D) D)) D) D) (E (J 115 D) D)) D) D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (J 69 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P D D) (E (J 71 D) D)) D) D) (E (J 81 D) D)) (E (J 83 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 79 D) D)) (E (J 81 D) D)) D) (E (J 87 D) D)) D) D) (E (J 99 D) D)) (E (J 105 D) D)) D) D) (E (J 131 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 85 D) D)) D) D) (E (J 93 D) D)) (E (J 95 D) D)) D) (E (J 105 D) D)) D) D) (E (J 123 D) D)) (E (J 131 D) D)) D) D) (E (J 175 D) D)) D) D) (E (J 301 D) D)) D) D)) D)) D) (S (State.power 145 180 37 1 3) chunk104)) D) D) (S (State.power 145 180 31 1 3) chunk105)) (E (P (P D D) (E (P (P D D) D) D)) D))) D) D) (S (State.power 5 6 23 1 4) chunk110)) D) (E (P (P (S (State.search 95 120 25 4) chunk115) (E (J 85 (P (P (P (P (P (P (P (P (P D (E (J 541 D) D)) (E (J 603 D) D)) D) (E (J 797 D) D)) D) D) D) (E (J 2989 D) D)) D)) (E (J 101 D) D))) D) (E (P (P (P (P (P (P (P (P (P (P D D) (E (J 39 (P (P D (E (J 559 D) D)) (E (J 1483 D) D))) D)) D) D) (E (J 49 D) D)) (E (J 55 D) D)) D) D) (E (J 111 D) D)) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk119 : (State.search 5 6 19 5).Closed :=
  checkCertificate_sound cert_chunk119 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk120 : Certificate := (J 7 (P (P (P (P (P (S (State.search 5 6 19 5) chunk119) (E (S (State.search 85 108 19 4) chunk118) (E (J 21 (P (P (P (P (P (P (P (P (P (P D (E (J 47 D) D)) D) (E (J 53 D) D)) D) D) (E (J 75 D) D)) (E (J 89 D) D)) D) D) (E (J 419 D) D))) (E (J 21 D) D)))) D) (E (J 31 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D (E (J 147 D) D)) D) D)) D) D) (E (P (P (P (P (P (P D D) (E (J 175 D) D)) D) (E (J 195 D) D)) D) D) D)) (E (P (P (P (P (P (P (P D D) (E (J 187 D) D)) D) (E (J 211 D) D)) D) D) (E (J 271 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 223 D) D)) D) (E (J 257 D) D)) D) D) (E (J 351 D) D)) (E (J 407 D) D)) D) D)) D) D) (E (J 65 (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 261 D) D)) D) D) (E (J 331 D) D)) D) (E (J 413 D) D)) D) D) (E (J 719 D) D)) (E (J 993 D) D)) D) (E (J 5651 D) D))) D)) (E (J 67 (P (P (P (P (P (P (P (P (P (P (P D (E (J 305 D) D)) D) D) (E (J 403 D) D)) D) (E (J 535 D) D)) D) D) (E (J 1189 D) D)) (E (J 2177 D) D)) D)) D)) D) D) (E (J 79 (P (P (P (P (P (P (P D D) D) (E (J 719 D) D)) D) D) (E (J 1711 D) D)) D)) D)) D) D) (E (J 97 D) D)) D) (E (J 119 D) D)) (E (J 139 D) D)) D) (E (J 217 D) (E (J 257 D) D))) D) D)) (E (J 37 (P (P (P (P (P D (E (J 211 D) D)) D) (E (J 357 D) D)) (E (J 595 D) D)) D)) (E (J 37 D) D)))) (E (J 53 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 155 D) D)) D) (E (J 171 D) D)) D) D) (E (J 209 D) D)) (E (J 227 D) D)) D) (E (J 281 D) D)) D) D) (E (J 477 D) D)) (E (J 647 D) D)) D) D)) (E (J 91 D) (E (J 97 D) (E (J 97 D) D))))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk120 : (State.search 5 6 7 5).Closed :=
  checkCertificate_sound cert_chunk120 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_no_admissible6 : Certificate := (P (P (P (P (P (P D D) (E (P (P (P D (E (P D D) (E (P D D) D))) (E (P (P (P D (E D (E (P D D) D))) D) (E (P (P (P (P D D) D) (E (P (P (P (P D (E D (E (J 33 D) D))) (E (J 35 D) (E (J 35 D) D))) D) D) (E (P (P (P (P D (E (J 33 D) D)) (E (J 37 D) D)) D) D) D))) D) (E (P (P (P (P D D) D) (E (P (P (P (P D (E (J 35 D) D)) (E (J 37 D) D)) D) D) D)) D) D))) (E (P (P (P D (E (P D D) D)) D) (E (P (P (P (P D D) D) (E (P (P (P (P (P D D) (E (J 35 D) D)) (E (J 39 D) D)) D) D) D)) D) D)) D))) D) (E (P (P (P D (E (P (P D (E D D)) D) D)) (E (P (P (P D (E (P D D) D)) D) (E (P (P (P (P D D) D) (E (P (P (P (P (P D D) (E (J 39 D) D)) (E (J 43 D) D)) D) D) D)) D) D)) (E (P D (E (P D D) D)) D))) D) (E (P (P D (E (P D (E (P D D) D)) D)) D) D)))) (S (State.power 1 1 11 1 5) chunk77)) D) (S (State.power 1 1 7 1 5) chunk102)) (E (S (State.search 5 6 7 5) chunk120) (E (J 13 (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P (P D D) (E (P (P D (E (J 225 D) D)) D) D)) D)) D) (E (P (P (P (P D D) (E (P (P (P D D) (E (J 537 D) D)) D) D)) (E (J 45 (P (P D D) (E (J 1329 D) D))) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P D (E (J 49 D) D)) D) (E (J 55 D) D)) (E (J 59 D) D)) D) (E (J 69 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P D (E (J 55 D) D)) D) (E (J 63 D) D)) (E (J 67 D) D)) D) (E (J 81 D) D)) D) D) (E (J 143 D) D)) D)) D) D) (E (J 31 (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 111 D) D)) D) (E (J 141 D) D)) (E (J 167 D) D)) D) (E (J 297 D) D)) D) D)) (E (J 33 D) D))) D) (E (J 45 (P (P (P (P D (E (J 385 D) D)) D) D) (E (J 4463 D) D))) (E (J 53 D) D))) (E (J 63 D) (E (J 81 D) D))) D)) (E (J 13 (P (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (J 2041 D) D)) D)) D) D) (E (J 41 D) D)) D) (E (J 65 D) D)) (E (J 109 D) (E (J 173 D) D))) D)) (E (J 13 (P (P (P (P (P D (E (J 43 D) D)) D) (E (J 73 D) D)) (E (J 129 D) D)) D)) (E (J 13 (P D D)) (E (J 13 D) (E (J 13 D) D))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no_admissible6 : (State.search 1 1 5 6).Closed :=
  checkCertificate_sound cert_no_admissible6 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk122 : Certificate := (E (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) D) (E (P (P (P (P D D) D) (E (P (P (P (P D (E (P D D) D)) (E (P (P (P D D) D) (E (P (P (P (P D D) (E (J 69 D) D)) D) D) D)) D)) D) D) D)) D) D)) (E (P (P (P (P (P (P D (E (P D (E (P D D) D)) D)) D) D) (E (P (P (P (P (P D D) (E (P (P D D) D) D)) (E (P (P (P D D) D) (E (P (P (P (P D D) (E (J 115 D) D)) D) D) D)) D)) D) D) D)) D) (E (P (P (P (P (P (P (P D D) (E (P (P (P D (E (P D D) D)) D) D) D)) (E (P (P (P (P D (E (P D D) D)) D) D) (E (J 37 (P (P (P D (E (J 279 D) D)) (E (J 405 D) D)) D)) D)) D)) D) D) (E (P (P (P (P (P (P (P (P D D) (E (J 41 (P D (E (J 621969 D) D))) D)) D) D) (E (J 55 D) D)) (E (J 61 D) D)) D) D) D)) D) D)) D)) D) (E (P (P (P (P (P (P (P (P D (E (P (P D D) (E (P (P D D) D) D)) D)) D) D) (E (P (P (P (P (P (P D D) D) (E (P (P (P D (E (P (P D (E (J 671 D) D)) D) D)) D) D) D)) (E (P (P (P (P (P D D) (E (J 41 D) D)) D) D) (E (J 53 D) D)) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 57 D) D)) D) D) D)) (E (P (P (P (P (P (P D (E (J 57 D) D)) D) (E (J 67 D) D)) D) D) (E (J 103 D) D)) D)) D) D) (E (J 29 (P (P (P (P (P (P (P D (E (J 101 D) D)) (E (J 115 D) D)) D) (E (J 165 D) D)) D) D) (E (J 1039 D) D))) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P D (E (J 73 D) D)) D) (E (J 89 D) D)) D) D) D)) (E (P (P (P (P (P (P D (E (J 87 D) D)) D) (E (J 111 D) D)) D) D) (E (J 265 D) D)) D)) D) D) (E (J 35 (P (P (P (P (P D D) (E (J 257 D) D)) (E (J 363 D) D)) D) (E (J 5665 D) D))) D)) D) (E (J 53 D) (E (J 63 D) D))) (E (P D (E (J 65 D) D)) D))) D) (E (P (P D (E (P (P D D) (E (J 77 D) D)) D)) D) D))) (E (P (P D D) (E (P (P (P D (E (P D D) D)) (E (P (P D D) (E (J 93 D) D)) D)) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk122 : (State.power 1 1 11 1 6).Closed :=
  checkCertificate_sound cert_chunk122 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk123 : Certificate := (E (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P D (E (P D (E (P (P D D) D) D)) D)) D) D) D)) D) (E (P (P (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (P (P D D) D) D)) D)) D) D) (E (P (P (P (P (P (P D D) D) (E (J 33 (P (P (P D D) (E (J 531 D) D)) D)) D)) (E (J 37 (P D D)) D)) D) D) D)) D) D)) (E (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (P (P (P D (E (J 213 D) D)) D) D) D)) D)) D) D) (E (P (P (P (P (P (P D D) D) (E (J 43 D) D)) (E (J 47 D) D)) D) D) D)) D) (E (J 21 (P (P (P (P (P (P (P (P D (E (J 51 D) D)) D) D) (E (J 71 D) D)) (E (J 83 D) D)) D) D) (E (J 317 D) D))) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) (E (P (P (P D D) D) (E (J 67 D) D)) D)) D) D) (E (J 25 (P (P (P (P (P (P D (E (J 91 D) D)) D) D) (E (J 173 D) D)) (E (J 277 D) D)) D)) D)) D) (E (J 33 (P (P (P D D) (E (J 479 D) D)) D)) D)) (E (J 43 D) (E (J 49 D) D))) D) (E (P (P (P D (E (J 41 D) D)) (E (J 55 D) D)) D) D))) (E (J 13 (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E (J 113 D) D)) D) D) D)) (E (P (P (P (P D (E (J 151 D) D)) D) D) (E (J 671 D) D)) D)) D) D) (E (J 39 D) D)) D) (E (J 61 D) (E (J 75 D) D))) (E (J 99 D) (E (J 147 D) D))) D)) (E (J 15 (P (P (P D D) (E (J 119 D) D)) (E (J 409 D) D))) (E (J 15 D) D)))) D) (E (P (P (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (J 35 D) D)) D)) D) (E (J 15 (P (P (P (P D (E (J 49 D) D)) D) (E (J 89 D) D)) (E (J 191 D) D))) D)) (E (J 19 (P (P D (E (J 143 D) D)) D)) (E (J 23 D) D))) D) (E (P (P (P D (E (J 15 D) D)) (E (J 19 D) D)) D) (E (P D D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk123 : (State.power 1 1 7 1 6).Closed :=
  checkCertificate_sound cert_chunk123 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_no_admissible7 : Certificate := (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (P (P D (E (P D D) D)) D) D)) D)) D) (E (P (P (P (P (P D (E (P D D) D)) D) (E (P (P (P (P D D) D) (E (P (P (P (P D (E D D)) (E (P (P D D) (E (P (P D D) D) D)) D)) D) D) D)) D) D)) (E (P (P (P (P (P D D) D) (E (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (P (P (P D (E (J 45 D) D)) D) D) D)) D)) D) D) D)) D) (E (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) (E (P (P (P D D) D) (E (P (P (P (P (P D (E (J 65 D) D)) D) (E (J 77 D) D)) D) D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P D D) (E (P (P D (E (J 85 D) D)) D) D)) D) D) (E (P (P (P (P (P (P D (E (J 127 D) D)) (E (J 149 D) D)) D) (E (J 241 D) D)) D) D) D)) (E (J 33 (P (P (P (P (P (P D D) (E (J 175 D) D)) (E (J 219 D) D)) D) (E (J 501 D) D)) D)) D)) D) D) D)) D) D)) D)) D) (E (P D D) D))) (S (State.power 1 1 11 1 6) chunk122)) D) (S (State.power 1 1 7 1 6) chunk123)) (E (J 7 (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D (E (P D D) D)) (E (J 33 (P D D)) D)) D) D) D)) D) (E (P (P (P (P (P (P (P D D) (E (J 43 D) D)) (E (J 49 D) D)) D) D) (E (J 85 D) D)) D) D)) (E (J 19 (P (P (P (P (P (P (P D D) (E (J 59 D) D)) (E (J 69 D) D)) D) D) (E (J 175 D) D)) D)) (E (J 21 D) D))) D) (E (J 31 (P (P D D) D)) (E (J 37 D) D))) (E (J 53 D) (E (J 91 D) (E (J 97 D) D)))) D)) (E (J 13 (P (P (P (P D D) (E (J 45 D) D)) (E (J 63 D) D)) D)) (E (J 13 (P D D)) (E (J 13 D) (E (J 13 D) D))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no_admissible7 : (State.search 1 1 5 7).Closed :=
  checkCertificate_sound cert_no_admissible7 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_no_admissible8 : Certificate := (P (P (P (P D (E (P D (E (P D D) D)) D)) D) (E (P (P (P D (E (P (P D (E (J 43 D) D)) D) D)) (E (J 13 (P (P D (E (J 99 D) D)) D)) D)) D) (E (P D D) D))) (E (J 7 (P (P (P (P D D) (E (J 31 D) D)) (E (J 53 D) D)) D)) (E (J 13 D) (E (J 13 D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no_admissible8 : (State.search 1 1 5 8).Closed :=
  checkCertificate_sound cert_no_admissible8 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_no_admissible9 : Certificate := (P D (E (J 7 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no_admissible9 : (State.search 1 1 5 9).Closed :=
  checkCertificate_sound cert_no_admissible9 _ (by decide +kernel)

end HighThreeCertificate


namespace HighThreeCertificate

theorem tailMinimum_mono_length {p : ℕ} (hp : 1≤p) : Monotone (tailMinimum p) := by
  apply monotone_nat_of_le_succ
  intro r
  induction r using Nat.twoStepInduction generalizing p with
  | zero => simp only [tailMinimum]; nlinarith
  | one => simp only [tailMinimum]; nlinarith
  | more r ih₁ ih₂ => exact Nat.mul_le_mul_left p (ih₂ (by omega))

/-- There is no small cofactor in the abundance window forced by v₃≥20,
with at least five distinct odd prime factors and a repeated largest prime. -/
theorem cofactor_impossible (xs : Coordinates) (ht : TailFits 5 xs)
    (hl : LastRepeated xs) (hlen : 5≤xs.length) :
    ¬Admissible (number xs) (divisorSum xs) := by
  let r := xs.length
  have hr : xs.length=r := rfl
  have low : 5≤r := hlen
  by_cases high : 10≤r
  · have m := (tailMinimum_mono_length (p:=5) (by decide) high).trans
      (by simpa only [←hr] using tailMinimum_le_number ht hl)
    have cap : 286797199080 ≤ number xs := by
      have val : 286797199080≤tailMinimum 5 10 := by decide +kernel
      exact val.trans m
    intro h
    exact h.2.1.not_ge cap
  · have upper : r≤9 := by omega
    have cases : r=5 ∨ r=6 ∨ r=7 ∨ r=8 ∨ r=9 := by omega
    rcases cases with h|h|h|h|h
    · simpa only [one_mul] using no_admissible5 xs (by decide) ht (hr.trans h) hl
    · simpa only [one_mul] using no_admissible6 xs (by decide) ht (hr.trans h) hl
    · simpa only [one_mul] using no_admissible7 xs (by decide) ht (hr.trans h) hl
    · simpa only [one_mul] using no_admissible8 xs (by decide) ht (hr.trans h) hl
    · simpa only [one_mul] using no_admissible9 xs (by decide) ht (hr.trans h) hl

end HighThreeCertificate


namespace HighThreeCertificate
open Finset
def primeCoordinates (n : ℕ) : List (ℕ × ℕ) :=
  n.primeFactors.sort.map (fun p => (p, n.factorization p))

theorem mem_primeCoordinates {n p a : ℕ} :
    (p, a) ∈ primeCoordinates n ↔ p ∈ n.primeFactors ∧ a = n.factorization p := by
  simp only [primeCoordinates, List.mem_map, Finset.mem_sort, Prod.mk.injEq]
  constructor
  · rintro ⟨q, hq, rfl, rfl⟩
    exact ⟨hq, rfl⟩
  · rintro ⟨hp, rfl⟩
    exact ⟨p, hp, rfl, rfl⟩

theorem primeCoordinates_pairwise (n : ℕ) :
    (primeCoordinates n).Pairwise (fun x y => x.1 < y.1) := by
  simpa only [primeCoordinates, List.pairwise_map] using n.primeFactors.sortedLT_sort.pairwise

theorem primeCoordinates_length (n : ℕ) :
    (primeCoordinates n).length = n.primeFactors.card := by
  simp [primeCoordinates, Finset.length_sort]

theorem primeCoordinates_prime_pos {n : ℕ} {x : ℕ × ℕ}
    (hx : x ∈ primeCoordinates n) : x.1.Prime ∧ 0 < x.2 := by
  obtain ⟨p, a⟩ := x
  obtain ⟨hp, rfl⟩ := mem_primeCoordinates.mp hx
  exact ⟨Nat.prime_of_mem_primeFactors hp, by
    rw [Nat.pos_iff_ne_zero, ← Finsupp.mem_support_iff, Nat.support_factorization]
    exact hp⟩

theorem primeCoordinates_odd {n : ℕ} (hn : Odd n) {x : ℕ × ℕ}
    (hx : x ∈ primeCoordinates n) : Odd x.1 := by
  obtain ⟨p, a⟩ := x
  exact hn.of_dvd_nat (Nat.dvd_of_mem_primeFactors (mem_primeCoordinates.mp hx).1)

theorem primeCoordinates_prod_map (n : ℕ) (f : ℕ × ℕ → ℕ) :
    ((primeCoordinates n).map f).prod =
      ∏ p ∈ n.primeFactors, f (p, n.factorization p) := by
  rw [primeCoordinates, List.map_map, ← List.prod_toFinset _ (Finset.sort_nodup _ _),
    Finset.sort_toFinset]
  rfl

theorem primeCoordinates_prod {n : ℕ} (hn : n ≠ 0) :
    ((primeCoordinates n).map (fun x => x.1 ^ x.2)).prod = n := by
  rw [primeCoordinates_prod_map]
  exact (Nat.prod_primeFactors_pow_factorization hn).symm

theorem primeCoordinates_three {n : ℕ} (hodd : Odd n) (hthree : 3 ∣ n) :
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

end HighThreeCertificate

namespace HighThreeCertificate
open Finset

theorem lastRepeated_of_max {xs : Coordinates} {q e : ℕ}
    (ho : xs.Pairwise (fun x y => x.1<y.1)) (mem : (q,e)∈xs)
    (max : ∀ x∈xs, x.1≤q) (rep : 2≤e) : LastRepeated xs := by
  induction xs with
  | nil => simp at mem
  | cons x xs ih =>
    cases xs with
    | nil =>
      have h : (q,e)=x := by simpa using mem
      simpa [LastRepeated,←h] using rep
    | cons y ys =>
      obtain ⟨head,tail⟩ := List.pairwise_cons.mp ho
      have rest : (q,e)∈y::ys := by
        rcases List.mem_cons.mp mem with eq|h
        · have a := head y (by simp)
          have b := max y (by simp)
          rw [←eq] at a
          omega
        · exact h
      exact ih tail rest (fun z hz => max z (by simp [hz]))

theorem powerSum_three (a : ℕ) : 2*powerSum 3 a+1=3^(a+1) := by
  induction a with
  | zero => decide
  | succ a ih =>
    rw [powerSum_succ_mul,pow_succ]
    omega

/-- The cofactor of the full power of three lies in a short rational interval. -/
theorem admissible_of_high_three {n : ℕ} (hn : n<10^21) (_ho : Odd n)
    (ha : n.Abundant) (hprim : ∀ d∈n.properDivisors,d.Deficient)
    (hexp : 20≤n.factorization 3) {xs : Coordinates}
    (coords : primeCoordinates n=(3,n.factorization 3)::xs) :
    Admissible (number xs) (divisorSum xs) := by
  let a := n.factorization 3
  have a20 : 20≤a := hexp
  have valid : PrimeCoordinates (primeCoordinates n) :=
    ⟨fun x hx => (primeCoordinates_prime_pos hx).1,primeCoordinates_pairwise n⟩
  rw [coords] at valid
  have validTail : PrimeCoordinates xs := by
    exact ⟨fun x hx => valid.1 x (List.mem_cons_of_mem _ hx),(List.pairwise_cons.mp valid.2).2⟩
  have validPrev : PrimeCoordinates ((3,a-1)::xs) := by
    simpa only [PrimeCoordinates,List.mem_cons,forall_eq_or_imp,List.pairwise_cons] using valid
  have mp : 0<number xs := number_pos validTail.1
  have nEq : n=3^a*number xs := by
    have h := primeCoordinates_prod (n:=n) ha.pos.ne'
    change number (primeCoordinates n)=n at h
    rw [coords,number_cons] at h
    exact h.symm
  have sigmaEq : (∑ d∈n.divisors,d)=powerSum 3 a*divisorSum xs := by
    have h := divisorSum_eq valid
    change powerSum 3 a*divisorSum xs=(∑ d∈(3^a*number xs).divisors,d) at h
    rw [←nEq] at h
    exact h.symm
  have abundant : 2*(3^a*number xs)<powerSum 3 a*divisorSum xs := by
    have h := (Nat.abundant_iff_sum_divisors).mp ha
    rwa [sigmaEq,nEq] at h
  have powRel : 3^a=3*3^(a-1) := by
    rw [←pow_succ']
    congr 1
    omega
  let d := number ((3,a-1)::xs)
  have dp : 0<d := number_pos validPrev.1
  have nPrev : n=3*d := by
    rw [nEq,powRel]
    dsimp [d,number_cons]
    ring
  have proper : d∈n.properDivisors := by
    rw [Nat.mem_properDivisors,nPrev]
    exact ⟨dvd_mul_left d 3,by omega⟩
  have deficient := (deficient_iff_divisorSum_lt validPrev).mp (hprim d proper)
  change powerSum 3 (a-1)*divisorSum xs<2*(3^(a-1)*number xs) at deficient
  have g := powerSum_three a
  have gp := powerSum_three (a-1)
  rw [show a-1+1=a by omega] at gp
  rw [pow_succ] at g
  rw [powRel] at gp
  have low : 4*number xs<3*divisorSum xs := by
    by_contra! bad
    have v := Nat.mul_le_mul_left (3^a) bad
    have eq := congrArg (fun z => z*divisorSum xs) g
    nlinarith
  have bp : 1162261467≤3^(a-1) := by
    exact Nat.pow_le_pow_right (by decide : 0<3) (by omega : 19≤a-1)
  obtain ⟨c,hc⟩ : ∃ c,3^(a-1)=1162261467+c := ⟨3^(a-1)-1162261467,by omega⟩
  have upper : 3486784400*divisorSum xs<4649045868*number xs := by
    have eq := congrArg (fun z => z*divisorSum xs) gp
    rw [hc] at eq deficient
    have m := Nat.mul_le_mul_left c low.le
    nlinarith
  have powCap : 3486784401≤3^a := Nat.pow_le_pow_right (by decide : 0<3) a20
  have mBound := Nat.mul_le_mul_right (number xs) powCap
  rw [←nEq] at mBound
  exact ⟨mp,by norm_num at hn; omega,low,upper⟩

theorem high_three_repeated_largest_impossible
    (certificate : ∀ xs : Coordinates, TailFits 5 xs → LastRepeated xs → 5≤xs.length →
      ¬Admissible (number xs) (divisorSum xs))
    (b q j : ℕ) (hb : 1<b) (hq : q.Prime)
    (largest : ∀ p∈b.primeFactors,p<q) (exp3 : 20≤b.factorization 3)
    (bound : b*q^(j+2)<10^21) (odd : Odd (b*q^(j+2)))
    (abundant : (b*q^(j+2)).Abundant)
    (primitive : ∀ d∈(b*q^(j+2)).properDivisors,d.Deficient)
    (many : 5<(b*q^(j+2)).primeFactors.card) : False := by
  let n := b*q^(j+2)
  change 5<n.primeFactors.card at many
  have np : 0<n := abundant.pos
  have bp : b≠0 := by omega
  have ep : 20≤n.factorization 3 := exp3.trans
    (Nat.factorization_le_factorization_mul_left (pow_ne_zero _ hq.ne_zero) 3)
  have threeb : 3∣b := (Nat.prime_three.dvd_iff_one_le_factorization bp).mpr (by omega)
  have three : 3∣n := dvd_mul_of_dvd_left threeb _
  have q3 : 3<q := largest 3 (Nat.mem_primeFactors.mpr ⟨Nat.prime_three,threeb,bp⟩)
  obtain ⟨xs,coords,hfive⟩ := primeCoordinates_three odd three
  have factorQ : 2≤n.factorization q := by
    apply (hq.pow_dvd_iff_le_factorization np.ne').mp
    exact dvd_mul_of_dvd_right (pow_dvd_pow q (show 2≤j+2 by omega)) b
  have qmem : (q,n.factorization q)∈xs := by
    have h : (q,n.factorization q)∈primeCoordinates n :=
      mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨hq,
        (hq.dvd_iff_one_le_factorization np.ne').mpr (by omega),np.ne'⟩,rfl⟩
    rw [coords] at h
    rcases List.mem_cons.mp h with h|h
    · have := congrArg Prod.fst h
      change q=3 at this
      omega
    · exact h
  have xmax : ∀ x∈xs,x.1≤q := by
    intro x hx
    have mem : x∈primeCoordinates n := by rw [coords]; exact List.mem_cons_of_mem _ hx
    have prime := (primeCoordinates_prime_pos mem).1
    have div := Nat.dvd_of_mem_primeFactors ((mem_primeCoordinates.mp mem).1)
    rcases prime.dvd_mul.mp div with h|h
    · exact (largest x.1 (Nat.mem_primeFactors.mpr ⟨prime,h,bp⟩)).le
    · exact ((Nat.prime_dvd_prime_iff_eq prime hq).mp (prime.dvd_of_dvd_pow h)).le
  have sorted : xs.Pairwise (fun x y => x.1<y.1) := by
    have h := primeCoordinates_pairwise n
    rw [coords] at h
    exact (List.pairwise_cons.mp h).2
  have repeated :=  lastRepeated_of_max sorted qmem xmax factorQ
  have tail : TailFits 5 xs := tailFits_of_sorted (by decide) hfive (by
    intro x hx
    have mem : x∈primeCoordinates n := by rw [coords]; exact List.mem_cons_of_mem _ hx
    exact ⟨(primeCoordinates_prime_pos mem).1,primeCoordinates_odd odd mem,
      (primeCoordinates_prime_pos mem).2⟩) sorted
  have len : 5≤xs.length := by
    have h := primeCoordinates_length n
    rw [coords,List.length_cons] at h
    omega
  exact certificate xs tail repeated len (admissible_of_high_three bound odd abundant primitive ep coords)

end HighThreeCertificate

/-- This existing branch closes before the additional subset-sum assumptions. -/
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1.H4 := by
  intro b q j high hb hq _hq3 _coprime largest _n bound odd abundant primitive _three many
  exact False.elim
    (HighThreeCertificate.high_three_repeated_largest_impossible
      HighThreeCertificate.cofactor_impossible
      b q j hb hq largest high bound odd abundant primitive many)
