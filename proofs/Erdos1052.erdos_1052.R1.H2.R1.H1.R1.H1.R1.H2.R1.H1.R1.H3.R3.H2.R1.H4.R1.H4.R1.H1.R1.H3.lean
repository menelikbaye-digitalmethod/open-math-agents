import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H1_R1

namespace Core243Event
def products (H : Nat) : List Nat → List Nat
  | [] => if 1 ≤ H then [1] else []
  | c :: cs =>
    let rest := products H cs
    rest ++ (rest.map (fun d => c*d)).filter (fun d => decide (d ≤ H))
theorem products_filter_complete (H : Nat) (slots : List Nat) (f : Nat → Bool)
    (hp : ∀ c ∈ slots, 0 < c) (hH : (slots.filter f).prod ≤ H) :
    (slots.filter f).prod ∈ products H slots := by
  induction slots with
  | nil =>
    have h1 : 1 ≤ H := by simpa using hH
    simp [products,h1]
  | cons c cs ih =>
    have hc : 0 < c := hp c (by simp)
    have hcs : ∀ d ∈ cs, 0 < d := fun d hd => hp d (by simp [hd])
    by_cases hf : f c = true
    · have hprod : c * (cs.filter f).prod ≤ H := by
        simpa [hf] using hH
      have htail : (cs.filter f).prod ≤ H := by
        calc
          (cs.filter f).prod = 1 * (cs.filter f).prod := by simp
          _ ≤ c * (cs.filter f).prod := Nat.mul_le_mul_right _ (by omega)
          _ ≤ H := hprod
      have hm := ih hcs htail
      have hfilter : (c::cs).filter f = c :: cs.filter f := by simp [hf]
      rw [hfilter,List.prod_cons,products,List.mem_append]
      right
      exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_,hm,rfl⟩,decide_eq_true_eq.mpr hprod⟩
    · have hf' : f c = false := by cases hfc : f c <;> simp_all
      have htail : (cs.filter f).prod ≤ H := by simpa [hf'] using hH
      have hfilter : (c::cs).filter f = cs.filter f := by simp [hf']
      rw [hfilter,products,List.mem_append]
      exact Or.inl (ih hcs htail)
def doubles (H : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel+1, z => if z ≤ H then z :: doubles H fuel (2*z) else []
theorem doubles_complete (H fuel z k : Nat) (hk : k < fuel)
    (hH : z*2^k ≤ H) : z*2^k ∈ doubles H fuel z := by
  induction fuel generalizing z k with
  | zero => omega
  | succ n ih =>
    have hz : z ≤ H := calc
      z = z*1 := by simp
      _ ≤ z*2^k := Nat.mul_le_mul_left _ (by
        have h : 0 < (2:Nat)^k := by positivity
        omega)
      _ ≤ H := hH
    rw [doubles, if_pos hz]
    cases k with
    | zero => simp
    | succ k =>
      have hval : z*2^(k+1) = (2*z)*2^k := by rw [pow_succ]; ac_rfl
      rw [hval] at hH ⊢
      exact List.mem_cons_of_mem _ (ih (2*z) k (by omega) hH)
def shifts (K b hi : Nat) (slots : List Nat) : List Nat :=
  (products (hi+1) slots).flatMap fun d =>
    (List.range (b+1)).flatMap fun j =>
      doubles (hi+1) K (2*(3^j*d))
def candidates (K b lo hi : Nat) (slots : List Nat) : List Nat :=
  ((shifts K b hi slots).map (fun z => z-1)).filter
    (fun p => decide (lo < p ∧ p ≤ hi))
theorem candidate_of_form {K b lo hi p k j : Nat} {slots : List Nat}
    (f : Nat → Bool) (hslots : ∀ c ∈ slots, 0 < c)
    (hk : 1 ≤ k) (hkK : k ≤ K) (hjb : j ≤ b)
    (hlo : lo < p) (hhi : p ≤ hi)
    (hform : p+1 = 2^k*3^j*(slots.filter f).prod) :
    p ∈ candidates K b lo hi slots := by
  let d := (slots.filter f).prod
  have hd : d ≤ hi+1 := by
    have hpow : 1 ≤ 2^k*3^j := by
      have hpos : 0 < (2:Nat)^k*3^j := by positivity
      omega
    calc
      d = 1*d := by simp
      _ ≤ (2^k*3^j)*d := Nat.mul_le_mul_right _ hpow
      _ = p+1 := hform.symm
      _ ≤ hi+1 := by omega
  have hdm : d ∈ products (hi+1) slots := products_filter_complete _ _ f hslots hd
  obtain ⟨r,hr⟩ : ∃ r : Nat, k = r+1 := ⟨k-1,by omega⟩
  have hshift : p+1 = (2*(3^j*d))*2^r := by
    rw [hform,hr,pow_succ]
    change (2^r*2)*3^j*d = _
    ac_rfl
  have hm : p+1 ∈ shifts K b hi slots := by
    unfold shifts
    apply List.mem_flatMap.mpr
    refine ⟨d,hdm,?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨j,List.mem_range.mpr (by omega),?_⟩
    rw [hshift]
    exact doubles_complete _ _ _ _ (by omega) (by rw [← hshift]; omega)
  unfold candidates
  exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨p+1,hm,by omega⟩,
    decide_eq_true_eq.mpr ⟨hlo,hhi⟩⟩

def divisorReject (p a : Nat) : Bool :=
  Nat.blt 1 a && Nat.blt a p && (p % a == 0)
theorem divisorReject_sound {p a : Nat} (h : divisorReject p a = true) : ¬ p.Prime := by
  intro hp
  unfold divisorReject at h
  simp only [Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at h
  obtain ⟨⟨h1a, hap⟩, hd⟩ := h
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hd) with h1 | h2 <;> omega
def smallDiv (p a : Nat) : Bool := (p % a == 0) && Nat.blt a p
private theorem smallDiv_sound {p a : Nat} (ha : 1 < a) (h : smallDiv p a = true) : ¬ p.Prime := by
  intro hp
  unfold smallDiv at h
  simp only [Bool.and_eq_true, beq_iff_eq, Nat.blt_eq] at h
  obtain ⟨hd, hap⟩ := h
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hd) with h1 | h2 <;> omega
def trialReject (p : Nat) : Bool :=
  smallDiv p 2 || smallDiv p 3 || smallDiv p 5 || smallDiv p 7 ||
  smallDiv p 11 || smallDiv p 13 || smallDiv p 17 || smallDiv p 19 ||
  smallDiv p 23 || smallDiv p 29 || smallDiv p 31 || smallDiv p 37 ||
  smallDiv p 41 || smallDiv p 43 || smallDiv p 47 || smallDiv p 53
theorem trialReject_sound {p : Nat} (h : trialReject p = true) : ¬ p.Prime := by
  unfold trialReject at h
  simp only [Bool.or_eq_true, or_assoc] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;>
    exact smallDiv_sound (by decide) h
def fastGcd : Nat → Nat → Nat → Nat
  | 0, a, _ => a
  | fuel+1, a, b => if b == 0 then a else fastGcd fuel b (a % b)
def gcdReject (p m : Nat) : Bool :=
  divisorReject p (fastGcd 100 p (m % p))
theorem gcdReject_sound {p m : Nat} (h : gcdReject p m = true) : ¬ p.Prime :=
  divisorReject_sound h

end Core243Event

namespace Core243Large

structure Frac where
  n : Nat
  d : Nat
  deriving DecidableEq, Repr
def Frac.mul (a b : Frac) : Frac := ⟨a.n*b.n, a.d*b.d⟩
def Frac.pow (a : Frac) (k : Nat) : Frac := ⟨a.n^k,a.d^k⟩
def Frac.val (a : Frac) : ℚ := (a.n : ℚ)/a.d
def aWeight (p : Nat) : Frac := ⟨p+1,p⟩
def bWeight (p : Nat) : Frac := ⟨p+1,p-1⟩

def mExponents : List Nat := [2, 3, 5, 7, 13, 17, 19, 31, 61]
def mValues : List Nat := [3, 7, 31, 127, 8191, 131071, 524287, 2147483647, 2305843009213693951]
def mDivisors : List Nat := [0, 0, 0, 0, 3, 0, 3, 0, 3, 7, 3, 23, 3, 0, 3, 7, 3, 0, 3, 0, 3, 7, 3, 47, 3, 31, 3, 7, 3, 233, 3, 0, 3, 7, 3, 31, 3, 223, 3, 7, 3, 13367, 3, 431, 3, 7, 3, 2351, 3, 127, 3, 7, 3, 6361, 3, 31, 3, 7, 3, 179951, 3, 0]
def mDiv (k : Nat) : Nat := mDivisors[k]?.getD 0
def mCheck (k : Nat) : Bool :=
  decide (k < 2) || mExponents.contains k ||
    Core243Event.divisorReject (2^k-1) (mDiv k)
private theorem mCheck_all : (List.range 62).all mCheck = true := by decide
private theorem mExp_allowed {q k : Nat} (hq : q.Prime)
    (hk : q+1=2^k) (h62 : k<62) : k ∈ mExponents := by
  have hm := (List.all_eq_true.mp mCheck_all) k (List.mem_range.mpr h62)
  have heq : 2^k-1=q := by omega
  simp only [mCheck, Bool.or_eq_true, decide_eq_true_eq, or_assoc] at hm
  rcases hm with hlt | hmem | h
  · have hp := hq.two_le
    interval_cases k <;> norm_num at hk <;> omega
  · simpa using hmem
  · rw [heq] at h
    exact False.elim (Core243Event.divisorReject_sound h hq)
private theorem mValues_map :
    mExponents.map (fun k => 2^k-1) = mValues := by decide
private theorem mValues_nodup : mValues.Nodup := by decide
private theorem mValues_ge (p : Nat) (hp : p ∈ mValues) : 2 ≤ p := by
  simp only [mValues,List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with h|h|h|h|h|h|h|h|h <;> omega
private theorem mSmall {q k : Nat} (hq : q.Prime) (hk : q+1=2^k)
    (hsmall : q<2^62-1) : q ∈ mValues := by
  have hk62 : k<62 := by
    by_contra! hn
    have hp : 2^62 ≤ 2^k := Nat.pow_le_pow_right (by norm_num) hn
    omega
  rw [← mValues_map]
  exact List.mem_map.mpr ⟨k,mExp_allowed hq hk hk62,by omega⟩
def mt (x : Nat) : Frac :=
  mValues.foldl (fun acc p => acc.mul (if x<p then bWeight p else ⟨1,1⟩))
    ⟨2^60,2^60-1⟩

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

private def AW (p : Nat) : ℚ := 1 + 1 / (p : ℚ)
private def BW (p : Nat) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)
private theorem aw_ge (p : Nat) : 1 ≤ AW p := by
  unfold AW
  exact le_add_of_nonneg_right (by positivity)
private theorem aw_pos (p : Nat) : 0 < AW p := by
  have := aw_ge p
  linarith
private theorem bw_ge {p : Nat} (hp : 2 ≤ p) : 1 ≤ BW p :=
  (aw_ge p).trans (one_add_le_B hp)
private theorem bw_pos {p : Nat} (hp : 2 ≤ p) : 0 < BW p := by
  have := bw_ge hp
  linarith

private theorem val_mul (a b : Frac) : (a.mul b).val = a.val * b.val := by
  simp only [Frac.mul, Frac.val, Nat.cast_mul, div_mul_div_comm]

private theorem val_b {p : Nat} (hp : 2 ≤ p) : (bWeight p).val = BW p := by
  simp [bWeight, Frac.val, BW, Nat.cast_sub (by omega : 1 ≤ p)]

private theorem fold_val (l : List Nat) (f : Nat → Frac) (a : Frac) :
    (l.foldl (fun acc p => acc.mul (f p)) a).val =
      a.val * (l.map (fun p => (f p).val)).prod := by
  induction l generalizing a with
  | nil => simp
  | cons p l ih =>
    simp only [List.foldl_cons, ih, val_mul, List.map_cons, List.prod_cons, mul_assoc]

private def MB (x p : Nat) : ℚ := if x < p then BW p else 1
private theorem mb_ge (x : Nat) {p : Nat} (hp : 2 ≤ p) : 1 ≤ MB x p := by
  unfold MB
  split <;> first | exact bw_ge hp | exact le_rfl
private theorem mt_val (x : Nat) :
    (mt x).val = (∏ p ∈ mValues.toFinset, MB x p) *
      ((2^60 : ℚ)/(2^60-1)) := by
  unfold mt
  rw [fold_val,List.prod_toFinset _ mValues_nodup]
  have hm : mValues.map (fun p => (if x<p then bWeight p else ⟨1,1⟩ : Frac).val) =
      mValues.map (MB x) := by
    apply List.map_congr_left
    intro p hp
    by_cases hxp : x<p
    · simp only [MB,if_pos hxp]
      exact val_b (mValues_ge p hp)
    · simp [MB,hxp,Frac.val]
  rw [hm]
  change ((2^60 : Nat) : ℚ) / (((2^60 : Nat)-1 : Nat) : ℚ) *
    (mValues.map (MB x)).prod = _
  norm_num
  ring
theorem mersenne_large (x : Nat) (R : Finset Nat)
    (hp : ∀ p ∈ R, p.Prime)
    (hm : ∀ p ∈ R, ∃ k : Nat, p+1=2^k)
    (hx : ∀ p ∈ R, x<p) :
    ∏ p ∈ R, BW p ≤ (mt x).val := by
  classical
  let S := R.filter (fun p => p<2^62-1)
  let Q := R.filter (fun p => ¬p<2^62-1)
  have hS : S ⊆ R := Finset.filter_subset _ _
  have hQ : Q ⊆ R := Finset.filter_subset _ _
  have hsub : S ⊆ mValues.toFinset := by
    intro p hps
    obtain ⟨k,hk⟩ := hm p (hS hps)
    exact List.mem_toFinset.mpr (mSmall (hp p (hS hps)) hk (Finset.mem_filter.mp hps).2)
  have hB : (∏ p ∈ S, BW p) = ∏ p ∈ S, MB x p :=
    Finset.prod_congr rfl (fun p hps => (if_pos (hx p (hS hps))).symm)
  have hsmall : (∏ p ∈ S, BW p) ≤ ∏ p ∈ mValues.toFinset, MB x p := by
    rw [hB]
    apply Finset.prod_le_prod_of_subset_of_one_le hsub
    · intro p hps
      exact le_trans (by norm_num) (mb_ge x (hp p (hS hps)).two_le)
    · intro p hpm _
      exact mb_ge x (mValues_ge p (List.mem_toFinset.mp hpm))
  have htail : (∏ p ∈ Q, BW p) ≤ (2^60 : ℚ)/(2^60-1) := by
    have ht := tail_bound Q.card Q (2^62-1) rfl (by norm_num)
      (fun p hpq => by have hh := (Finset.mem_filter.mp hpq).2; omega)
      (fun p hpq p' hpq' hlt => by
        obtain ⟨k,hk⟩ := hm p (hQ hpq)
        obtain ⟨k',hk'⟩ := hm p' (hQ hpq')
        have hkk : k<k' := by
          by_contra! hn
          have hh : 2^k' ≤ 2^k := Nat.pow_le_pow_right (by norm_num) hn
          omega
        have hh : 2^(k+1) ≤ 2^k' := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ] at hh
        omega)
    convert ht using 1 <;> norm_num [BW]
  have hsplit : (∏ p ∈ R, BW p) = (∏ p ∈ S, BW p) * ∏ p ∈ Q, BW p :=
    (Finset.prod_filter_mul_prod_filter_not R (fun p => p<2^62-1) BW).symm
  rw [hsplit,mt_val]
  exact mul_le_mul hsmall htail
    (Finset.prod_nonneg (fun p hpq => (bw_pos (hp p (hQ hpq)).two_le).le))
    (Finset.prod_nonneg (fun p hpm => (le_trans (by norm_num) (mb_ge x (mValues_ge p (List.mem_toFinset.mp hpm))))))

end Core243Large

/-
# Transporting the exponent-eleven balance through the two finite searches

The initial cancellations are those of the R3 census. The remaining positive
three-adic valuations determine its initial partition. Erasing a chosen prime
updates that same partition and the exact integer balance.
-/
namespace OMA.ElevenPartitionStart
open Finset

def balance (a : ℕ) (T : Finset ℕ) : Prop :=
  (2^a+1)*2^21*(∏ p ∈ T, (p+1)) = 2^(a+1)*(3^5*257*19)*(∏ p ∈ T, p)

theorem present_root {a : ℕ} {T : Finset ℕ} (bal : balance a T)
    (cost : ∑ p ∈ T, (p+1).factorization 3 = 5) (h : 37 ∈ T) :
    let S := T.erase 37
    (2^a+1)*2^22*(∏ p ∈ S, (p+1)) = 2^(a+1)*2310687*(∏ p ∈ S, p) ∧
    ∑ p ∈ S, (p+1).factorization 3 = 5 := by
  classical
  dsimp only
  unfold balance at bal
  rw [← mul_prod_erase T (fun p : ℕ => p+1) h, ← mul_prod_erase T (fun p : ℕ => p) h] at bal
  constructor
  · apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 19)
    calc
      19 * ((2^a+1)*2^22*(∏ p ∈ T.erase 37, (p+1))) =
          (2^a+1)*2^21*((37+1)*(∏ p ∈ T.erase 37, (p+1))) := by ring
      _ = 2^(a+1)*(3^5*257*19)*(37*(∏ p ∈ T.erase 37, p)) := bal
      _ = 19*(2^(a+1)*2310687*(∏ p ∈ T.erase 37, p)) := by ring
  · rw [← add_sum_erase T (fun p : ℕ => (p+1).factorization 3) h] at cost
    simpa only [show (37+1 : ℕ).factorization 3 = 0 by decide +kernel, zero_add] using cost

theorem absent_root {a : ℕ} {T : Finset ℕ} (bal : balance a T)
    (cost : ∑ p ∈ T, (p+1).factorization 3 = 5) (h23 : 23 ∈ T) (h31 : 31 ∈ T) :
    let S := (T.erase 23).erase 31
    (2^a+1)*2^29*(∏ p ∈ S, (p+1)) = 2^(a+1)*282007899*(∏ p ∈ S, p) ∧
    ∑ p ∈ S, (p+1).factorization 3 = 4 := by
  classical
  dsimp only
  have still31 : 31 ∈ T.erase 23 := mem_erase.mpr ⟨by decide,h31⟩
  unfold balance at bal
  rw [← mul_prod_erase T (fun p : ℕ => p+1) h23, ← mul_prod_erase T (fun p : ℕ => p) h23,
    ← mul_prod_erase (T.erase 23) (fun p : ℕ => p+1) still31,
    ← mul_prod_erase (T.erase 23) (fun p : ℕ => p) still31] at bal
  constructor
  · apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
    calc
      3*((2^a+1)*2^29*(∏ p ∈ (T.erase 23).erase 31, (p+1))) =
          (2^a+1)*2^21*((23+1)*((31+1)*(∏ p ∈ (T.erase 23).erase 31, (p+1)))) := by ring
      _ = 2^(a+1)*(3^5*257*19)*(23*(31*(∏ p ∈ (T.erase 23).erase 31, p))) := bal
      _ = 3*(2^(a+1)*282007899*(∏ p ∈ (T.erase 23).erase 31, p)) := by ring
  · rw [← add_sum_erase T (fun p : ℕ => (p+1).factorization 3) h23,
      ← add_sum_erase (T.erase 23) (fun p : ℕ => (p+1).factorization 3) still31] at cost
    simp only [show (23+1 : ℕ).factorization 3 = 1 by decide +kernel,
      show (31+1 : ℕ).factorization 3 = 0 by decide +kernel, zero_add] at cost
    omega
end OMA.ElevenPartitionStart

namespace OMA.ElevenPartitionBridge
open Finset

abbrev cost (p : ℕ) := (p+1).factorization 3

def count (S : Finset ℕ) (j : ℕ) := (S.filter (fun p => cost p = j)).card

structure Pattern where
  ones : ℕ
  twos : ℕ
  threes : ℕ
  fours : ℕ
  fives : ℕ
deriving DecidableEq

def partition (S : Finset ℕ) : Pattern :=
  ⟨count S 1,count S 2,count S 3,count S 4,count S 5⟩

def value (p : Pattern) := p.ones + 2*p.twos + 3*p.threes + 4*p.fours + 5*p.fives

/-- The entries count parts of size one through five, in that order. -/
def presentPatterns : List Pattern :=
  [⟨0,0,0,0,1⟩, ⟨1,0,0,1,0⟩, ⟨0,1,1,0,0⟩, ⟨2,0,1,0,0⟩,
   ⟨1,2,0,0,0⟩, ⟨3,1,0,0,0⟩, ⟨5,0,0,0,0⟩]

def absentPatterns : List Pattern :=
  [⟨0,0,0,1,0⟩, ⟨1,0,1,0,0⟩, ⟨0,2,0,0,0⟩, ⟨2,1,0,0,0⟩, ⟨4,0,0,0,0⟩]

theorem count_insert {p : ℕ} {S : Finset ℕ} (hp : p ∉ S) (j : ℕ) :
    count (insert p S) j = count S j + if cost p = j then 1 else 0 := by
  classical
  by_cases e : cost p = j <;> simp [count,filter_insert,e,hp]

theorem partition_value (S : Finset ℕ) (small : ∀ p ∈ S, cost p ≤ 5) :
    value (partition S) = ∑ p ∈ S,cost p := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [value,partition,count]
  | @insert p S hp ih =>
    have ih' := ih (fun q hq => small q (mem_insert_of_mem hq))
    have ple := small p (mem_insert_self _ _)
    have cases : cost p = 0 ∨ cost p = 1 ∨ cost p = 2 ∨ cost p = 3 ∨ cost p = 4 ∨ cost p = 5 := by omega
    simp only [value,partition] at ih' ⊢
    rw [sum_insert hp, ← ih']
    simp only [count_insert hp]
    rcases cases with h|h|h|h|h|h <;> simp [h] <;> omega

private theorem five {p : Pattern} (hv : value p = 5) : p ∈ presentPatterns := by
  rcases p with ⟨u,v,w,x,y⟩
  change u+2*v+3*w+4*x+5*y = 5 at hv
  simp only [presentPatterns,List.mem_cons,List.not_mem_nil,or_false,Pattern.mk.injEq]
  by_cases hy : 0 < y
  · left; omega
  by_cases hx : 0 < x
  · right; left; omega
  by_cases hw : 0 < w
  · by_cases h : 0 < v
    · right; right; left; omega
    · right; right; right; left; omega
  by_cases hv2 : v = 2
  · right; right; right; right; left; omega
  by_cases hv1 : v = 1
  · right; right; right; right; right; left; omega
  · right; right; right; right; right; right; omega

private theorem four {p : Pattern} (hv : value p = 4) : p ∈ absentPatterns := by
  rcases p with ⟨u,v,w,x,y⟩
  change u+2*v+3*w+4*x+5*y = 4 at hv
  simp only [absentPatterns,List.mem_cons,List.not_mem_nil,or_false,Pattern.mk.injEq]
  by_cases hx : 0 < x
  · left; omega
  by_cases hw : 0 < w
  · right; left; omega
  by_cases hv2 : v = 2
  · right; right; left; omega
  by_cases hv1 : v = 1
  · right; right; right; left; omega
  · right; right; right; right; omega

theorem bounded_cost {S : Finset ℕ} (h : ∑ p∈S,cost p ≤ 5) :
    ∀ p ∈ S, cost p ≤ 5 := by
  intro p hp
  exact (Finset.single_le_sum (f := cost) (fun _ _ => Nat.zero_le _) hp).trans h

/-- Every actual normalized solution starts in one of the seven 37-present jobs. -/
theorem present {a : ℕ} {T : Finset ℕ} (bal : ElevenPartitionStart.balance a T)
    (budget : ∑ p ∈ T,cost p = 5) (h : 37 ∈ T) :
    let S := T.erase 37
    (2^a+1)*2^22*(∏ p∈S,(p+1)) = 2^(a+1)*2310687*(∏ p∈S,p) ∧
    partition S ∈ presentPatterns := by
  obtain ⟨eq,sum⟩ := ElevenPartitionStart.present_root bal budget h
  exact ⟨eq,five ((partition_value _ (bounded_cost sum.le)).trans sum)⟩

/-- Every actual normalized solution in the 37-absent case starts in one of the five jobs. -/
theorem absent {a : ℕ} {T : Finset ℕ} (bal : ElevenPartitionStart.balance a T)
    (budget : ∑ p ∈ T,cost p = 5) (h23 : 23 ∈ T) (h31 : 31 ∈ T) :
    let S := (T.erase 23).erase 31
    (2^a+1)*2^29*(∏ p∈S,(p+1)) = 2^(a+1)*282007899*(∏ p∈S,p) ∧
    partition S ∈ absentPatterns := by
  obtain ⟨eq,sum⟩ := ElevenPartitionStart.absent_root bal budget h23 h31
  exact ⟨eq,four ((partition_value _ (bounded_cost (sum.le.trans (by decide)))).trans sum)⟩

/-- An actual positive cost is always admitted by its partition slot. -/
theorem count_pos {S : Finset ℕ} {p : ℕ} (hp : p∈S) : 0 < count S (cost p) := by
  exact Finset.card_pos.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,rfl⟩⟩

/-- Erasing one prime updates every slot exactly, including repeated costs. -/
theorem erase_count {S : Finset ℕ} {p : ℕ} (hp : p∈S) (j : ℕ) :
    count (S.erase p) j = count S j - if cost p=j then 1 else 0 := by
  have he := count_insert (Finset.notMem_erase p S) j
  rw [Finset.insert_erase hp] at he
  omega

/-- This is the exact integer update in the C++ visit loop, conditional on
the independently verified successor shape and positive odd divisor. -/
theorem erase_balance {S : Finset ℕ} {p a z k D d : ℕ} (hp : p∈S)
    (shape : p+1 = 2^k*d) (dpos : 0<d) (div : d∣D)
    (bal : (2^a+1)*2^z*(∏ q∈S,(q+1)) = 2^(a+1)*D*(∏ q∈S,q)) :
    (2^a+1)*2^(z+k)*(∏ q∈S.erase p,(q+1)) =
      2^(a+1)*((D/d)*p)*(∏ q∈S.erase p,q) := by
  rw [← mul_prod_erase S (fun q : ℕ => q+1) hp, ← mul_prod_erase S (fun q : ℕ => q) hp] at bal
  have D_eq := Nat.div_mul_cancel div
  apply Nat.eq_of_mul_eq_mul_left dpos
  calc
    d*((2^a+1)*2^(z+k)*(∏ q∈S.erase p,(q+1))) =
      (2^a+1)*2^z*((p+1)*(∏ q∈S.erase p,(q+1))) := by rw [shape,pow_add]; ring
    _ = 2^(a+1)*D*(p*(∏ q∈S.erase p,q)) := bal
    _ = 2^(a+1)*((D/d)*d)*(p*(∏ q∈S.erase p,q)) := by rw [D_eq]
    _ = d*(2^(a+1)*((D/d)*p)*(∏ q∈S.erase p,q)) := by ring


end OMA.ElevenPartitionBridge

namespace OMA.ElevenPartitionBridge
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

/-- The simple factors consumed by this successor. -/
def used (p : ℕ) := ((p+1).primeFactors.erase 2).erase 3

theorem used_iff {p c : ℕ} : c ∈ used p ↔ c.Prime ∧ c ≠ 2 ∧ c ≠ 3 ∧ c ∣ p+1 := by
  simp only [used,mem_erase,Nat.mem_primeFactors]
  have : p+1 ≠ 0 := by omega
  tauto

/-- The search can preload 37, or 19,23,31, before starting at 4. No order
assumption between already open primes and future primes is required. -/
theorem least_consumes_open {O S : Finset ℕ} {p : ℕ} (hp : p∈S)
    (least : ∀ q∈S,p≤q) (pr : p.Prime) (p5 : 5≤p)
    (children : ∀ q∈S, ∀ c, c.Prime → c≠2 → c≠3 → c∣q+1 → c∈O∪S) :
    used p ⊆ O := by
  intro c hc
  obtain ⟨prime,c2,c3,div⟩ := used_iff.mp hc
  rcases mem_union.mp (children p hp c prime c2 c3 div) with old|future
  · exact old
  · have small := two_mul_le prime c2 pr (by omega) div
    have := least c future
    omega

/-- Squarefreeness of the odd factors other than 3 gives the exact
candidate shape, including the case with no simple factors. -/
theorem candidate_shape {p : ℕ}
    (square : ∀ c, c.Prime → c≠2 → c≠3 → ¬ c*c ∣ p+1) :
    p+1 = 2^(p+1).factorization 2 * 3^(cost p) * ∏ c∈used p,c := by
  classical
  let f := fun c : ℕ => c^(p+1).factorization c
  have all : (p+1).primeFactors ⊆ insert 2 (insert 3 (used p)) := by
    intro c hc
    by_cases e : c=2
    · simp [e]
    by_cases t : c=3
    · simp [t]
    exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨t,mem_erase.mpr ⟨e,hc⟩⟩))
  have same : ∏ c∈(p+1).primeFactors,f c = ∏ c∈insert 2 (insert 3 (used p)),f c := by
    apply Finset.prod_subset all
    intro c _ hn
    have zero : (p+1).factorization c=0 := Finsupp.notMem_support_iff.mp hn
    simp [f,zero]
  have first : 2 ∉ insert 3 (used p) := by simp [used]
  have second : 3 ∉ used p := by simp [used]
  have unweighted : ∏ c∈used p,f c = ∏ c∈used p,c := by
    apply prod_congr rfl
    intro c hc
    obtain ⟨pr,c2,c3,dv⟩ := used_iff.mp hc
    have positive := pr.factorization_pos_of_dvd (by omega : p+1≠0) dv
    have less : (p+1).factorization c < 2 := by
      by_contra! h
      have dbl := (pr.pow_dvd_iff_le_factorization (by omega : p+1≠0)).mpr h
      exact square c pr c2 c3 (by simpa only [pow_two] using dbl)
    simp [f,show (p+1).factorization c=1 by omega]
  calc
    p+1 = ∏ c∈(p+1).primeFactors,f c := Nat.prod_primeFactors_pow_factorization (by omega)
    _ = ∏ c∈insert 2 (insert 3 (used p)),f c := same
    _ = _ := by rw [prod_insert first,prod_insert second,unweighted]; simp [f,cost,mul_assoc]

/-- Erasing a chosen supplier removes each simple factor it consumed from
the open set. Unique supply prevents any remaining successor from using it. -/
theorem remaining_children {O S : Finset ℕ} {p : ℕ} (hp : p∈S)
    (children : ∀ q∈S, ∀ c, c.Prime → c≠2 → c≠3 → c∣q+1 → c∈O∪S)
    (unique : ∀ q∈S, ∀ r∈S, ∀ c, c.Prime → c≠2 → c≠3 → c∣q+1 → c∣r+1 → q=r) :
    ∀ q∈S.erase p, ∀ c, c.Prime → c≠2 → c≠3 → c∣q+1 →
      c∈insert p (O \ used p) ∪ S.erase p := by
  intro q hq c prime c2 c3 dv
  obtain ⟨ne,hs⟩ := mem_erase.mp hq
  rcases mem_union.mp (children q hs c prime c2 c3 dv) with old|future
  · refine mem_union_left _ (mem_insert_of_mem (mem_sdiff.mpr ⟨old,?_⟩))
    intro hu
    exact ne (unique q hs p hp c prime c2 c3 dv (used_iff.mp hu).2.2.2)
  · by_cases e : c=p
    · exact mem_union_left _ (mem_insert.mpr (Or.inl e))
    · exact mem_union_right _ (mem_erase.mpr ⟨e,future⟩)

end OMA.ElevenPartitionBridge

namespace OMA.ElevenPartitionBridge
open Finset

def denominator (b : ℕ) (O : Finset ℕ) := 257*3^b*(∏ c∈O,c)
def oddPart (p : ℕ) := 3^(cost p)*(∏ c∈used p,c)

theorem oddPart_pos (p : ℕ) : 0 < oddPart p :=
  Nat.mul_pos (by positivity) (Finset.prod_pos fun c hc => (used_iff.mp hc).1.pos)

/-- The exact division in the implementation is justified by the product
of the current open primes and the remaining three-adic budget. -/
theorem denominator_step {O : Finset ℕ} {p b : ℕ} (sub : used p ⊆ O)
    (fresh : p ∉ O) (budget : cost p ≤ b) :
    oddPart p ∣ denominator b O ∧
    (denominator b O / oddPart p)*p = denominator (b-cost p) (insert p (O \ used p)) := by
  have hp : 3^b = 3^(b-cost p)*3^(cost p) := by rw [←pow_add,Nat.sub_add_cancel budget]
  have hs : (∏ c∈O \ used p,c)*(∏ c∈used p,c) = ∏ c∈O,c := Finset.prod_sdiff sub
  have eq : denominator b O = denominator (b-cost p) (O \ used p)*oddPart p := by
    unfold denominator oddPart
    rw [←hs,hp]
    ring
  refine ⟨⟨_,eq.trans (Nat.mul_comm _ _)⟩,?_⟩
  rw [eq,Nat.mul_div_cancel _ (oddPart_pos p)]
  have fn : p∉O \ used p := fun h => fresh (mem_sdiff.mp h).1
  simp only [denominator,prod_insert fn]
  ring

def recipients (x : Pattern) := x.ones+x.twos+x.threes+x.fours+x.fives

/-- This identifies the number of paths charged by the C++ horizon to the
number of positive three-adic recipients in the actual remaining set. -/
theorem recipient_count (S : Finset ℕ) (small : ∀ p∈S,cost p ≤ 5) :
    recipients (partition S) = (S.filter (fun p => 3∣p+1)).card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [recipients,partition,count]
  | @insert p S hp ih =>
    have ih' := ih (fun q hq => small q (mem_insert_of_mem hq))
    have ple := small p (mem_insert_self _ _)
    have cases : cost p = 0 ∨ cost p = 1 ∨ cost p = 2 ∨ cost p = 3 ∨ cost p = 4 ∨ cost p = 5 := by omega
    have hd : 3∣p+1 ↔ 0<cost p := ⟨Nat.prime_three.factorization_pos_of_dvd (by omega),
      fun v => Nat.dvd_of_factorization_pos v.ne'⟩
    simp only [recipients,partition] at ih' ⊢
    simp only [count_insert hp,filter_insert]
    by_cases v : 3∣p+1
    · have pos := hd.mp v
      simp [v,hp,←ih']
      rcases cases with h|h|h|h|h|h <;> simp [h] at * <;> omega
    · have zero : cost p=0 := by have hn := mt hd.mpr v; omega
      simp [v,zero,ih']

theorem listed_once : presentPatterns.Nodup ∧ absentPatterns.Nodup := by decide

end OMA.ElevenPartitionBridge

namespace OMA.ElevenPartitionBridge
open Finset

/-- Every state records the unexpanded actual prime set. The integer equation,
rather than the output of an external program, constrains each transition. -/
structure State (a z b : ℕ) (O S : Finset ℕ) : Prop where
  old : ∀ r∈O,r.Prime ∧ 5≤r
  future : ∀ r∈S,r.Prime ∧ 5≤r
  disjoint : Disjoint O S
  no257 : ∀ r∈S,¬257∣r+1
  total : ∑ r∈S,cost r = b
  balance : (2^a+1)*2^z*(∏ r∈S,(r+1)) = 2^(a+1)*denominator b O*(∏ r∈S,r)

private theorem ordinary_budget {a z b c : ℕ} {O S : Finset ℕ}
    (state : State a z b O S) (pr : c.Prime) (c2 : c≠2) (c3 : c≠3) (c257 : c≠257) :
    ∑ r∈S,(r+1).factorization c ≤ if c∈O∪S then 1 else 0 := by
  let P := O∪S
  have primes (r : ℕ) (hr : r∈P) : r.Prime := by
    rcases mem_union.mp hr with ho|hs
    · exact (state.old r ho).1
    · exact (state.future r hs).1
  have prodpos : (∏ r∈P,r) ≠ 0 := (Finset.prod_pos (fun r hr => (primes r hr).pos)).ne'
  have incpos : (∏ r∈S,(r+1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun _ _ => by omega)
  have countP : (∏ r∈P,r).factorization c = if c∈P then 1 else 0 := by
    rw [Nat.factorization_prod_apply (fun r hr => (primes r hr).ne_zero)]
    calc
      _ = ∑ r∈P, if r=c then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro r hr
        simp [(primes r hr).factorization,Finsupp.single_apply,eq_comm]
      _ = _ := by simp
  have nodiv : ¬c ∣ 2^(a+1)*257*3^b := by
    intro dv
    rcases pr.dvd_mul.mp dv with v|v
    · rcases pr.dvd_mul.mp v with t|t
      · exact c2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow t))
      · exact c257 ((Nat.prime_dvd_prime_iff_eq pr (by norm_num : Nat.Prime 257)).mp t)
    · exact c3 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_three).mp (pr.dvd_of_dvd_pow v))
  have eq : (2^a+1)*2^z*(∏ r∈S,(r+1)) = (2^(a+1)*257*3^b)*(∏ r∈P,r) := by
    rw [state.balance,show (∏r∈P,r)=(∏r∈O,r)*(∏r∈S,r) from prod_union state.disjoint]
    unfold denominator
    ring
  have valuations := congrArg (fun x : ℕ => x.factorization c) eq
  rw [Nat.factorization_mul (by positivity : (2^a+1)*2^z≠0) incpos,
    Nat.factorization_mul (by positivity : 2^(a+1)*257*3^b≠0) prodpos,
    Finsupp.add_apply,Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd nodiv,
    zero_add,countP,Nat.factorization_prod_apply (fun _ _ => by omega)] at valuations
  change _ ≤ if c∈P then 1 else 0
  omega

/-- The right side of the exact state equation contains every open or future
ordinary prime just once. This rules out both repeated use and squares. -/
theorem graph {a z b : ℕ} {O S : Finset ℕ} (state : State a z b O S) :
    (∀ p∈S, ∀ c, c.Prime → c≠2 → c≠3 → c∣p+1 → c∈O∪S) ∧
    (∀ p∈S, ∀ q∈S, ∀ c, c.Prime → c≠2 → c≠3 → c∣p+1 → c∣q+1 → p=q) ∧
    (∀ p∈S, ∀ c, c.Prime → c≠2 → c≠3 → ¬ c*c∣p+1) := by
  have one {c p : ℕ} (hp : p∈S) (pr : c.Prime) (c2 : c≠2) (c3 : c≠3) (dv : c∣p+1) :=
    ordinary_budget state pr c2 c3 (fun he => state.no257 p hp (he ▸ dv))
  have bound {c p : ℕ} (hp : p∈S) : (p+1).factorization c ≤ ∑ r∈S,(r+1).factorization c :=
    Finset.single_le_sum (f := fun r => (r+1).factorization c) (fun _ _ => Nat.zero_le _) hp
  refine ⟨?_,?_,?_⟩
  · intro p hp c pr c2 c3 dv
    by_contra hn
    have l := one hp pr c2 c3 dv
    have h := bound (c:=c) hp
    have pos := pr.factorization_pos_of_dvd (by omega : p+1≠0) dv
    rw [if_neg hn] at l
    omega
  · intro p hp q hq c pr c2 c3 vp vq
    by_contra hn
    have l := one hp pr c2 c3 vp
    have ppos := pr.factorization_pos_of_dvd (by omega : p+1≠0) vp
    have qpos := pr.factorization_pos_of_dvd (by omega : q+1≠0) vq
    have erased := Finset.single_le_sum (f := fun r => (r+1).factorization c)
      (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨Ne.symm hn,hq⟩ : q ∈ S.erase p)
    rw [← add_sum_erase S (fun r => (r+1).factorization c) hp] at l
    split at l <;> omega
  · intro p hp c pr c2 c3 sq
    have l := one hp pr c2 c3 ((dvd_mul_right c c).trans sq)
    have h := bound (c:=c) hp
    have high := (pr.pow_dvd_iff_le_factorization (by omega : p+1≠0)).mp
      (show c^2 ∣ p+1 by simpa only [pow_two] using sq)
    split at l <;> omega

theorem advance {a z b p : ℕ} {O S : Finset ℕ} (state : State a z b O S)
    (hp : p∈S) (least : ∀ q∈S,p≤q) :
    0<(p+1).factorization 2 ∧
    used p ⊆ O ∧
    p+1 = 2^(p+1).factorization 2 * oddPart p ∧
    oddPart p ∣ denominator b O ∧
    (denominator b O / oddPart p)*p = denominator (b-cost p) (insert p (O \ used p)) ∧
    State a (z+(p+1).factorization 2) (b-cost p) (insert p (O \ used p)) (S.erase p) := by
  obtain ⟨closure,_,sq⟩ := graph state
  obtain ⟨pr,p5⟩ := state.future p hp
  have odd := (pr.eq_two_or_odd).resolve_left (by omega)
  have even : 2∣p+1 := by omega
  have two := Nat.prime_two.factorization_pos_of_dvd (by omega : p+1≠0) even
  have sub := least_consumes_open hp least pr p5 closure
  have shape : p+1 = 2^(p+1).factorization 2 * oddPart p := by
    simpa only [oddPart,mul_assoc] using candidate_shape (sq p hp)
  have cb := (Finset.single_le_sum (f := cost) (fun _ _ => Nat.zero_le _) hp).trans state.total.le
  obtain ⟨div,dstep⟩ := denominator_step sub (fun ho => Finset.disjoint_left.mp state.disjoint ho hp) cb
  have next := erase_balance hp shape (oddPart_pos p) div state.balance
  rw [dstep] at next
  refine ⟨two,sub,shape,div,dstep,?_,?_,?_,?_,?_,next⟩
  · intro q hq
    rcases mem_insert.mp hq with rfl|ho
    · exact state.future _ hp
    · exact state.old _ (mem_sdiff.mp ho).1
  · exact fun q hq => state.future q (mem_of_mem_erase hq)
  · apply Finset.disjoint_left.mpr
    intro q old future
    rcases mem_insert.mp old with rfl|ho
    · exact (mem_erase.mp future).1 rfl
    · exact Finset.disjoint_left.mp state.disjoint (mem_sdiff.mp ho).1 (mem_of_mem_erase future)
  · exact fun q hq => state.no257 q (mem_of_mem_erase hq)
  · have h := state.total
    rw [← add_sum_erase S cost hp] at h
    omega

end OMA.ElevenPartitionBridge

namespace OMA.ElevenPartitionBridge
open Finset

abbrev InitialPrime (T : Finset ℕ) :=
  ∀ p∈T,p.Prime ∧ p≠2 ∧ p∉({3,5,7,11,17,19,43,67,83,257,331,661}:Finset ℕ)

private theorem initial_prime {T : Finset ℕ} (h : InitialPrime T) {p : ℕ} (hp : p∈T) :
    p.Prime ∧ 5 ≤ p := by
  obtain ⟨pr,n2,excluded⟩ := h p hp
  have n3 : p≠3 := fun he => excluded (by rw [he]; decide)
  have n4 : p≠4 := fun he => (by have hh : (4:ℕ).Prime := he ▸ pr; norm_num at hh)
  exact ⟨pr,by have := pr.two_le; omega⟩

theorem present_state {a : ℕ} {T : Finset ℕ} (h : InitialPrime T)
    (bal : ElevenPartitionStart.balance a T) (no257 : ∀ p∈T,¬257∣p+1)
    (budget : ∑p∈T,cost p=5) (h37 : 37∈T) :
    State a 22 5 {37} (T.erase 37) ∧ partition (T.erase 37) ∈ presentPatterns := by
  obtain ⟨eq,sum⟩ := ElevenPartitionStart.present_root bal budget h37
  refine ⟨⟨?_,fun p hp => initial_prime h (mem_of_mem_erase hp),?_,
    fun p hp => no257 p (mem_of_mem_erase hp),sum,?_⟩,(present bal budget h37).2⟩
  · intro p hp
    have := mem_singleton.mp hp
    subst p; decide
  · simp
  · simpa only [show denominator 5 {37}=2310687 by decide] using eq

theorem absent_state {a : ℕ} {T : Finset ℕ} (h : InitialPrime T)
    (bal : ElevenPartitionStart.balance a T) (no257 : ∀ p∈T,¬257∣p+1)
    (budget : ∑p∈T,cost p=5) (h23 : 23∈T) (h31 : 31∈T) :
    let S := (T.erase 23).erase 31
    State a 29 4 {19,23,31} S ∧ partition S ∈ absentPatterns := by
  obtain ⟨eq,sum⟩ := ElevenPartitionStart.absent_root bal budget h23 h31
  let S := (T.erase 23).erase 31
  have inc : S⊆T := fun _ hp => mem_of_mem_erase (mem_of_mem_erase hp)
  refine ⟨⟨?_,fun _ hp => initial_prime h (inc hp),?_,fun p hp => no257 p (inc hp),sum,?_⟩,
    (absent bal budget h23 h31).2⟩
  · intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> decide
  · apply Finset.disjoint_left.mpr
    intro p ho hf
    simp only [mem_insert,mem_singleton] at ho
    rcases ho with rfl|rfl|rfl
    · exact (h 19 (inc hf)).2.2 (by decide)
    · exact (mem_erase.mp (mem_of_mem_erase hf)).1 rfl
    · exact (mem_erase.mp hf).1 rfl
  · simpa only [show denominator 4 {19,23,31}=282007899 by decide] using eq

/-- An empty actual remainder necessarily triggers the recorded exact-terminal
condition. The census requires the count of such terminal hits to be zero. -/
theorem terminal {a z b : ℕ} {O : Finset ℕ} (ha : 0<a) (state : State a z b O ∅) :
    b=0 ∧ z=a+1 ∧ denominator b O=2^a+1 ∧ 2*denominator b O-2^z=2 := by
  have bzero : b=0 := by simpa using state.total.symm
  have nodvd : ¬2 ∣ denominator b O := by
    intro h
    rcases Nat.prime_two.dvd_mul.mp h with v|v
    · rcases Nat.prime_two.dvd_mul.mp v with w|w
      · exact (by decide : ¬2∣257) w
      · exact (by decide : ¬2∣3) (Nat.prime_two.dvd_of_dvd_pow w)
    · obtain ⟨p,hp,dv⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).mp v
      have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (state.old p hp).1).mp dv
      have := (state.old p hp).2
      omega
  have E : (2^a+1)*2^z=2^(a+1)*denominator b O := by simpa using state.balance
  have nodvd1 : ¬2∣2^a+1 := by
    have even : 2∣(2:ℕ)^a := dvd_pow_self _ (by omega)
    omega
  have hd : denominator b O≠0 := fun he => nodvd (by simp [he])
  have val := congrArg (fun n : ℕ => n.factorization 2) E
  simp [Nat.factorization_mul (show 2^a+1≠0 by omega) (show (2:ℕ)^z≠0 by positivity),
    Nat.factorization_mul (show (2:ℕ)^(a+1)≠0 by positivity) hd,
    Nat.factorization_eq_zero_of_not_dvd nodvd1,Nat.factorization_eq_zero_of_not_dvd nodvd,
    Nat.factorization_pow,Nat.prime_two.factorization] at val
  have zeq : z=a+1 := val
  rw [zeq,mul_comm (2^a+1)] at E
  have deq : denominator b O = 2^a+1 := (Nat.eq_of_mul_eq_mul_left (by positivity) E).symm
  refine ⟨bzero,zeq,deq,?_⟩
  rw [zeq,deq,pow_succ]
  omega

end OMA.ElevenPartitionBridge

namespace ElevenCensusState

def W (p : ℕ) : ℚ := ((p:ℚ)+1)/p
theorem lower_prime (N D p : ℕ) (upper : N*(p+1)<2*D*p) :
    N/(2*D-N)<p := by
  have same : N<2*D := by
    by_contra! rev
    have := Nat.mul_le_mul_right p rev
    nlinarith
  apply (Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt same)).mpr
  rw [Nat.mul_sub]
  have bound : p*N+N<p*(2*D) := by nlinarith only [upper]
  omega
theorem from_integer_balance (H V N D : ℕ) (T : Finset ℕ) (le : H≤V) (hd : 0<D)
    (positive : ∀ p∈T, 0<p)
    (balance : (V+1)*N*(∏ p∈T, (p+1)) = 2*V*D*(∏ p∈T, p)) :
    2*(D:ℚ)*(H:ℚ)/((H:ℚ)+1) ≤ (N:ℚ)*∏ p∈T, W p ∧
    (N:ℚ)*∏ p∈T, W p < 2*D := by
  let A : ℚ := ∏p∈T, ((p:ℚ)+1)
  let B : ℚ := ∏p∈T, (p:ℚ)
  have hB : 0<B := Finset.prod_pos (fun p hp => by exact_mod_cast positive p hp)
  have bal : ((V:ℚ)+1)*N*A = 2*V*D*B := by
    have cast := congrArg (Nat.cast : ℕ → ℚ) balance
    push_cast at cast
    exact cast
  have exact : (N:ℚ)*∏p∈T, W p = 2*(V:ℚ)*D/((V:ℚ)+1) := by
    change (N:ℚ)*∏p∈T, (((p:ℚ)+1)/(p:ℚ)) = _
    rw [Finset.prod_div_distrib]
    change (N:ℚ)*(A/B) = _
    apply (eq_div_iff (by positivity : (V:ℚ)+1≠0)).mpr
    apply (mul_left_inj' (ne_of_gt hB)).mp
    field_simp [ne_of_gt hB]
    linarith only [bal,show (N:ℚ)*A*((V:ℚ)+1) = ((V:ℚ)+1)*N*A by ring]
  rw [exact]
  have hD : (0:ℚ)<D := by exact_mod_cast hd
  have hle : (H:ℚ)≤V := by exact_mod_cast le
  constructor
  · apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hle hD.le]
  · apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith
end ElevenCensusState

/- Candidate-specific path inequality for the exponent-eleven census. The underlying
finite path argument follows PR #42675 and the Graham path inequality path_bound.
The open set need not be a prefix of the complete ordered support. -/
namespace ElevenForest
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
def AW (p : Nat) : ℚ := 1 + 1 / (p : ℚ)
def BW (p : Nat) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)
private theorem aw_ge (p : Nat) : 1 ≤ AW p := by
  unfold AW
  exact le_add_of_nonneg_right (by positivity)
private theorem aw_pos (p : Nat) : 0 < AW p := by
  have := aw_ge p
  linarith
private theorem bw_ge {p : Nat} (hp : 2 ≤ p) : 1 ≤ BW p :=
  (aw_ge p).trans (one_add_le_B hp)
private theorem bw_pos {p : Nat} (hp : 2 ≤ p) : 0 < BW p := by
  have := bw_ge hp
  linarith
private theorem child_lt {p c : Nat} (hp : p.Prime) (hp2 : p ≠ 2)
    (hc : c.Prime) (hc2 : c ≠ 2) (hd : c ∣ p+1) : c < p := by
  have hh := two_mul_le hc hc2 hp hp2 hd
  have hc' := hc.two_le
  omega

/-- Once every possible supplier of an open prime r has been proved at least L r,
its remaining path costs at most BW (L r). All other paths start at Mersenne
primes or primes with successor supported on two and three. -/
theorem weight_by_roots (O T : Finset ℕ) (L : ℕ → ℕ) (smooth mers : ℚ)
    (hO : ∀ p ∈ O, p.Prime ∧ 5 ≤ p)
    (hT : ∀ p ∈ T, p.Prime ∧ 5 ≤ p)
    (hdis : Disjoint O T)
    (hchildren : ∀ p ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 → c ∈ O ∪ T)
    (hunique : ∀ p ∈ T, ∀ p' ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 →
        c ∣ p+1 → c ∣ p'+1 → p = p')
    (hL : ∀ r ∈ O, 2 ≤ L r)
    (hsupplier : ∀ r ∈ O, ∀ p ∈ T, r ∣ p+1 → L r ≤ p)
    (hsmooth : ∀ R ⊆ T, (∀ p ∈ R, 3 ∣ p+1 ∧ ∃ k j : ℕ, p+1 = 2^k*3^j) →
        ∏ p ∈ R, BW p ≤ smooth)
    (hmers : ∀ R ⊆ T, (∀ p ∈ R, ∃ k : ℕ, p+1 = 2^k) →
        ∏ p ∈ R, BW p ≤ mers) :
    (∏ p ∈ T, AW p) ≤ (∏ r ∈ O, BW (L r)) * (smooth * mers) := by
  classical
  have hnot : ∀ p ∈ T, p ∉ O := fun p hp ho => Finset.disjoint_left.mp hdis ho hp
  obtain ⟨g,hg⟩ := exists_child ({3} : Finset Nat)
  let f : Nat → Nat := fun p => if p ∈ O then 1 else g p
  let β : Nat → ℚ := fun p => if p ∈ O then AW p * BW (L p) else BW p
  have hmem : ∀ p ∈ O ∪ T, 5 ≤ p := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact (hO p hp).2
    · exact (hT p hp).2
  have hone : 1 ∉ O ∪ T := fun hh => by have := hmem 1 hh; omega
  have hf : ∀ p ∈ T, f p = g p := fun p hp => if_neg (hnot p hp)
  have hchild : ∀ p ∈ T, g p ≠ 1 → g p ∈ O ∪ T := by
    intro p hp hne
    obtain ⟨hpr,h2,h3⟩ := (hg p).2.2.1 hne
    exact hchildren p hp _ hpr h2 (by simpa using h3) (hg p).1
  have hβ : ∀ p ∈ O ∪ T, AW p ≤ β p := by
    intro p hp
    by_cases ho : p ∈ O
    · change AW p ≤ if p ∈ O then AW p * BW (L p) else BW p
      rw [if_pos ho]
      have hb := bw_ge (hL p ho)
      nlinarith [mul_nonneg (aw_pos p).le (sub_nonneg.mpr hb)]
    · simpa [β,ho,AW,BW] using (one_add_le_B (p := p) (by have := hmem p hp; omega))
  have hpath := path_bound f β (O ∪ T).card (O ∪ T) rfl
    (fun p hp => by have := hmem p hp; omega)
    (fun p hp hfp => by
      have ho : p ∉ O := by
        intro ho
        exact hone (by simpa [f,ho] using hfp)
      have ht := (Finset.mem_union.mp hp).resolve_left ho
      have hne : g p ≠ 1 := fun he => hone (by simpa [f,ho,he] using hfp)
      obtain ⟨hc,hc2,_⟩ := (hg p).2.2.1 hne
      rw [hf p ht]
      exact child_lt (hT p ht).1 (by have := hmem p hp; omega) hc hc2 (hg p).1)
    (fun p hp p' hp' hfp he => by
      have ho : p ∉ O := by
        intro ho
        exact hone (by simpa [f,ho] using hfp)
      have ho' : p' ∉ O := by
        intro ho'
        have hfp' : f p' ∈ O ∪ T := he ▸ hfp
        exact hone (by simpa [f,ho'] using hfp')
      have ht := (Finset.mem_union.mp hp).resolve_left ho
      have ht' := (Finset.mem_union.mp hp').resolve_left ho'
      have hne : g p ≠ 1 := fun hh => hone (by simpa [f,ho,hh] using hfp)
      obtain ⟨hc,hc2,hc3⟩ := (hg p).2.2.1 hne
      have he' : g p = g p' := by simpa [f,ho,ho'] using he
      exact hunique p ht p' ht' _ hc hc2 (by simpa using hc3) (hg p).1 (by rw [he']; exact (hg p').1))
    (fun p hp => hβ p hp)
    (fun p hp hfp => by
      have ho : p ∉ O := by
        intro ho
        exact hone (by simpa [f,ho] using hfp)
      have ht := (Finset.mem_union.mp hp).resolve_left ho
      have hne : g p ≠ 1 := fun hh => hone (by simpa [f,ho,hh] using hfp)
      obtain ⟨hc,hc2,_⟩ := (hg p).2.2.1 hne
      have hd := two_mul_le hc hc2 (hT p ht).1 (by have := hmem p hp; omega) (hg p).1
      rw [hf p ht]
      change AW (g p) * β p ≤ β (g p)
      rw [show β p = BW p from if_neg ho]
      by_cases hco : g p ∈ O
      · rw [show β (g p) = AW (g p) * BW (L (g p)) from if_pos hco]
        have hmax : L (g p) ≤ p := hsupplier _ hco _ ht (hg p).1
        exact mul_le_mul_of_nonneg_left (B_anti (hL _ hco) hmax) (aw_pos _).le
      · rw [show β (g p) = BW (g p) from if_neg hco]
        exact B_step hc.two_le hd)
  let R := T.filter (fun p => g p = 1)
  have hroot : (O ∪ T).filter (fun p => f p ∉ O ∪ T) = O ∪ R := by
    ext p
    constructor
    · intro hp
      obtain ⟨hp,hn⟩ := Finset.mem_filter.mp hp
      apply Finset.mem_union.mpr
      rcases Finset.mem_union.mp hp with ho | ht
      · exact Or.inl ho
      · right
        apply Finset.mem_filter.mpr
        refine ⟨ht,?_⟩
        by_contra he
        exact hn (by rw [hf p ht]; exact hchild p ht he)
    · intro hp
      apply Finset.mem_filter.mpr
      rcases Finset.mem_union.mp hp with ho | hr
      · exact ⟨Finset.mem_union.mpr (Or.inl ho),by simpa [f,ho] using hone⟩
      · obtain ⟨ht,hg1⟩ := Finset.mem_filter.mp hr
        exact ⟨Finset.mem_union.mpr (Or.inr ht),by rw [hf p ht,hg1]; exact hone⟩
  have hR : R ⊆ T := Finset.filter_subset _ _
  have hdisR : Disjoint O R := Finset.disjoint_left.mpr (fun p hp hr =>
    Finset.disjoint_left.mp hdis hp (hR hr))
  have hBO : (∏ p ∈ O, β p) =
      (∏ p ∈ O, AW p) * ∏ p ∈ O, BW (L p) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun p hp => if_pos hp)
  have hBR : (∏ p ∈ R, β p) = ∏ p ∈ R, BW p := by
    exact Finset.prod_congr rfl (fun p hp => if_neg (hnot p (hR hp)))
  change (∏ p ∈ O ∪ T, AW p) ≤ ∏ p ∈ (O ∪ T).filter (fun p => f p ∉ O ∪ T), β p at hpath
  rw [hroot, Finset.prod_union hdis, Finset.prod_union hdisR, hBO,hBR] at hpath
  have hOpos : 0 < ∏ p ∈ O, AW p := Finset.prod_pos (fun p _ => aw_pos p)
  have hTbound : (∏ p ∈ T, AW p) ≤
      (∏ p ∈ O, BW (L p)) * ∏ p ∈ R, BW p := by
    apply le_of_mul_le_mul_left _ hOpos
    rwa [← mul_assoc]
  let R3 := R.filter (fun p => 3 ∣ p+1)
  let RM := R.filter (fun p => ¬ 3 ∣ p+1)
  have hR3 : R3 ⊆ T := (Finset.filter_subset _ _).trans hR
  have hRM : RM ⊆ T := (Finset.filter_subset _ _).trans hR

  have hb3 : (∏ p ∈ R3, BW p) ≤ smooth := by
    apply hsmooth R3 hR3
    intro p hp
    have hr := (Finset.mem_filter.mp hp).1
    have hg1 := (Finset.mem_filter.mp hr).2
    refine ⟨(Finset.mem_filter.mp hp).2, two_pow_mul_pow_of_odd_primes_eq (by omega) ?_⟩
    intro c hc hc2 hd
    simpa using (hg p).2.1 hg1 c hc hc2 hd
  have hbM : (∏ p ∈ RM, BW p) ≤ mers := by
    apply hmers RM hRM
    intro p hp
    have hr := (Finset.mem_filter.mp hp).1
    have hg1 := (Finset.mem_filter.mp hr).2
    have h3 := (Finset.mem_filter.mp hp).2
    apply two_pow_of_no_odd_prime
    intro c hc hc2 hd
    have hc3 : c = 3 := by simpa using (hg p).2.1 hg1 c hc hc2 hd
    exact h3 (hc3 ▸ hd)
  have hsplit : (∏ p ∈ R, BW p) =
      (∏ p ∈ R3, BW p) * ∏ p ∈ RM, BW p :=
    (Finset.prod_filter_mul_prod_filter_not R (fun p => 3 ∣ p+1) BW).symm
  have hRMnonneg : 0 ≤ ∏ p ∈ RM, BW p :=
    Finset.prod_nonneg (fun p hp => (bw_pos (by have := (hT p (hRM hp)).2; omega)).le)
  have hsmoothnonneg : 0 ≤ smooth := by
    apply le_trans _ hb3
    exact Finset.prod_nonneg (fun p hp => (bw_pos (by have := (hT p (hR3 hp)).2; omega)).le)
  have hRcap : (∏ p ∈ R, BW p) ≤ smooth * mers := by
    rw [hsplit]
    exact mul_le_mul hb3 hbM hRMnonneg hsmoothnonneg
  exact hTbound.trans (mul_le_mul_of_nonneg_left hRcap
    (Finset.prod_nonneg (fun p hp => (bw_pos (hL p hp)).le)))

/-- Bound the contribution of at most this many distinct roots in one valuation class,
using its smallest eligible candidate values and a common bound for the rest. -/
def rootCap (floor : ℕ) : ℕ → List ℕ → ℚ
  | 0, _ => 1
  | b+1, [] => BW floor ^ (b+1)
  | b+1, y::ys => BW y * rootCap floor b ys

private theorem rootCap_one {floor : ℕ} (hf : 2 ≤ floor) (b : ℕ) (es : List ℕ)
    (he : ∀ p ∈ es, 2 ≤ p) : 1 ≤ rootCap floor b es := by
  induction b generalizing es with
  | zero => simp [rootCap]
  | succ b ih =>
    cases es with
    | nil => exact one_le_pow₀ (bw_ge hf)
    | cons y ys =>
      exact one_le_mul_of_one_le_of_one_le (bw_ge (he y (by simp)))
        (ih ys (fun p hp => he p (by simp [hp])))

theorem rootCap_sound {floor : ℕ} (hf : 2 ≤ floor) (b : ℕ) (es : List ℕ) (R : Finset ℕ)
    (he : ∀ p ∈ es, 2 ≤ p ∧ p ≤ floor) (horder : es.Pairwise (· ≤ ·))
    (hcard : R.card ≤ b) (hcover : ∀ p ∈ R, p ∈ es ∨ floor ≤ p) :
    ∏ p ∈ R, BW p ≤ rootCap floor b es := by
  classical
  induction b generalizing es R with
  | zero =>
    have hr : R = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [hr,rootCap]
  | succ b ih =>
    cases es with
    | nil =>
      apply prod_le_pow_of_card (bw_ge hf) _ hcard
      intro q hq
      have hh : floor ≤ q := by simpa using hcover q hq
      exact ⟨(bw_pos (hf.trans hh)).le, B_anti hf hh⟩
    | cons y ys =>
      have hy := he y (by simp)
      have hys : ∀ t ∈ ys, 2 ≤ t ∧ t ≤ floor := fun t ht => he t (by simp [ht])
      obtain ⟨hord,htail⟩ := List.pairwise_cons.mp horder
      by_cases hnon : R.Nonempty
      · obtain ⟨q,hq,hpick⟩ : ∃ q ∈ R, y ∈ R → q = y := by
          by_cases h : y ∈ R
          · exact ⟨y,h,fun _ => rfl⟩
          · obtain ⟨q,hq⟩ := hnon
            exact ⟨q,hq,fun hyR => (h hyR).elim⟩
        have hyq : y ≤ q := by
          rcases hcover q hq with h | hfar
          · rcases List.mem_cons.mp h with eq | ht
            · exact le_of_eq eq.symm
            · exact hord _ ht
          · exact hy.2.trans hfar
        have hnext := ih ys (R.erase q) hys htail (by
          rw [Finset.card_erase_of_mem hq]; omega) (by
          intro p hp
          obtain ⟨hne,hpr⟩ := Finset.mem_erase.mp hp
          rcases hcover p hpr with hi | hfar
          · rcases List.mem_cons.mp hi with hy' | ht
            · subst p
              exact (hne (hpick hpr).symm).elim
            · exact Or.inl ht
          · exact Or.inr hfar)
        rw [← Finset.mul_prod_erase R BW hq]
        apply mul_le_mul (B_anti hy.1 hyq) hnext _ (bw_pos hy.1).le
        apply Finset.prod_nonneg
        intro p hp
        rcases hcover p (Finset.mem_of_mem_erase hp) with hh | hh
        · exact (bw_pos (he p hh).1).le
        · exact (bw_pos (hf.trans hh)).le
      · have hr : R = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnon
        rw [hr, Finset.prod_empty]
        exact rootCap_one hf _ _ fun p hp => (he p hp).1


end ElevenForest

namespace ElevenForest
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

theorem geometric_far_weight (O T : Finset ℕ) (C b : ℕ) (c4 : 4≤C)
    (hO : ∀ p ∈ O, p.Prime ∧ 5 ≤ p) (hT : ∀ p ∈ T, p.Prime ∧ 5 ≤ p)
    (hdis : Disjoint O T)
    (hchildren : ∀ p ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 → c ∈ O ∪ T)
    (hunique : ∀ p ∈ T, ∀ p' ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 → c ∣ p'+1 → p=p')
    (hcost : (T.filter (fun p => 3 ∣ p+1)).card ≤ b) (far : ∀ p ∈ T, C<p) :
    (∏ p ∈ T, AW p) ≤ (((C:ℚ)+2)/(C:ℚ))^(O.card+b) * (((C:ℚ)+1)/((C:ℚ)-3)) := by
  classical
  let X := C+1
  let M := ((C:ℚ)+1)/((C:ℚ)-3)
  have x2 : 2≤X := by dsimp [X]; omega
  have graph := weight_by_roots O T (fun _ => X) ((BW X)^b) M hO hT hdis hchildren hunique
    (fun _ _ => x2) (fun _ _ p hp _ => by have := far p hp; dsimp [X]; omega) (by
      intro R hr smooth
      apply prod_le_pow_of_card (bw_ge x2)
      · intro p hp
        have hle : X≤p := by have := far p (hr hp); dsimp [X]; omega
        exact ⟨(bw_pos (x2.trans hle)).le,B_anti x2 hle⟩
      · refine (Finset.card_le_card ?_).trans hcost
        intro p hp
        exact Finset.mem_filter.mpr ⟨hr hp,(smooth p hp).1⟩) (by
      intro R hr mers
      apply tail_bound R.card R C rfl c4 (fun p hp => (far p (hr hp)).le)
      intro p hp q hq lt
      obtain ⟨k,hk⟩ := mers p hp
      obtain ⟨l,hl⟩ := mers q hq
      have kl : k<l := by
        by_contra! hn
        have := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) hn
        omega
      have pw := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : k+1≤l)
      rw [pow_succ] at pw
      omega)
  have bval : BW X = ((C:ℚ)+2)/(C:ℚ) := by
    unfold BW X
    push_cast
    congr 1 <;> ring
  simpa only [Finset.prod_const, bval, ←mul_assoc, ←pow_add, M] using graph

end ElevenForest

/- The integer horizon in the exponent-eleven partition search. -/
namespace ElevenHorizon

def horizon (H D N h : ℕ) : ℕ :=
  let G := 2*H*D - (H+1)*N
  let A := (2*h+4)*(2*H*D)
  (A+G-1)/G+1

theorem horizon_mul (H D N h : ℕ) (hg : (H+1)*N < 2*H*D) :
    (2*h+4)*(2*H*D) < (horizon H D N h + 1)*(2*H*D - (H+1)*N) := by
  let G := 2*H*D - (H+1)*N
  let A := (2*h+4)*(2*H*D)
  have pos : 0<G := Nat.sub_pos_of_lt hg
  have hle : A ≤ A+G-1 := by omega
  have hdiv : A/G ≤ (A+G-1)/G := Nat.div_le_div_right hle
  have hlt : A < G*(A/G+1) := Nat.lt_mul_div_succ _ pos
  change A < ((A+G-1)/G+1+1)*G
  rw [Nat.mul_comm _ G]
  exact hlt.trans_le (Nat.mul_le_mul_left G (by omega))

theorem path_cap (X : ℚ) (h : ℕ) (hx : 4<X) :
    (X-(2*(h:ℚ)+4))*((X+1)/(X-1))^h ≤ X-4 := by
  have step (A : ℚ) (ha : 0≤A) : (X-A-2)*((X+1)/(X-1)) ≤ X-A := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by linarith : 0<X-1)).mpr
    nlinarith
  have hp : 0≤(X+1)/(X-1) := div_nonneg (by linarith) (by linarith)
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Nat.cast_succ, pow_succ]
    calc
      _ = ((X-(2*(h:ℚ)+4)-2)*((X+1)/(X-1)))*((X+1)/(X-1))^h := by ring
      _ ≤ (X-(2*(h:ℚ)+4))*((X+1)/(X-1))^h :=
        mul_le_mul_of_nonneg_right (step _ (by positivity)) (pow_nonneg hp _)
      _ ≤ X-4 := ih

theorem no_solution_beyond (H D N h : ℕ) (hd : 0<D) (hH : 0<H) (hn : 0<N)
    (gap : (H+1)*N < 2*H*D) (W : ℚ)
    (hcap : let X : ℚ := horizon H D N h+1
        W ≤ ((X+1)/(X-1))^h * (X/(X-4))) :
    (N:ℚ)*W < 2*D*(H:ℚ)/((H:ℚ)+1) := by
  let X : ℚ := (horizon H D N h : ℚ)+1
  let A : ℚ := 2*(h:ℚ)+4
  let B : ℚ := 2*(H:ℚ)*(D:ℚ)
  let Y : ℚ := ((H:ℚ)+1)*(N:ℚ)
  have hx : 0<X := by dsimp [X]; positivity
  have hy : 0<Y := by dsimp [Y]; positivity
  have hb : 0<B := by dsimp [B]; positivity
  have hh := horizon_mul H D N h gap
  have cast : (2*(h:ℚ)+4)*(2*(H:ℚ)*D) < ((horizon H D N h:ℚ)+1)*((2*(H:ℚ)*D)-((H:ℚ)+1)*N) := by
    have hh' : (((2*h+4)*(2*H*D) : ℕ) : ℚ) <
      (((horizon H D N h+1)*(2*H*D-(H+1)*N) : ℕ) : ℚ) := by exact_mod_cast hh
    push_cast [Nat.cast_sub gap.le] at hh'
    exact hh'
  have gap' : A*B < X*(B-Y) := cast
  have xy : X*Y>0 := mul_pos hx hy
  have hab : A*B < X*B := by nlinarith only [gap',xy]
  have xa : A < X := (mul_lt_mul_iff_left₀ hb).mp hab
  have ax4 : 4≤A := by dsimp [A]; linarith [show (0:ℚ) ≤ (h:ℚ) by positivity]
  have x4 : 4<X := ax4.trans_lt xa
  have cp : (X-A)*((X+1)/(X-1))^h ≤ X-4 := path_cap X h x4
  have wpre : W ≤ ((X+1)/(X-1))^h * (X/(X-4)) := hcap
  have wp : (X-A)*W ≤ X := calc
    _ ≤ (X-A)*(((X+1)/(X-1))^h*(X/(X-4))) := mul_le_mul_of_nonneg_left wpre (sub_nonneg.mpr xa.le)
    _ = ((X-A)*((X+1)/(X-1))^h)*(X/(X-4)) := (mul_assoc _ _ _).symm
    _ ≤ (X-4)*(X/(X-4)) := mul_le_mul_of_nonneg_right cp (div_nonneg hx.le (by linarith))
    _ = X := by field_simp [ne_of_gt (sub_pos.mpr x4)]
  have help := mul_le_mul_of_nonneg_left wp hy.le
  have cmp : (Y*W)*(X-A) < B*(X-A) := by nlinarith only [gap',help]
  have final : Y*W < B := (mul_lt_mul_iff_left₀ (sub_pos.mpr xa)).mp cmp
  apply (lt_div_iff₀ (by positivity : 0<(H:ℚ)+1)).mpr
  dsimp [Y,B] at final
  linarith only [final,show (N:ℚ)*W*((H:ℚ)+1) = ((H:ℚ)+1)*N*W by ring,
    show 2*(D:ℚ)*(H:ℚ) = 2*(H:ℚ)*D by ring]

end ElevenHorizon

/- The dyadic Mersenne tail used in the whole-branch integer census. -/
namespace Core243Large
open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

def dyadicCeiling (x : ℕ) := 2^((x+1).log2+1)

def mtDynamic (x : ℕ) : Frac :=
  if x<2^61-1 then mt x else ⟨dyadicCeiling x,dyadicCeiling x-4⟩

private theorem ceiling_ge {x : ℕ} (h : ¬x<2^61-1) : 8≤dyadicCeiling x := by
  have hx : 2^3≤x+1 := by omega
  have ht : 3≤(x+1).log2 := (Nat.le_log2 (by omega)).mpr hx
  exact Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 3≤(x+1).log2+1)

theorem dynamic_tail {x : ℕ} (large : ¬x<2^61-1) {R : Finset ℕ}
    (mers : ∀ p∈R, ∃ k : ℕ, p+1=2^k) (future : ∀ p∈R, x<p) :
    ∏ p∈R, (((p:ℚ)+1)/((p:ℚ)-1)) ≤ (dyadicCeiling x : ℚ)/((dyadicCeiling x : ℚ)-4) := by
  let n := dyadicCeiling x
  have n8 : 8≤n := ceiling_ge large
  have ge (p : ℕ) (hp : p∈R) : n-1≤p := by
    obtain ⟨k,hk⟩ := mers p hp
    have lt : x+1<2^k := by have := future p hp; omega
    have kl := (Nat.log2_lt (by omega : x+1≠0)).mpr lt
    have dv : n ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have sparse (p : ℕ) (hp : p∈R) (q : ℕ) (hq : q∈R) (lt : p<q) : 2*p+1≤q := by
    obtain ⟨k,hk⟩ := mers p hp
    obtain ⟨l,hl⟩ := mers q hq
    have order : k<l := by
      by_contra! bo
      have := Nat.pow_le_pow_right (by decide : 0<2) bo
      omega
    have pw : 2^(k+1)≤2^l := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ] at pw
    omega
  have ht := tail_bound R.card R (n-1) rfl (by omega) ge sparse
  rw [Nat.cast_sub (by omega : 1≤n), Nat.cast_one] at ht
  convert ht using 1
  ring

theorem mersenne_dynamic (x : ℕ) (R : Finset ℕ) (hp : ∀p∈R,p.Prime)
    (hm : ∀p∈R,∃k : ℕ,p+1=2^k) (hx : ∀p∈R,x<p) :
    ∏p∈R, (((p:ℚ)+1)/((p:ℚ)-1)) ≤ (mtDynamic x).val := by
  by_cases h : x<2^61-1
  · rw [mtDynamic,if_pos h]
    exact mersenne_large x R hp hm hx
  · rw [mtDynamic,if_neg h]
    change _ ≤ (dyadicCeiling x : ℚ)/((dyadicCeiling x-4 : ℕ) : ℚ)
    rw [Nat.cast_sub (by have := ceiling_ge h; omega : 4≤dyadicCeiling x), Nat.cast_ofNat]
    exact dynamic_tail h hm hx

end Core243Large

/- A computational replay of the exponent-eleven census. No external primality oracle is used. -/
namespace OMA.ElevenCensusReplay

structure Node where
  openPrimes : List ℕ
  parts : List ℕ
  denominator : ℕ
  twos : ℕ
  first : ℕ
  deriving DecidableEq

structure Ratio where
  numerator : ℕ
  denominator : ℕ

def threshold : ℕ := 2^262

def includePath (v : Ratio) (p : ℕ) : Ratio :=
  ⟨v.numerator*(p+1),v.denominator*(p-1)⟩

def mersennes : List ℕ := [3,7,31,127,8191,131071,524287,2147483647,2305843009213693951]

def mersenneTail (first : ℕ) : Ratio :=
  if first>2305843009213693951 then
    let z := 2^(first.log2+1)
    ⟨z,z-4⟩
  else
    (mersennes.filter (fun p => first≤p)).foldl includePath ⟨2^60,2^60-1⟩

def valuation (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, n => if n%p=0 then 1+valuation p k (n/p) else 0

theorem valuation_correct {p : ℕ} (hp : p.Prime) (fuel n : ℕ) (hn : 0<n)
    (bound : n<p^fuel) : valuation p fuel n = n.factorization p := by
  induction fuel generalizing n with
  | zero => simp at bound; omega
  | succ k ih =>
    by_cases h : n%p=0
    · have d : p∣n := Nat.dvd_of_mod_eq_zero h
      have pos : 0<n/p := Nat.div_pos (Nat.le_of_dvd hn d) hp.pos
      have smaller : n/p<p^k := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by simpa [pow_succ] using bound)
      have shape : p*(n/p)=n := Nat.mul_div_cancel' d
      have factor : n.factorization p = 1+(n/p).factorization p := by
        conv_lhs => rw [←shape,Nat.factorization_mul hp.ne_zero pos.ne',Finsupp.add_apply]
        simp [hp.factorization]
      rw [valuation,if_pos h,ih _ pos smaller,factor]
    · rw [valuation,if_neg h,Nat.factorization_eq_zero_of_not_dvd (fun d => h (Nat.mod_eq_zero_of_dvd d))]

def ceiling (s : Node) : ℕ :=
  let N := 2^s.twos
  let G := threshold*(2*s.denominator-N)-N
  let A := (2*(s.openPrimes.length+s.parts.length)+4)*2*threshold*s.denominator
  (A+G-1)/G+1

def floor (s : Node) : ℕ :=
  let N := 2^s.twos
  max s.first (N/(2*s.denominator-N)+1)

def excluded (present : Bool) : List ℕ :=
  [5,7,11,17,19,37,43,67,83,257,331,661] ++ (if present then [] else [23,31])

def validShape (parts : List ℕ) (p : ℕ) : Bool :=
  let j := valuation 3 128 (p+1)
  j==0 || parts.contains j

private def gcdMask0 : Nat := 0x7b87c2a1912f5ea311d779824c275daeee5dfabd8532c0e14f392684892c017868cdf669b5c7de6e439ff3f57b6c0756290c07950d96fd6caa48afd79af4aafc1227c7f2987d52887c323418f9c07b2d390fd9ae406a6891cf6380c7677176292154f6ab4b5df1994c92bffd9f6faa0891436c417ac85361a4db006205f03e18c6722627157345a92becc4cec9d571eb9ae3c2b31badb54b9403dd2ba466966e974297a23c39ae86e29f435fbff3b6e2e75ba405b72a92b92c596a9b11ef52b0dc9d97894453db54c52575be0d7931f3ef5e0f94674476bf3ea4ec21136b639b1a30beb795a7443b554e14087d4f53205e3aec283952138608e098bb161ec438ee01fdde8ad98f0d097b8df7031560515b34d38ddb997eecfd7150c01d5748a32906599779ac55baf547e02a3c7b7eb6e3345706241a79205101e7534e6182af28f2eb1edf1edd591a20b38ff863695d5bd1f781d30425cf0620ed888996ddd84813f1d2f59e0933d3e744dd89d5fde4e99d46f1885349292b657aa125d6d4685711bc9e979d87fc69f48d3a45a27654447ce0219796051bfa77ec10d120298ec4ccfbc67c335859230e8c958489e1fc9e6f5095ed19371d80cf87350ed77be7e1af6dc49c98c9b6b74d21e492bd42484b96c81ecc00cf13d858dcdf604fc87e72d237f8bdeb520377e717ea66bb492ffe6f28c63c71e61902b5bbeea63f6d52382fbbe37bf6ea27fb9c935650e24fd24e6cdd2884709ad862bd0ecdf40c014393c2c3700211533c99cc1a86bef5b649d1368766b6774cdec6cec727c67ca25d566d267e901c8dcfd1ab650c161a6c820d20ff80eb368b7448acd8490b1c34eba933ac588eadeb41bdbd7dbeaf9ccc45f42f91d4dbbcdbc4cf1920b421128325bc383ca92d7bd35add8929b33536cbcc62a02d53185646e683146e9d1ace1133de4f07098c8d30223611f80fe37161f36007493db966fb442780f320317e4417e28ceaed4bd7d104b5546b3cef67d5b61636eed91a49c2ccee3a1ab1b6744e87c46ce50a922a06785d84ab18914b607657091b499ec05d44bae64795f872961f66c46e7067e8bb435f66bcd2b527de6365437ce090a4fb2f7adf645423a52bd3bf9a43dbfc75ac4cbb2da297f5441398ed82fc2a5e08ae7287739ba315c53af2ef286674f7130356a59a8f49cb214611af194f899706186b9960ab351879fd047b004017c43c9f3c104d332241ccb1711c4b36cf97b54294096655402f0834160eb4dab77abe6b155024ab278031380b28f363cc60584749b42548abf018ae372ae227c0d77b4900d71c44ec6094c0ef0b29f6e185546268fe25c025329a6bcf5bd2a7736ce3d45659e19ab8276bdf8f11691a5f44e81fbabb68844e7586aec05acf6bf9b77d06502f0a770f24c143b961e46ee874d8a84638a7671a03eb3bb2ac9ddb5bbf7e18a786e1e3a679d85d0d751973a49f7dfd4f16597b2bf36980db4d8a0386784790913a2855e1d8e6cf1a0a68a1c3f3386abad5639b965d745f9aa62f20815b128ad8e70f046293d7f6c35014c3b8775759f534b5159219fbbfe9620f607339a219043bfe96dc5039b500747fcec1f4e2b39e364148314461a4ac8a9eb10946730dddce6bff36d84af3b94fcd570c56977f5bc8cfeaf7947b6b6947245282899ef77bb8d48370fccf2fb75d38a9a914f8d9df420d32f416e6a2e711b36089756bf32d991fb95fc7053a7360a54c759af327e2bc5e552d7ad8a1f111ff860aa27ba57bc675e7e1d8dfe3838cc406c19822f48aa136dcad71abed364ec0213434179c36983b07893ad10aa62afa3ee7fab4f987c5758411fdf8339271dae44d2c5d970652d9295f9eb362a4ab7cc2eb9f4a086a167fd7370ddb7bd5fd59e6bed7f1b1b0c683397d3886cfad308e1fdcae313d8329af27ba1f89515e616df5a78dc3571618512b8742414032f6c36c23a0e2c039f49303fe9952b2f4a4b62aa8fee007bfcd11cee36305ddf9ab3abfb8c38944b44fe0cd9f65292856cddacd65a43bd73d488f759778ed5069929c34547863087c77944b8faa5d0825d11a06f08aea0216649f9ed9a5c51f4f4e1541c7884261e5cbd15c7963ab8384b37a80b554ed85a9a91ff80ea8c89d55884f52ecbfd2d0fbfabf3e13f5c52ecf9ce105c17f052056c08c80e07402828628913553131b1241c3fe4f0c5b7e9c14353bb970894458d93766103a7fa2b1930f37b56acc282e6fd50b9da86c006bd104a842e9b8ee456d22af266acf3832330f06d06868af881d4a5c36aabab36cfb0c35031601f9cb4a4501f69d28ecd1233364989b14b8626f0d4b04f32abc185078789e60718caf92385a44b4b1fe6747ce0be6ed56c148296eda451d952928749bfc46cc35355894c1836179d7785b58fe6d0bb43581cf4d5a66de34043391f3705b4e48bc05a69c546897aba5b8c83f53c2b6fd645be186a7bb0150fc3e8643b506d1a7bf6b062bb0a7f65f4171b685a2a5b5118a310e119dc969e716929256fa4fff4b8c6a6be8e20a9b23d0507bf65a5eb76b2464a9387c0d005a9f71d17b9e88fc49d394c6b89a288d31197c71c359d9239a4a0f64ffe7c482fcc54288f5313ea3885de6a470991be08c64c8f134f7a61b941980a8f50363507e6b978078386476db233b49866016df64ed64f7038c9e7f9c8d7ff637e44bcc99109b7c903e008165252bf8c0919d03fa9f01cf1f6d34821147fb8453fa9db4a23c01f2e8f69cf4e9e73b246d9d983081807ee94fee3dd8c4abae0a8d32c0acaf0bc3721399c2f04280e2387782e46a35da1e3c74ea403d7948ea146e902adc3de956023b4fee17268ff15dfaa3ada86754482b5c8b1e15f16b11a47e7d872debb960522c7e7993ddfd1308027707bd8f5b2524ecd46ea98b0b6bb1100ec373132c6730c5b1d3a043a55dc68dcb57dddb49d50197ea7ded7f0b677998cc1cd8186b1848c42fedabb734940e603310f1bec9760efcb18e5d4a1822df4c0fd1d239efd62d97ef4887cbd8c38cfb7ef70c2c1573
private def gcdMask1 : Nat := 0x588fe1ad7137a9af8ac6397aaa7a148dc53be27d91fd11019cf774a380234d0fcedef70edcebdbc212ee5d27251ee4f95222000caf4d6a923cdc0ca09b373a6e8b47ead660fa146129904ee365a952643c0fc4a5970898fc777e60e6212894d7e9b39533f1928451fa7e5dcc84f9f83d9d605b9a2707f9691d70d0db330cf171b
private def gcdMask2 : Nat := 0x610575f99078e8c8593

def excludesComposite (p : ℕ) : Bool :=
  Core243Event.trialReject p ||
  Core243Event.gcdReject p gcdMask0 ||
  Core243Event.gcdReject p gcdMask1 ||
  Core243Event.gcdReject p gcdMask2

theorem excludesComposite_sound {p : ℕ} (h : excludesComposite p = true) : ¬p.Prime := by
  simp only [excludesComposite,Bool.or_eq_true,or_assoc] at h
  rcases h with ha|hb|hc|hd
  · exact Core243Event.trialReject_sound ha
  · exact Core243Event.gcdReject_sound hb
  · exact Core243Event.gcdReject_sound hc
  · exact Core243Event.gcdReject_sound hd

def choicesReference (present : Bool) (s : Node) (lo hi : ℕ) : List ℕ :=
  let ps := Core243Event.candidates 128 s.parts.sum (lo-1) hi s.openPrimes
  (ps.filter (fun p => !(excluded present).contains p && validShape s.parts p && !excludesComposite p)).insertionSort (· ≤ ·)

section
open Core243Event

def scan (lo hi : ℕ) (accept : ℕ → Bool) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k+1,z =>
    if z≤hi+1 then
      let tail := scan lo hi accept k (2*z)
      let p := z-1
      if lo<p && accept p then p::tail else tail
    else []

private theorem scan_eq (lo hi : ℕ) (accept : ℕ → Bool) (k z : ℕ) :
    scan lo hi accept k z = ((doubles (hi+1) k z).map (fun z=>z-1)).filter
      (fun p=>decide (lo<p ∧ p≤hi) && accept p) := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    by_cases h : z≤hi+1
    · have hle : z-1≤hi := by omega
      simp only [scan,doubles,h,if_true,List.map_cons,List.filter_cons,hle,and_true,ih]
    · simp only [scan,doubles,h,if_false,List.map_nil,List.filter_nil]

def baseline (present : Bool) (s : Node) (lo hi : ℕ) : List ℕ :=
  let accept := fun p=> !(excluded present).contains p && validShape s.parts p && !excludesComposite p
  let all := (products (hi+1) s.openPrimes).flatMap (fun d=>(List.range (s.parts.sum+1)).flatMap
    (fun j=>scan (lo-1) hi accept 128 (2*(3^j*d))))
  all.insertionSort (·≤·)

theorem baseline_eq_reference (present : Bool) (s : Node) (lo hi : ℕ) :
    baseline present s lo hi=choicesReference present s lo hi := by
  simp only [baseline,choicesReference,candidates,shifts,List.filter_filter,List.map_flatMap,List.filter_flatMap,scan_eq,Bool.and_comm]


theorem baseline_complete {present : Bool} {s : Node} {lo hi p : ℕ}
    (hp : p ∈ choicesReference present s lo hi) :
    ∃ u ∈ products (hi+1) s.openPrimes, ∃ j ∈ List.range (s.parts.sum+1),
      p ∈ scan (lo-1) hi (fun q => !(excluded present).contains q && validShape s.parts q && !excludesComposite q) 128 (2*(3^j*u)) := by
  rw [← baseline_eq_reference] at hp
  unfold baseline at hp
  rw [List.mem_insertionSort, List.mem_flatMap] at hp
  obtain ⟨u, hu, hju⟩ := hp
  rw [List.mem_flatMap] at hju
  obtain ⟨j, hj, hscan⟩ := hju
  exact ⟨u, hu, j, hj, hscan⟩

namespace RowCache

def witnessReject (p w : Nat) : Bool := divisorReject p w

theorem witnessReject_sound {p w : Nat} (h : witnessReject p w = true) : ¬ p.Prime :=
  divisorReject_sound h

def checkWs (z : Nat) : List Nat → Bool
  | [] => true
  | w :: ws => (w == 0 || witnessReject (z - 1) w) && checkWs (2 * z) ws

def keepWs (z : Nat) : List Nat → List Nat
  | [] => []
  | w :: ws =>
    let tail := keepWs (2 * z) ws
    if w == 0 then (z - 1) :: tail else tail

private theorem scan_bounds {lo hi : Nat} {acc : Nat → Bool} {k z p : Nat}
    (h : p ∈ scan lo hi acc k z) : lo < p ∧ p ≤ hi := by
  induction k generalizing z with
  | zero => simp [scan] at h
  | succ k ih =>
    rw [scan] at h
    split at h
    · dsimp only at h
      split at h
      · rename_i ok
        rcases List.mem_cons.mp h with rfl | tl
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
          omega
        · exact ih tl
      · exact ih h
    · simp at h

private theorem scan_mono {lo hi : Nat} {f g : Nat → Bool} {k z p : Nat}
    (hfg : ∀ q, f q = true → g q = true) (h : p ∈ scan lo hi f k z) : p ∈ scan lo hi g k z := by
  induction k generalizing z with
  | zero => simp [scan] at h
  | succ k ih =>
    rw [scan] at h ⊢
    by_cases hle : z ≤ hi + 1
    · simp only [hle, if_true] at h ⊢
      by_cases hf : (decide (lo < z - 1) && f (z - 1)) = true
      · have hfc : lo < z - 1 ∧ f (z - 1) = true := by
          simpa only [Bool.and_eq_true, decide_eq_true_eq] using hf
        have hg : (decide (lo < z - 1) && g (z - 1)) = true := by simp [hfc.1, hfg _ hfc.2]
        rw [if_pos hf, List.mem_cons] at h
        rw [if_pos hg]
        rcases h with rfl | tl
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih tl)
      · have hff : (decide (lo < z - 1) && f (z - 1)) = false := Bool.eq_false_iff.mpr hf
        rw [if_neg (by simp [hff])] at h
        split
        · exact List.mem_cons_of_mem _ (ih h)
        · exact ih h
    · simp only [hle, if_false, List.not_mem_nil] at h

private theorem scan_accept {lo hi : Nat} {f : Nat → Bool} {k z p : Nat}
    (h : p ∈ scan lo hi f k z) : z ≤ hi+1 ∧ f p = true := by
  induction k generalizing z with
  | zero => simp [scan] at h
  | succ k ih =>
    rw [scan] at h
    split at h
    · rename_i hle
      dsimp only at h
      split at h
      · rename_i ok
        rcases List.mem_cons.mp h with rfl | tl
        · simp only [Bool.and_eq_true] at ok
          exact ⟨hle, ok.2⟩
        · exact ⟨hle, (ih tl).2⟩
      · exact ⟨hle, (ih h).2⟩
    · simp at h

private theorem scan_k_mono {lo hi : Nat} {f : Nat → Bool} {k₁ k₂ z p : Nat}
    (hk : k₁ ≤ k₂) (h : p ∈ scan lo hi f k₁ z) : p ∈ scan lo hi f k₂ z := by
  induction k₁ generalizing k₂ z with
  | zero => simp [scan] at h
  | succ k₁ ih =>
    cases k₂ with
    | zero => omega
    | succ k₂ =>
      rw [scan] at h ⊢
      by_cases hle : z ≤ hi + 1
      · simp only [hle, if_true] at h ⊢
        by_cases hok : (lo < z - 1 && f (z - 1)) = true
        · rw [if_pos hok, List.mem_cons] at h
          rw [if_pos hok]
          rcases h with rfl | tl
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ih (by omega) tl)
        · rw [if_neg hok] at h ⊢
          exact ih (by omega) h
      · simp only [hle, if_false, List.not_mem_nil] at h

private theorem keepWs_split {lo hi p : Nat} {ok : Nat → Bool} (hp : p.Prime)
    {k z : Nat} {ws : List Nat} (hz : 2 ≤ z) (hk : ws.length ≤ k)
    (hc : checkWs z ws = true)
    (hscan : p ∈ scan lo hi (fun q => ok q && !excludesComposite q) k z) :
    p ∈ (keepWs z ws).filter (fun q => lo < q && q ≤ hi && ok q) ∨
      p ∈ scan lo hi (fun q => ok q && !excludesComposite q) (k - ws.length) (z * 2^ws.length) := by
  induction ws generalizing k z with
  | nil =>
    exact Or.inr (by simpa using hscan)
  | cons w ws ih =>
    cases k with
    | zero => simp at hk
    | succ k' =>
      simp only [List.length_cons] at hk ⊢
      have hlen : ws.length ≤ k' := by omega
      have hsub : k' + 1 - (ws.length + 1) = k' - ws.length := by omega
      have hpow : z * 2^(ws.length + 1) = (2 * z) * 2^ws.length := by rw [pow_succ']; ring
      rw [hsub, hpow]
      simp only [checkWs, Bool.and_eq_true] at hc
      rw [scan] at hscan
      split at hscan
      · rename_i hle
        dsimp only at hscan
        by_cases hw : (w == 0) = true
        · simp only [keepWs, hw, if_true]
          by_cases hok : (lo < z - 1 && (ok (z - 1) && !excludesComposite (z - 1))) = true
          · simp only [hok, if_true, List.mem_cons] at hscan
            rcases hscan with rfl | tl
            · have hok' : (lo < z - 1 && (ok (z - 1) && !excludesComposite (z - 1))) = true := hok
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hok'
              have hhi : z - 1 ≤ hi := by omega
              left
              rw [List.filter_cons, if_pos (by simp [hok'.1, hhi, hok'.2.1])]
              exact List.mem_cons_self
            · rcases ih (by omega) hlen hc.2 tl with hl | hr
              · left
                rw [List.filter_cons]
                split
                · exact List.mem_cons_of_mem _ hl
                · exact hl
              · exact Or.inr hr
          · have hokf : (lo < z - 1 && (ok (z - 1) && !excludesComposite (z - 1))) = false :=
              Bool.eq_false_iff.mpr hok
            simp only [hokf, Bool.false_eq_true, if_false] at hscan
            rcases ih (by omega) hlen hc.2 hscan with hl | hr
            · left
              rw [List.filter_cons]
              split
              · exact List.mem_cons_of_mem _ hl
              · exact hl
            · exact Or.inr hr
        · have hw0 : (w == 0) = false := Bool.eq_false_iff.mpr hw
          have hw' : witnessReject (z - 1) w = true := by
            simpa [hw0] using hc.1
          have npr : ¬ (z - 1).Prime := witnessReject_sound hw'
          have neq : p ≠ z - 1 := fun e => npr (e ▸ hp)
          have tl : p ∈ scan lo hi (fun q => ok q && !excludesComposite q) k' (2 * z) := by
            split at hscan
            · exact (List.mem_cons.mp hscan).resolve_left neq
            · exact hscan
          simpa only [keepWs, hw0, Bool.false_eq_true, if_false] using ih (by omega) hlen hc.2 tl
      · simp at hscan

inductive Cache where
  | nil
  | node (d hi : Nat) (keep ws : List Nat) (left right : Cache)

def lookup (d : Nat) : Cache → Option (Nat × List Nat)
  | .nil => none
  | .node v hi ps _ left right =>
    if Nat.blt d v then lookup d left else if Nat.blt v d then lookup d right else some (hi, ps)

def validateW : Cache → Bool
  | .nil => true
  | .node d hi ps ws l r =>
    ((0 < d && ws.length ≤ 128 && hi == 2^(ws.length + 1) * d - 2 && ps == keepWs (2 * d) ws && checkWs (2 * d) ws)
      && validateW l) && validateW r

private theorem checked_wrow {d hi : Nat} {ps ws : List Nat} {l r : Cache}
    (h1 : (0 < d && ws.length ≤ 128 && hi == 2^(ws.length + 1) * d - 2 && ps == keepWs (2 * d) ws && checkWs (2 * d) ws) = true)
    (hl : validateW l = true) (hr : validateW r = true) :
    validateW (.node d hi ps ws l r) = true := by
  simp only [validateW, h1, hl, hr, Bool.true_and]

def ValidEntry (d H : Nat) (ps : List Nat) : Prop :=
  ∀ p lo hi (ok : Nat → Bool), p.Prime →
    p ∈ scan lo hi (fun q => ok q && !excludesComposite q) 128 (2 * d) →
    p ∈ ps.filter (fun q => lo < q && q ≤ hi && ok q) ∨
      (H < hi ∧ p ∈ scan lo hi (fun q => ok q && !excludesComposite q) 128 (H + 2))

def ValidCache : Cache → Prop
  | .nil => True
  | .node d H ps _ l r => ValidEntry d H ps ∧ ValidCache l ∧ ValidCache r

theorem validateW_sound (wt : Cache) (h : validateW wt = true) : ValidCache wt := by
  induction wt with
  | nil => trivial
  | node d H ps ws l r ihl ihr =>
    simp only [validateW, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨hd, hlen⟩, rfl⟩, rfl⟩, hc⟩, hl⟩, hr⟩
    refine ⟨?_, ihl hl, ihr hr⟩
    intro p lo hi ok hp hscan
    have hpow2 : 2 ≤ 2^(ws.length + 1) := by
      have : 1 ≤ 2^ws.length := Nat.one_le_pow _ _ (by decide)
      rw [pow_succ']
      omega
    have hmul : 2 ≤ 2^(ws.length + 1) * d := by
      calc 2 ≤ 2^(ws.length + 1) * 1 := by omega
        _ ≤ 2^(ws.length + 1) * d := Nat.mul_le_mul_left _ hd
    have hpow : 2^(ws.length + 1) * d = (2 * d) * 2^ws.length := by rw [pow_succ']; ring
    have hH2 : 2^(ws.length + 1) * d - 2 + 2 = (2 * d) * 2^ws.length := by omega
    rcases keepWs_split hp (by omega) hlen hc hscan with hl' | hr'
    · exact Or.inl hl'
    · rw [← hH2] at hr'
      have hle := (scan_accept hr').1
      exact Or.inr ⟨by omega, scan_k_mono (Nat.sub_le _ _) hr'⟩

theorem lookup_valid {d : Nat} {t : Cache} (ht : ValidCache t) {H : Nat} {ps : List Nat}
    (h : lookup d t = some (H, ps)) : ValidEntry d H ps := by
  induction t with
  | nil => simp [lookup] at h
  | node v hi qs _ l r ihl ihr =>
    obtain ⟨hv, hl, hr⟩ := ht
    unfold lookup at h
    by_cases h1 : Nat.blt d v = true
    · rw [if_pos h1] at h; exact ihl hl h
    · rw [if_neg h1] at h
      by_cases h2 : Nat.blt v d = true
      · rw [if_pos h2] at h; exact ihr hr h
      · rw [if_neg h2] at h
        have hdv : ¬ d < v := fun hc => h1 (Nat.blt_eq.mpr hc)
        have hvd : ¬ v < d := fun hc => h2 (Nat.blt_eq.mpr hc)
        have eq : v = d := by omega
        cases h
        exact eq ▸ hv

private def wTree0 : Cache := (.node 213 457414017022 [3407,218111,111673343,228707008511] [5,23,13,0,5,43,137,11,5,0,179,373,5,59,13,19,5,11,0,43,5,21557,3923,23,5,79,13,11,5,0] (.node 71 2439541424126 [283,1163263] [3,0,3,5,3,7,3,5,3,23,3,5,3,0,3,5,3,7,3,5,3,821,3,5,3,11,3,5,3,7,3,5,3,12889] (.node 31 7934 [61,991,3967] [0,3,13,3,0,3,0] (.node 3 52776558133246 [5,11,23,47,191,383,6143,786431,51539607551,824633720831,26388279066623] [0,0,0,0,5,0,0,13,5,37,0,11,5,23,197,421,5,0,71,13,5,11,19,7669,5,1223,47,51349,5,431,101,11,5,0,53,23,5,0,577,144899,5,11,0] (.node 1 4611686018427387902 [1,3,7,31,127,8191,131071,524287,2147483647,2305843009213693951] [0,0,0,3,0,3,0,3,7,3,23,3,0,3,7,3,0,3,0,3,7,3,47,3,31,3,7,3,233,3,0,3,7,3,31,3,223,3,7,3,13367,3,431,3,7,3,2351,3,127,3,7,3,6361,3,23,3,7,3,179951,3,0] .nil .nil) (.node 9 2302 [17,71,1151] [0,5,0,11,7,5,0] .nil .nil)) (.node 47 25838523252734 [751,770047] [3,11,3,0,3,31,3,53,3,17,3,11,3,0,3,31,3,17,3,3659,3,11,3,1171,3,17,3,19,3,190759,3,11,3,17,3,31,3,787] (.node 37 10170482556926 [73] [0,3,5,3,7,3,5,3,19,3,5,3,47,3,5,3,7,3,5,3,61,3,5,3,29,3,5,3,7,3,5,3,1439,3,5,3,73] .nil .nil) (.node 61 16767552323582 [487,1951,31231,499711,7995391,31981567,2046820351] [11,3,0,3,0,3,37,3,0,3,11,3,0,3,991,3,0,3,0,3,11,3,29,3,0,3,103,3,353,3,11,3,47,3,1187,3,3885499] .nil .nil))) (.node 141 605590388734 [281,563,18047,144383,288767,1155071] [0,0,7,5,13,7,0,5,7,0,0,5,0,11,7,5,13,7,641,5,7,37,1697,5,23,797,7,5,13,7,109] (.node 93 2974 [743,1487] [5,7,0,0] (.node 73 80264348827646 [9343,149503,38273023] [5,3,11,3,5,3,0,3,5,3,0,3,5,3,41,3,5,3,0,3,5,3,11,3,5,3,277,3,5,3,23,3,5,3,41,3,5,3,59] .nil .nil) (.node 111 14206 [443,887,7103] [13,0,0,5,53,0] .nil .nil)) (.node 191 1680053767241726 [] [3,7,3,5,3,17,3,5,3,131,3,5,3,7,3,5,3,11,3,5,3,17,3,5,3,7,3,5,3,17,3,5,3,3209,3,5,3,7,3,5,3,811691] (.node 183 12575664242686 [2927,374783,767557631,392989507583] [5,17,7,0,5,7,59,79,5,17,0,7,5,47,7,43,5,7,73,67,5,0,11,7,5,17,7,73,5,7,0,53,5,17,503] .nil .nil) .nil))) (.node 549 2194 [1097] [0] (.node 283 1215475744766 [579583] [5,3,31,3,5,3,11,3,5,3,0,3,5,3,167,3,5,3,14401,3,5,3,31,3,5,3,11,3,5,3,149] (.node 279 1114 [557] [0] (.node 219 30099130810366 [28031] [19,5,17,31,7,5,0,7,31,5,7,23,797,5,11,2837,7,5,17,7,467,5,7,29,11,5,17,37,7,5,97,7,52457,5,7,109] .nil .nil) (.node 281 37715181566 [1123] [3,0,3,5,3,7,3,5,3,59,3,5,3,31,3,5,3,7,3,5,3,877,3,5,3,163] .nil .nil)) (.node 383 49022 [1531] [3,0,3,11,3,127] (.node 381 3046 [761,1523] [0,0] .nil .nil) (.node 487 8366596292606 [15583,261456134143] [7,3,5,3,0,3,5,3,23,3,5,3,7,3,5,3,47,3,5,3,19,3,5,3,7,3,5,3,0,3,5,3,23911] .nil .nil))) (.node 843 452582178814 [3371,13487,53951,107903,863231,883949567,14143193087,226291089407] [5,0,11,0,5,0,0,67,5,0,149,19,5,41,37,3119,5,59,2441,0,5,337,11,0,5,103,29,0] (.node 573 19688130084862 [4583,36671,9388031,2461016260607] [5,29,0,89,5,0,71,47,5,11,199,13,5,0,89,1283,5,4817,37,11,5,17359,19,13,5,89,107,138079,5,11,47,0,5,97] (.node 563 18014 [2251,9007] [3,0,3,0] .nil .nil) (.node 751 49217534 [6007,6152191] [19,3,0,3,7,3,97,3,29,3,7,3,0,3,89] .nil .nil)) (.node 1123 316096398846066686 [143743,588775423] [5,3,13,3,5,3,0,3,5,3,29,3,5,3,13,3,5,3,0,3,5,3,733,3,5,3,13,3,5,3,20563,3,5,3,19,3,5,3,13,3,5,3,125287,3,5,3,376241] (.node 849 13582 [1697,6791] [0,5,0] .nil .nil) .nil))))
private def wTree1 : Cache := (.node 4583 38444990462 [73327,293311,18771967,4805623807] [3,23,3,0,3,0,3,193,3,53,3,0,3,13171,3,19,3,107,3,0,3,241] (.node 3337 3583076466686 [6673,106783,1708543] [0,3,5,3,0,3,5,3,0,3,5,3,2459,3,5,3,61,3,5,3,19,3,5,3,53,3,5,3,103] (.node 1951 2145147185790974 [15607,249727,3995647,255721471,4091543551,16366174207,261858787327,1047435149311,16758962388991] [47,3,0,3,149,3,0,3,967,3,0,3,19,3,3109,3,0,3,7417,3,0,3,0,3,29,3,0,3,0,3,19,3,0,3,255361,3,97,3,1466107] (.node 1461 98046050302 [5843,46751,93503] [23,0,13,5,0,0,43,5,73,59,113,5,31,11,13,5,4219,31,37,5,43,127,23,5,1571] (.node 1151 9206 [4603] [3,0] .nil .nil) (.node 1531 26302379720702 [3061,48991,195967,3135487,3210739711,51371835391] [0,3,37,3,0,3,0,3,11,3,0,3,563,3,23,3,67,3,11,3,0,3,547,3,0,3,2099,3,11,3,2056381,3,331] .nil .nil)) (.node 2867 96200556542 [11467,183487,46972927,751566847,3006267391] [3,0,3,7,3,0,3,19,3,7,3,29,3,0,3,7,3,0,3,0,3,7,3,4987] (.node 2257 36978686 [4513,72223] [0,3,5,3,0,3,5,3,11,3,5,3,109] .nil .nil) (.node 3061 52587579572222 [6121,26293789786111] [0,3,47,3,7,3,13,3,661,3,7,3,83,3,887,3,7,3,13,3,23,3,7,3,43,3,157,3,7,3,13,3,0] .nil .nil))) (.node 3547 3632126 [1816063] [41,3,5,3,13,3,5,3,0] (.node 3407 457279799294 [13627,218047,3572498431,228639899647] [3,0,3,19,3,0,3,683,3,37,3,13,3,23,3,9613,3,41,3,0,3,19,3,13,3,0] (.node 3369 226089762814 [6737,26951,1724927,27598847,110395391] [0,5,0,19,7,5,59,7,0,5,7,11,0,5,0,863,7,5,227,7,139,5,7,131,419] .nil .nil) (.node 3431 112427006 [13723] [3,0,3,5,3,7,3,5,3,281,3,5,3,1867] .nil .nil)) (.node 4453 74708942846 [569983] [5,3,7,3,5,3,0,3,5,3,127,3,5,3,7,3,5,3,67,3,5,3,859] (.node 4331 36331061246 [277183] [3,17,3,5,3,0,3,5,3,17,3,5,3,53,3,5,3,17,3,5,3,15319] .nil .nil) .nil))) (.node 7067 14820573182 [115785727,7410286591] [3,23,3,7,3,11,3,71,3,7,3,1129,3,0,3,7,3,61,3,0] (.node 5853 25138443583486 [749183,95895551,383582207,49098522623] [5,41,7,37,5,7,0,13,5,11,83,7,5,0,7,0,5,7,383,11,5,41,0,7,5,101,7,47,5,7,227] (.node 5183 695650484222 [20731,331711] [3,0,3,13,3,0,3,23,3,37,3,1439,3,337,3,13,3,29567,3,53,3,18443,3,67,3,193] (.node 4593 4816109566 [18371,1175807,75251711,2408054783] [5,0,7,43,5,7,23,0,5,13,11,7,5,0,7,47,5,7,0] .nil .nil) (.node 5843 3063414782 [23371,93487,373951,5983231,23932927] [3,0,3,0,3,0,3,109,3,0,3,0,3,127,3,383,3,613] .nil .nil)) (.node 6143 13191992049662 [24571,1572607,25161727,100646911] [3,0,3,7,3,11,3,0,3,7,3,0,3,0,3,7,3,839,3,29,3,7,3,797,3,11,3,7,3,1457891] (.node 6121 430727083111481342 [12241,783487,12535807,3209166847,52578989637631,210315958550527,841263834202111] [0,3,23,3,13,3,0,3,379,3,0,3,233,3,16979,3,13,3,0,3,21227,3,19,3,23,3,29,3,13,3,59,3,0,3,0,3,0,3,9200183,3,13,3,83,3,19301] .nil .nil) (.node 6737 14467597336574 [26947,107791,1808449667071] [3,0,3,0,3,11,3,13,3,37,3,1823,3,157,3,11,3,29,3,13,3,1163,3,19,3,11,3,0,3,191] .nil .nil))) (.node 10011 2624323582 [20021,1281407,1312161791] [0,23,7,5,109,7,0,5,7,11,17,5,23,37,7,5,0] (.node 8601 2254700542 [34403,1127350271] [103,0,83,5,11,71,29,5,13,2131,907,5,19,43,11,5,0] (.node 8191 35180077121534 [16381,262111,1048447] [0,3,7,3,0,3,0,3,7,3,1531,3,11,3,7,3,19,3,33601,3,7,3,11,3,23,3,7,3,503,3,587] .nil .nil) (.node 9343 642046071144446 [306151423] [5,3,41,3,5,3,331,3,5,3,19,3,5,3,0,3,5,3,1129,3,5,3,41,3,5,3,983,3,5,3,479,3,5,3,239] .nil .nil)) (.node 10293 5270014 [658751,2635007] [5,13,67,37,5,0,11,0] (.node 10221 685919698942 [20441,40883,327071,1308287,20932607] [0,0,7,5,0,7,0,5,7,29,0,5,521,17,7,5,23,7,11,5,7,17,53,5,199] .nil .nil) .nil))))
private def wTree2 : Cache := .node 1149 73534 [2297,36767] [0,5,7,31,0] wTree0 wTree1
private def wTree3 : Cache := (.node 20019 20991442942 [40037,320303,2562431,40998911,81997823,1311965183,10495721471] [0,5,19,0,11,5,0,293,67,5,0,0,3001,5,11,0,23,5,0] (.node 15583 16339959806 [1994623] [5,3,7,3,5,3,0,3,5,3,139,3,5,3,7,3,5,3,89] (.node 13487 113137156094 [3452671,3535536127] [3,73,3,31,3,23,3,0,3,11,3,5147,3,19,3,349,3,0,3,11,3,6469] (.node 12993 1703018494 [51971] [5,0,7,449,5,7,13,31,5,101,1663,7,5,19,7,19597] (.node 12241 841195114725374 [24481,97927,391711,1566847,100278271,1604452351,6417809407] [0,3,0,3,0,3,0,3,13,3,1307,3,0,3,47,3,0,3,0,3,13,3,29,3,53,3,37,3,445447,3,18899,3,13,3,1301] .nil .nil) (.node 13359 448253657086 [26717,106871,1709951] [0,5,0,211,293,5,0,163,13,5,139,2417,227,5,97,11,19,5,29,503,13,5,563,821] .nil .nil)) (.node 13943 479077832065022 [223087,892351,57110527,3655073791] [3,43,3,0,3,0,3,29,3,461,3,0,3,19,3,43,3,0,3,59,3,71,3,9349,3,541,3,2039,3,43,3,19,3,1181] (.node 13723 230233735166 [] [5,3,311,3,5,3,139,3,5,3,11,3,5,3,223,3,5,3,179,3,5,3,191] .nil .nil) (.node 15549 2038038526 [248783,7961087,127377407] [11,5,53,0,7,5,661,7,0,5,7,13,0,5,79,131] .nil .nil))) (.node 18363 150429694 [2350463,75214847] [5,7,41,229,5,23,0,7,5,19,7,0] (.node 16381 1125693748412414 [33548287] [181,3,7,3,19,3,233,3,7,3,0,3,1381,3,7,3,7247,3,11,3,7,3,19,3,18719,3,7,3,11,3,559201,3,7,3,5416303] (.node 15607 16757888647166 [499423] [7,3,5,3,0,3,5,3,59,3,5,3,7,3,5,3,89,3,5,3,16661,3,5,3,7,3,5,3,5119] .nil .nil) (.node 18047 36960254 [288751,18480127] [3,37,3,0,3,7,3,13,3,0] .nil .nil)) (.node 18429 1236749254654 [36857,2358911,9662103551,19324207103] [0,5,379,71,241,5,0,11,13,5,41,107,23,5,29,17,613,5,0,0,13,5,2017,17,227] (.node 18371 601980926 [73483,1175743,300990463] [3,0,3,5,3,0,3,5,3,11,3,5,3,0] .nil .nil) .nil))) (.node 31231 130992308222 [] [7,3,13,3,97,3,7,3,11,3,19,3,7,3,13,3,149,3,7,3,1571] (.node 24571 412232974334 [49141,786271,206116487167] [0,3,7,3,0,3,11,3,7,3,2213,3,47,3,7,3,11,3,8039,3,7,3,0] (.node 20731 1358626814 [42457087] [7,3,11,3,17,3,7,3,1811,3,0,3,7,3,97] (.node 20513 2753208254462 [82051,21005311,1344339967] [3,0,3,11,3,13,3,83,3,0,3,3209,3,11,3,0,3,13,3,1607,3,57143,3,11,3,107] .nil .nil) (.node 24481 420580377493502 [12534271,200548351,802193407] [11,3,151,3,7,3,37,3,0,3,7,3,0,3,0,3,7,3,22147,3,11,3,7,3,233,3,59,3,7,3,11,3,151] .nil .nil)) (.node 28029 15047954792446 [896927,3587711,940497174527] [29,5,7,277,0,5,0,163,7,5,37,7,2711,5,7,19,47,5,131,11,7,5,53,7,0,5,7,257] (.node 24573 6596264460286 [196583,1610416127,412266528767] [5,227,0,19,5,23,61,13,5,787,1201,6761,5,103,11,0,5,30431,1237,13,5,19,13103,0,5,421,4507] .nil .nil) (.node 28031 14696316926 [1793983,28703743,459259903] [3,11,3,5,3,0,3,5,3,0,3,5,3,0,3,5,3,113] .nil .nil))) (.node 36037 2306366 [72073,1153183] [0,3,5,3,0] (.node 34403 281829374 [550447,35228671] [3,241,3,0,3,661,3,233,3,0,3,9859] (.node 34401 140906494 [275207,1100831,17613311,35226623] [107,37,0,5,0,19,23,5,0,0,67] .nil .nil) (.node 35551 596446806014 [284407,72808447,74555850751] [97,3,0,3,11,3,23,3,29,3,0,3,67,3,11,3,19,3,74297,3,0,3,109] .nil .nil)) (.node 36723 1175134 [146891] [5,0,7,367] (.node 36671 78750372855806 [146683,600817663,153809321983,39375186427903] [3,0,3,5,3,23,3,5,3,157,3,5,3,0,3,5,3,19,3,5,3,0,3,5,3,419,3,5,3,0] .nil .nil) .nil))))
private def wTree4 : Cache := (.node 61539 15753982 [123077] [0,5,31,17,7,5,61] (.node 48991 205483147262 [25083391,102741573631] [13,3,349,3,29,3,11,3,0,3,23,3,13,3,53,3,11,3,104891,3,0] (.node 41829 342663166 [] [7,5,11,7,41,5,7,2801,13,5,163,5021] (.node 41169 5396103166 [658703,21078527,168628223] [137,5,11,0,7,5,19,7,0,5,7,0,11,5,31,499] (.node 40037 1343418793982 [10249471,10495459327] [3,13,3,7,3,31,3,0,3,7,3,43,3,13,3,7,3,0,3,409,3,7,3,239] .nil .nil) (.node 41551 680771582 [83101,1329631,340385791] [0,3,491,3,0,3,67,3,1061,3,10331,3,0] .nil .nil)) (.node 46749 12254969854 [93497,11967743,23935487,382967807] [0,5,61,17,11,5,1609,0,0,5,43,13,0,5,11,347,1301] (.node 45811 187641854 [91621,5863807,93820927] [0,3,11,3,23,3,0,3,2381,3,0] .nil .nil) (.node 46821 3068461054 [] [29,19,463,5,199,11,23,5,13,41,419,5,349,103,6547] .nil .nil))) (.node 53951 110491646 [55245823] [3,7,3,5,3,863,3,5,3,0] (.node 49143 1648965451774 [393143,412241362943,824482725887] [5,17,0,37,5,41,29,13,5,17,11,31,5,109,1663,2141,5,17,644401,13,5,31,0,0] (.node 49141 211058987892734 [1572511,6290047,25764036607,412224585727,1648898342911] [29,3,7,3,0,3,0,3,7,3,67,3,37,3,7,3,191,3,0,3,7,3,0,3,0,3,7,3,29,3,113] .nil .nil) (.node 53671 225112489982 [429367] [13,3,0,3,7,3,17,3,11,3,7,3,13,3,17,3,7,3,11,3,12829] .nil .nil)) (.node 54141 6930046 [] [19,17,397,5,11,103] (.node 54053 1813717712894 [216211,55350271,226714714111] [3,0,3,47,3,13,3,19,3,0,3,53,3,23,3,37,3,13,3,509,3,0,3,2083] .nil .nil) .nil))) (.node 81979 343844847614 [41973247,171922423807] [127,3,11,3,7,3,37,3,0,3,7,3,11,3,127,3,7,3,48619,3,0] (.node 73443 157717641560062 [4700351,150411263] [5,263,11,113,5,0,13,31,5,4421,0,71,5,53,19,32479,5,31,13,23,5,6803,11,173917,5,3181,3793,31,5,61] (.node 72073 75574018046 [9225343,37787009023] [5,3,7,3,5,3,0,3,5,3,173,3,5,3,7,3,5,3,0] (.node 62193 127371262 [63685631] [5,47,647,19,5,827,29,41,5,0] .nil .nil) (.node 73327 307555729406 [] [13,3,5,3,7,3,5,3,593,3,5,3,13,3,5,3,7,3,5,3,503] .nil .nil)) (.node 73713 18870526 [4717631,9435263] [5,43,19,859,5,0,0] (.node 73483 4815781886 [587863,2407890943] [5,3,0,3,5,3,7,3,5,3,79,3,5,3,0] .nil .nil) .nil)) (.node 93017 12484530405374 [372067,23812351,1523990527,390141575167] [3,0,3,67,3,7,3,0,3,11,3,7,3,0,3,150767,3,7,3,11,3,0,3,7,3,173] (.node 83101 21784428542 [10892214271] [7,3,11,3,89,3,7,3,53,3,19,3,7,3,13,3,0] (.node 82051 1376587350014 [656407] [7,3,0,3,29,3,7,3,11,3,1321,3,7,3,397,3,17,3,7,3,13,3,371633] .nil .nil) (.node 84093 688889854 [672743,5381951,10763903,86111231] [5,7,0,11,5,0,0,7,5,0,7,71] .nil .nil)) (.node 93693 6140264446 [374771,749543,11992703,383766527,1535066111] [5,0,0,373,5,103,0,29,5,1429,11,0,5,0,67] (.node 93497 784309682174 [373987,5983807,392154841087] [3,0,3,509,3,0,3,19,3,23,3,13,3,2531,3,193,3,179,3,31,3,0] .nil .nil) .nil))))
private def wTree5 : Cache := .node 36857 301932542 [589711,37741567,150966271] [3,7,3,0,3,263,3,7,3,0,3,0] wTree3 wTree4
private def wTree6 : Cache := .node 10471 175674228734 [21444607] [43,3,211,3,11,3,13,3,1051,3,0,3,23,3,11,3,19,3,13,3,80449,3,197033] wTree2 wTree5
private def wTree7 : Cache := (.node 149503 10273767930462206 [1254122061823] [5,3,23,3,5,3,7,3,5,3,839,3,5,3,71,3,5,3,7,3,5,3,0,3,5,3,61,3,5,3,7,3,5,3,1483] (.node 137821 2258059262 [275641,1102567] [0,3,0,3,223,3,17,3,11,3,19,3,271] (.node 120111 62972755966 [3843551,7687103,15374207,3935797247,15743188991,31486377983] [229,29,19,5,0,0,0,5,11,13,113,5,71,463,0,5,0,0] (.node 107791 28256763902 [13797247,220755967] [193,3,31,3,1061,3,0,3,11,3,0,3,29,3,23,3,19793] (.node 106783 28664343298046 [854263,3499065343,14332171649023] [5,3,0,3,5,3,53,3,5,3,11,3,5,3,0,3,5,3,51241,3,5,3,19,3,5,3,0] .nil .nil) (.node 107903 14143062014 [431611,1726447,7071531007] [3,0,3,0,3,17,3,11,3,43,3,181,3,17,3,0] .nil .nil)) (.node 131071 2251782633816062 [4194271,67108351,68718952447,1099503239167] [11,3,13,3,0,3,71,3,0,3,11,3,8941,3,13,3,61,3,0,3,11,3,0,3,311,3,13,3,37,3,11,3,367] (.node 123077 1008246782 [7876927,126030847] [3,43,3,11,3,0,3,59,3,0,3,66851] .nil .nil) (.node 136847 4591823355902 [547387] [3,0,3,7,3,1307,3,43,3,7,3,29,3,37,3,7,3,431,3,14537,3,7,3,907] .nil .nil))) (.node 146683 153808273406 [1173463,18775423,4806508543,76904136703] [5,3,0,3,5,3,0,3,5,3,157,3,5,3,0,3,5,3,0] (.node 143743 38585717751806 [1149943,19292858875903] [5,3,0,3,5,3,23,3,5,3,11,3,5,3,19,3,5,3,29,3,5,3,13,3,5,3,0] (.node 142423 149341339646 [] [5,3,7,3,5,3,227,3,5,3,11,3,5,3,7,3,5,3,379] .nil .nil) (.node 144383 1211172388862 [577531,36962047,147848191,605586194431] [3,0,3,71,3,7,3,0,3,0,3,7,3,55313,3,31,3,7,3,37,3,0] .nil .nil)) (.node 147423 19323027454 [1179383] [5,491,0,17,5,2357,23,13,5,11,9949,17,5,6089,89,139] (.node 146973 602001406 [587891,37625087] [5,0,7,31,5,7,43,0,5,13499,12637] .nil .nil) .nil))) (.node 214493 28788763131902 [219640831,14394381565951] [3,83,3,263,3,17,3,11,3,0,3,137,3,17,3,23,3,11,3,73571,3,17,3,2736947,3,0] (.node 196583 6596230905854 [3145327,805203967,3298115452927] [3,7,3,0,3,61,3,7,3,19,3,0,3,7,3,55163,3,283,3,7,3,677,3,0] (.node 161013 84417183742 [644051,1288103,164877311] [5,0,0,23,5,29,173,43,5,0,11,19,5,2657,23,3677,5,20639] (.node 160129 41976856574 [5124127] [7,3,23,3,0,3,7,3,11,3,3433,3,7,3,461,3,349] .nil .nil) (.node 183487 769600258046 [366973,93945343,24050008063,384800129023] [0,3,5,3,1499,3,5,3,0,3,5,3,11,3,5,3,0,3,5,3,0] .nil .nil)) (.node 209291 1674326 [] [3,79] (.node 203557 13027646 [] [7,3,5,3,103] .nil .nil) (.node 212533 54408446 [27204223] [5,3,43,3,5,3,0] .nil .nil))) (.node 226477 59369586686 [452953,115956223,1855299583,29684793343] [0,3,5,3,43,3,5,3,0,3,5,3,0,3,5,3,0] (.node 218111 114352979966 [13959103,57176489983] [3,11,3,5,3,0,3,5,3,23,3,5,3,13,3,5,3,0] (.node 216211 14169604094 [1729687,27675007] [11,3,0,3,7,3,0,3,13,3,7,3,4153,3,25717] .nil .nil) (.node 223087 935694696446 [114220543,29240459263] [7,3,5,3,47,3,5,3,0,3,5,3,7,3,5,3,0,3,5,3,409] .nil .nil)) (.node 246153 516220256254 [984611,1969223,3938447,15753791,31507583,129055064063] [5,0,0,0,5,0,0,43,5,47,11,1721,5,21397,19,197,5,67,0,293] (.node 245937 7869982 [491873,3934991] [0,61,5,0] .nil .nil) .nil))))
private def wTree8 : Cache := (.node 320303 2623922174 [1281211,81997567,1311961087] [3,0,3,7,3,11,3,0,3,7,3,0] (.node 288767 38757650661374 [1182789631,1211176583167] [3,19,3,31,3,71,3,2297,3,23,3,0,3,31,3,1321,3,41,3,19,3,0,3,31,3,1433] (.node 279051 73151545342 [8929631,4571971583,9143943167,36575772671] [197,11,769,5,0,107,13,5,127,17,3823,5,41,0,0,5,0] (.node 262111 4397492862974 [524221,549686607871] [0,3,13,3,137,3,761,3,41,3,5197,3,71,3,13,3,131,3,28627,3,0,3,61] (.node 249727 1047430955006 [127860223,2045763583] [19,3,5,3,7,3,5,3,0,3,5,3,0,3,5,3,7,3,5,3,59] .nil .nil) (.node 275641 4516102142 [551281] [0,3,79,3,7,3,53,3,41,3,7,3,3947] .nil .nil)) (.node 288721 302745911294 [9239071] [97,3,839,3,0,3,479,3,29,3,13417,3,1193,3,181,3,59,3,263] (.node 284407 74555588606 [9101023] [7,3,5,3,0,3,5,3,11,3,5,3,7,3,5,3,4729] .nil .nil) (.node 288751 1182724094 [] [271,3,7,3,1097,3,359,3,7,3,7433] .nil .nil))) (.node 303067 310340606 [155170303] [11,3,5,3,7,3,5,3,0] (.node 293311 1230235500542 [150175231,615117750271] [7,3,11,3,487,3,7,3,0,3,43,3,7,3,13,3,83,3,7,3,0] (.node 292421 598878206 [1169683] [3,0,3,5,3,13,3,5,3,4007] .nil .nil) (.node 293781 75207934 [1175123] [13,0,29,5,19,17,1699] .nil .nil)) (.node 317809 325436414 [635617,2542471] [0,3,0,3,7,3,11,3,5503] (.node 316163 10117214 [1264651] [3,0,3,79] .nil .nil) .nil))) (.node 373987 98038448126 [11967583,191481343] [19,3,5,3,0,3,5,3,0,3,5,3,619,3,5,3,83] (.node 366973 6156785287166 [46972543,3078392643583] [5,3,389,3,5,3,0,3,5,3,59,3,5,3,107,3,5,3,11,3,5,3,0] (.node 331711 89042993545214 [2653687] [11,3,0,3,7,3,827,3,37,3,7,3,59,3,113,3,7,3,89,3,11,3,7,3,193,3,353] (.node 320349 21498257473534 [5125583] [29,5,7,0,967,5,43,13,7,5,1483,7,11,5,7,17,109,5,59,13,7,5,11,7,2670589] .nil .nil) (.node 335289 1341154 [670577] [0] .nil .nil)) (.node 372641 3125939273726 [381584383] [3,739,3,5,3,11,3,5,3,0,3,5,3,67,3,5,3,643,3,5,3,307] (.node 372067 1560562106366 [48767565823] [13,3,5,3,149,3,5,3,29,3,5,3,13,3,5,3,0,3,5,3,547] .nil .nil) .nil)) (.node 391711 420596483620862 [783421,802224127,51342344191,52574560452607] [0,3,577,3,113,3,53,3,13,3,0,3,71789,3,37,3,0,3,73351,3,13,3,1462627,3,29,3,0,3,3623] (.node 374783 12280889342 [5996527,23986111] [3,59,3,0,3,0,3,17,3,71,3,37,3,7351] (.node 374723 196462772222 [23982271,1534865407,98231386111] [3,19,3,337,3,0,3,43,3,79,3,0,3,347,3,83,3,0] .nil .nil) (.node 384977 12319262 [] [3,167,3,1607] .nil .nil)) (.node 393213 13194038870014 [402650111,103078428671,206156857343] [5,7,11,1873,5,233,97,7,5,0,7,1823,5,7,19,3259,5,0,0,7,5,43,7,4217] (.node 393143 206120157182 [] [3,7,3,1019,3,2027,3,7,3,31,3,11,3,7,3,17,3,179] .nil .nil) .nil))))
private def wTree9 : Cache := .node 248783 31844222 [3980527] [3,31,3,0,3,1951] wTree7 wTree8
private def wTree10 : Cache := (.node 524221 2251512050876414 [274842779647,70359751589887] [17,3,41,3,1447,3,29,3,17,3,43,3,37,3,73,3,17,3,0,3,1423,3,41,3,17,3,0,3,5779,3,2617067] (.node 448439 940444745726 [1836806143,29388898303] [3,5,3,43,3,5,3,23,3,5,3,0,3,5,3,0,3,5,3,127] (.node 433149 221772286 [55443071] [59,5,1031,19,109,5,0,293] (.node 430211 14097154046 [1720843] [3,0,3,5,3,293,3,5,3,11,3,5,3,61] (.node 429367 112555982846 [] [37,3,5,3,59,3,5,3,7,3,5,3,157,3,5,3,199] .nil .nil) (.node 431229 1766313982 [6899663,883156991] [127,5,7,0,101,5,13,127,7,5,0] .nil .nil)) (.node 439121 230225870846 [1756483,115112935423] [3,0,3,5,3,2111,3,5,3,7,3,5,3,10103,3,5,3,0] (.node 436153 1786482686 [893241343] [5,3,41,3,5,3,7,3,5,3,0] .nil .nil) (.node 446833 29283647486 [14641823743] [5,3,139,3,5,3,137,3,5,3,7,3,5,3,0] .nil .nil))) (.node 499423 127852286 [63926143] [5,3,7,3,5,3,0] (.node 480387 251861139454 [7686191,3935330303] [11,41,5,0,13,23,5,17,857,2309,5,173,0,97,5,17,13,7643] (.node 448509 15049464741886 [114818303,229636607,3762366185471] [11,5,17,13,31,5,67,0,0,5,11,41,53,5,31,13,23,5,17,29,11,5,0,2777] .nil .nil) (.node 487129 1995280382 [249410047,997640191] [23,3,113,3,353,3,13,3,0,3,0] .nil .nil)) (.node 499711 134140150153214 [63963007,67070075076607] [53,3,317,3,7,3,0,3,9013,3,7,3,76831,3,23,3,7,3,54493,3,29,3,7,3,43,3,0] (.node 499651 523922046974 [4093140991,65490255871] [181,3,53,3,29,3,5821,3,491,3,2797,3,0,3,19,3,0,3,1201] .nil .nil) .nil))) (.node 579583 2373971966 [4636663,1186985983] [5,3,0,3,5,3,7,3,5,3,0] (.node 550461 9018753022 [1100921,35229503,4509376511] [0,7,19,5,7,0,2371,5,751,23,7,5,0] (.node 546901 2187602 [] [59] (.node 524287 144114913197948926 [1048573,16777183,281474439839743] [0,3,5,3,0,3,5,3,7,3,5,3,59,3,5,3,20897,3,5,3,7,3,5,3,67,3,5,3,0,3,5,3,7,3,5,3,605221] .nil .nil) (.node 547387 2189546 [1094773] [0] .nil .nil)) (.node 577459 9461088254 [4730544127] [223,3,7,3,311,3,3637,3,7,3,347,3,0] (.node 551281 2258046974 [282255871] [331,3,41,3,157,3,19,3,0,3,1801] .nil .nil) (.node 577531 9689362333694 [1155061] [0,3,1201,3,31,3,13,3,331,3,23,3,41,3,31,3,37,3,13,3,59,3,269] .nil .nil))) (.node 589711 603864062 [1179421,301932031] [0,3,13,3,67,3,59,3,0] (.node 587863 616419033086 [4702903] [5,3,0,3,5,3,4973,3,5,3,211,3,5,3,953,3,5,3,2021563] (.node 584651 306525503486 [2338603] [3,0,3,5,3,17,3,5,3,7,3,5,3,17,3,5,3,103] .nil .nil) (.node 587901 308229439486 [2351603,4703207,75251327,301005311,77057359871] [11,0,0,5,19,191,0,5,0,29,11,5,73,17713,577,5,0,112901] .nil .nil)) (.node 610671 9770734 [2442683,4885367] [11,0,0] (.node 597943 626988679166 [] [5,3,59,3,5,3,17,3,5,3,29,3,5,3,17,3,5,3,113] .nil .nil) .nil))))
private def wTree11 : Cache := (.node 783421 821476458494 [6267367,410738229247] [29,3,0,3,7,3,1777,3,2269,3,7,3,19,3,4909,3,7,3,0] (.node 669261 2741293054 [1338521,5354087,85665407] [0,19,0,5,11,773,0,5,13,409,5741] (.node 654141 42869784574 [334920191] [13,71,17,5,727,79,29,5,0,19,17,5,13,47,97] (.node 638731 10219694 [1277461,5109847] [0,3,0] (.node 627873 20091934 [10045967] [5,89,7,0] .nil .nil) (.node 643479 5271379966 [] [7,5,13,7,347,5,7,23,269,5,15053,83] .nil .nil)) (.node 658703 5396094974 [10539247,168627967,2698047487] [3,23,3,0,3,17,3,0,3,11,3,0] (.node 656407 10754572286 [1312813,336080383,5377286143] [0,3,5,3,13,3,5,3,0,3,5,3,0] .nil .nil) (.node 663353 5434187774 [42454591] [3,17,3,11,3,0,3,73,3,17,3,6203] .nil .nil))) (.node 749181 785573216254 [1498361,383580671] [0,73,31,5,17,19,5431,5,0,13,73,5,17,67,19553,5,8699,11,229] (.node 745597 47718206 [23859103] [11,3,5,3,0] (.node 730803 5846422 [2923211] [5,0] .nil .nil) (.node 746133 191010046 [5969063,95505023] [5,11,0,23,5,593,0] .nil .nil)) (.node 770047 3229811212286 [100931600383,1614905606143] [271,3,5,3,29,3,5,3,367,3,5,3,577,3,5,3,0,3,5,3,0] (.node 769907 6159254 [3079627] [3,0] .nil .nil) .nil))) (.node 854263 229314477948926 [7166077435903] [5,3,769,3,5,3,7,3,5,3,839,3,5,3,18143,3,5,3,7,3,5,3,0,3,5,3,25171] (.node 786431 6597061378046 [] [3,7,3,5,3,1289,3,5,3,211,3,5,3,7,3,5,3,29,3,5,3,113] (.node 786271 206116225022 [1610283007,103058112511] [89,3,13,3,2531,3,23,3,11,3,0,3,19,3,13,3,0] (.node 783487 52578922528766 [] [373,3,5,3,17,3,5,3,97,3,5,3,17,3,5,3,43,3,5,3,17,3,5,3,1231] .nil .nil) (.node 786333 6596239294462 [100650623,25766559743,3298119647231] [5,7,17,11,5,23,0,7,5,53,7,79,5,7,0,151,5,43,17,7,5,0] .nil .nil)) (.node 831549 1743884648446 [6652391,106438271] [827,5,0,907,47,5,0,11,181,5,19,103,197,5,2213,487,27763,5,97,208787] (.node 814157 26053022 [13026511] [3,11,3,0] .nil .nil) .nil)) (.node 877263 7186538494 [14036207] [5,7,1877,0,5,643,131,7,5,29,7,11027] (.node 863231 1767897086 [3452923,55246783,883948543] [3,0,3,5,3,0,3,5,3,0] (.node 861983 110333822 [3447931,55166911] [3,0,3,47,3,0] .nil .nil) (.node 866163 443475454 [221737727] [5,17,317,7,5,13,7,0] .nil .nil)) (.node 896927 7523969007614 [3587707,940496125951] [3,0,3,11,3,1019,3,31,3,1373,3,37,3,11,3,59,3,31,3,0,3,308887] (.node 892351 935697842174 [114220927] [31,3,13,3,37,3,0,3,2617,3,29,3,109,3,13,3,61,3,83] .nil .nil) .nil))))
private def wTree12 : Cache := .node 623481 2553778174 [1246961,2493923,4987847,39902783,319222271] [0,0,0,5,29,0,19,5,0,11,79] wTree10 wTree11
private def wTree13 : Cache := .node 410541 1681575934 [821081,26274623] [0,31,389,5,11,0,29,5,71,3187,3917] wTree9 wTree12
private def wTree14 : Cache := .node 97927 1682373049581566 [50138623,205367803903,841186524790783] [7,3,5,3,13,3,5,3,0,3,5,3,7,3,5,3,13,3,5,3,0,3,5,3,7,3,5,3,13,3,5,3,0] wTree6 wTree13
private def wTree15 : Cache := (.node 1155061 19378707890174 [147847807] [11,3,1609,3,13,3,0,3,29663,3,11,3,19,3,31,3,13,3,61,3,11,3,67] (.node 1116201 18287837182 [2232401,142873727,1142989823] [0,7,17,5,7,71,0,5,13,0,7,5,14149] (.node 1048447 1125761394147326 [2096893,8588877823,137422045183] [0,3,5,3,29,3,5,3,7,3,5,3,0,3,5,3,0,3,5,3,7,3,5,3,149,3,5,3,308813] (.node 995133 267128980635646 [3980531,127377023,254754047,2038032383,4076064767,260868145151,66782245158911,133564490317823] [5,0,11,13,5,17,0,0,5,173,0,0,5,17,19,13,5,0,31,67,5,17,11,31,5,0,0] (.node 974333 510831099902 [3897331,255415549951] [3,0,3,13,3,61,3,37,3,79,3,3457,3,829,3,13,3,0] .nil .nil) (.node 999241 1023222782 [31975711,511611391] [37,3,17,3,0,3,29,3,0] .nil .nil)) (.node 1100919 1154397241342 [9018728447] [11,5,7,17,6547,5,1663,16829,7,5,11,7,0,5,7,31,19,5,59] (.node 1048573 17592135712766 [2147477503,8796067856383] [5,3,7,3,5,3,13,3,5,3,0,3,5,3,7,3,5,3,13,3,5,3,0] .nil .nil) (.node 1100921 2254686206 [4403683,1127343103] [3,0,3,5,3,73,3,5,3,0] .nil .nil))) (.node 1139311 74665885694 [9114487,36457951,37332942847] [349,3,0,3,0,3,11,3,79,3,19,3,23,3,0] (.node 1124169 575574526 [8993351] [7,5,0,7,1259,5,7,97] (.node 1117923 9377817821182 [17886767,71547071,143094143] [5,7,2459,0,5,0,0,7,5,31,7,13,5,7,31,1033,5,11,23,7,5,2647] .nil .nil) (.node 1137559 74551066622 [582430207,37275533311] [13,3,53,3,131,3,47,3,0,3,11959,3,13,3,0] .nil .nil)) (.node 1154931 9239446 [] [97,89] (.node 1149943 308685473579006 [9199543,37681332223,154342736789503] [5,3,0,3,5,3,7,3,5,3,13,3,5,3,0,3,5,3,7,3,5,3,13,3,5,3,0] .nil .nil) .nil))) (.node 1264651 5180010494 [2529301,10117207] [0,3,0,3,13,3,1373,3,109,3,19889] (.node 1173313 1230307852286 [150184063] [5,3,7,3,5,3,0,3,5,3,12241,3,5,3,7,3,5,3,87589] (.node 1163263 19516314615806 [148897663] [5,3,43,3,5,3,0,3,5,3,37,3,5,3,53,3,5,3,11,3,5,3,313] (.node 1155071 37849366526 [4620283] [3,0,3,5,3,7,3,5,3,2381,3,5,3,571] .nil .nil) (.node 1169111 612950867966 [1197169663] [3,31,3,5,3,17,3,5,3,0,3,5,3,11,3,5,3,1627] .nil .nil)) (.node 1179421 1236712554494 [2358841,37741471] [0,3,107,3,0,3,19,3,23,3,4679,3,3163,3,1753,3,373,3,461] (.node 1173463 19687442219006 [] [5,3,13,3,5,3,7,3,5,3,157,3,5,3,13,3,5,3,7,3,5,3,33223] .nil .nil) (.node 1195813 78368800766 [153064063] [5,3,541,3,5,3,0,3,5,3,347,3,5,3,433] .nil .nil))) (.node 1308459 85751169022 [41870687] [23,5,3067,11,0,5,109,1993,1907,5,9221,23,43591,5,11393] (.node 1288101 1319015422 [5152403,10304807] [1093,0,0,5,73,23,19,5,71] (.node 1286767 21082390526 [2573533,41176543] [0,3,5,3,0,3,5,3,4523,3,5,3,787] .nil .nil) (.node 1290633 41300254 [20650127] [5,11,7,0] .nil .nil)) (.node 1317363 5395918846 [10538903,84311231] [5,11,0,17,5,0,41,19,5,191,61] (.node 1312813 5377282046 [2688641023] [5,3,11,3,5,3,101,3,5,3,0] .nil .nil) .nil))))
private def wTree16 : Cache := (.node 1709951 218873726 [6839803,109436863] [3,0,3,5,3,0] (.node 1572607 25765593086 [12882796543] [761,3,5,3,4099,3,5,3,7,3,5,3,0] (.node 1499133 12280897534 [1535112191] [5,1453,31,11,5,13,23,31,5,0,19,353] (.node 1467857 3006171134 [] [3,29,3,67,3,2039,3,331,3,61] (.node 1461387 93528766 [5845547,46764383] [7,0,5,7,0] .nil .nil) (.node 1498269 5993074 [2996537] [0] .nil .nil)) (.node 1566847 1604451326 [] [79,3,5,3,7,3,5,3,71] (.node 1564481 13123817832446 [6561908916223] [3,7,3,5,3,8807,3,5,3,61,3,5,3,7,3,5,3,31,3,5,3,0] .nil .nil) (.node 1572511 105529426837502 [50320351,201281407] [11,3,13,3,0,3,0,3,1493,3,11,3,109,3,13,3,5347,3,71,3,11,3,251,3,59] .nil .nil))) (.node 1699981 6799922 [3399961] [0] (.node 1572861 6597057183742 [3145721,805304831,3221219327,824632147967] [0,23,47,5,19,17,29,5,0,13,0,5,23,17,211,5,113,11,0,5,59] (.node 1572663 13192453423102 [1649056677887,6596226711551] [5,29,7,31,5,7,3089,11,5,163,19,7,5,31,7,207497,5,7,31,0,5,0] .nil .nil) (.node 1642161 105098302 [6568643,13137287,52549151] [19,0,0,5,0] .nil .nil)) (.node 1709949 7003951102 [218873471,3501975551] [13,5,67,19,11,5,0,109,257,5,0] (.node 1709769 448205684734 [437700863,7003213823] [11,5,83,13,23,5,6841,0,63247,5,11,0,48049,5,277,13,2551] .nil .nil) .nil))) (.node 1793983 459259646 [14351863] [5,3,0,3,5,3,211] (.node 1784513 59878320111614 [467799375871,29939160055807] [3,1447,3,181,3,11,3,13,3,37,3,23,3,25801,3,11,3,0,3,13,3,2591,3,0] (.node 1726447 28286107646 [3452893] [0,3,5,3,7,3,5,3,13,3,5,3,1907] (.node 1720843 440535806 [13766743,220267903] [5,3,0,3,5,3,0] .nil .nil) (.node 1729687 6918746 [3459373] [0] .nil .nil)) (.node 1793683 7346925566 [14349463,3673462783] [5,3,0,3,5,3,151,3,5,3,0] (.node 1787113 7320014846 [14296903,3660007423] [5,3,0,3,5,3,29,3,5,3,0] .nil .nil) (.node 1793829 1836880894 [3587657,14350631] [0,5,0,23,7,5,397,7,263] .nil .nil))) (.node 1994623 2091513806846 [255311743,4084987903] [5,3,7,3,5,3,0,3,5,3,0,3,5,3,7,3,5,3,113] (.node 1990059 32605126654 [3980117,16302563327] [0,5,7,59,223,5,13,61,7,5,29,7,0] (.node 1969221 31507534 [] [13,7,59] .nil .nil) (.node 1990201 7960802 [3980401] [0] .nil .nil)) (.node 2279863 149413101566 [18238903] [5,3,0,3,5,3,19,3,5,3,733,3,5,3,89] (.node 2096893 8588873726 [] [5,3,7,3,5,3,13,3,5,3,21407] .nil .nil) .nil))))
private def wTree17 : Cache := .node 1345317 44083347454 [21525071] [11,643,5,0,19,7,5,239,7,79,5,7,5009,17863] wTree15 wTree16
private def wTree18 : Cache := (.node 2922999 93535966 [23383991] [109,5,0,229] (.node 2562789 5374558076926 [10497183743,167954939903,2687279038463] [53,5,19,11,3539,5,59,67,13,5,109,0,367,5,589717,0,103,5,41,0] (.node 2351603 75251294 [] [3,7,3,5077] (.node 2338603 598682366 [] [5,3,7,3,5,3,71] (.node 2310141 2422358409214 [4620281,73924511] [0,1709,7,5,0,7,131,5,7,8243,13,5,79,11,7,5,181763,7,257] .nil .nil) (.node 2350461 9401842 [] [67] .nil .nil)) (.node 2442257 78152222 [39076111] [3,29,3,0] (.node 2359293 1236949008382 [9437171,18874343,301989503,2415916031,38654656511] [5,0,0,17,5,67,0,26161,5,0,107,13,5,0,7079,47,5,181] .nil .nil) (.node 2511309 40180942 [5022617,20090471] [0,5,0] .nil .nil))) (.node 2653687 695648124926 [5307373,84917983,21739003903] [0,3,5,3,0,3,5,3,7,3,5,3,0,3,5,3,367] (.node 2616847 10467386 [5233693] [0] (.node 2576017 42205462526 [1318920703,21102731263] [577,3,5,3,53,3,5,3,0,3,5,3,0] .nil .nil) (.node 2625383 1344196094 [10501531,42006127,672098047] [3,0,3,0,3,37,3,0] .nil .nil)) (.node 2922701 374105726 [11690803] [3,0,3,5,3,1867] (.node 2690781 44085755902 [5381561,21526247,22042877951] [0,7,0,5,7,11,41,5,73,389,7,5,0] .nil .nil) .nil))) (.node 3145719 51539460094 [6291437,6442432511,25769730047] [0,5,13,53,19,5,967,47,349,5,0,84067,0] (.node 3128771 1640377090046 [] [3,7,3,5,3,461,3,5,3,83,3,5,3,7,3,5,3,1483] (.node 2980937 6251477991422 [47694991,3052479487,195358687231] [3,11,3,0,3,7,3,47,3,0,3,7,3,17,3,0,3,7,3,73] (.node 2976353 380973182 [] [3,7,3,691,3,61] .nil .nil) (.node 2997723 767417086 [47963567,383708543] [5,11,7,0,5,7,0] .nil .nil)) (.node 3145327 824528601086 [1610407423] [19,3,5,3,4451,3,5,3,0,3,5,3,89,3,5,3,179] (.node 3135487 821949104126 [100335583] [23,3,5,3,0,3,5,3,461,3,5,3,107,3,5,3,251] .nil .nil) (.node 3145341 103066533886 [6290681,402603647] [0,19,113,5,5821,1319,0,5,3929,11,47,5,181,93893] .nil .nil))) (.node 3452893 883940606 [441970303] [5,3,197,3,5,3,0] (.node 3449829 231514105184254 [6899657,883156223,226087993343] [0,5,1447,11,12347,5,13,0,19,5,1823,3547,503,5,17,0,29,5,13,269,37,5,17,11,1301551] (.node 3145721 103078985726 [201326143] [3,19,3,5,3,0,3,5,3,227,3,5,3,1487] .nil .nil) (.node 3452671 226274246654 [] [19,3,23,3,3083,3,104207,3,11,3,41,3,51329,3,67] .nil .nil)) (.node 3489011 7145494526 [13956043,3572747263] [3,0,3,5,3,7,3,5,3,0] (.node 3465183 29068061835262 [13860731,55442927,1816753864703,3633507729407,14534030917631] [5,0,7,0,5,7,359,149,5,47,31573,7,5,23,7,2879,5,7,0,0,5,0] .nil .nil) .nil))))
private def wTree19 : Cache := (.node 4717533 9661507582 [301922111,603844223] [5,7,11,17,5,0,0,7,5,24229] (.node 4194271 1125891048472574 [33554167,137437872127] [7,3,0,3,229,3,7,3,31,3,43,3,7,3,0,3,19,3,7,3,20333,3,31013,3,7,3,3229] (.node 3897331 1021661937662 [31178647] [7,3,0,3,431,3,7,3,23,3,29,3,7,3,107,3,577] (.node 3509049 14036194 [7018097] [0] (.node 3489789 3659308990462 [27918311,1786771967,228706811903,1829654495231] [11,5,0,739,7,5,41,7,0,5,7,109,883,5,67,0,7,5,0] .nil .nil) (.node 3587707 229613246 [114806623] [7,3,5,3,0] .nil .nil)) (.node 3938447 132152352047102 [252060607,4032969727,16131878911] [3,7,3,1889,3,0,3,7,3,0,3,0,3,7,3,258847,3,71,3,7,3,587,3,24061] (.node 3938439 2016480766 [504120191] [397,5,7,1171,11,5,0,367] .nil .nil) (.node 3995647 268143331115006 [] [2647,3,5,3,23,3,5,3,659,3,5,3,11,3,5,3,643,3,5,3,9137,3,5,3,5802047] .nil .nil))) (.node 4636663 1186985726 [593492863] [5,3,13,3,5,3,0] (.node 4603061 36824486 [] [3,269] (.node 4378823 2241957374 [17515291,1120978687] [3,0,3,11,3,7,3,0] .nil .nil) (.node 4620281 36962246 [] [3,3533] .nil .nil)) (.node 4693443 9842863374334 [18773771,1201521407,307589480447,1230357921791,4921431687167] [5,0,11,19,5,107,241,0,5,349,17,13,5,31123,15401,0,5,0,17,0] (.node 4675871 2451503054846 [] [3,101,3,5,3,17,3,5,3,7,3,5,3,17,3,5,3,163] .nil .nil) .nil))) (.node 5318491 1394210504702 [] [191,3,61,3,6203,3,47,3,11,3,401,3,523,3,46993,3,157] (.node 5125629 2624322046 [41005031] [37,5,0,151,587,5,401,191] (.node 5099377 20397506 [] [431] (.node 4717821 79151901966334 [9435641,2415524351,38648389631] [0,79,17,5,337,25189,41,5,0,13,17,5,0,11,29,5,112501,85691,17,5,383,13,149] .nil .nil) (.node 5125583 167955103742 [83977551871] [3,1811,3,197,3,7,3,1607,3,11,3,7,3,0] .nil .nil)) (.node 5307373 21738999806 [] [5,3,7,3,5,3,13,3,5,3,61] (.node 5147641 5397692809214 [10295281,2635592191,42169475071] [0,3,13,3,7,3,3049,3,0,3,7,3,0,3,13,3,7,3,67] .nil .nil) .nil)) (.node 5983869 784317677566 [12254963711,49019854847,392158838783] [59,5,137,37,31,5,9437,97,13,5,0,2063,0,5,31,0] (.node 5353539 43856191486 [10707077,2741011967] [0,5,653,13,7,5,179,7,0,5,7,30637] (.node 5352871 350805753854 [2740669951,10962679807] [23,3,11,3,389,3,31,3,0,3,0,3,11,3,617] .nil .nil) (.node 5972011 100193718501374 [47776087] [31,3,0,3,347,3,13,3,59,3,31,3,137,3,61,3,181,3,13,3,29,3,375757] .nil .nil)) (.node 6160337 807447691262 [1577046271] [3,17,3,487,3,7,3,0,3,17,3,7,3,109,3,816691] (.node 6152191 6299843582 [49217527,196870111] [19,3,0,3,0,3,13,3,1123] .nil .nil) .nil))))
private def wTree20 : Cache := .node 3489153 457330262014 [13956611,55826447,893223167] [5,0,13,0,5,11807,11,0,5,47,277,43,5,30757,13,599] wTree18 wTree19
private def wTree21 : Cache := .node 2309721 9238882 [4619441] [0] wTree17 wTree20
private def wTree22 : Cache := (.node 7995391 8383775113214 [15990781,255852511,16374560767,4191887556607] [0,3,619,3,0,3,11,3,101,3,0,3,53,3,17,3,11,3,0] (.node 6873883 1845193917595646 [] [5,3,199,3,5,3,1283,3,5,3,7,3,5,3,131,3,5,3,11423,3,5,3,7,3,5,3,1571] (.node 6291437 3298524921854 [402651967,6442431487,1649262460927] [3,19,3,11,3,0,3,43,3,0,3,449,3,11,3,13,3,0] (.node 6290679 25766621182 [12581357,3220827647,12883310591] [0,5,13,17,11,5,7681,31,0,5,0] (.node 6290047 402563006 [12580093] [0,3,5,3,971] .nil .nil) (.node 6290681 3298128560126 [] [3,227,3,5,3,71,3,5,3,11,3,5,3,103,3,5,3,631] .nil .nil)) (.node 6652203 212870494 [53217623] [5,1223,0,1093] (.node 6513763 426885971966 [13340186623] [5,3,19,3,5,3,7,3,5,3,0,3,5,3,14503] .nil .nil) (.node 6839589 1750934782 [13679177,875467391] [0,5,7,11,127,5,0] .nil .nil))) (.node 7795159 130781066297342 [15964485631,63857942527,1021727080447,65390533148671] [19,3,7,3,67,3,29,3,7,3,0,3,0,3,7,3,0,3,19,3,7,3,0] (.node 7026641 14390560766 [] [3,43,3,5,3,173,3,5,3,89] (.node 6905013 1767683326 [27620051] [5,0,317,151,5,11,137] .nil .nil) (.node 7148671 114378734 [57189367] [71,3,0] .nil .nil)) (.node 7995331 130995503102 [255850591] [223,3,7,3,0,3,13,3,7,3,10267,3,74381] (.node 7961061 8152126462 [31844243,4076063231] [1933,0,1877,5,29,43,113,5,0] .nil .nil) .nil))) (.node 9357281 1197731966 [37429123] [3,0,3,5,3,3187] (.node 9119683 597667545086 [72957463,1167319423,18677110783] [5,3,0,3,5,3,0,3,5,3,0,3,5,3,4679] (.node 8929059 73146851326 [285729887,2285839103,4571678207] [89,5,11,13,0,5,29,0,0,5,1447,73] (.node 8807363 288599670782 [140917807] [3,4337,3,0,3,29,3,11,3,317,3,2551,3,131] .nil .nil) (.node 9114487 9333234686 [291663583,4666617343] [7,3,5,3,0,3,5,3,0] .nil .nil)) (.node 9239071 605491757054 [4730404351] [11,3,2879,3,7,3,157,3,0,3,7,3,167,3,199] (.node 9199543 39511736323145726 [] [5,3,23,3,5,3,163,3,5,3,13,3,5,3,761,3,5,3,4871,3,5,3,13,3,5,3,233,3,5,3,149] .nil .nil) (.node 9306041 74448326 [37224163] [3,0] .nil .nil))) (.node 9406461 19264432126 [18812921,37625843,1204027007] [0,0,7,5,43,7,0,5,7,2239] (.node 9386313 38446338046 [75090503,600724031,1201448063] [5,103,0,23,5,0,0,17,5,19,11587] (.node 9385931 19222386686 [9611193343] [3,7,3,5,3,11,3,5,3,0] .nil .nil) (.node 9388031 19226687486 [] [3,7,3,5,3,151,3,5,3,229] .nil .nil)) (.node 9698107 9930861566 [19396213,310339423] [0,3,5,3,0,3,5,3,2683] (.node 9568183 627060441086 [] [5,3,4987,3,5,3,359,3,5,3,7,3,5,3,12457] .nil .nil) .nil))))
private def wTree23 : Cache := (.node 12535807 12836666366 [6418333183] [7,3,5,3,13,3,5,3,0] (.node 11691993 47890403326 [93535943] [5,149,0,31,5,11,211,157,5,12539,1483] (.node 10493239 11002958577662 [1375369822207] [59,3,7,3,23,3,6029,3,7,3,19,3,101,3,7,3,0,3,206279] (.node 10295281 42169470974 [20590561,1317795967,21084735487] [0,3,11,3,47,3,0,3,16319,3,0] (.node 10251193 2624305406 [] [5,3,7,3,5,3,151] .nil .nil) (.node 10492189 171904024574 [20984377,335750047] [0,3,7,3,0,3,13,3,7,3,313,3,137] .nil .nil)) (.node 10707077 1370505854 [171313231,685252927] [3,1303,3,0,3,0] (.node 10614713 5565166649342 [43477864447] [3,23,3,7,3,467,3,73,3,7,3,0,3,441403,3,7,3,2179] .nil .nil) (.node 10729029 686657854 [85832231] [23,5,0,547,2129] .nil .nil))) (.node 11986941 3068656894 [47947763] [31,0,7,5,11,7,2467] (.node 11942071 12522169040894 [1528585087,24457361407] [2027,3,7,3,13,3,0,3,7,3,0,3,6761,3,7,3,13,3,151] (.node 11753949 752252734 [94031591] [7,5,0,7,2441] .nil .nil) (.node 11967743 1531871102 [765935551] [3,251,3,7,3,0] .nil .nil)) (.node 12534271 210290171969534 [102680748031,1642891968511] [89,3,7,3,1009,3,1693,3,7,3,503,3,0,3,7,3,0,3,11,3,7,3,89] (.node 11991563 383730014 [191865007] [3,71,3,0] .nil .nil) .nil))) (.node 13143887 26918680574 [13459340287] [3,1223,3,11,3,7,3,13,3,0] (.node 13027577 416882462 [208441231] [3,1879,3,0] (.node 12581357 412265906174 [] [3,61,3,13,3,1201,3,971,3,163,3,23,3,2237] (.node 12540421 51365564414 [100323367] [59,3,0,3,19,3,23,3,26981,3,13381] .nil .nil) (.node 12582813 13194035724286 [1610600063,3221200127,3298508931071] [5,2707,41,13,5,3037,0,0,5,11,4241,73061,5,1151,97,13,5,0,79] .nil .nil)) (.node 13136469 6725872126 [] [3361,5,2017,29,17,5,16691,107] (.node 13027601 26680526846 [] [3,1289,3,5,3,941,3,5,3,61] .nil .nil) .nil)) (.node 13766471 1762108286 [] [3,587,3,5,3,4273] (.node 13304771 106438166 [53219083] [3,0] (.node 13300867 851255486 [425627743] [251,3,5,3,0] .nil .nil) (.node 13394551 53578202 [26789101] [0] .nil .nil)) (.node 14035253 7186049534 [56141011,224564047,3593024767] [3,0,3,0,3,7,3,0] (.node 14027613 29418036658174 [56110451,224441807] [5,0,1663,0,5,211,491,29,5,2129,11,21859,5,142567,19,59,5,113783,36607,7103] .nil .nil) .nil))))
private def wTree24 : Cache := .node 10249471 167927332862 [20498941] [0,3,7,3,13,3,7621,3,7,3,61,3,124291] wTree22 wTree23
private def wTree25 : Cache := (.node 18230071 4778903732222 [] [6701,3,41,3,23,3,17,3,11,3,13,3,67,3,17,3,131] (.node 15988771 65490006014 [] [79,3,7,3,353,3,13,3,7,3,163] (.node 15671741 125373926 [] [3,101] (.node 14350559 459217886 [] [3,5,3,59] (.node 14305591 14648925182 [1831115647] [179,3,6719,3,37,3,0,3,5791] .nil .nil) (.node 15372381 245958094 [30744761,122979047] [0,31,0] .nil .nil)) (.node 15922119 16304249854 [254753903] [743,5,13,0,61,5,29,11,2521] (.node 15872291 126978326 [] [3,113] .nil .nil) (.node 15980641 16756916617214 [8182088191,130913411071,523653644287] [11,3,97,3,1429,3,29,3,0,3,11,3,0,3,0,3,32089,3,272717] .nil .nil))) (.node 17526661 1148627255294 [35053321,140213287,143578406911,574313627647] [0,3,0,3,3533,3,619,3,557,3,37,3,0,3,0] (.node 16777183 68719341566 [] [5,3,19,3,5,3,17,3,5,3,33773] (.node 15990781 67070196711422 [] [467,3,43,3,7,3,47,3,71,3,7,3,48121,3,223,3,7,3,23,3,281] .nil .nil) (.node 17515291 286970527742 [35030581,140122327,2241957247,143485263871] [0,3,0,3,41,3,0,3,11,3,191,3,0] .nil .nil)) (.node 18228193 305818331250686 [597301428223] [5,3,23,3,5,3,7,3,5,3,691,3,5,3,0,3,5,3,7,3,5,3,61627] (.node 17857927 71431706 [35715853] [0] .nil .nil) .nil))) (.node 19398619 317826973694 [158913486847] [73,3,67,3,7,3,13,3,19,3,7,3,0] (.node 18771967 78735336275966 [600702943,9611247103] [7,3,5,3,0,3,5,3,0,3,5,3,7,3,5,3,47981,3,5,3,1612759] (.node 18481011 18924555262 [147848087] [743,1579,0,5,11,43,19,5,149] (.node 18478651 1211016871934 [147829207,9461069311] [31,3,0,3,7,3,41,3,0,3,7,3,17,3,96323] .nil .nil) (.node 18609881 609808580606 [1191032383] [3,23,3,5,3,0,3,5,3,13,3,5,3,97] .nil .nil)) (.node 19134103 4898330366 [2449165183] [5,3,31,3,5,3,0] (.node 18775423 19687457947646 [] [5,3,11,3,5,3,409,3,5,3,7,3,5,3,61,3,5,3,50359] .nil .nil) (.node 19396177 5084591423486 [620677663] [151,3,5,3,0,3,5,3,13,3,5,3,31,3,5,3,642701] .nil .nil))) (.node 20984377 83937506 [41968753] [0] (.node 20234371 82879983614 [40468741,161874967] [0,3,0,3,47,3,17,3,137,3,3343] (.node 19541289 40981053308926 [39082577,156330311,40020559871,1280657915903] [0,5,0,11,15727,5,41,19,89,5,0,13,23,5,367,0,37,5,83,89] .nil .nil) (.node 20498941 343915160928254 [171957580464127] [157,3,7,3,487,3,89,3,7,3,13217,3,617,3,7,3,343333,3,19381,3,7,3,0] .nil .nil)) (.node 21078527 2762804690942 [337256431,5396102911] [3,29,3,0,3,7,3,0,3,47,3,7,3,4373,3,103] (.node 21005311 1344339902 [672169951] [17,3,101,3,0] .nil .nil) .nil))))
private def wTree26 : Cache := (.node 25083391 6575460450302 [802668511] [7,3,15649,3,0,3,7,3,13,3,613,3,7,3,967,3,2113] (.node 23981723 196458274814 [383707567] [3,73,3,0,3,13,3,43,3,281,3,967] (.node 23517583 376281326 [188140663] [5,3,0] (.node 23385477 12260724965374 [383147655167] [6607,29,5,23677,13,11,5,211,8861,73751,5,1453,331,0,5,11,13,10789] (.node 21444571 5489810174 [2744905087] [3539,3,7,3,61,3,0] .nil .nil) (.node 23486417 12025045502 [93945667] [3,0,3,11,3,4801,3,3527] .nil .nil)) (.node 23932641 98028097534 [47865281,1531689023] [0,149,11,5,1283,0,853,5,41,167,347] (.node 23882191 97821454334 [764230111,48910727167] [7,3,23,3,0,3,7,3,13,3,0] .nil .nil) (.node 23935487 3063742334 [382967791] [3,7,3,0,3,1801] .nil .nil))) (.node 23986173 767557534 [95944691] [5,0,7,601] (.node 23985993 12280828414 [3070207103,6140414207] [5,17,13,11,5,1091,0,0] (.node 23982271 392925528062 [47964541,12278922751] [0,3,673,3,89,3,19,3,0,3,103,3,241] .nil .nil) (.node 23986111 24561777662 [191888887] [11,3,0,3,7,3,13,3,79] .nil .nil)) (.node 25072651 25674394622 [50145301,200581207] [0,3,0,3,7,3,13,3,2659] (.node 24638387 807350665214 [] [3,167,3,7,3,103,3,11,3,7,3,2477,3,773] .nil .nil) .nil))) (.node 27492163 1801726394366 [] [5,3,43,3,5,3,65713,3,5,3,11,3,5,3,7477] (.node 27109591 108438362 [54219181] [0] (.node 26055083 3415091838974 [6670101247,26680404991] [3,2647,3,17,3,409,3,0,3,0,3,17,3,16369,3,1189151] (.node 25161727 105535932203006 [] [197,3,5,3,5059,3,5,3,229,3,5,3,223211,3,5,3,11,3,5,3,225263] .nil .nil) (.node 26789029 109727862782 [] [13,3,7,3,1181,3,79,3,7,3,99391] .nil .nil)) (.node 27454913 921234011324414 [109819651,1757114431,28113830911,112455323647,449821294591,460617005662207] [3,0,3,557,3,0,3,733,3,0,3,0,3,0,3,2207,3,97,3,41,3,8929,3,0] (.node 27202793 55711320062 [435244687] [3,7,3,0,3,89,3,7,3,27767] .nil .nil) .nil)) (.node 27913153 7145767166 [223305223,3572883583] [5,3,0,3,5,3,0] (.node 27675007 1771200446 [55350013] [0,3,5,3,4951] (.node 27598629 28260996094 [55197257,220789031,441578063,14130498047] [0,5,0,0,7,5,13,7,0] .nil .nil) (.node 27717213 227059408894 [443475407,7095606527,113529704447] [5,163,11,0,5,89,181,0,5,13,3221,0] .nil .nil)) (.node 28555073 239537313808382 [29240394751,467846316031,119768656904191] [3,1021,3,29,3,7,3,193,3,0,3,7,3,0,3,11083,3,7,3,643,3,0] (.node 27918123 57176315902 [223344983] [5,7,0,13309,5,13,181,7,5,17977] .nil .nil) .nil))))
private def wTree27 : Cache := .node 21079923 1381493833726 [84319691,5396460287,86343364607] [5,0,11,7,5,23,7,0,5,7,31,0,5,113,2861] wTree25 wTree26
private def wTree28 : Cache := .node 14296903 3660007166 [114375223] [5,3,0,3,5,3,131] wTree24 wTree27
private def wTree29 : Cache := .node 6267367 420595879641086 [200555743] [449,3,5,3,0,3,5,3,7,3,5,3,11,3,5,3,1987,3,5,3,7,3,5,3,912871] wTree21 wTree28
private def wTree30 : Cache := .node 905833 14493326 [7246663] [5,3,0] wTree14 wTree29
private def wTree31 : Cache := (.node 36457879 2333304254 [] [53,3,11,3,211] (.node 31977481 2095676194814 [1023279391,65489881087] [7,3,4861,3,0,3,7,3,42017,3,0,3,7,3,31531] (.node 31839169 521652944894 [63678337] [0,3,29,3,11,3,23,3,151,3,19,3,103] (.node 31178647 31926934526 [62357293,997716703] [0,3,5,3,0,3,5,3,37199] (.node 28704549 7348364542 [918545567] [283,5,17,107,0,5,823] .nil .nil) (.node 31476567 32232004606 [] [67,17,5,157,109,23,5,31,1327] .nil .nil)) (.node 31959331 2094486716414 [63918661,1022698591,65452709887,261810839551,1047243358207] [0,3,23,3,0,3,11,3,29,3,0,3,0,3,0] (.node 31844139 32608398334 [] [101,5,197,19,23,5,11,32321,127] .nil .nil) (.node 31975711 2095560196094 [4092891007] [97,3,71,3,19,3,0,3,127,3,29,3,73,3,8669] .nil .nil))) (.node 35030581 573941039102 [1120978591,17935657471,71742629887] [47,3,263,3,0,3,19,3,0,3,0,3,349] (.node 33548287 140711714357246 [] [397,3,5,3,1483,3,5,3,23,3,5,3,677,3,5,3,401,3,5,3,269] (.node 31981507 523985010686 [1023408223] [31,3,5,3,0,3,5,3,47,3,5,3,5171] .nil .nil) (.node 33554167 140736376864766 [1073733343] [17,3,5,3,0,3,5,3,17,3,5,3,79,3,5,3,17,3,5,3,73523] .nil .nil)) (.node 35786221 9161272574 [71572441,286289767] [0,3,0,3,7,3,83] (.node 35479481 72661977086 [2270686783] [3,7,3,5,3,0,3,5,3,107] .nil .nil) .nil))) (.node 37601303 77007468542 [9625933567] [3,11,3,499,3,13,3,0,3,811] (.node 37219691 1219614834686 [2382060223] [3,11,3,5,3,0,3,5,3,79,3,5,3,131] (.node 36478903 149417586686 [74708793343] [5,3,293,3,5,3,13,3,5,3,0] (.node 36457951 597327069182 [1166654431,4666617727,298663534591] [19,3,5479,3,0,3,0,3,11,3,29,3,0] .nil .nil) (.node 36962047 605586178046 [] [23,3,5,3,29,3,5,3,123631,3,5,3,263] .nil .nil)) (.node 37224377 76235524094 [] [3,11,3,61,3,7,3,50053,3,45893] (.node 37224163 595586606 [297793303] [5,3,0] .nil .nil) (.node 37429697 306624077822 [2395500607] [3,107,3,7,3,0,3,46499,3,7,3,983] .nil .nil))) (.node 38272951 160528391471102 [1224734431,4898937727,1254128058367,80264195735551] [97,3,43,3,0,3,0,3,11,3,13,3,29,3,0,3,43,3,11,3,0] (.node 37741471 39574800695294 [4830908287,309178130431] [17,3,43,3,6113,3,0,3,17,3,83,3,0,3,397,3,17,3,983] (.node 37602813 19252640254 [300822503] [5,151,0,59,5,809,15973,73] .nil .nil) (.node 38268133 156746272766 [] [5,3,7,3,5,3,67,3,5,3,127033] .nil .nil)) (.node 38792539 155170154 [77585077] [0] (.node 38273023 642114773843966 [20066086682623,321057386921983] [5,3,19,3,5,3,11,3,5,3,101,3,5,3,59,3,5,3,0,3,5,3,0] .nil .nil) .nil))))
private def wTree32 : Cache := (.node 50137111 3285785706494 [401096887,102680803327,410723213311,1642892853247] [2971,3,0,3,13,3,347,3,11,3,0,3,0,3,0] (.node 47697857 100029656203262 [50014828101631] [3,59,3,7,3,13,3,43,3,7,3,37,3,11,3,7,3,13,3,0] (.node 42547891 174276161534 [1361532511,87138080767] [761,3,7,3,0,3,17,3,7,3,0] (.node 42010343 1376594919422 [10754647807,172074364927,688297459711] [3,199,3,7,3,1433,3,0,3,7,3,0,3,0] (.node 41968753 10744000766 [5372000383] [5,3,7,3,5,3,0] .nil .nil) (.node 42159763 2762982227966 [337278103] [5,3,0,3,5,3,11,3,5,3,7,3,5,3,1879] .nil .nil)) (.node 47015223 385148706814 [48143588351] [5,41,23,607,5,277,29,131,5,0,587,421] (.node 46972543 12024971006 [6012485503] [5,3,2713,3,5,3,0] .nil .nil) (.node 47694991 3200756664500222 [1526239711,97679341567,1600378332250111] [2017,3,7,3,0,3,13,3,7,3,0,3,19,3,7,3,1171,3,13,3,7,3,16508969,3,0] .nil .nil))) (.node 49217527 196870106 [98435053] [0] (.node 47964541 3143404158974 [392925519871] [19,3,907,3,7,3,31,3,137,3,7,3,0,3,9141151] (.node 47762431 200330155393022 [6260317356031] [37,3,29,3,19,3,271,3,11,3,13,3,82013,3,467,3,0,3,11,3,73] .nil .nil) (.node 47972343 392989433854 [191889371,383778743] [5,0,0,9403,5,53,937,13,5,11,23,56149] .nil .nil)) (.node 50063201 26247535525886 [13123767762943] [3,1487,3,5,3,109,3,5,3,11,3,5,3,89,3,5,3,0] (.node 49282931 25838449328126 [12919224664063] [3,83,3,5,3,11,3,5,3,19,3,5,3,23,3,5,3,0] .nil .nil) .nil))) (.node 55442927 28386778622 [221771707,887086831,14193389311] [3,0,3,0,3,7,3,0] (.node 52545873 13451743486 [] [5,7,26729,12011,5,367,79] (.node 50320351 211058849480702 [1610251231,25764019711,103056078847] [7,3,31,3,0,3,7,3,0,3,0,3,7,3,59,3,197,3,7,3,73] (.node 50138623 12835487486 [] [5,3,11,3,5,3,163] .nil .nil) (.node 50331549 6597056790526 [100663097,3298528395263] [0,5,2551,113,7,5,59,7,13,5,7,53,37,5,32839,0] .nil .nil)) (.node 54673361 111971043326 [] [3,197,3,5,3,7,3,5,3,1697] (.node 54673337 7166143627262 [895767953407,3583071813631] [3,37,3,14969,3,43,3,11,3,13,3,57283,3,0,3,0] .nil .nil) (.node 54684579 55997008894 [437476631,6999626111] [53,5,0,17,37,5,0,11,241] .nil .nil))) (.node 57194551 14641805054 [] [19,3,7,3,13,3,277] (.node 56213431 224853722 [112426861] [0] (.node 55836601 3659307483134 [] [691,3,11,3,7,3,53,3,5347,3,7,3,11,3,293] .nil .nil) (.node 57110527 239538911838206 [467849437183] [29,3,5,3,379,3,5,3,31,3,5,3,0,3,5,3,23,3,5,3,1223] .nil .nil)) (.node 57409463 7524773134334 [229637851,14696822527,235149160447] [3,0,3,79,3,17,3,0,3,11,3,0,3,17,3,251] (.node 57402309 470239715326 [459218471,117559928831] [79,5,0,23,19,5,11,13,61,5,0,37441] .nil .nil) .nil))))
private def wTree33 : Cache := .node 38797201 2542613364734 [310377607,4966041727] [29,3,0,3,7,3,0,3,19,3,7,3,245899,3,971] wTree31 wTree32
private def wTree34 : Cache := (.node 74448683 38117725694 [1191178927,19058862847] [3,13,3,0,3,7,3,0] (.node 67108351 4398012891134 [536866807,2199006445567] [31,3,0,3,7,3,761,3,11,3,7,3,18583,3,0] (.node 63831577 65363534846 [2042610463] [349,3,5,3,0,3,5,3,211] (.node 62687447 8023993214 [250749787,4011996607] [3,0,3,7,3,0] (.node 62361199 1021725884414 [] [2927,3,271,3,11,3,67,3,104021,3,127,3,1597] .nil .nil) (.node 63681817 1043362889726 [127363633] [0,3,5,3,827,3,5,3,229,3,5,3,359] .nil .nil)) (.node 63962953 16374515966 [511703623] [5,3,0,3,5,3,79] (.node 63926143 16365092606 [8182546303] [5,3,7,3,5,3,0] .nil .nil) (.node 63963007 16767518507006 [127926013,2046816223] [0,3,5,3,0,3,5,3,67931,3,5,3,29,3,5,3,1907377] .nil .nil))) (.node 73653191 2413467762686 [] [3,193,3,5,3,11411,3,5,3,10691,3,5,3,203563] (.node 70459251 281837002 [140918501] [0] (.node 70458721 1127339534 [] [7,3,373] .nil .nil) (.node 70959043 290648240126 [145324120063] [5,3,7,3,5,3,21163,3,5,3,0] .nil .nil)) (.node 74439737 152452581374 [297758947,76226290687] [3,0,3,11,3,7,3,17,3,0] (.node 73915161 591321286 [147830321,295660643] [0,0] .nil .nil) .nil))) (.node 82009331 656074646 [] [3,4597] (.node 76545829 5016507449342 [612366631,2508253724671] [23,3,0,3,29,3,11,3,71,3,127,3,18041,3,0] (.node 75485181 1236749205502 [] [127,7,13,5,7,23,97,5,11,17,7,5,3319] (.node 75103683 2460997484542 [300414731] [5,0,13,7,5,29,7,61,5,7,11,23,5,71] .nil .nil) (.node 76528513 80245962047486 [612228103,40122981023743] [5,3,0,3,5,3,97,3,5,3,11,3,5,3,2837,3,5,3,0] .nil .nil)) (.node 78165249 5002575934 [] [67,5,7,257,79] (.node 77585077 310340306 [] [61] .nil .nil) (.node 80367087 164591794174 [5143493567,20573974271] [6829,4001,5,11,83,0,5,0,13,61] .nil .nil))) (.node 85345103 2796588335102 [] [3,47,3,7,3,13,3,2281,3,7,3,463,3,574031] (.node 83945839 88023592075262 [10745067391] [17,3,953,3,11,3,0,3,17,3,41,3,103,3,11,3,17,3,113] (.node 82346221 84322530302 [10540316287] [263,3,19,3,33893,3,0,3,773] .nil .nil) (.node 84918199 5565199089662 [679345591,10869529471,43478117887,695649886207] [59,3,0,3,7,3,0,3,0,3,7,3,0,3,257] .nil .nil)) (.node 93535941 1532492857342 [187071881,95780803583] [0,7,13,5,7,50849,907,5,167,0,7,5,317] (.node 85651849 1403319894014 [685214791,701659947007] [233,3,0,3,1601,3,11,3,24697,3,41,3,0] .nil .nil) .nil))))
private def wTree35 : Cache := (.node 100644861 1648965402622 [6441271103] [23,7,13,5,7,0,59,5,19,29,7,5,97] (.node 95944521 392988758014 [] [73,13,7,5,71,7,28439,5,7,73,173] (.node 95874091 392700276734 [191748181,766992727,3067970911] [0,3,0,3,0,3,19,3,1451,3,367] (.node 95530447 1565170843646 [191060893] [0,3,5,3,29,3,5,3,1047649,3,5,3,1013] (.node 95435929 1563622260734 [3053949727] [11,3,7,3,0,3,127,3,7,3,11,3,104543] .nil .nil) (.node 95873801 12271846526 [] [3,7,3,5,3,163] .nil .nil)) (.node 95929027 25147218853886 [191858053,49115661823,12573609426943] [0,3,5,3,19,3,5,3,0,3,5,3,11,3,5,3,0] (.node 95927133 24557346046 [] [5,67,7,251,5,7,204887] .nil .nil) (.node 95932443 6287028584446 [383729771] [5,0,17,13,5,263,73,719,5,2113,17,1619,5,59,18481] .nil .nil))) (.node 100268101 102674535422 [12834316927] [677,3,89,3,11,3,0,3,95929] (.node 100126211 52494970912766 [400504843,102529240063] [3,0,3,5,3,19,3,5,3,0,3,5,3,11,3,5,3,479] (.node 95944701 6287831924734 [3070230431,3143915962367] [11,83,53,5,0,317,607,5,13,3863,11,5,10949,29,0] .nil .nil) (.node 100138817 840025281396734 [410168594431,6562697510911,420012640698367] [3,7,3,11,3,13,3,7,3,149867,3,0,3,7,3,0,3,13,3,7,3,0] .nil .nil)) (.node 100335583 410974547966 [205487273983] [5,3,11,3,5,3,17,3,5,3,0] (.node 100278271 6571836768254 [51342474751] [331,3,191,3,7,3,74713,3,0,3,7,3,67,3,349] .nil .nil) .nil))) (.node 111655097 3658714218494 [114334819327] [3,29,3,109,3,7,3,11,3,0,3,7,3,1601] (.node 100663097 824632090622 [25769752831,412316045311] [3,43,3,197,3,23,3,0,3,109,3,0] (.node 100650623 206132475902 [1610409967,6441639871] [3,1321,3,0,3,0,3,7019,3,59] (.node 100646911 1648998989822 [12882804607] [17,3,7,3,79,3,0,3,7,3,167,3,292661] .nil .nil) (.node 100662501 6597017665534 [201325001,805300007,3298508832767] [0,7,0,5,7,11,97,5,41,13,7,5,37,7,0] .nil .nil)) (.node 109972021 112611349502 [56305674751] [431,3,631,3,21773,3,991,3,0] (.node 109819651 7197140647934 [3598570323967] [7,3,11,3,17,3,7,3,139,3,79,3,7,3,0] .nil .nil) .nil)) (.node 112289091 459936116734 [449156363] [1657,0,13,5,19,23,89,5,11,1297,1979] (.node 111673343 14294187902 [446693371] [3,0,3,67,3,151901] (.node 111673131 457413144574 [228706572287] [23,269,15859,5,13,283,35291,5,31,6211,0] .nil .nil) (.node 112281833 3679251103742 [1796509327,7186037311] [3,67,3,0,3,0,3,11,3,2311,3,13,3,157] .nil .nil)) (.node 114207113 58474041854 [29237020927] [3,61,3,11,3,277,3,0] (.node 112426861 1842001690622 [224853721,3597659551] [0,3,7,3,0,3,11,3,7,3,21491,3,241] .nil .nil) .nil))))
private def wTree36 : Cache := .node 95389793 781433184254 [6104946751] [3,7,3,47,3,0,3,7,3,34061,3,2237] wTree34 wTree35
private def wTree37 : Cache := .node 61496823 125945493502 [983949167] [5,11,5333,0,5,37,239,19,5,257] wTree33 wTree36
private def wTree38 : Cache := (.node 145816201 2389052637182 [1166529607,74657894911,1194526318591] [3917,3,0,3,13,3,23899,3,0,3,127,3,0] (.node 126031029 516223094782 [4032992927,258111547391] [13,5,14159,17,0,5,167,1429,31,5,0] (.node 114818853 15049536700414 [918550823,7348406591] [5,7,0,911,5,0,13,7,5,41941,7,67,5,7,377021,1567] (.node 114800311 117555518462 [229600621] [0,3,19,3,11,3,787,3,59219] (.node 114220927 116962229246 [58481114623] [337,3,5,3,7,3,5,3,0] .nil .nil) (.node 114818303 235147884542 [1837092847,29393485567] [3,107,3,0,3,19,3,0,3,127] .nil .nil)) (.node 119876511 491014189054 [479506043,7672096703,61376773631,122753547263,245507094527] [109,0,11,5,17,0,101,5,0,0,0] (.node 114819069 1881195626494 [940597813247] [4643,5,7,179,43,5,97,19,7,5,17,7,0] .nil .nil) (.node 124710293 3990729374 [498841171] [3,0,3,367] .nil .nil))) (.node 140917629 2308794433534 [1127341031] [11,5,0,19,1289,5,29,7723,13,5,11,83,1597] (.node 127860223 134071161192446 [16366108543,67035580596223] [5,3,7,3,5,3,0,3,5,3,853,3,5,3,7,3,5,3,0] (.node 127363773 32605125886 [8151281471] [5,18797,10723,11,5,0,83] .nil .nil) (.node 127926013 32749059326 [16374529663] [5,3,97,3,5,3,0] .nil .nil)) (.node 145607479 149102058494 [4659439327] [11,3,1697,3,0,3,32443,3,523] (.node 143093571 9377780269054 [4688890134527] [709,13,17,5,127,11,311,5,235349,59,17,5,59671,13,0] .nil .nil) .nil))) (.node 148897663 609884827646 [] [5,3,13,3,5,3,47,3,5,3,937] (.node 147829207 9461069246 [4730534623] [71,3,5,3,0] (.node 147306101 18855180926 [9427590463] [3,17,3,5,3,0] (.node 147192733 37681339646 [18840669823] [5,3,53,3,5,3,0] .nil .nil) (.node 147324647 4827534032894 [589298587,150860438527] [3,0,3,113,3,7,3,1087,3,0,3,7,3,265543] .nil .nil)) (.node 147848191 37849136894 [] [53,3,7,3,709,3,61] (.node 147847807 2422338469886 [] [19,3,5,3,7,3,5,3,613,3,5,3,83] .nil .nil) (.node 147848793 4731161374 [591395171,2365580687] [5,0,7,0] .nil .nil))) (.node 150411263 308042266622 [2406580207,9626320831] [3,7,3,0,3,0,3,7,3,317] (.node 150175231 2460470984702 [307558873087] [19,3,5741,3,13,3,11,3,349,3,0,3,79] (.node 149646017 4903600685054 [] [3,53,3,23,3,54367,3,11,3,2969,3,13,3,97] .nil .nil) (.node 150189603 4921412911102 [307588306943] [5,11,13,7,5,150833,7,227,5,7,0,11,5,61] .nil .nil)) (.node 153073189 156746945534 [4898342047] [14447,3,19,3,0,3,83,3,541] (.node 150961053 38646029566 [1207688423,19323014783] [5,53,0,13,5,19,0] .nil .nil) .nil))))
private def wTree39 : Cache := (.node 201281407 3457988241431461886 [6441005023,108062132544733183] [23,3,5,3,0,3,5,3,8929,3,5,3,1000187,3,5,3,11,3,5,3,53,3,5,3,173,3,5,3,0,3,5,3,10993] (.node 191889021 196494357502 [383778041,24561794687] [0,7,47,5,7,11,0,5,71] (.node 167891869 45068130413707262 [352094768857087,5633516301713407] [509,3,109,3,19,3,28649,3,11,3,13,3,103,3,599,3,1303,3,11,3,0,3,13,3,0,3,83] (.node 165189503 338308102142 [10572128191] [3,29,3,181,3,0,3,27103,3,727] (.node 164877121 2638033934 [329754241] [0,3,863] .nil .nil) (.node 167509803 85765019134 [1340078423] [5,79,0,43,5,59,13,153589] .nil .nil)) (.node 191748181 3141602197502 [98175068671] [19,3,24337,3,7,3,214733,3,0,3,7,3,6961] (.node 187867909 48094184702 [375735817] [0,3,31,3,17,3,113] .nil .nil) (.node 191888887 12280888766 [6140444383] [109,3,5,3,0] .nil .nil))) (.node 200548351 841160750792702 [105145093849087] [23,3,29,3,2879,3,461,3,3259,3,236507,3,379,3,107,3,41,3,0,3,5303] (.node 200277443 410168203262 [3204439087] [3,7,3,0,3,43,3,7,3,56957] (.node 197130737 100930937342 [] [3,37,3,941,3,311,3,1051] .nil .nil) (.node 200523871 13141532409854 [25667055487,6570766204927] [1607,3,2719,3,7,3,0,3,19,3,7,3,41,3,0] .nil .nil)) (.node 200669701 821943095294 [] [7019,3,7,3,13,3,53,3,7,3,71] (.node 200555743 51342270206 [1604445943] [5,3,0,3,5,3,348731] .nil .nil) .nil))) (.node 223346049 7147073566 [446692097] [0,5,17,2251] (.node 212877129 217986180094 [425754257] [0,5,337,19489,43,5,73,17,449] (.node 201325053 26388077346814 [805300211,824627417087] [5,0,71,73,5,47,37,119653,5,103,11,0,5,631,19,1539691] (.node 201325001 412313602046 [805300003] [3,0,3,5,3,2837,3,5,3,8329] .nil .nil) (.node 211376163 54112297726 [845504651] [5,0,73,11,5,101,79] .nil .nil)) (.node 219640831 224912210942 [7028506591] [7,3,17,3,0,3,7,3,83] (.node 219639113 28788537819134 [14394268909567] [3,97,3,19,3,7,3,433,3,11,3,7,3,103,3,0] .nil .nil) .nil)) (.node 229600621 14694439742 [459201241,7347219871] [0,3,17,3,0] (.node 228890551 915562202 [457781101] [0] (.node 228725983 58553851646 [29276925823] [5,3,13,3,5,3,0] .nil .nil) (.node 229585539 58773897982 [459171077,7346737247] [0,5,7,79,0,5,101] .nil .nil)) (.node 229637633 7348404254 [918550531] [3,0,3,293] (.node 229636607 117573942782 [14696742847,58786971391] [3,47,3,7,3,0,3,0] .nil .nil) .nil))))
private def wTree40 : Cache := .node 164020011 41989122814 [656080043] [101,0,7,5,19,7,4993] wTree38 wTree39
private def wTree41 : Cache := (.node 291680353 1194722725886 [] [5,3,283,3,5,3,11,3,5,3,34877] (.node 255721471 1047435145214 [511442941] [0,3,13,3,17,3,19,3,199,3,1879] (.node 255295627 1021182506 [510591253] [0] (.node 254753949 8152126366 [] [257,5,137,593] (.node 250526701 64134835454 [8016854431] [1481,3,11,3,0,3,277] .nil .nil) (.node 254754597 130434353662 [65217176831] [17,41,5,11,8111,20443,5,0] .nil .nil)) (.node 255327769 1045822541822 [8170488607] [7,3,19,3,0,3,7,3,13,3,1503781] (.node 255311743 1045756899326 [32679903103] [5,3,7,3,5,3,0,3,5,3,679961] .nil .nil) (.node 255719521 67035338113022 [2094854316031] [29,3,7,3,19,3,263,3,7,3,23,3,0,3,7,3,229] .nil .nil))) (.node 280442593 4487081486 [] [5,3,1889] (.node 255850591 1047964020734 [511701181,8187218911] [0,3,11,3,0,3,103,3,43,3,937] (.node 255850531 65497735934 [32748867967] [53,3,23,3,1523,3,0] .nil .nil) (.node 255852511 4191887540222 [511705021] [0,3,13,3,14303,3,2953,3,11,3,22643,3,1427] .nil .nil)) (.node 286289281 293160223742 [9161256991,36645027967] [151,3,13,3,0,3,0,3,617] (.node 280443421 18379140038654 [560886841,143587031551,9189570019327] [0,3,859,3,13,3,262747,3,0,3,313,3,2524033,3,0] .nil .nil) .nil))) (.node 300367937 9611773982 [] [3,7,3,103] (.node 296746159 4861889069054 [] [11,3,73,3,701,3,821,3,13,3,11,3,368399] (.node 294350653 75353767166 [] [5,3,19,3,5,3,79] (.node 291682231 4778921672702 [2389460836351] [1129,3,7,3,1171,3,103,3,7,3,37,3,0] .nil .nil) (.node 294649013 603441178622 [1178596051] [3,0,3,13,3,7,3,29,3,251] .nil .nil)) (.node 297793303 4764692846 [2382346423] [5,3,0] (.node 297793241 38117534846 [1191172963] [3,0,3,5,3,4421] .nil .nil) (.node 300349601 615115982846 [1201398403] [3,0,3,5,3,59,3,5,3,359] .nil .nil))) (.node 301940733 9893993938942 [4831051727,309187310591] [5,2003,51721,0,5,18593,1217,13,5,0,11,89,5,56857] (.node 300792061 4928177127422 [] [12527,3,4663,3,13,3,23,3,37,3,257,3,149] (.node 300416451 19688092532734 [2461011566591] [41,13,67,5,19,11,31,5,139,3967,37,5,0,13,323899] .nil .nil) (.node 301006749 77057727742 [4816107983] [2371,5,7,0,11,5,137] .nil .nil)) (.node 329751377 10805293121534 [1319005507,84416352511,1350661640191] [3,0,3,7,3,23,3,0,3,7,3,0,3,1609] (.node 306181783 4898908526 [] [5,3,6199] .nil .nil) .nil))))
private def wTree42 : Cache := (.node 446692989 228706810366 [14294175647,114353405183] [11,5,7,19,0,5,31,0] (.node 400504843 26247485390846 [] [5,3,3313,3,5,3,7,3,5,3,23,3,5,3,1319] (.node 381584383 25007514124286 [48842801023,12503757062143] [5,3,64781,3,5,3,0,3,5,3,29663,3,5,3,0] (.node 337280583 86343829246 [1349122331,5396489327,21585957311] [5,0,19,0,5,0,69341] (.node 337256431 86337646334 [43168823167] [11,3,7,3,103,3,0] .nil .nil) (.node 380972993 3120930758654 [6095567887,1560465379327] [3,7,3,0,3,11,3,7,3,157,3,0] .nil .nil)) (.node 383580671 49098325886 [1534322683] [3,0,3,5,3,379] (.node 383580669 6284585680894 [49098325631,785573210111] [79,5,773,61,11,5,0,191,359,5,0,45541,67] .nil .nil) (.node 383778039 12280897246 [6140448623] [13007,5,7,0] .nil .nil))) (.node 437383927 27992571326 [874767853] [0,3,5,3,2767] (.node 402650111 13194038837246 [412313713663] [3,31,3,5,3,311,3,5,3,0,3,5,3,139] (.node 400506563 52495196225534 [6408105007,25632420031,1640474882047] [3,7,3,0,3,0,3,7,3,67,3,0,3,7,3,1207903] .nil .nil) (.node 425627743 108960702206 [54480351103] [5,3,97,3,5,3,0] .nil .nil)) (.node 443543421 908376926206 [887086841,1774173683,3548347367,454188463103] [0,0,0,5,17,19,59,5,11,0] (.node 441578199 226088037886 [] [28349,5,11,179,31,5,353,92857] .nil .nil) .nil))) (.node 511442941 8379481145342 [] [19,3,17,3,7,3,23039,3,227,3,7,3,71] (.node 498891511 1995566042 [997783021] [0] (.node 459217741 29389935422 [3673741927,14694967711] [29,3,0,3,0] (.node 459143049 1880649928702 [940324964351] [71,5,7,829,37,5,6311,157931,7,5,0] .nil .nil) (.node 459275701 120396369362942 [3674205607,14696822431] [359,3,0,3,0,3,179,3,3889,3,821,3,29761,3,37,3,46141] .nil .nil)) (.node 511378561 8378426343422 [1022757121,65456455807,4189213171711] [0,3,7,3,53,3,0,3,7,3,157,3,0] (.node 509356721 4074853766 [2037426883] [3,0] .nil .nil) .nil)) (.node 560489063 286970400254 [] [3,631,3,4349,3,7,3,31973] (.node 511705021 33535100256254 [1023410041,261992970751] [0,3,3833,3,7,3,2143,3,0,3,7,3,1153,3,1571] (.node 511701181 8187218894 [] [9007,3,239] .nil .nil) (.node 536866807 140736412254206 [70368206127103] [29,3,5,3,59,3,5,3,7,3,5,3,2297,3,5,3,0] .nil .nil)) (.node 560886841 36758280011774 [] [7,3,59,3,1237,3,7,3,13,3,4877,3,7,3,367] (.node 560852029 574312477694 [4486816231] [73,3,0,3,371479,3,134597,3,103] .nil .nil) .nil))))
private def wTree43 : Cache := .node 334965291 343004457982 [669930581,1339861163,42875557247,171502228991] [0,0,1259,5,13,48271,0,5,0] wTree41 wTree42
private def wTree44 : Cache := .node 229637851 918551402 [459275701] [0] wTree40 wTree43
private def wTree45 : Cache := .node 114220543 467847344126 [913764343] [5,3,0,3,5,3,11,3,5,3,10889] wTree37 wTree44
private def wTree46 : Cache := (.node 802193407 3208773626 [] [103] (.node 658922493 337368316414 [5271379943,84342079103] [5,257,0,11,5,58657,0,40163] (.node 601645053 1232169068542 [] [5,7,1021,11,5,83,73,7,5,617] (.node 588775423 617375777947646 [] [5,3,2447,3,5,3,14923,3,5,3,13,3,5,3,97,3,5,3,223] (.node 588774301 39511974492504062 [308687300722687,1234749202890751] [223,3,149,3,13,3,41,3,16073,3,2273,3,47,3,293,3,13,3,0,3,0,3,29,3,24820879] .nil .nil) (.node 591392211 2422342496254 [18924550751,37849101503,1211171248127] [7,11,7219,5,0,0,7,5,449,7,0] .nil .nil)) (.node 620755771 158913477374 [19864184671,79456738687] [67,3,677,3,0,3,0] (.node 603844221 38646030142 [19323015071] [29,103,7,5,0] .nil .nil) (.node 658917339 337365677566 [5271338711,10542677423,84341419391] [127,5,0,0,17,5,0,127] .nil .nil))) (.node 767557631 25151328452606 [3070230523,785979014143] [3,0,3,5,3,7,3,5,3,0,3,5,3,229] (.node 686177949 702646219774 [5489423591,10978847183] [11,5,0,0,7,5,29,7,659] (.node 671566639 44011791253502 [85960529791] [23,3,11,3,7,3,0,3,2591,3,7,3,11,3,38059117] .nil .nil) (.node 763168577 400120126898174 [] [3,37,3,12197,3,17,3,103,3,47,3,163,3,17,3,19,3,6480413] .nil .nil)) (.node 801105761 26250633576446 [820332299263] [3,23,3,5,3,7,3,5,3,0,3,5,3,18289] (.node 788527601 6308220806 [3154110403] [3,0] .nil .nil) .nil))) (.node 883013249 452102783486 [14128211983] [3,5,3,0,3,5,3,97] (.node 805169153 1648986425342 [3220676611] [3,0,3,13,3,113,3,31469,3,4813] (.node 802582351 12841317614 [6420658807] [7,3,0] (.node 802285591 821540445182 [410770222591] [619,3,29,3,7,3,11,3,0] .nil .nil) (.node 802668511 205483138814 [25685392351] [29,3,7,3,0,3,73] .nil .nil)) (.node 879855901 225243110654 [] [83,3,7,3,17,3,11471] (.node 805304831 103079018366 [51539509183] [3,7,3,5,3,0] .nil .nil) (.node 881071847 451108785662 [3524287387,225554392831] [3,0,3,389,3,43,3,0] .nil .nil))) (.node 918454269 240767275892734 [29390536607,120383637946367] [59,5,11,31,0,5,431,47,31,5,191,19,11,5,13,1451,0] (.node 915113911 937076644862 [29283645151] [373,3,1033,3,0,3,11,3,170503] (.node 915107863 15352962280849406 [117133806463,7676481140424703] [5,3,751,3,5,3,0,3,5,3,19,3,5,3,11,3,5,3,173,3,5,3,0] .nil .nil) (.node 918396929 7523507642366 [14694350863] [3,5,3,0,3,5,3,7,3,5,3,79] .nil .nil)) (.node 1023408223 16374531566 [8187265783] [5,3,0] (.node 1022883937 4091535746 [] [307] .nil .nil) .nil))))
private def wTree47 : Cache := (.node 1224734431 80264195670014 [] [7,3,1553,3,13,3,7,3,421,3,41,3,7,3,19694251] (.node 1182641153 605512270334 [4730564611] [3,0,3,23,3,7,3,3191] (.node 1177398913 301414121726 [] [5,3,62129,3,5,3,12251] (.node 1144753149 586113612286 [] [13,5,7,743,101,5,227,275711] (.node 1073602561 17589904359422 [2147205121] [0,3,13,3,53,3,619,3,19,3,3833,3,13553] .nil .nil) (.node 1167319423 18677110766 [] [5,3,5233] .nil .nil)) (.node 1178590151 9428721206 [] [3,59] (.node 1177547479 19292937895934 [602904309247] [67,3,107,3,41,3,2047547,3,0,3,37,3,79] .nil .nil) (.node 1178596051 1206882356222 [150860294527] [11,3,3583,3,17,3,0,3,1823] .nil .nil))) (.node 1201664467 76906525886 [2403328933] [0,3,5,3,12049] (.node 1201480453 19223687246 [9611843623] [5,3,0] (.node 1182789631 302794145534 [2365579261,151397072767] [0,3,23,3,7,3,0] .nil .nil) (.node 1201514529 1230350877694 [615175438847] [11,5,23,113,761,5,19,6803,0] .nil .nil)) (.node 1224734359 313531995902 [] [107,3,389,3,7,3,359] (.node 1224579073 5015875883006 [9796632583] [5,3,0,3,5,3,7,3,5,3,56659] .nil .nil) .nil))) (.node 1534322683 392786606846 [12274581463,196393303423] [5,3,0,3,5,3,0] (.node 1365515527 87392993726 [43696496863] [28307,3,5,3,0] (.node 1344077431 86020955582 [] [7,3,269,3,59] (.node 1241504179 5085201117182 [] [159157,3,1759,3,47,3,13,3,16451,3,1021] .nil .nil) (.node 1348970369 43167051806 [] [3,5,3,89] .nil .nil)) (.node 1528578967 1565264862206 [3057157933,48914526943] [0,3,5,3,0,3,5,3,659] (.node 1523711477 48758767262 [] [3,59,3,10007] .nil .nil) .nil)) (.node 1604842507 6419370026 [] [3463] (.node 1604381431 410721646334 [205360823167] [67,3,47,3,7,3,0] (.node 1577046271 403723845374 [3154092541,50465480671,201861922687] [0,3,139,3,0,3,0] .nil .nil) (.node 1604452351 410739801854 [] [89,3,11,3,263,3,121421] .nil .nil)) (.node 1610407423 412264300286 [206132150143] [5,3,367,3,5,3,0] (.node 1610251231 103056078782 [51528039391] [11,3,7,3,0] .nil .nil) .nil))))
private def wTree48 : Cache := .node 1023410041 4191887527934 [32749121311,130996485247,523985940991] [41,3,31,3,0,3,0,3,0,3,137] wTree46 wTree47
private def wTree49 : Cache := (.node 2147074051 8794415312894 [4294148101] [0,3,13,3,139,3,23,3,19427,3,419] (.node 2042609977 8170439906 [4085219953] [0] (.node 1766100549 113030435134 [3532201097] [0,5,13,238967,8501] (.node 1757114431 115154251350014 [] [11,3,3607,3,7,3,631,3,59,3,7,3,13,3,79] (.node 1757112713 230308277518334 [28788534689791] [3,31,3,5851,3,4337,3,11,3,19,3,31,3,0,3,853] .nil .nil) (.node 1766037661 7064150642 [3532075321] [0] .nil .nil)) (.node 1786771967 914827247102 [] [3,2371,3,67,3,7,3,2617187] (.node 1766326269 113044881214 [] [41,5,7,233,61] .nil .nil) (.node 2037426883 32598830126 [16299415063] [5,3,0] .nil .nil))) (.node 2046445507 8185782026 [] [79] (.node 2045625097 8182500386 [] [83] (.node 2045520097 33513801269246 [16756900634623] [17449,3,5,3,61,3,5,3,1277,3,5,3,0] .nil .nil) (.node 2045763583 134071162175486 [67035581087743] [5,3,3109,3,5,3,13,3,5,3,11,3,5,3,0] .nil .nil)) (.node 2046820351 32749125614 [] [241,3,10289] (.node 2046816223 134140147990526 [4191879624703] [5,3,19,3,5,3,7,3,5,3,0,3,5,3,271] .nil .nil) .nil))) (.node 2365582803 605589197566 [37849324847] [5,2861,73,0,5,13,7211] (.node 2243397001 2297238529022 [4486794001] [0,3,37,3,11,3,307171,3,991] (.node 2147477503 2251793370185726 [70368542818303] [5,3,29,3,5,3,1511,3,5,3,11,3,5,3,0,3,5,3,1381] (.node 2147205121 549684510974 [274842255487] [11,3,67,3,373,3,0] .nil .nil) (.node 2147483647 8589934586 [] [9241] .nil .nil)) (.node 2333199361 38227138330622 [74662379551,298649518207] [31,3,29,3,0,3,0,3,47,3,31,3,353] (.node 2289281581 586056084734 [18314252647] [643,3,0,3,23,3,1753] .nil .nil) (.node 2333293321 9333173282 [] [80923] .nil .nil))) (.node 2449024951 9796099802 [4898049901] [0] (.node 2382345857 19516177260542 [38117533711] [3,73,3,0,3,362371,3,691,3,11,3,8761] (.node 2382060223 156110698774526 [19056481783] [5,3,0,3,5,3,7,3,5,3,1051,3,5,3,774217] .nil .nil) (.node 2406580221 2464338146302 [] [439,32887,677,5,31,278413,13,5,3593] .nil .nil)) (.node 2624305337 1343644332542 [] [3,109,3,443,3,11,3,3135883] (.node 2449454191 2508241091582 [4898908381] [0,3,19,3,7,3,11,3,383] .nil .nil) .nil))))
private def wTree50 : Cache := (.node 3209681953 51354911246 [25677455623] [5,3,0] (.node 3069838173 785878572286 [49117410767] [5,61493,151,0,5,13,18199] (.node 2993150109 95780803486 [] [83,5,157,79] (.node 2717384633 1391300932094 [] [3,3919,3,1301,3,217271,3,73] (.node 2717037443 21736299542 [10868149771] [3,0] .nil .nil) (.node 2755190787 1410657682942 [44083052591,705328841471] [509,271829,5,0,13,139,5,0] .nil .nil)) (.node 3068651811 12569197817854 [6137303621,6284598908927] [0,4013,7,5,25261,7,53,5,7,13,0] (.node 3067968961 12566400864254 [98175006751,392700027007] [67,3,7,3,0,3,0,3,7,3,277] .nil .nil) (.node 3069724673 98231189534 [12278898691] [3,0,3,137] .nil .nil))) (.node 3208749151 210288584359934 [6417498301,6571518261247] [0,3,31,3,47,3,787,3,80701,3,0,3,31,3,359] (.node 3204439087 840024480022526 [420012240011263] [97,3,5,3,168409,3,5,3,101749,3,5,3,5749,3,5,3,0] (.node 3154110403 807452263166 [403726131583] [5,3,8089,3,5,3,0] .nil .nil) (.node 3204441953 6562697119742 [3281348559871] [3,31,3,11,3,73,3,173,3,0] .nil .nil)) (.node 3209166847 13460221343039486 [6418333693,102693339103] [0,3,5,3,0,3,5,3,277,3,5,3,11,3,5,3,131,3,5,3,163] (.node 3209160727 841262229618686 [] [271,3,5,3,19,3,5,3,83,3,5,3,23,3,5,3,3331] .nil .nil) .nil))) (.node 3573536781 914825415934 [7147073561,457412707967] [0,7253,50441,5,31,23,0] (.node 3221219327 1649264295422 [12884877307,206158036927] [3,0,3,7,3,0,3,233] (.node 3220676611 13191891398654 [6441353221,1648986424831] [0,3,277,3,109,3,67,3,0,3,113] (.node 3210739711 3287797464062 [25685917687,102743670751] [7,3,0,3,0,3,7,3,617] .nil .nil) (.node 3221200029 1649254414846 [51539200463] [13789,5,19,0,101,5,5011,1907] .nil .nil)) (.node 3501411493 56022583886 [28011291943] [5,3,0] (.node 3481584863 27852678902 [] [3,227] .nil .nil) .nil)) (.node 4487111581 4705077513158654 [8974223161,143587570591,574350282367,2352538756579327] [0,3,7,3,0,3,0,3,7,3,5519,3,11,3,7,3,733,3,0] (.node 4093609411 16767424147454 [8187218821] [0,3,97,3,112997,3,157483,3,13,3,569729] (.node 4091543551 16758962384894 [130929393631] [7,3,11,3,0,3,7,3,191089,3,1979] .nil .nil) (.node 4294434817 274843828286 [] [1447,3,5,3,7817] .nil .nil)) (.node 4666608439 4778607041534 [9333216877,149331470047] [0,3,29,3,0,3,54499,3,2377] (.node 4541373497 2325183230462 [72661975951,290647903807] [3,31,3,0,3,0,3,173] .nil .nil) .nil))))
private def wTree51 : Cache := .node 2643190357 169164182846 [5286380713,84582091423] [0,3,5,3,0] wTree49 wTree50
private def wTree52 : Cache := .node 1610600421 422209236762622 [206156853887] [691,23,6203,5,383,17,0,5,43,11,101,5,23,17,1451,5,571] wTree48 wTree51
private def wTree53 : Cache := (.node 6408845897 13125316397054 [6562658198527] [3,11,3,293,3,13,3,2143,3,0] (.node 5229458233 1338741307646 [41835665863] [5,3,0,3,5,3,40771] (.node 4897796803 78364748846 [39182374423] [5,3,0] (.node 4805889857 39369849708542 [4921231213567] [3,23669,3,31,3,113,3,71,3,0,3,131] (.node 4790927681 38327421446 [] [3,83] .nil .nil) (.node 4812960641 9856943392766 [] [3,40253,3,5,3,11,3,5,3,137] .nil .nil)) (.node 4898908381 1254120545534 [156765068191] [383,3,101,3,0,3,107] (.node 4898413441 80255605817342 [] [1511,3,59,3,47387,3,17,3,107,3,19,3,193] .nil .nil) (.node 4898909623 20065933815806 [] [5,3,24109,3,5,3,131,3,5,3,122963] .nil .nil))) (.node 6140448669 1571954859262 [12280897337] [0,5,17,176819,1249,5,263] (.node 6137290749 50276685815806 [12274581497,98196651983] [0,5,11,0,7,5,59,7,73,5,7,1879] (.node 6095567887 390116344766 [12191135773,195058172383] [0,3,5,3,0] .nil .nil) (.node 6139336521 785835074686 [12278673041] [0,277,283,5,11,59] .nil .nil)) (.node 6408105007 410118720446 [] [151,3,5,3,277] (.node 6407722817 839873045069822 [1640377041151] [3,37,3,19,3,71,3,0,3,11,3,563,3,2011,3,30871] .nil .nil) .nil))) (.node 6442432509 6597050889214 [3298525444607] [31,5,11,61,7,5,13,7,0] (.node 6417544087 105145042321406 [205361410783,3285782572543] [443,3,5,3,0,3,5,3,0,3,5,3,1301] (.node 6417498301 1682308674617342 [205359945631,3285759130111,13143036520447] [7,3,227,3,0,3,7,3,0,3,0,3,7,3,4724089,3,6793] (.node 6416739391 410671321022 [] [619,3,11,3,1481] .nil .nil) (.node 6417542017 6571563025406 [12835084033,3285781512703] [0,3,5,3,569,3,5,3,0] .nil .nil)) (.node 6440609921 824398069886 [412199034943] [3,761,3,5,3,0] (.node 6418333693 1643093425406 [821546712703] [5,3,13,3,5,3,0] .nil .nil) (.node 6441005023 1648897285886 [] [5,3,107,3,5,3,9433] .nil .nil))) (.node 7145930681 57167445446 [] [3,389] (.node 6442450941 6597069763582 [206158430111,3298534881791] [109,11,1667,5,0,1627,179,5,0] (.node 6442432511 824631361406 [25769730043] [3,0,3,5,3,109] .nil .nil) (.node 7038801103 28830929317886 [] [5,3,1601,3,5,3,37,3,5,3,179] .nil .nil)) (.node 7310133641 14971153696766 [] [3,67,3,5,3,17,3,5,3,4139] (.node 7146180669 1829422251262 [] [37591,5,73,31,607,5,173] .nil .nil) .nil))))
private def wTree54 : Cache := (.node 10743917449 2816453495750654 [21487834897,343805358367,1375221433471] [0,3,13,3,0,3,0,3,101,3,179,3,103,3,13,3,67] (.node 9157738817 75020196388862 [146523821071] [3,23,3,0,3,8779,3,113,3,22273,3,613] (.node 8170488121 522911239742 [261455619871] [59,3,1171,3,0] (.node 7347224503 1880889472766 [58777796023] [5,3,0,3,5,3,113] (.node 7346709219 7523030240254 [235094695007] [9437,5,13,269,0,5,48193,1601,333517] .nil .nil) (.node 7632137867 61057102934 [30528551467] [3,0] .nil .nil)) (.node 8588345347 34353381386 [] [263] (.node 8183022721 33517661065214 [] [70663,3,1459,3,1259,3,43,3,61,3,607] .nil .nil) (.node 9018716227 577197838526 [18037432453] [0,3,5,3,109] .nil .nil))) (.node 9625339831 38501359322 [] [113] (.node 9528287233 2439241531646 [] [5,3,227,3,5,3,293] (.node 9462331209 9689427158014 [18924662417,75698649671,151397299343] [0,5,0,0,7,5,13,7,239] .nil .nil) (.node 9611187041 76889496326 [] [3,829] .nil .nil)) (.node 9796817539 160511058558974 [313498161247] [5399,3,431,3,0,3,941,3,53,3,13,3,101] (.node 9625927447 38503709786 [19251854893] [0] .nil .nil) .nil))) (.node 12883304451 13192503757822 [51533217803,1649062969727] [11,0,5209,5,23,307,0,5,71] (.node 12271834507 49087338026 [24543669013] [0] (.node 10963664809 2874058947690494 [21927329617,87709318471,350837273887] [0,3,0,3,0,3,13,3,19,3,5779,3,43,3,479,3,1486813] (.node 10868366209 43473464834 [] [419] .nil .nil) (.node 12227881609 3130337691902 [97823052871] [79,3,0,3,17,3,149] .nil .nil)) (.node 12880396651 824345385662 [412172692831] [281,3,13,3,0] (.node 12817695041 102541560326 [] [3,1181] .nil .nil) .nil)) (.node 16366174207 268143398207486 [32732348413] [0,3,5,3,73,3,5,3,337,3,5,3,421] (.node 14692561187 470161957982 [58770244747] [3,0,3,4217] (.node 13906320551 111250564406 [55625282203] [3,0] .nil .nil) (.node 15964378849 16347523941374 [8173761970687] [859,3,29,3,73,3,152203,3,0] .nil .nil)) (.node 18840776509 19292955145214 [37681553017,150726212071] [0,3,0,3,7,3,17,3,143261] (.node 17947160401 4594473062654 [143577283207] [19,3,0,3,7,3,1913] .nil .nil) .nil))))
private def wTree55 : Cache := .node 7310147393 14971181860862 [] [3,179,3,21589,3,239,3,13,3,419] wTree53 wTree54
private def wTree56 : Cache := (.node 38648389629 9893987745022 [77296779257,4946993872511] [0,5,13,43,953,5,0] (.node 32067194641 2052300457022 [256537557127,1026150228511] [7919,3,0,3,0] (.node 24457355287 6411348944355326 [48914710573,782635369183,200354654511103,3205674472177663] [0,3,5,3,0,3,5,3,7,3,5,3,0,3,5,3,0] (.node 21490009729 22005769962494 [] [31019,3,19,3,127,3,13,3,61] (.node 19595507713 5016449974526 [] [5,3,2273,3,5,3,173] .nil .nil) (.node 21929548549 1403491107134 [] [6173,3,11,3,293] .nil .nil)) (.node 25766559743 13192478588414 [103066238971] [3,0,3,19,3,7,3,61417] (.node 25764036607 1648898342846 [51528073213] [0,3,5,3,23339] .nil .nil) (.node 28257549339 1808483157694 [452120789423] [131,5,971,0,64997] .nil .nil))) (.node 37681332223 9646421049086 [] [5,3,11,3,5,3,311] (.node 34355150881 35179674502142 [] [151,3,11,3,7,3,211,3,281] (.node 32726209051 2094477379262 [261809672407] [7,3,0,3,61] .nil .nil) (.node 34355273761 549684380174 [] [7,3,347] .nil .nil)) (.node 38505210141 9857333796094 [] [2693,443,109297,5,127,17,35963] (.node 38444748737 314939381653502 [39367422706687,157469690826751] [3,19,3,31,3,349,3,17,3,0,3,0] .nil .nil) .nil))) (.node 55977891043 895646256686 [447823128343] [5,3,0] (.node 43686662753 89470285318142 [698986604047,2795946416191] [3,547,3,0,3,0,3,67,3,61] (.node 39186380833 10031713493246 [5015856746623] [5,3,79,3,5,3,0] (.node 38648413821 4946996969086 [309187310567,1236749242271] [11,647,0,5,0,67] .nil .nil) (.node 39187073953 2568164078583806 [313496591623,5015945465983,1284082039291903] [5,3,0,3,5,3,0,3,5,3,23,3,5,3,0] .nil .nil)) (.node 51342344191 3364771868901374 [1642955014111,1682385934450687] [11,3,19,3,0,3,827,3,13,3,11,3,73,3,0] (.node 48842801023 12503757061886 [] [5,3,174959,3,5,3,42719] .nil .nil) (.node 53564535263 1714065128414 [214258141051] [3,0,3,3583] .nil .nil))) (.node 68718821377 70368073090046 [35184036545023] [89,3,5,3,13,3,5,3,0] (.node 58474921793 119756639832062 [] [3,26879,3,17,3,7,3,47,3,83] (.node 56310402703 14415463091966 [450483221623] [5,3,0,3,5,3,79] .nil .nil) (.node 65456193697 261824774786 [] [109] .nil .nil)) (.node 71788560289 1148616964622 [574308482311] [11,3,0] (.node 68718952447 4398012956606 [] [31,3,5,3,26627] .nil .nil) .nil))))
private def wTree57 : Cache := (.node 156766306231 40132174395134 [313532612461] [0,3,11,3,241,3,199] (.node 130912137667 8378376810686 [] [16903,3,5,3,26203] (.node 112455323647 115154251414526 [224910647293,57577125707263] [0,3,5,3,7,3,5,3,0] (.node 100930830337 6459573141566 [201861660673,3229786570783] [0,3,5,3,0] (.node 79456894939 1271310319022 [635655159511] [198571,3,0] .nil .nil) (.node 102529240063 6719356276768766 [3359678138384383] [5,3,97,3,5,3,11,3,5,3,59,3,5,3,0] .nil .nil)) (.node 117133656961 1874138511374 [234267313921] [0,3,1033] (.node 115124336641 117887320720382 [920994693127,3683978772511] [11,3,0,3,0,3,479,3,55609] .nil .nil) (.node 117133806463 1874140903406 [937070451703] [5,3,0] .nil .nil))) (.node 137422045183 9006091153113086 [1099376361463] [5,3,0,3,5,3,23,3,5,3,62903,3,5,3,31147] (.node 137420996737 549683986946 [] [4507] (.node 130929393631 523717574522 [261858787261] [0] .nil .nil) (.node 137421389857 549685559426 [274842779713] [0] .nil .nil)) (.node 150725028739 602900114954 [301450057477] [0] (.node 144514559257 578058237026 [289029118513] [0] .nil .nil) .nil))) (.node 612949698857 78457561453694 [9807195181711] [3,23293,3,0,3,22699] (.node 410770216471 105157175416574 [3286161731767] [371071,3,0,3,11,3,6163] (.node 274842255427 4503015512915966 [140719234778623,2251507756457983] [1451,3,5,3,37,3,5,3,0,3,5,3,0] (.node 173911308289 11130323730494 [347822616577] [0,3,20959,3,3083] .nil .nil) (.node 410168203073 13125382498334 [1640672812291,6562691249167] [3,0,3,0] .nil .nil)) (.node 597361213441 9787166121017342 [76462235320447,1223395765127167] [59,3,13,3,593,3,0,3,18946099,3,0,3,4051] (.node 549687132289 2198748529154 [1099374264577] [0] .nil .nil) .nil)) (.node 2094865778689 549156494688649214 [268142819672191] [331,3,239,3,47,3,0,3,11,3,761,3,137,3,23,3,50442727] (.node 1099376361463 17590021783406 [8795010891703] [5,3,0] (.node 900965391241 57661785039422 [] [1861,3,87277,3,8447] .nil .nil) (.node 1349415562609 1381801536111614 [10795324500871] [751,3,0,3,7,3,43,3,233] .nil .nil)) (.node 160526355978529 41094747130503422 [1284210847828231] [29,3,0,3,7,3,79] (.node 20063939713921 5136368566763774 [160511517711367] [61,3,0,3,19577,3,71] .nil .nil) .nil))))
private def wTree58 : Cache := .node 78382479361 20547496669609982 [] [7,3,66499,3,11,3,7,3,29,3,191,3,7,3,11,3,643] wTree56 wTree57
private def wTree59 : Cache := .node 19055411203 4878185267966 [152443289623] [5,3,0,3,5,3,142183] wTree55 wTree58
private def wTree60 : Cache := .node 4730398721 605491036286 [18921594883,302745518143] [3,0,3,5,3,0] wTree52 wTree59
private def wTree61 : Cache := .node 567672761 4541382086 [] [3,113] wTree45 wTree60
private def wTree62 : Cache := .node 28598923 29988144283646 [] [5,3,2081,3,5,3,2293,3,5,3,13,3,5,3,107,3,5,3,1321] wTree30 wTree61
private def wTreeRoot : Cache := wTree62
private theorem andL {a b : Bool} (h : (a && b) = true) : a = true := (Bool.and_eq_true_iff.mp h).1
private theorem andR {a b : Bool} (h : (a && b) = true) : b = true := (Bool.and_eq_true_iff.mp h).2
def wHead : Cache → Bool | .nil => true | .node d hi ps ws _ _ => (0 < d && ws.length ≤ 128 && hi == 2^(ws.length + 1) * d - 2 && ps == keepWs (2 * d) ws && checkWs (2 * d) ws)
private theorem checked_whead {d hi : Nat} {ps ws : List Nat} {l r : Cache} (h1 : wHead (.node d hi ps ws l r) = true) (hl : validateW l = true) (hr : validateW r = true) : validateW (.node d hi ps ws l r) = true := checked_wrow h1 hl hr
set_option maxHeartbeats 120000000 in
private theorem validLeafBatch0 : (((((((validateW wTree0 && validateW wTree1) && validateW wTree3) && validateW wTree4) && validateW wTree7) && validateW wTree8) && validateW wTree10) && validateW wTree11) = true := by decide +kernel
set_option maxHeartbeats 120000000 in
private theorem validLeafBatch1 : (((((((validateW wTree15 && validateW wTree16) && validateW wTree18) && validateW wTree19) && validateW wTree22) && validateW wTree23) && validateW wTree25) && validateW wTree26) = true := by decide +kernel
set_option maxHeartbeats 120000000 in
private theorem validLeafBatch2 : (((((((validateW wTree31 && validateW wTree32) && validateW wTree34) && validateW wTree35) && validateW wTree38) && validateW wTree39) && validateW wTree41) && validateW wTree42) = true := by decide +kernel
set_option maxHeartbeats 120000000 in
private theorem validLeafBatch3 : (((((((validateW wTree46 && validateW wTree47) && validateW wTree49) && validateW wTree50) && validateW wTree53) && validateW wTree54) && validateW wTree56) && validateW wTree57) = true := by decide +kernel
private theorem validW0 : validateW wTree0 = true := (andL (andL (andL (andL (andL (andL (andL validLeafBatch0)))))))
private theorem validW1 : validateW wTree1 = true := (andR (andL (andL (andL (andL (andL (andL validLeafBatch0)))))))
private theorem validW3 : validateW wTree3 = true := (andR (andL (andL (andL (andL (andL validLeafBatch0))))))
private theorem validW4 : validateW wTree4 = true := (andR (andL (andL (andL (andL validLeafBatch0)))))
private theorem validW7 : validateW wTree7 = true := (andR (andL (andL (andL validLeafBatch0))))
private theorem validW8 : validateW wTree8 = true := (andR (andL (andL validLeafBatch0)))
private theorem validW10 : validateW wTree10 = true := (andR (andL validLeafBatch0))
private theorem validW11 : validateW wTree11 = true := (andR validLeafBatch0)
private theorem validW15 : validateW wTree15 = true := (andL (andL (andL (andL (andL (andL (andL validLeafBatch1)))))))
private theorem validW16 : validateW wTree16 = true := (andR (andL (andL (andL (andL (andL (andL validLeafBatch1)))))))
private theorem validW18 : validateW wTree18 = true := (andR (andL (andL (andL (andL (andL validLeafBatch1))))))
private theorem validW19 : validateW wTree19 = true := (andR (andL (andL (andL (andL validLeafBatch1)))))
private theorem validW22 : validateW wTree22 = true := (andR (andL (andL (andL validLeafBatch1))))
private theorem validW23 : validateW wTree23 = true := (andR (andL (andL validLeafBatch1)))
private theorem validW25 : validateW wTree25 = true := (andR (andL validLeafBatch1))
private theorem validW26 : validateW wTree26 = true := (andR validLeafBatch1)
private theorem validW31 : validateW wTree31 = true := (andL (andL (andL (andL (andL (andL (andL validLeafBatch2)))))))
private theorem validW32 : validateW wTree32 = true := (andR (andL (andL (andL (andL (andL (andL validLeafBatch2)))))))
private theorem validW34 : validateW wTree34 = true := (andR (andL (andL (andL (andL (andL validLeafBatch2))))))
private theorem validW35 : validateW wTree35 = true := (andR (andL (andL (andL (andL validLeafBatch2)))))
private theorem validW38 : validateW wTree38 = true := (andR (andL (andL (andL validLeafBatch2))))
private theorem validW39 : validateW wTree39 = true := (andR (andL (andL validLeafBatch2)))
private theorem validW41 : validateW wTree41 = true := (andR (andL validLeafBatch2))
private theorem validW42 : validateW wTree42 = true := (andR validLeafBatch2)
private theorem validW46 : validateW wTree46 = true := (andL (andL (andL (andL (andL (andL (andL validLeafBatch3)))))))
private theorem validW47 : validateW wTree47 = true := (andR (andL (andL (andL (andL (andL (andL validLeafBatch3)))))))
private theorem validW49 : validateW wTree49 = true := (andR (andL (andL (andL (andL (andL validLeafBatch3))))))
private theorem validW50 : validateW wTree50 = true := (andR (andL (andL (andL (andL validLeafBatch3)))))
private theorem validW53 : validateW wTree53 = true := (andR (andL (andL (andL validLeafBatch3))))
private theorem validW54 : validateW wTree54 = true := (andR (andL (andL validLeafBatch3)))
private theorem validW56 : validateW wTree56 = true := (andR (andL validLeafBatch3))
private theorem validW57 : validateW wTree57 = true := (andR validLeafBatch3)
set_option maxHeartbeats 40000000 in
private theorem validNodeBatch : ((((((((((((((((((((((((((((((wHead wTree2 && wHead wTree5) && wHead wTree6) && wHead wTree9) && wHead wTree12) && wHead wTree13) && wHead wTree14) && wHead wTree17) && wHead wTree20) && wHead wTree21) && wHead wTree24) && wHead wTree27) && wHead wTree28) && wHead wTree29) && wHead wTree30) && wHead wTree33) && wHead wTree36) && wHead wTree37) && wHead wTree40) && wHead wTree43) && wHead wTree44) && wHead wTree45) && wHead wTree48) && wHead wTree51) && wHead wTree52) && wHead wTree55) && wHead wTree58) && wHead wTree59) && wHead wTree60) && wHead wTree61) && wHead wTree62) = true := by decide +kernel
private theorem validW2 : validateW wTree2 = true := checked_whead (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL validNodeBatch)))))))))))))))))))))))))))))) validW0 validW1
private theorem validW5 : validateW wTree5 = true := checked_whead (andR (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL validNodeBatch)))))))))))))))))))))))))))))) validW3 validW4
private theorem validW6 : validateW wTree6 = true := checked_whead (andR (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL validNodeBatch))))))))))))))))))))))))))))) validW2 validW5
private theorem validW9 : validateW wTree9 = true := checked_whead (andR (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL validNodeBatch)))))))))))))))))))))))))))) validW7 validW8
private theorem validW12 : validateW wTree12 = true := checked_whead (andR (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL validNodeBatch))))))))))))))))))))))))))) validW10 validW11
private theorem validW13 : validateW wTree13 = true := checked_whead (andR (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL validNodeBatch)))))))))))))))))))))))))) validW9 validW12
private theorem validW14 : validateW wTree14 = true := checked_whead (andR (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL validNodeBatch))))))))))))))))))))))))) validW6 validW13
private theorem validW17 : validateW wTree17 = true := checked_whead (andR (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL validNodeBatch)))))))))))))))))))))))) validW15 validW16
private theorem validW20 : validateW wTree20 = true := checked_whead (andR (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL validNodeBatch))))))))))))))))))))))) validW18 validW19
private theorem validW21 : validateW wTree21 = true := checked_whead (andR (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL validNodeBatch)))))))))))))))))))))) validW17 validW20
private theorem validW24 : validateW wTree24 = true := checked_whead (andR (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL validNodeBatch))))))))))))))))))))) validW22 validW23
private theorem validW27 : validateW wTree27 = true := checked_whead (andR (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL validNodeBatch)))))))))))))))))))) validW25 validW26
private theorem validW28 : validateW wTree28 = true := checked_whead (andR (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL validNodeBatch))))))))))))))))))) validW24 validW27
private theorem validW29 : validateW wTree29 = true := checked_whead (andR (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL validNodeBatch)))))))))))))))))) validW21 validW28
private theorem validW30 : validateW wTree30 = true := checked_whead (andR (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL validNodeBatch))))))))))))))))) validW14 validW29
private theorem validW33 : validateW wTree33 = true := checked_whead (andR (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL validNodeBatch)))))))))))))))) validW31 validW32
private theorem validW36 : validateW wTree36 = true := checked_whead (andR (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL validNodeBatch))))))))))))))) validW34 validW35
private theorem validW37 : validateW wTree37 = true := checked_whead (andR (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL validNodeBatch)))))))))))))) validW33 validW36
private theorem validW40 : validateW wTree40 = true := checked_whead (andR (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL validNodeBatch))))))))))))) validW38 validW39
private theorem validW43 : validateW wTree43 = true := checked_whead (andR (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL validNodeBatch)))))))))))) validW41 validW42
private theorem validW44 : validateW wTree44 = true := checked_whead (andR (andL (andL (andL (andL (andL (andL (andL (andL (andL (andL validNodeBatch))))))))))) validW40 validW43
private theorem validW45 : validateW wTree45 = true := checked_whead (andR (andL (andL (andL (andL (andL (andL (andL (andL (andL validNodeBatch)))))))))) validW37 validW44
private theorem validW48 : validateW wTree48 = true := checked_whead (andR (andL (andL (andL (andL (andL (andL (andL (andL validNodeBatch))))))))) validW46 validW47
private theorem validW51 : validateW wTree51 = true := checked_whead (andR (andL (andL (andL (andL (andL (andL (andL validNodeBatch)))))))) validW49 validW50
private theorem validW52 : validateW wTree52 = true := checked_whead (andR (andL (andL (andL (andL (andL (andL validNodeBatch))))))) validW48 validW51
private theorem validW55 : validateW wTree55 = true := checked_whead (andR (andL (andL (andL (andL (andL validNodeBatch)))))) validW53 validW54
private theorem validW58 : validateW wTree58 = true := checked_whead (andR (andL (andL (andL (andL validNodeBatch))))) validW56 validW57
private theorem validW59 : validateW wTree59 = true := checked_whead (andR (andL (andL (andL validNodeBatch)))) validW55 validW58
private theorem validW60 : validateW wTree60 = true := checked_whead (andR (andL (andL validNodeBatch))) validW52 validW59
private theorem validW61 : validateW wTree61 = true := checked_whead (andR (andL validNodeBatch)) validW45 validW60
private theorem validW62 : validateW wTree62 = true := checked_whead (andR validNodeBatch) validW30 validW61
private theorem validRoot : validateW wTreeRoot = true := validW62


def table : Cache := wTreeRoot

theorem table_valid : ValidCache table := validateW_sound wTreeRoot validRoot

private theorem val_double (k n : Nat) : valuation 3 k (2*n)=valuation 3 k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    simp only [valuation]
    by_cases e : n%3=0
    · have f : (2*n)%3=0 := by omega
      simp only [e,f,if_pos,show 2*n/3=2*(n/3) by omega,ih]
    · have f : (2*n)%3≠0 := by omega
      simp only [e,f,if_false]

private theorem shape_double (parts : List Nat) (z : Nat) :
    validShape parts (2*z-1) = validShape parts (z-1) := by
  by_cases h : z=0
  · simp [h]
  · simp only [validShape,Nat.sub_add_cancel (by omega : 1≤2*z),Nat.sub_add_cancel (by omega : 1≤z),val_double]

private theorem row_shape {lo hi z k : Nat} {test : Nat → Bool} {p : Nat}
    (parts : List Nat) (mem : p∈scan lo hi test k z) :
    validShape parts p = validShape parts (z-1) := by
  induction k generalizing z with
  | zero => simp [scan] at mem
  | succ k ih =>
    rw [scan] at mem
    split at mem
    · dsimp only at mem
      split at mem
      · rcases List.mem_cons.mp mem with h | h
        · rw [h]
        · exact (ih h).trans (shape_double _ _)
      · exact (ih mem).trans (shape_double _ _)
    · simp at mem

namespace Fast
open Core243Event

def rowShape (parts : List Nat) (d : Nat) : Bool :=
  match parts with
  | [] => d%3!=0
  | _::_ => validShape parts (2*d-1)

private theorem shape_at (d : Nat) (pos : d≠0) (parts : List Nat) :
    rowShape parts d = validShape parts (2*d-1) := by
  unfold rowShape
  cases parts with
  | cons => rfl
  | nil =>
    simp only [validShape,Nat.sub_add_cancel (by omega : 1≤2*d),val_double]
    change (d%3!=0)=(valuation 3 (127+1) d == 0 || ([] : List Nat).contains (valuation 3 (127+1) d))
    rw [valuation]
    by_cases e : d%3=0 <;> simp [e]

def fastFixedOK (present : Bool) (p : Nat) : Bool :=
  if Nat.ble p 661 then !(excluded present).contains p else true

private theorem fastFixedOK_eq (present : Bool) (p : Nat) :
    fastFixedOK present p = !(excluded present).contains p := by
  unfold fastFixedOK
  by_cases h : Nat.ble p 661 = true
  · simp [h]
  · have hgt : 661 < p := by
      have hle : ¬ p ≤ 661 := fun hc => h (Nat.ble_eq.mpr hc)
      omega
    have hnot : (excluded present).contains p = false := by
      apply Bool.eq_false_iff.mpr
      intro hm
      have hmem := List.contains_iff_mem.mp hm
      unfold excluded at hmem
      cases present <;> simp at hmem <;> omega
    rw [if_neg h, hnot]; rfl

def row (present : Bool) (s : Node) (lo hi d : Nat) : List Nat :=
  if Nat.blt (hi+1) (2*d) then [] else
  if !rowShape s.parts d then [] else
  let fixedOK := fastFixedOK present
  match lookup d table with
  | some (H,ps) =>
    if Nat.ble hi H then ps.filter (fun p=>Nat.blt (lo-1) p && Nat.ble p hi && fixedOK p)
    else ps.filter (fun p=>Nat.blt (lo-1) p && Nat.ble p hi && fixedOK p) ++
      scan (lo-1) hi (fun p=> fixedOK p && !excludesComposite p) 128 (H+2)
  | none => scan (lo-1) hi (fun p=> fixedOK p && !excludesComposite p) 128 (2*d)

def walk (emitRow : Nat → List Nat) (H : Nat) : List Nat → Nat → List Nat
  | [],d => emitRow d
  | c::cs,d =>
    let left := walk emitRow H cs d
    let z := c*d
    if z≤H then left ++ walk emitRow H cs z else left

private theorem products_pos {U : Nat} {xs : List Nat} (positive : ∀c∈xs,0<c) {u : Nat} (mem : u∈products U xs) : 0<u := by
  induction xs generalizing u with
  | nil =>
    by_cases hu : 1≤U
    · simp [products,hu] at mem
      omega
    · simp [products,hu] at mem
  | cons c cs ih =>
    rw [products,List.mem_append] at mem
    have tail : ∀r∈cs,0<r := fun r hr=>positive r (List.mem_cons_of_mem _ hr)
    rcases mem with left|right
    · exact ih tail left
    · obtain ⟨v,hv,eq⟩ := List.mem_map.mp (List.mem_filter.mp right).1
      rw [←eq]
      exact Nat.mul_pos (positive c (by simp)) (ih tail hv)

private theorem flat_filter {α β : Type} (xs : List α) (check : α → Bool) (f : α → List β)
    (empty : ∀x,check x=false → f x=[]) :
    (xs.filter check).flatMap f=xs.flatMap f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : check x <;> simp [h,ih,empty]

private theorem walk_eq (emitRow : Nat → List Nat) (H U : Nat) (upper : H≤U) (up : 0<U)
    (dead : ∀k,H<k → emitRow k=[]) (xs : List Nat) (positive : ∀c∈xs,0<c)
    (d : Nat) (dpos : 0<d) :
    walk emitRow H xs d=(products U xs).flatMap (fun u=>emitRow (d*u)) := by
  induction xs generalizing d with
  | nil => simp [walk,products,show 1≤U by omega]
  | cons c cs ih =>
    have tail : ∀r∈cs,0<r := fun r hr=>positive r (List.mem_cons_of_mem _ hr)
    have cp := positive c (by simp)
    rw [walk,products,List.flatMap_append,ih tail d dpos]
    have ignored (x : Nat) (no : decide (x≤U)=false) : emitRow (d*x)=[] := by
      apply dead
      have big := of_decide_eq_false no
      have le : x≤d*x := by simpa only [one_mul] using Nat.mul_le_mul_right x (show 1≤d by omega)
      omega
    rw [flat_filter _ _ _ ignored,List.flatMap_map]
    by_cases yes : c*d≤H
    · rw [if_pos yes,ih tail (c*d) (Nat.mul_pos cp dpos)]
      simp only [Nat.mul_left_comm,Nat.mul_comm]
    · rw [if_neg yes]
      have empty : (products U cs).flatMap (fun x=>emitRow (d*(c*x)))=[] := by
        apply List.flatMap_eq_nil_iff.mpr
        intro x hx
        apply dead
        have xp := products_pos tail hx
        have le := Nat.mul_le_mul_left (c*d) (show 1≤x by omega)
        calc
          H < c*d := Nat.lt_of_not_ge yes
          _ ≤ (c*d)*x := by simpa only [mul_one] using le
          _ = d*(c*x) := by ac_rfl
      rw [empty,List.append_nil]

def emit (present : Bool) (s : Node) (lo hi d : Nat) : List Nat :=
  match s.parts with
  | [] => row present s lo hi d
  | _::_ => (List.range (s.parts.sum+1)).flatMap (fun j=>row present s lo hi (3^j*d))

private theorem emit_dead (present : Bool) (s : Node) (lo hi d : Nat) (large : (hi+1)/2<d) :
    emit present s lo hi d=[] := by
  have out : Nat.blt (hi+1) (2*d) = true := Nat.blt_eq.mpr (by omega)
  unfold emit
  split
  · simp only [row,out,if_true]
  · apply List.flatMap_eq_nil_iff.mpr
    intro x _
    have positive : 1≤3^x := Nat.one_le_pow x 3 (by decide)
    have le : d≤3^x*d := by simpa only [one_mul] using Nat.mul_le_mul_right d positive
    have outx : Nat.blt (hi+1) (2*(3^x*d)) = true := Nat.blt_eq.mpr (by omega)
    simp only [row,outx,if_true]

def choices (present : Bool) (s : Node) (lo hi : Nat) : List Nat :=
  if s.openPrimes.contains 0 then baseline present s lo hi else
  (walk (emit present s lo hi) ((hi+1)/2) s.openPrimes 1).insertionSort (·≤·)

theorem choices_pairwise (present : Bool) (s : Node) (lo hi : Nat) :
    (choices present s lo hi).Pairwise (·≤·) := by
  unfold choices
  split
  · exact List.pairwise_insertionSort _ _
  · exact List.pairwise_insertionSort _ _

private theorem row_range {present : Bool} {s : Node} {lo hi d p : Nat}
    (h : p ∈ row present s lo hi d) : lo-1 < p ∧ p ≤ hi := by
  unfold row at h
  split at h
  · simp at h
  split at h
  · simp at h
  cases hk : lookup d table with
  | none =>
    simp only [hk] at h
    exact scan_bounds h
  | some ent =>
    simp only [hk] at h
    split at h
    · have hb := (List.mem_filter.mp h).2
      simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hb
      exact hb.1
    · rcases List.mem_append.mp h with h1 | h2
      · have hb := (List.mem_filter.mp h1).2
        simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hb
        exact hb.1
      · exact scan_bounds h2

private theorem emit_mem_row {present : Bool} {s : Node} {lo hi u p : Nat}
    (h : p ∈ emit present s lo hi u) : ∃ j, p ∈ row present s lo hi (3^j*u) := by
  unfold emit at h
  cases hp : s.parts with
  | nil =>
    simp only [hp] at h
    exact ⟨0, by simpa only [pow_zero, one_mul] using h⟩
  | cons a as =>
    simp only [hp, List.mem_flatMap] at h
    obtain ⟨j, _, hj⟩ := h
    exact ⟨j, hj⟩

private theorem walk_mem_emit {emitRow : Nat → List Nat} {H : Nat} {cs : List Nat} {d p : Nat}
    (h : p ∈ walk emitRow H cs d) : ∃ u, p ∈ emitRow (d*u) := by
  induction cs generalizing d with
  | nil =>
    simp only [walk] at h
    exact ⟨1, by simpa only [mul_one] using h⟩
  | cons c cs ih =>
    simp only [walk] at h
    split at h
    · rcases List.mem_append.mp h with l | r
      · exact ih l
      · obtain ⟨u, hu⟩ := ih r
        exact ⟨c*u, by simpa only [Nat.mul_left_comm, Nat.mul_assoc] using hu⟩
    · exact ih h

theorem choices_range {present : Bool} {s : Node} {lo hi p : Nat}
    (h : p ∈ choices present s lo hi) : lo-1 < p ∧ p ≤ hi := by
  unfold choices at h
  split at h
  · unfold baseline at h
    rw [List.mem_insertionSort, List.mem_flatMap] at h
    obtain ⟨u, _, hju⟩ := h
    rw [List.mem_flatMap] at hju
    obtain ⟨j, _, hscan⟩ := hju
    exact scan_bounds hscan
  · rw [List.mem_insertionSort] at h
    obtain ⟨u, hu⟩ := walk_mem_emit h
    obtain ⟨j, hj⟩ := emit_mem_row hu
    exact row_range hj

theorem choices_complete {present : Bool} {s : Node} {lo hi p : Nat} (hp : p.Prime)
    (href : p ∈ choicesReference present s lo hi) : p ∈ choices present s lo hi := by
  unfold choices
  by_cases h0 : s.openPrimes.contains 0 = true
  · rw [if_pos h0, baseline_eq_reference]
    exact href
  · rw [if_neg h0, List.mem_insertionSort]
    obtain ⟨u, hu, j, hj, hscan⟩ := baseline_complete href
    have positive : ∀ r ∈ s.openPrimes, 0 < r := by
      intro r hr
      by_contra! no
      have eq : r = 0 := by omega
      exact h0 (List.contains_iff_mem.mpr (eq ▸ hr))
    rw [walk_eq _ _ (hi+1) (by omega) (by omega) (emit_dead _ _ _ _) _ positive 1 (by decide)]
    simp only [one_mul, List.mem_flatMap]
    refine ⟨u, hu, ?_⟩
    let d := 3^j * u
    have upos : 0 < u := products_pos positive hu
    have dpos : 0 < d := Nat.mul_pos (pow_pos (by decide) _) upos
    obtain ⟨hle, hacc⟩ := scan_accept hscan
    have hshape_p : validShape s.parts p = true := by
      simp only [Bool.and_eq_true] at hacc
      exact hacc.1.2
    have hshape_row : rowShape s.parts d = true := by
      rw [shape_at d (by omega) s.parts, ← row_shape s.parts hscan]
      exact hshape_p
    have hscan_row : p ∈ scan (lo-1) hi (fun q => !(excluded present).contains q && !excludesComposite q) 128 (2*d) := by
      apply scan_mono (fun q hq => ?_) hscan
      simp only [Bool.and_eq_true] at hq ⊢
      exact ⟨hq.1.1, hq.2⟩
    have hrow : p ∈ row present s lo hi d := by
      have hff : fastFixedOK present = fun q => !(excluded present).contains q := funext (fastFixedOK_eq present)
      have hfilt : ∀ ps : List Nat,
          ps.filter (fun q => Nat.blt (lo-1) q && Nat.ble q hi && fastFixedOK present q) =
          ps.filter (fun q => lo-1 < q && q ≤ hi && !(excluded present).contains q) := by
        intro ps; congr 1; funext q
        rw [hff]
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, decide_eq_true_eq]
      unfold row
      have hnotlt : ¬ Nat.blt (hi+1) (2*d) = true := fun hc => by have := Nat.blt_eq.mp hc; omega
      rw [if_neg hnotlt, hshape_row]
      simp only [Bool.not_true, Bool.false_eq_true, if_false]
      cases hk : lookup d table with
      | none =>
        dsimp only
        rwa [hff]
      | some ent =>
        obtain ⟨H, ps⟩ := ent
        dsimp only
        have hvalid := lookup_valid table_valid hk p (lo-1) hi (fun q => !(excluded present).contains q) hp hscan_row
        by_cases hfit : hi ≤ H
        · rw [if_pos (Nat.ble_eq.mpr hfit), hfilt]
          rcases hvalid with h1 | ⟨hlt, _⟩
          · exact h1
          · omega
        · have hnfit : ¬ Nat.ble hi H = true := fun hc => hfit (Nat.ble_eq.mp hc)
          rw [if_neg hnfit, List.mem_append, hfilt, hff]
          rcases hvalid with h1 | ⟨_, h2⟩
          · exact Or.inl h1
          · exact Or.inr h2
    unfold emit
    cases hp_parts : s.parts with
    | nil =>
      simp only [hp_parts] at hj ⊢
      have hj0 : j = 0 := by simpa [hp_parts] using hj
      simpa only [d, hj0, pow_zero, one_mul] using hrow
    | cons a as =>
      simp only [hp_parts, List.mem_flatMap] at hj ⊢
      exact ⟨j, hj, hrow⟩

end Fast

end RowCache

def choices (present : Bool) (s : Node) (lo hi : Nat) : List Nat :=
  RowCache.Fast.choices present s lo hi

theorem choices_pairwise (present : Bool) (s : Node) (lo hi : Nat) :
    (choices present s lo hi).Pairwise (·≤·) :=
  RowCache.Fast.choices_pairwise present s lo hi

theorem choices_range {present : Bool} {s : Node} {lo hi p : Nat}
    (h : p ∈ choices present s lo hi) : lo-1 < p ∧ p ≤ hi :=
  RowCache.Fast.choices_range h

theorem choices_complete {present : Bool} {s : Node} {lo hi p : Nat} (hp : p.Prime)
    (href : p ∈ choicesReference present s lo hi) : p ∈ choices present s lo hi :=
  RowCache.Fast.choices_complete hp href

end

def slotFloor (choices : List ℕ) (first hi child : ℕ) : ℕ :=
  let known := (choices.find? (fun p => (p+1)%child==0)).getD (max (2*child-1) (hi+1))
  min known (2*child*first-1)

def smoothList (choices : List ℕ) (openPrimes : List ℕ) (j : ℕ) : List ℕ :=
  choices.filter (fun p => valuation 3 128 (p+1)==j && !openPrimes.any (fun r => (p+1)%r==0))

def smoothCap (choices : List ℕ) (s : Node) (hi : ℕ) (v : Ratio) (j : ℕ) : Ratio :=
  let needed := s.parts.count j
  if needed==0 then v else
    let used := (smoothList choices s.openPrimes j).take needed
    let far := max (hi+1) (2*3^j-1)
    let after := used.foldl includePath v
    (List.replicate (needed-used.length) far).foldl includePath after

def cap (ps : List ℕ) (s : Node) (first hi : ℕ) : Ratio :=
  let start := mersenneTail first
  let slots := s.openPrimes.foldl (fun v r => includePath v (slotFloor ps first hi r)) start
  [1,2,3,4,5].foldl (smoothCap ps s hi) slots

def after (s : Node) (p : ℕ) : Node :=
  let k := valuation 2 128 (p+1)
  let j := valuation 3 128 (p+1)
  let d := (p+1)/2^k
  ⟨(s.openPrimes.filter (fun r => (p+1)%r != 0)) ++ [p], s.parts.erase j,
    s.denominator/d*p, s.twos+k, p+1⟩

def run (present : Bool) : ℕ → Node → Bool
  | 0, _ => false
  | fuel+1, s =>
    let N := 2^s.twos
    let D := s.denominator
    if 2*D≤N then true else
    if threshold*(2*D-N)≤N then false else
    let hi := ceiling s
    let lo := floor s
    if hi+1 ≥ 2^128 then false else
    if hi<lo then true else
    let ps := choices present s lo hi
    match ps with
    | [] => true
    | first::_ =>
      let v := cap ps s first hi
      if N*v.numerator*(threshold+1) < D*v.denominator*(2*threshold) then true else
      ps.all (fun p => run present fuel (after s p))

def start (present : Bool) (parts : List ℕ) : Node :=
  if present then ⟨[37],parts,2310687,22,4⟩ else ⟨[19,23,31],parts,282007899,29,4⟩

end OMA.ElevenCensusReplay

/- The exact C++ finite search interval for any genuine remaining set.

The horizon and its analytic proof are the census team's geometric forest
bound from PR #43647, using the Graham path inequality from PR #42675.
The final theorem specializes it to the integer state invariant and proves
the lower endpoint from the same state equation.
-/

namespace OMA.ElevenPartitionWindow
open ElevenHorizon
open ElevenForest

theorem next_prime_le_horizon (H D N b : ℕ) (O T : Finset ℕ)
    (hd : 0<D) (hH : 0<H) (hn : 0<N) (gap : (H+1)*N < 2*H*D)
    (hO : ∀ p ∈ O, p.Prime ∧ 5 ≤ p) (hT : ∀ p ∈ T, p.Prime ∧ 5 ≤ p)
    (hdis : Disjoint O T)
    (hchildren : ∀ p ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 → c ∈ O ∪ T)
    (hunique : ∀ p ∈ T, ∀ p' ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 → c ∣ p'+1 → p=p')
    (hcost : (T.filter (fun p => 3 ∣ p+1)).card ≤ b)
    (weight : 2*(D:ℚ)*(H:ℚ)/((H:ℚ)+1) ≤ N*∏ p∈T, AW p) :
    ∃ p∈T, p ≤ horizon H D N (O.card+b) := by
  classical
  let h := O.card+b
  let C := horizon H D N h
  let G := 2*H*D-(H+1)*N
  have big : 4*G < (C+1)*G := calc
    _ ≤ 4*(2*H*D) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ ≤ (2*h+4)*(2*H*D) := Nat.mul_le_mul_right _ (by omega)
    _ < (C+1)*G := horizon_mul H D N h gap
  have bound : 4<C+1 := Nat.lt_of_mul_lt_mul_right big
  by_contra! none
  have cap := geometric_far_weight O T C b (by omega) hO hT hdis hchildren hunique hcost none
  apply (not_lt_of_ge weight) (no_solution_beyond H D N h hd hH hn gap _ ?_)
  change _ ≤ (((C:ℚ)+1+1)/((C:ℚ)+1-1))^h * (((C:ℚ)+1)/((C:ℚ)+1-4))
  rw [show (C:ℚ)+1-1 = C by ring,show (C:ℚ)+1+1 = C+2 by ring,
    show (C:ℚ)+1-4 = C-3 by ring]
  exact cap

end OMA.ElevenPartitionWindow

namespace OMA.ElevenPartitionBridge
open Finset

theorem least_in_window {a z b H : ℕ} {O S : Finset ℕ} (state : State a z b O S)
    (Hpos : 0<H) (Hle : H≤2^a) (small : b≤5)
    (gap : (H+1)*2^z < 2*H*denominator b O) :
    ∃ p∈S, (∀ q∈S,p≤q) ∧ 2^z/(2*denominator b O-2^z) < p ∧
    p ≤ ElevenHorizon.horizon H (denominator b O) (2^z) (O.card + recipients (partition S)) := by
  let D := denominator b O
  let N := 2^z
  have hd : 0<D := by
    exact Nat.mul_pos (by positivity) (Finset.prod_pos fun q hq => (state.old q hq).1.pos)
  have hn : 0<N := by dsimp [N]; positivity
  have nexp : (2:ℕ)^(a+1)=2*2^a := by rw [pow_succ,Nat.mul_comm]
  have E : (2^a+1)*N*(∏ q∈S,(q+1)) = 2*2^a*D*(∏ q∈S,q) := by
    simpa only [nexp] using state.balance
  obtain ⟨lo,hi⟩ := ElevenCensusState.from_integer_balance H (2^a) N D S Hle hd
    (fun q hq => (state.future q hq).1.pos) E
  have same : ∏ q∈S,ElevenCensusState.W q = ∏ q∈S,ElevenForest.AW q := by
    apply Finset.prod_congr rfl
    intro q hq
    have qpos : (0:ℚ)<q := by exact_mod_cast (state.future q hq).1.pos
    unfold ElevenCensusState.W ElevenForest.AW
    field_simp
  have costs := recipient_count S (bounded_cost (state.total.le.trans small))
  have gr := graph state
  rw [same] at lo
  obtain ⟨q,hq,qhi⟩ := OMA.ElevenPartitionWindow.next_prime_le_horizon H D N (recipients (partition S)) O S
    hd Hpos hn gap state.old state.future state.disjoint gr.1 gr.2.1 costs.symm.le lo
  have nonempty : S.Nonempty := ⟨q,hq⟩
  let p := S.min' nonempty
  have hp : p∈S := S.min'_mem nonempty
  have lq : ∀r∈S,p≤r := fun _ hr => S.min'_le _ hr
  refine ⟨p,hp,lq,?_,(lq q hq).trans qhi⟩
  have wp (r : ℕ) (hr : r∈S) : 1≤ElevenCensusState.W r := by
    have rp : (0:ℚ)<r := by exact_mod_cast (state.future r hr).1.pos
    unfold ElevenCensusState.W
    apply (le_div_iff₀ rp).mpr
    linarith
  have tail : 1 ≤ ∏r∈S.erase p,ElevenCensusState.W r :=
    Finset.one_le_prod fun r hr => wp r (mem_of_mem_erase hr)
  have N0 : 0≤(N:ℚ) := by positivity
  have weight : (N:ℚ)*ElevenCensusState.W p < 2*D := by
    rw [← Finset.mul_prod_erase S ElevenCensusState.W hp,←mul_assoc] at hi
    exact (le_mul_of_one_le_right (mul_nonneg N0 (by linarith [wp p hp])) tail).trans_lt hi
  have pp : (0:ℚ)<p := by exact_mod_cast (state.future p hp).1.pos
  unfold ElevenCensusState.W at weight
  rw [←mul_div_assoc] at weight
  have bound := (div_lt_iff₀ pp).mp weight
  apply ElevenCensusState.lower_prime
  exact_mod_cast bound

end OMA.ElevenPartitionBridge

namespace OMA.ElevenPartitionBridge
open Finset

def fixedPresent : Finset ℕ := {5,7,11,17,19,37,43,67,83,257,331,661}
def fixedAbsent : Finset ℕ := insert 23 (insert 31 fixedPresent)

theorem present_exclusions {T : Finset ℕ} (h : InitialPrime T) :
    Disjoint fixedPresent (T.erase 37) := by
  apply Finset.disjoint_left.mpr
  intro p fixed hs
  have hx := (h p (mem_of_mem_erase hs)).2.2
  have n37 := (mem_erase.mp hs).1
  simp only [fixedPresent,mem_insert,mem_singleton,not_or] at fixed hx
  tauto

theorem absent_exclusions {T : Finset ℕ} (h : InitialPrime T) (no37 : 37∉T) :
    Disjoint fixedAbsent ((T.erase 23).erase 31) := by
  apply Finset.disjoint_left.mpr
  intro p fixed hs
  have ht := mem_of_mem_erase (mem_of_mem_erase hs)
  have hx := (h p ht).2.2
  have n31 := (mem_erase.mp hs).1
  have n23 := (mem_erase.mp (mem_of_mem_erase hs)).1
  have n37 : p≠37 := fun e => no37 (e ▸ ht)
  simp only [fixedAbsent,fixedPresent,mem_insert,mem_singleton,not_or] at fixed hx
  tauto

/-- Every genuine state with positive gap has a genuine next choice. It passes the
interval, fixed-prime, exact partition, factorization, and exact-division tests.
The final conjunct preserves the lower endpoint for the recursive call. -/
theorem next_choice {a z b H first : ℕ} {O S fixed : Finset ℕ} (state : State a z b O S)
    (Hpos : 0<H) (Hle : H≤2^a) (small : b≤5) (gap : (H+1)*2^z < 2*H*denominator b O)
    (floor : ∀p∈S, first≤p) (exc : Disjoint fixed S) :
    ∃ p∈S, p.Prime ∧ p∉fixed ∧
      max first (2^z/(2*denominator b O-2^z)+1) ≤ p ∧
      p ≤ ElevenHorizon.horizon H (denominator b O) (2^z) (O.card+recipients (partition S)) ∧
      0<(p+1).factorization 2 ∧ used p ⊆ O ∧
      p+1=2^(p+1).factorization 2 * oddPart p ∧ cost p≤5 ∧
      (cost p=0 ∨ 0<count S (cost p)) ∧
      (∀ j, count (S.erase p) j = count S j - if cost p=j then 1 else 0) ∧
      oddPart p∣denominator b O ∧
      (denominator b O/oddPart p)*p = denominator (b-cost p) (insert p (O \ used p)) ∧
      State a (z+(p+1).factorization 2) (b-cost p) (insert p (O \ used p)) (S.erase p) ∧
      Disjoint fixed (S.erase p) ∧ (∀ q∈S.erase p,p+1≤q) := by
  obtain ⟨p,hp,least,lo,hi⟩ := least_in_window state Hpos Hle small gap
  obtain ⟨two,sub,shape,div,den,next⟩ := advance state hp least
  refine ⟨p,hp,(state.future p hp).1,fun hh => Finset.disjoint_left.mp exc hh hp,
    max_le (floor p hp) (by omega),hi,two,sub,shape,bounded_cost (state.total.le.trans small) p hp,
    Or.inr (count_pos hp),erase_count hp,div,den,next,?_,?_⟩
  · exact Finset.disjoint_left.mpr fun _ hf hs => Finset.disjoint_left.mp exc hf (mem_of_mem_erase hs)
  · intro q hq
    obtain ⟨ne,hqs⟩ := mem_erase.mp hq
    have := least q hqs
    omega

end OMA.ElevenPartitionBridge

namespace OMA.ElevenPartitionBridge
open Finset

/-- The finite supplier list contains the least genuine remaining prime.
The list may use any duplicate-free enumeration of the open set. -/
theorem mem_candidates {a z b p lo hi K : ℕ} {O S : Finset ℕ}
    (state : State a z b O S) (hp : p∈S) (least : ∀q∈S,p≤q)
    (opens : List ℕ) (nd : opens.Nodup) (rep : opens.toFinset=O)
    (low : lo≤p) (high : p≤hi) (hk : hi+1≤2^K) :
    p∈Core243Event.candidates K b (lo-1) hi opens := by
  obtain ⟨two,sub,shape,_,_,_⟩ := advance state hp least
  let choose := fun c => decide (c∈used p)
  have selected : (opens.filter choose).toFinset=used p := by
    ext c
    simp only [List.mem_toFinset,List.mem_filter,choose,decide_eq_true_eq]
    refine ⟨And.right,fun hc => ⟨?_,hc⟩⟩
    exact List.mem_toFinset.mp (rep ▸ sub hc)
  have prodEq : (opens.filter choose).prod = ∏c∈used p,c := by
    have h := List.prod_toFinset id (List.Nodup.filter choose nd)
    simpa only [selected,List.map_id_fun,id_eq] using h.symm
  have p5 := (state.future p hp).2
  have max2 : (p+1).factorization 2≤K :=
    Nat.factorization_le_of_le_pow ((Nat.succ_le_succ high).trans hk)
  have max3 := (Finset.single_le_sum (f:=cost) (fun _ _ => Nat.zero_le _) hp).trans state.total.le
  have positive (c : ℕ) (hc : c∈opens) : 0<c := by
    have ho : c∈O := rep ▸ List.mem_toFinset.mpr hc
    exact (state.old c ho).1.pos
  apply Core243Event.candidate_of_form choose positive two max2 max3 (by omega) high
  simpa only [oddPart,mul_assoc,prodEq] using shape

/-- Interface for a finite certificate at the C++ floor and horizon. A
genuine successor survives fixed-prime exclusions, has a valid updated state,
and gives the lower endpoint for the next recursive call. -/
theorem next_listed {a z b H first K lo hi : ℕ} {O S fixed : Finset ℕ}
    (state : State a z b O S) (Hpos : 0<H) (Hle : H≤2^a) (small : b≤5)
    (gap : (H+1)*2^z < 2*H*denominator b O) (floor : ∀p∈S,first≤p)
    (exc : Disjoint fixed S) (opens : List ℕ) (nd : opens.Nodup) (rep : opens.toFinset=O)
    (lower : lo=max first (2^z/(2*denominator b O-2^z)+1))
    (upper : hi=ElevenHorizon.horizon H (denominator b O) (2^z) (O.card+recipients (partition S)))
    (hk : hi+1≤2^K) :
    ∃ p ∈ Core243Event.candidates K b (lo-1) hi opens, p∈S ∧ p.Prime ∧ p∉fixed ∧
      (cost p=0 ∨ 0<count S (cost p)) ∧
      State a (z+(p+1).factorization 2) (b-cost p) (insert p (O \ used p)) (S.erase p) ∧
      Disjoint fixed (S.erase p) ∧ (∀ q∈S.erase p,p+1≤q) := by
  obtain ⟨p,hp,pr,allowed,loP,hiP,_,_,_,_,slot,_,_,_,step,still,ordered⟩ :=
    next_choice state Hpos Hle small gap floor exc
  have least (q : ℕ) (hq : q∈S) : p≤q := by
    by_cases e : q=p
    · omega
    · have := ordered q (mem_erase.mpr ⟨e,hq⟩)
      omega
  refine ⟨p,mem_candidates state hp least opens nd rep (lower ▸ loP) (upper ▸ hiP) hk,
    hp,pr,allowed,slot,step,still,ordered⟩

end OMA.ElevenPartitionBridge

/- Per-node soundness of the numerical remaining-weight test in the two exponent-eleven
censuses. Candidate records retain the successor's exact power of three and spent ordinary
primes. The primality filter may admit composites. -/
namespace OMA.ElevenRemainingWeight
open Finset ElevenForest ElevenPartitionBridge
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

structure Entry where
  p : ℕ
  j : ℕ
  spent : Finset ℕ
deriving DecidableEq

def entry (p : ℕ) : Entry := ⟨p,cost p,used p⟩
def ordered (es : List Entry) := es.Pairwise fun e f => e.p ≤ f.p

/-- Sorting and interval facts plus completeness only for future primes with no future child. -/
structure Catalog (O S : Finset ℕ) (es : List Entry) (C : ℕ) : Prop where
  order : ordered es
  bounds : ∀ e∈es, 2≤e.p ∧ e.p≤C
  cover : ∀ p∈S, p≤C → used p ⊆ O → entry p ∈ es

def supplier (es : List Entry) (r m C : ℕ) :=
  let default := max (2*r-1) (C+1)
  let found := ((es.find? (fun e => decide (r∈e.spent))).map Entry.p).getD default
  min (2*r*m-1) (min default found)

def smoothList (es : List Entry) (j : ℕ) :=
  (es.filter fun e => decide (e.spent=∅ ∧ e.j=j)).map Entry.p

def smoothFloor (C j : ℕ) := max (C+1) (2*3^j-1)

def remainingWeight (es : List Entry) (O : Finset ℕ) (n : ℕ → ℕ) (m C : ℕ) : ℚ :=
  (∏r∈O, BW (supplier es r m C)) *
    ((∏j∈Icc 1 5, rootCap (smoothFloor C j) (n j) (smoothList es j)) *
      (Core243Large.mtDynamic (m-1)).val)

private theorem first_match {es : List Entry} {pred : Entry → Bool} (ord : ordered es)
    {e : Entry} (mem : e∈es) (yes : pred e = true) :
    ∃ f, es.find? pred = some f ∧ f.p≤e.p := by
  induction es with
  | nil => simp at mem
  | cons a es ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp ord
    by_cases hit : pred a = true
    · refine ⟨a,by simp [List.find?,hit],?_⟩
      rcases List.mem_cons.mp mem with rfl|h
      · exact le_rfl
      · exact head _ h
    · have af : pred a = false := Bool.eq_false_iff.mpr hit
      have m : e∈es := (List.mem_cons.mp mem).resolve_left (fun he => hit (he ▸ yes))
      obtain ⟨f,hf,bound⟩ := ih tail m
      exact ⟨f,by simpa [List.find?,af] using hf,bound⟩

theorem supplier_two {O S : Finset ℕ} {es : List Entry} {C r m : ℕ}
    (cat : Catalog O S es C) (hr : 5 ≤ r) (hm : 2 ≤ m) : 2 ≤ supplier es r m C := by
  have mul : 2*r*2≤2*r*m := Nat.mul_le_mul_left _ hm
  have d : 2 ≤ max (2*r-1) (C+1) := (show 2≤2*r-1 by omega).trans (le_max_left _ _)
  unfold supplier
  apply le_min (by omega)
  apply le_min d
  cases he : es.find? (fun e => decide (r∈e.spent)) with
  | none => exact d
  | some e => exact (cat.bounds _ (List.mem_of_find?_eq_some he)).1

private theorem supplier_le {a z b : ℕ} {O S : Finset ℕ} {es : List Entry} {C m : ℕ}
    (st : State a z b O S) (cat : Catalog O S es C) (low : ∀ q∈S,m≤q)
    {r p : ℕ} (hr : r∈O) (hp : p∈S) (dv : r∣p+1) : supplier es r m C ≤ p := by
  obtain ⟨rpr,r5⟩ := st.old _ hr
  obtain ⟨ppr,p5⟩ := st.future _ hp
  have step := two_mul_le rpr (by omega) ppr (by omega) dv
  unfold supplier
  by_cases hi : p≤C
  · by_cases old : used p⊆O
    · have yes : (decide (r∈(entry p).spent)) = true :=
        decide_eq_true (used_iff.mpr ⟨rpr,by omega,by omega,dv⟩)
      obtain ⟨f,hf,le⟩ := first_match (pred:=fun e => decide (r∈e.spent)) cat.order
        (cat.cover _ hp hi old) yes
      rw [hf]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans le)
    · obtain ⟨c,hc,hn⟩ := Finset.not_subset.mp old
      obtain ⟨pr,c2,c3,dc⟩ := used_iff.mp hc
      have cS := (mem_union.mp ((graph st).1 _ hp _ pr c2 c3 dc)).resolve_left hn
      have rc : r≠c := fun e => hn (e ▸ hr)
      have tr := (Nat.coprime_primes Nat.prime_two rpr).mpr (by omega)
      have tc := (Nat.coprime_primes Nat.prime_two pr).mpr (by omega)
      have rc' := (Nat.coprime_primes rpr pr).mpr rc
      have odd := Nat.odd_iff.mp (ppr.odd_of_ne_two (by omega))
      have even : 2∣p+1 := Nat.dvd_of_mod_eq_zero (by omega)
      have both : 2*r*c ∣ p+1 := (Nat.coprime_mul_iff_left.mpr ⟨tc,rc'⟩).mul_dvd_of_dvd_of_dvd
        (tr.mul_dvd_of_dvd_of_dvd even dv) dc
      have size := (Nat.mul_le_mul_left (2*r) (low _ cS)).trans (Nat.le_of_dvd (by omega) both)
      exact (min_le_left _ _).trans (by omega)
  · exact (min_le_right _ _).trans ((min_le_left _ _).trans (max_le (by omega) (by omega)))

private theorem smooth_empty {p k j : ℕ} (h : p+1=2^k*3^j) : used p=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro c hc
  obtain ⟨pr,c2,c3,dv⟩ := used_iff.mp hc
  rw [h] at dv
  rcases pr.dvd_mul.mp dv with d|d
  · exact c2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow d))
  · exact c3 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_three).mp (pr.dvd_of_dvd_pow d))

private theorem smooth_bound {a z b : ℕ} {O S R : Finset ℕ} {es : List Entry} {C : ℕ}
    (st : State a z b O S) (cat : Catalog O S es C) (C1 : 1≤C)
    (small : ∀p∈S,cost p≤5) (sub : R⊆S)
    (smooth : ∀p∈R, 3∣p+1 ∧ ∃ k j : ℕ, p+1=2^k*3^j) :
    (∏p∈R,BW p) ≤ ∏j∈Icc 1 5, rootCap (smoothFloor C j) (count S j) (smoothList es j) := by
  classical
  have maps (p : ℕ) (hp : p∈R) : cost p∈Icc 1 5 :=
    mem_Icc.mpr ⟨Nat.prime_three.factorization_pos_of_dvd (by omega) (smooth _ hp).1,small _ (sub hp)⟩
  rw [← Finset.prod_fiberwise_of_maps_to maps BW]
  apply Finset.prod_le_prod
  · intro j hj
    apply Finset.prod_nonneg
    intro p hp
    obtain ⟨_,p5⟩ := st.future _ (sub (mem_filter.mp hp).1)
    unfold BW
    apply div_nonneg (by positivity)
    exact sub_nonneg.mpr (by exact_mod_cast (show 1≤p by omega))
  · intro j hj
    apply rootCap_sound (floor:=smoothFloor C j) ((by omega : 2≤C+1).trans (le_max_left _ _))
    · intro p hp
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hp
      have hh := cat.bounds _ (List.mem_filter.mp he).1
      exact ⟨hh.1,hh.2.trans ((Nat.le_succ C).trans (le_max_left _ _))⟩
    · exact List.pairwise_map.mpr (cat.order.filter _)
    · apply Finset.card_le_card
      intro p hp
      obtain ⟨hr,eq⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨sub hr,eq⟩
    · intro p hp
      obtain ⟨hr,hj'⟩ := mem_filter.mp hp
      obtain ⟨_,k,t,shape⟩ := smooth _ hr
      have empty := smooth_empty shape
      by_cases hi : p≤C
      · left
        apply List.mem_map.mpr
        refine ⟨entry p,List.mem_filter.mpr ⟨cat.cover _ (sub hr) hi (by simp [empty]),?_⟩,rfl⟩
        simp [entry,empty,hj']
      · right
        have odd := Nat.odd_iff.mp ((st.future p (sub hr)).1.odd_of_ne_two (by have := (st.future p (sub hr)).2; omega))
        have even : 2∣p+1 := Nat.dvd_of_mod_eq_zero (by omega)
        have twos := Nat.prime_two.factorization_pos_of_dvd (by omega : p+1≠0) even
        have two : 2≤2^(p+1).factorization 2 := Nat.pow_le_pow_right (n:=2) (by decide) twos
        have form := candidate_shape ((graph st).2.2 _ (sub hr))
        rw [empty,Finset.prod_empty,mul_one,hj'] at form
        have bound := Nat.mul_le_mul_right (3^j) two
        exact max_le (by omega) (by omega)

/-- The smallest retained entry is a lower bound for every future prime: the actual
least prime has only old children and the global horizon places it in the catalog. -/
theorem first_lower {a z b : ℕ} {O S : Finset ℕ} {e : Entry} {es : List Entry} {C : ℕ}
    (st : State a z b O S) (cat : Catalog O S (e::es) C) (within : ∃p∈S,p≤C) :
    ∀q∈S,e.p≤q := by
  obtain ⟨p,hp,hi⟩ := within
  let u := S.min' ⟨p,hp⟩
  have hu : u∈S := S.min'_mem _
  have least (q) (hq : q∈S) : u≤q := S.min'_le _ hq
  obtain ⟨pr,p5⟩ := st.future _ hu
  have listed := cat.cover _ hu ((least _ hp).trans hi) (least_consumes_open hu least pr p5 (graph st).1)
  have eu : e.p≤u := by
    rcases List.mem_cons.mp listed with eq|mem
    · exact le_of_eq (congrArg Entry.p eq.symm)
    · exact (List.pairwise_cons.mp cat.order).1 _ mem
  exact fun q hq => eu.trans (least _ hq)

/-- The exact three factors in the C++ per-node comparison, with the real multiplicities,
including missing recipients and suppliers beyond the horizon. -/
theorem remainingWeight_sound {a z b : ℕ} {O S : Finset ℕ} {e : Entry} {es : List Entry} {C : ℕ}
    (st : State a z b O S) (cat : Catalog O S (e::es) C) (small : ∀q∈S,cost q≤5)
    (within : ∃p∈S,p≤C) :
    (∏p∈S, AW p) ≤ remainingWeight (e::es) O (count S) e.p C := by
  classical
  have low := first_lower st cat within
  have bounds := cat.bounds e (by simp)
  have g := graph st
  apply weight_by_roots O S _ _ _ st.old st.future st.disjoint g.1 g.2.1
  · intro r hr
    exact supplier_two cat (st.old _ hr).2 bounds.1
  · intro r hr p hp hv
    exact supplier_le st cat low hr hp hv
  · intro R sub h
    exact smooth_bound st cat (by omega) small sub h
  · intro R sub h
    apply Core243Large.mersenne_dynamic (e.p-1) R (fun p hp => (st.future _ (sub hp)).1) h
    intro p hp
    have := low p (sub hp)
    omega

end OMA.ElevenRemainingWeight

/- Equality of the executable per-node rational weight and the graph bound. -/
namespace OMA.ElevenReplayCap
open Finset ElevenForest ElevenPartitionBridge
open ElevenCensusReplay
abbrev E := ElevenRemainingWeight.Entry
abbrev Cata := ElevenRemainingWeight.Catalog

def tag (s : Node) (p : ℕ) : E :=
  ⟨p,valuation 3 128 (p+1),(s.openPrimes.filter (fun r => (p+1)%r==0)).toFinset⟩

def val (v : Ratio) : ℚ := (v.numerator:ℚ)/v.denominator
def frac (v : Ratio) : Core243Large.Frac := ⟨v.numerator,v.denominator⟩

private theorem inc_val (v : Ratio) {p : ℕ} (hp : 1≤p) :
    val (includePath v p)=val v * BW p := by
  simp [val,includePath,BW,Nat.cast_sub hp,div_mul_div_comm]

private theorem fold_factor {α : Type} (xs : List α) (step : Ratio → α → Ratio) (f : α → ℚ)
    (h : ∀v,∀x∈xs,val (step v x)=val v*f x) (v : Ratio) :
    val (xs.foldl step v)=val v*(xs.map f).prod := by
  induction xs generalizing v with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,ih (fun v y hy => h v y (by simp [hy])),h v x (by simp)]
    simp [mul_assoc]

private theorem tail_frac (first : ℕ) (hfirst : 1≤first) :
    frac (mersenneTail first)=Core243Large.mtDynamic (first-1) := by
  let start : Ratio := ⟨2^60,2^60-1⟩
  have same (l : List ℕ) (v : Ratio) :
      frac ((l.filter (fun p => decide (first≤p))).foldl includePath v) =
      l.foldl (fun acc p => acc.mul (if first-1<p then Core243Large.bWeight p else ⟨1,1⟩))
        (frac v) := by
    induction l generalizing v with
    | nil => rfl
    | cons p l ih =>
      by_cases yes : first≤p
      · have pos : first-1<p := by omega
        simp only [List.filter_cons,decide_eq_true yes,ite_true,List.foldl_cons,if_pos pos]
        exact ih (includePath v p)
      · have neg : ¬first-1<p := by omega
        simpa [List.filter_cons,yes,neg,Core243Large.Frac.mul,frac] using ih v
  by_cases big : first>2305843009213693951
  · have test : ¬first-1<2^61-1 := by norm_num; omega
    rw [mersenneTail,if_pos big,Core243Large.mtDynamic,if_neg test]
    simp [frac,Core243Large.dyadicCeiling,
      show first-1+1=first by omega]
  · have test : first-1<2^61-1 := by norm_num; omega
    rw [mersenneTail,if_neg big,Core243Large.mtDynamic,if_pos test]
    exact same mersennes start

private theorem smooth_tags (xs : List ℕ) (s : Node) (j : ℕ) :
    ElevenRemainingWeight.smoothList (xs.map (tag s)) j = smoothList xs s.openPrimes j := by
  simp only [ElevenRemainingWeight.smoothList,List.filter_map,List.map_map]
  change (List.map id _)=_
  rw [List.map_id]
  apply List.filter_congr
  intro p hp
  simp only [Function.comp_apply,tag,List.toFinset_eq_empty_iff,List.filter_eq_nil_iff,beq_iff_eq]
  apply Bool.eq_iff_iff.mpr
  simp [List.any_eq_false, and_comm]

private theorem slot_tags (xs : List ℕ) (s : Node) {r first hi : ℕ}
    (hr : r∈s.openPrimes) (bounded : ∀p∈xs,p≤hi) :
    ElevenRemainingWeight.supplier (xs.map (tag s)) r first hi = slotFloor xs first hi r := by
  unfold ElevenRemainingWeight.supplier slotFloor
  rw [List.find?_map]
  have same : (fun e : E => decide (r∈e.spent)) ∘ tag s =
      (fun p => (p+1)%r==0) := by
    funext p
    apply Bool.eq_iff_iff.mpr
    simp [tag,hr]
  rw [same]
  cases h : xs.find? (fun p => (p+1)%r==0) with
  | none => simp [min_comm]
  | some p =>
    have b := bounded _ (List.mem_of_find?_eq_some h)
    have le : p ≤ max (2*r-1) (hi+1) := b.trans ((Nat.le_succ _).trans (le_max_right _ _))
    simp [tag,min_eq_right le,min_comm]

private theorem cap_take (f n : ℕ) (l : List ℕ) :
    ((l.take n).map BW).prod * BW f^(n-(l.take n).length)=rootCap f n l := by
  induction n generalizing l with
  | zero => simp [rootCap]
  | succ n ih =>
    cases l with
    | nil => simp [rootCap]
    | cons x l => simpa [rootCap,mul_assoc] using congrArg (BW x * ·) (ih l)

private theorem smooth_value (xs : List ℕ) (s : Node) (hi j : ℕ) (v : Ratio)
    (bounded : ∀p∈xs,2≤p) (C1 : 1≤hi) :
    val (smoothCap xs s hi v j) = val v *
      rootCap (ElevenRemainingWeight.smoothFloor hi j) (s.parts.count j) (smoothList xs s.openPrimes j) := by
  let n := s.parts.count j
  let l := smoothList xs s.openPrimes j
  let f := ElevenRemainingWeight.smoothFloor hi j
  have fl : 1≤f := (show 1≤hi+1 by omega).trans (le_max_left _ _)
  by_cases zero : n=0
  · simp [smoothCap,show s.parts.count j=0 from zero,rootCap]
  · have nn : (s.parts.count j==0)=false := by simpa [n] using zero
    simp only [smoothCap,nn,Bool.false_eq_true,if_false]
    change val ((List.replicate (n-(l.take n).length) f).foldl includePath
      ((l.take n).foldl includePath v)) = val v * rootCap f n l
    rw [fold_factor _ includePath BW (by
      intro a p hp
      have eq := (List.mem_replicate.mp hp).2
      exact inc_val a (eq ▸ fl))]
    rw [fold_factor _ includePath BW (by
      intro a p hp
      have mem := List.mem_of_mem_take hp
      exact inc_val a ((by decide : 1≤2).trans (bounded _ (List.mem_filter.mp mem).1)))]
    rw [List.map_replicate,List.prod_replicate,mul_assoc,cap_take]

private theorem cap_value {a z b : ℕ} {O S : Finset ℕ} {s : Node} {h : ℕ} {t : List ℕ} {C : ℕ}
    (st : State a z b O S) (cat : Cata O S ((h::t).map (tag s)) C)
    (nd : s.openPrimes.Nodup) (rep : s.openPrimes.toFinset=O)
    (parts : ∀j∈Icc 1 5,s.parts.count j=count S j) :
    val (cap (h::t) s h C)=ElevenRemainingWeight.remainingWeight
      ((h::t).map (tag s)) O (count S) h C := by
  let xs := h::t
  let rs := xs.map (tag s)
  have bounds (p : ℕ) (hp : p∈xs) : 2≤p ∧ p≤C :=
    cat.bounds _ (List.mem_map_of_mem (f:=tag s) hp)
  have hh := bounds h (by simp [xs])
  have floors (r : ℕ) (hr : r∈s.openPrimes) :
      2 ≤ ElevenRemainingWeight.supplier rs r h C := by
    have ho : r∈O := rep ▸ List.mem_toFinset.mpr hr
    exact ElevenRemainingWeight.supplier_two cat (st.old _ ho).2 hh.1
  let slot := fun r => ElevenRemainingWeight.supplier rs r h C
  let smooth := fun j => rootCap (ElevenRemainingWeight.smoothFloor C j) (count S j)
      (ElevenRemainingWeight.smoothList rs j)
  have jset : ([1,2,3,4,5]:List ℕ).toFinset = Icc 1 5 := by decide
  have proveJ (j : ℕ) (hj : j∈([1,2,3,4,5]:List ℕ)) (v : Ratio) :
      val (smoothCap xs s C v j) = val v * smooth j := by
    have jmem : j∈Icc 1 5 := jset ▸ List.mem_toFinset.mpr hj
    rw [smooth_value xs s C j v (fun p hp => (bounds _ hp).1) (by omega)]
    simp only [smooth,rs,smooth_tags,parts j jmem]
  have jint := List.prod_toFinset smooth (l:=[1,2,3,4,5]) (by decide)
  rw [jset] at jint
  have sint := List.prod_toFinset (fun r => BW (slot r)) nd
  rw [rep] at sint
  unfold cap
  rw [fold_factor _ (smoothCap xs s C) smooth (fun v j hj => proveJ _ hj v),←jint]
  rw [fold_factor _ _ (fun r => BW (slot r)) (by
    intro v r hr
    rw [←slot_tags xs s hr (fun p hp => (bounds _ hp).2)]
    exact inc_val _ ((by decide : 1≤2).trans (floors _ hr))),←sint]
  have mt := congrArg Core243Large.Frac.val (tail_frac h ((by decide : 1≤2).trans hh.1))
  change val (mersenneTail h)=_ at mt
  rw [mt]
  unfold ElevenRemainingWeight.remainingWeight
  change _ = (∏r∈O,BW (slot r))*((∏j∈Icc 1 5,smooth j)*_)
  ring

theorem cap_sound {a z b : ℕ} {O S : Finset ℕ} {s : Node} {h : ℕ} {t : List ℕ} {C : ℕ}
    (st : State a z b O S) (cat : Cata O S ((h::t).map (tag s)) C)
    (nd : s.openPrimes.Nodup) (rep : s.openPrimes.toFinset=O)
    (parts : ∀j∈Icc 1 5,s.parts.count j=count S j)
    (small : ∀p∈S,cost p≤5) (within : ∃p∈S,p≤C) :
    (∏p∈S,AW p) ≤ val (cap (h::t) s h C) := by
  rw [cap_value st cat nd rep parts]
  exact ElevenRemainingWeight.remainingWeight_sound st cat small within

end OMA.ElevenReplayCap

/- Soundness of the sorted candidate catalog at every admissible search node. -/
namespace OMA.ElevenReplayCap
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay

private theorem old_shape {a z b : ℕ} {s : Node} {S : Finset ℕ}
    {p lo hi : ℕ} (st : State a z b s.openPrimes.toFinset S)
    (nd : s.openPrimes.Nodup) (hp : p∈S) (old : used p ⊆ s.openPrimes.toFinset)
    (lp : lo≤p) (high : p≤hi) (limit : hi+1<2^128) :
    p∈Core243Event.candidates 128 b (lo-1) hi s.openPrimes := by
  let choose := fun c => decide (c∈used p)
  have selected : (s.openPrimes.filter choose).toFinset=used p := by
    ext c
    simp only [List.mem_toFinset,List.mem_filter,choose,decide_eq_true_eq]
    exact ⟨And.right,fun hc => ⟨List.mem_toFinset.mp (old hc),hc⟩⟩
  have prodEq : (s.openPrimes.filter choose).prod = ∏c∈used p,c := by
    have h := List.prod_toFinset id (List.Nodup.filter choose nd)
    simpa only [selected,List.map_id_fun,id_eq] using h.symm
  obtain ⟨pr,p5⟩ := st.future p hp
  have odd := Nat.odd_iff.mp (pr.odd_of_ne_two (by omega))
  have even : 2∣p+1 := Nat.dvd_of_mod_eq_zero (by omega)
  have twos := Nat.prime_two.factorization_pos_of_dvd (by omega : p+1≠0) even
  have max2 : (p+1).factorization 2≤128 :=
    Nat.factorization_le_of_le_pow ((Nat.succ_le_succ high).trans limit.le)
  have max3 := (Finset.single_le_sum (f:=cost) (fun _ _ => Nat.zero_le _) hp).trans st.total.le
  apply Core243Event.candidate_of_form choose (fun c hc => (st.old c (List.mem_toFinset.mpr hc)).1.pos)
    twos max2 max3 (by omega) high
  simpa only [prodEq] using candidate_shape ((graph st).2.2 p hp)

private theorem true_tag {a z b : ℕ} {s : Node} {S : Finset ℕ} {p : ℕ}
    (st : State a z b s.openPrimes.toFinset S) (limit : p+1<2^128)
    (old : used p ⊆ s.openPrimes.toFinset) : tag s p = ElevenRemainingWeight.entry p := by
  have k : valuation 3 128 (p+1) = cost p :=
    valuation_correct Nat.prime_three _ _ (by omega) (limit.trans_le (Nat.pow_le_pow_left (by decide) 128))
  have spent : (s.openPrimes.filter (fun r => (p+1)%r==0)).toFinset = used p := by
    ext c
    simp only [List.mem_toFinset,List.mem_filter,beq_iff_eq]
    constructor
    · rintro ⟨ho,d⟩
      obtain ⟨pr,c5⟩ := st.old c (List.mem_toFinset.mpr ho)
      exact used_iff.mpr ⟨pr,by omega,by omega,Nat.dvd_of_mod_eq_zero d⟩
    · intro hc
      exact ⟨List.mem_toFinset.mp (old hc),Nat.mod_eq_zero_of_dvd (used_iff.mp hc).2.2.2⟩
  simp [tag,ElevenRemainingWeight.entry,k,spent]

theorem choices_catalog {present : Bool} {a z lo hi : ℕ} {s : Node} {S : Finset ℕ}
    (st : State a z s.parts.sum s.openPrimes.toFinset S) (nd : s.openPrimes.Nodup)
    (lo2 : 2≤lo) (lower : ∀p∈S,lo≤p) (limit : hi+1<2^128)
    (survives : ∀p∈S, p∈Core243Event.candidates 128 s.parts.sum (lo-1) hi s.openPrimes →
      p+1<2^128 → p∈choices present s lo hi) :
    Cata s.openPrimes.toFinset S ((choices present s lo hi).map (tag s)) hi := by
  constructor
  · apply List.pairwise_map.mpr
    exact choices_pairwise present s lo hi
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    have range := choices_range hp
    change 2≤p ∧ p≤hi
    omega
  · intro p hp hhi old
    have short : p+1<2^128 := by omega
    rw [←true_tag st short old]
    exact List.mem_map_of_mem (survives p hp (old_shape st nd hp old (lower _ hp) hhi limit) short)

theorem choices_cap_cross {present : Bool} {a z lo hi : ℕ} {s : Node} {S : Finset ℕ}
    {h : ℕ} {t : List ℕ} (st : State a z s.parts.sum s.openPrimes.toFinset S)
    (nd : s.openPrimes.Nodup) (lo2 : 2≤lo) (lower : ∀p∈S,lo≤p)
    (limit : hi+1<2^128) (within : ∃p∈S,p≤hi) (small : ∀p∈S,cost p≤5)
    (parts : ∀j∈Icc 1 5,s.parts.count j=count S j)
    (survives : ∀p∈S,p∈Core243Event.candidates 128 s.parts.sum (lo-1) hi s.openPrimes →
      p+1<2^128 → p∈choices present s lo hi) (head : choices present s lo hi=h::t) :
    let v := cap (h::t) s h hi
    (v.denominator:ℚ)*(∏p∈S,AW p) ≤ v.numerator := by
  let v := cap (h::t) s h hi
  have cat := choices_catalog st nd lo2 lower limit survives
  rw [head] at cat
  have bound := cap_sound st cat nd rfl parts small within
  change (∏p∈S,AW p) ≤ (v.numerator:ℚ)/v.denominator at bound
  change (v.denominator:ℚ)*(∏p∈S,AW p) ≤ v.numerator
  by_cases zero : v.denominator=0
  · simp [zero]
  · have pos : (0:ℚ)<v.denominator := by exact_mod_cast Nat.pos_of_ne_zero zero
    simpa only [mul_comm] using (le_div_iff₀ pos).mp bound

end OMA.ElevenReplayCap

/- Soundness of the exact integer replay for the exponent-eleven balance. -/
namespace OMA.ElevenReplaySound
open Finset ElevenCensusReplay ElevenPartitionBridge

/-- Connect the executable node to the actual finite set of unexpanded primes. -/
structure Realizes (present : Bool) (a : ℕ) (s : Node) (S : Finset ℕ) : Prop where
  state : State a s.twos s.parts.sum s.openPrimes.toFinset S
  den : s.denominator = denominator s.parts.sum s.openPrimes.toFinset
  nodup : s.openPrimes.Nodup
  noZero : 0∉s.parts
  counts : ∀ j, 0<j → s.parts.count j = count S j
  small : s.parts.sum≤5
  lower : ∀p∈S,s.first≤p
  fixed : Disjoint (excluded present).toFinset S
  first_two : 2 ≤ s.first

private theorem parts_length (l : List ℕ) (noZero : 0∉l) (small : l.sum≤5) :
    l.length = l.count 1 + l.count 2 + l.count 3 + l.count 4 + l.count 5 := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    have hit : p∈p::l := by simp
    have pos : p≠0 := fun h => noZero (h ▸ hit)
    have le := (List.le_sum_of_mem hit).trans small
    have rest := ih (fun h => noZero (List.mem_cons_of_mem _ h)) (by simpa using
      (show p+l.sum≤5 from small) |> fun h => (by omega : l.sum≤5))
    have cases : p=1 ∨ p=2 ∨ p=3 ∨ p=4 ∨ p=5 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl <;> simp [rest] <;> omega

theorem length_eq {present a s S} (r : Realizes present a s S) :
    s.parts.length = recipients (partition S) := by
  rw [parts_length s.parts r.noZero r.small]
  simp only [recipients,partition]
  rw [r.counts 1 (by decide),r.counts 2 (by decide),r.counts 3 (by decide),r.counts 4 (by decide),
      r.counts 5 (by decide)]

private theorem open_length {xs : List ℕ} (h : xs.Nodup) : xs.toFinset.card = xs.length := by
  rw [List.card_toFinset,List.Nodup.dedup h]

theorem cap_gap {N D : ℕ} (gap : N<threshold*(2*D-N)) :
    (threshold+1)*N<2*threshold*D := by
  have eq : threshold*(2*D-N) = threshold*(2*D)-threshold*N := Nat.mul_sub _ _ _
  rw [eq] at gap
  have same : 2*threshold*D=threshold*(2*D) := by ring
  rw [same, Nat.add_mul, one_mul]
  omega

theorem interval_ceiling {present a s S} (r : Realizes present a s S) :
    ceiling s = ElevenHorizon.horizon threshold (denominator s.parts.sum s.openPrimes.toFinset)
      (2^s.twos) (s.openPrimes.toFinset.card + recipients (partition S)) := by
  have balance : threshold*(2*s.denominator-2^s.twos)-2^s.twos =
      2*threshold*s.denominator-(threshold+1)*2^s.twos := by
    rw [Nat.mul_sub,Nat.add_mul,one_mul]
    have eq : 2*threshold*s.denominator=threshold*(2*s.denominator) := by ring
    omega
  rw [← r.den,open_length r.nodup,←length_eq r]
  simp only [ceiling,ElevenHorizon.horizon,balance]
  ac_rfl

private theorem shape_ok {present a s S p} (r : Realizes present a s S) (hp : p∈S)
    (limit : p+1<2^128) : validShape s.parts p=true := by
  have large : p+1<3^128 := limit.trans_le (Nat.pow_le_pow_left (by decide : 2≤3) _)
  have v := valuation_correct Nat.prime_three 128 (p+1) (by omega) large
  simp only [validShape,v]
  by_cases e : cost p=0
  · simp [cost] at e
    simp [e]
  · have n := count_pos hp
    have mem := List.count_pos_iff.mp (by rw [r.counts (cost p) (by omega)]; exact n)
    simp [show (p+1).factorization 3 ∈ s.parts from mem]

theorem choice_mem {present a s S p lo hi} (r : Realizes present a s S) (hp : p∈S)
    (raw : p∈Core243Event.candidates 128 s.parts.sum (lo-1) hi s.openPrimes)
    (limit : p+1<2^128) : p∈choices present s lo hi := by
  have excludedP : p∉excluded present := fun hx => Finset.disjoint_left.mp r.fixed (List.mem_toFinset.mpr hx) hp
  have composite : excludesComposite p=false := Bool.eq_false_iff.mpr fun bad =>
    excludesComposite_sound bad (r.state.future p hp).1
  have ef : (excluded present).contains p=false := by simpa using excludedP
  exact choices_complete (r.state.future p hp).1 (by
    simpa only [choicesReference,List.mem_insertionSort,List.mem_filter,Bool.and_eq_true,Bool.not_eq_true'] using
      (show p∈Core243Event.candidates 128 s.parts.sum (lo-1) hi s.openPrimes ∧
        ((excluded present).contains p=false ∧ validShape s.parts p=true) ∧ excludesComposite p=false from
        ⟨raw,⟨ef,shape_ok r hp limit⟩,composite⟩))

theorem next_live {present a s S} (r : Realizes present a s S) (ha : 262≤a)
    (_upper : 2^s.twos<2*s.denominator) (gap : 2^s.twos<threshold*(2*s.denominator-2^s.twos))
    (limit : ceiling s+1<2^128) :
    ∃p∈choices present s (floor s) (ceiling s), p∈S ∧ (∀q∈S,p≤q) ∧ p+1<2^128 := by
  have Hle : threshold≤2^a := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) ha
  obtain ⟨p,raw,hp,_,_,_,_,_,ordered⟩ := next_listed r.state (Nat.two_pow_pos _ : 0<threshold) Hle r.small
    (r.den ▸ cap_gap gap) r.lower r.fixed s.openPrimes r.nodup rfl
    (show floor s = _ by simp only [floor,r.den]) (interval_ceiling r) limit.le
  have high : p≤ceiling s := (of_decide_eq_true (List.mem_filter.mp raw).2).2
  have short : p+1<2^128 := by omega
  refine ⟨p,choice_mem r hp raw short,hp,?_,short⟩
  intro q hq
  by_cases e : q=p
  · omega
  · have := ordered q (mem_erase.mpr ⟨e,hq⟩)
    omega

end OMA.ElevenReplaySound

namespace OMA.ElevenReplaySound
open Finset ElevenCensusReplay ElevenPartitionBridge

/-- The only analytic pruning input to the recursive soundness theorem.
The cap ratio is cross-multiplied to allow a zero denominator. -/
def CapSound : Prop :=
  ∀ {present : Bool} {a : ℕ} {s : Node} {S : Finset ℕ} {first : ℕ} {rest : List ℕ},
    Realizes present a s S → 262≤a →
    2^s.twos<2*s.denominator → 2^s.twos<threshold*(2*s.denominator-2^s.twos) →
    ceiling s+1<2^128 → floor s≤ceiling s →
    choices present s (floor s) (ceiling s)=first::rest →
    let v := cap (first::rest) s first (ceiling s)
    (v.denominator:ℚ)*(∏p∈S,ElevenForest.AW p) ≤ v.numerator

private theorem erase_sum {present a s S p} (r : Realizes present a s S) (hp : p∈S) :
    (s.parts.erase (cost p)).sum = s.parts.sum-cost p := by
  by_cases z : cost p=0
  · simp [z,List.erase_of_not_mem r.noZero]
  · have mem := List.count_pos_iff.mp (by rw [r.counts (cost p) (by omega)]; exact count_pos hp)
    have h := (List.perm_cons_erase mem).sum_eq
    simp only [List.sum_cons] at h
    omega

theorem after_realizes {present a s S p} (r : Realizes present a s S) (hp : p∈S)
    (least : ∀q∈S,p≤q) (limit : p+1<2^128) :
    Realizes present a (after s p) (S.erase p) := by
  have v2 := valuation_correct Nat.prime_two 128 (p+1) (by omega) limit
  have v3 := valuation_correct Nat.prime_three 128 (p+1) (by omega)
    (limit.trans_le (Nat.pow_le_pow_left (by decide : 2≤3) _))
  obtain ⟨_,_,shape,_,denStep,step⟩ := advance r.state hp least
  have dEq : (p+1)/2^((p+1).factorization 2) = oddPart p :=
    Nat.div_eq_of_eq_mul_right (by positivity) shape
  let keep := fun q => (p+1)%q != 0
  have openSet :
      ((s.openPrimes.filter keep) ++ [p]).toFinset = insert p (s.openPrimes.toFinset \ used p) := by
    ext q
    simp only [List.mem_toFinset,List.mem_append,List.mem_filter,List.mem_singleton,
      mem_insert,mem_sdiff,keep,bne_iff_ne]
    by_cases hq : q∈s.openPrimes
    · obtain ⟨pr,q5⟩ := r.state.old q (List.mem_toFinset.mpr hq)
      have eq : q∈used p ↔ (p+1)%q=0 := by
        rw [used_iff]
        exact ⟨fun h => Nat.mod_eq_zero_of_dvd h.2.2.2,
          fun h => ⟨pr,by omega,by omega,Nat.dvd_of_mod_eq_zero h⟩⟩
      simp [hq,eq,or_comm]
    · simp [hq]
  have nextSum : ((after s p).parts).sum = s.parts.sum-cost p := by
    simpa only [after,v3] using erase_sum r hp
  have nextOpens : (after s p).openPrimes.toFinset = insert p (s.openPrimes.toFinset \ used p) := openSet
  have nextTwos : (after s p).twos = s.twos+(p+1).factorization 2 := by simp only [after,v2]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [nextTwos,nextSum,nextOpens] using step
  · rw [nextSum,nextOpens]
    simpa only [after,v2,dEq,r.den] using denStep
  · change (s.openPrimes.filter keep ++ [p]).Nodup
    rw [List.nodup_append_comm]
    simp only [List.singleton_append,List.nodup_cons,List.mem_filter,not_and]
    exact ⟨fun hx => (Finset.disjoint_left.mp r.state.disjoint (List.mem_toFinset.mpr hx) hp).elim,
      r.nodup.filter keep⟩
  · exact fun h => r.noZero (List.mem_of_mem_erase h)
  · intro j hj
    simp only [after,v3,List.count_erase,beq_iff_eq,r.counts j hj,erase_count hp]
  · rw [nextSum]
    exact (Nat.sub_le _ _).trans r.small
  · intro q hq
    change p+1≤q
    obtain ⟨ne,mem⟩ := mem_erase.mp hq
    have := least q mem
    omega
  · exact Finset.disjoint_left.mpr fun _ hf hs => Finset.disjoint_left.mp r.fixed hf (mem_of_mem_erase hs)
  · change 2≤p+1
    have := (r.state.future p hp).2
    omega

end OMA.ElevenReplaySound

namespace OMA.ElevenReplaySound
open Finset ElevenCensusReplay ElevenPartitionBridge

theorem weight_bounds {present a s S} (r : Realizes present a s S) (ha : 262≤a) :
    2*(s.denominator:ℚ)*threshold/((threshold:ℚ)+1) ≤
        (2^s.twos:ℕ)*(∏p∈S,ElevenForest.AW p) ∧
    (2^s.twos:ℕ)*(∏p∈S,ElevenForest.AW p) < 2*s.denominator := by
  have Hle : threshold≤2^a := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) ha
  have Dpos : 0<s.denominator := by
    rw [r.den]
    exact Nat.mul_pos (by positivity) (Finset.prod_pos (fun c hc => (r.state.old c hc).1.pos))
  have nexp : (2:ℕ)^(a+1)=2*2^a := by rw [pow_succ,Nat.mul_comm]
  have E : (2^a+1)*2^s.twos*(∏q∈S,(q+1))=2*2^a*s.denominator*(∏q∈S,q) := by
    simpa only [r.den,nexp] using r.state.balance
  have w := ElevenCensusState.from_integer_balance threshold (2^a) (2^s.twos) s.denominator S Hle Dpos
    (fun q hq => (r.state.future q hq).1.pos) E
  have same : ∏q∈S,ElevenCensusState.W q = ∏q∈S,ElevenForest.AW q := by
    apply Finset.prod_congr rfl
    intro q hq
    have qpos : (0:ℚ)<q := by exact_mod_cast (r.state.future q hq).1.pos
    unfold ElevenCensusState.W ElevenForest.AW
    field_simp
  simpa only [same] using w

theorem below_two {present a s S} (r : Realizes present a s S) (ha : 262≤a) :
    2^s.twos<2*s.denominator := by
  have weight : (1:ℚ)≤∏p∈S,ElevenForest.AW p := by
    apply Finset.one_le_prod
    intro p _
    unfold ElevenForest.AW
    exact le_add_of_nonneg_right (by positivity)
  have h := (le_mul_of_one_le_right (show (0:ℚ)≤((2^s.twos:ℕ):ℚ) by positivity) weight).trans_lt
    (weight_bounds r ha).2
  exact_mod_cast h

theorem no_cap_prune {present a s S first rest} (caps : CapSound) (r : Realizes present a s S)
    (ha : 262≤a) (upper : 2^s.twos<2*s.denominator)
    (gap : 2^s.twos<threshold*(2*s.denominator-2^s.twos))
    (limit : ceiling s+1<2^128) (interval : floor s≤ceiling s)
    (ps : choices present s (floor s) (ceiling s)=first::rest) :
    let v := cap (first::rest) s first (ceiling s)
    ¬2^s.twos*v.numerator*(threshold+1)<s.denominator*v.denominator*(2*threshold) := by
  let v := cap (first::rest) s first (ceiling s)
  let W : ℚ := ∏p∈S,ElevenForest.AW p
  let N : ℚ := ((2^s.twos:ℕ):ℚ)
  have capQ : (v.denominator:ℚ)*W≤v.numerator := caps r ha upper gap limit interval ps
  have low := (div_le_iff₀ (by positivity : 0<(threshold:ℚ)+1)).mp (weight_bounds r ha).1
  have lowQ : 2*(s.denominator:ℚ)*threshold≤ N*W*((threshold:ℚ)+1) := low
  have N0 : 0≤N*((threshold:ℚ)+1) := by dsimp [N]; positivity
  have rat : (s.denominator:ℚ)*v.denominator*(2*threshold) ≤ N*v.numerator*((threshold:ℚ)+1) := calc
    _ = (v.denominator:ℚ)*(2*s.denominator*threshold) := by ring
    _ ≤ (v.denominator:ℚ)*(N*W*((threshold:ℚ)+1)) :=
      mul_le_mul_of_nonneg_left lowQ (Nat.cast_nonneg _)
    _ = (N*((threshold:ℚ)+1))*((v.denominator:ℚ)*W) := by ring
    _ ≤ (N*((threshold:ℚ)+1))*v.numerator := mul_le_mul_of_nonneg_left capQ N0
    _ = _ := by ring
  apply not_lt_of_ge
  dsimp only [N] at rat
  exact_mod_cast rat

theorem choice_bounds {present s lo hi p} (h : p∈choices present s lo hi) :
    lo≤p ∧ p≤hi := by
  have limits := choices_range h
  omega

/-- A successful finite traversal rules out every genuine integral state.
The remaining-weight estimate is its only mathematical parameter. -/
theorem run_sound (caps : CapSound) {present : Bool} {a : ℕ} (ha : 262≤a) (fuel : ℕ)
    (s : Node) (S : Finset ℕ) (yes : run present fuel s=true) : ¬Realizes present a s S := by
  induction fuel generalizing s S with
  | zero => simp [run] at yes
  | succ fuel ih =>
    intro r
    have upper := below_two r ha
    have d : ¬2*s.denominator≤2^s.twos := by omega
    simp only [run,d,if_false] at yes
    by_cases noGap : threshold*(2*s.denominator-2^s.twos)≤2^s.twos
    · simp [noGap] at yes
    rw [if_neg noGap] at yes
    by_cases tooLarge : 2^128≤ceiling s+1
    · rw [if_pos tooLarge] at yes
      contradiction
    rw [if_neg tooLarge] at yes
    have gap := Nat.lt_of_not_ge noGap
    have limit := Nat.lt_of_not_ge tooLarge
    obtain ⟨p,pc,hp,least,short⟩ := next_live r ha upper gap limit
    obtain ⟨le,hi⟩ := choice_bounds pc
    have interval := le.trans hi
    rw [if_neg (not_lt_of_ge interval)] at yes
    cases ps : choices present s (floor s) (ceiling s) with
    | nil => simp [ps] at pc
    | cons first rest =>
      have np := no_cap_prune caps r ha upper gap limit interval ps
      rw [ps] at yes
      simp only [np,if_false] at yes
      have all : (first::rest).all (fun q => run present fuel (after s q))=true := yes
      have child := (List.all_eq_true.mp all) p (ps ▸ pc)
      exact ih (after s p) (S.erase p) child (after_realizes r hp least short)

end OMA.ElevenReplaySound

/- The numerical pruning premise of the recursive exponent-eleven replay. -/
namespace OMA.ElevenReplayCap
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay ElevenReplaySound

theorem actual_cap_sound : CapSound := by
  intro present a s S first rest r ha _ gap limit _ head
  have Hle : threshold≤2^a := by
    unfold threshold
    exact Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) ha
  obtain ⟨p,hp,least,lower,upper⟩ :=
    least_in_window r.state (by unfold threshold; exact pow_pos (by decide) _ : 0<threshold) Hle r.small
      (r.den ▸ cap_gap gap)
  have lowerAll (q : ℕ) (hq : q∈S) : floor s≤q := by
    unfold floor
    rw [r.den]
    exact max_le (r.lower _ hq) ((Nat.succ_le_of_lt lower).trans (least _ hq))
  have within : ∃p∈S,p≤ceiling s := ⟨p,hp,by simpa only [interval_ceiling r] using upper⟩
  apply choices_cap_cross r.state r.nodup (r.first_two.trans (le_max_left _ _)) lowerAll limit within
    (bounded_cost (r.state.total.le.trans r.small)) (fun j hj => r.counts j (mem_Icc.mp hj).1)
    (fun q hq raw short => choice_mem r hq raw short) head


theorem closed_of_replay {present : Bool} {a : ℕ} (ha : 262≤a) (fuel : ℕ)
    (s : Node) (S : Finset ℕ) (yes : run present fuel s=true) : ¬Realizes present a s S :=
  run_sound actual_cap_sound ha fuel s S yes

end OMA.ElevenReplayCap

/- Put the normalized exponent-eleven balance into the exact replay start node. -/
namespace OMA.ElevenReplaySound
open Finset ElevenCensusReplay ElevenPartitionBridge

/-- The part list uses the descending order of the published census job names. -/
def encode (v : Pattern) : List ℕ :=
  List.replicate v.fives 5 ++ List.replicate v.fours 4 ++ List.replicate v.threes 3 ++
  List.replicate v.twos 2 ++ List.replicate v.ones 1

def jobs (present : Bool) := (if present then presentPatterns else absentPatterns).map encode

theorem job_names :
    jobs true = [[5],[4,1],[3,2],[3,1,1],[2,2,1],[2,1,1,1],[1,1,1,1,1]] ∧
    jobs false = [[4],[3,1],[2,2],[2,1,1],[1,1,1,1]] := by decide

private theorem encode_sum (p : Pattern) : (encode p).sum=value p := by
  simp [encode,value,List.sum_replicate]
  omega

private theorem encode_positive (p : Pattern) : 0∉encode p := by simp [encode]

private theorem encode_counts {S : Finset ℕ} (small : ∑p∈S,cost p ≤ 5) (j : ℕ) (hj : 0<j) :
    (encode (partition S)).count j = count S j := by
  by_cases bound : j≤5
  · interval_cases j <;> simp_all [encode,partition,List.count_replicate]
  · have ne (k : ℕ) (hk : k≤5) : k≠j := by omega
    have zero : count S j=0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨mem,eq⟩ := Finset.mem_filter.mp hp
      exact ne (cost p) (bounded_cost small p mem) eq
    simp [encode,List.count_replicate,ne 1 (by decide),ne 2 (by decide),ne 3 (by decide),
      ne 4 (by decide),ne 5 (by decide),zero]

private theorem initialNode {present : Bool} {a z b : ℕ} {opens : List ℕ} {D : ℕ} {S : Finset ℕ}
    (r : State a z b opens.toFinset S) (den : denominator b opens.toFinset = D)
    (nd : opens.Nodup) (small : b≤5) (exc : Disjoint (excluded present).toFinset S) :
    Realizes present a ⟨opens,encode (partition S),D,z,4⟩ S := by
  have costSmall := r.total.le.trans small
  have sum : (encode (partition S)).sum=b :=
    (encode_sum _).trans ((partition_value _ (bounded_cost costSmall)).trans r.total)
  refine ⟨?_,?_,nd,encode_positive _,encode_counts costSmall,?_,?_,exc,(show (2:ℕ)≤4 by decide)⟩
  · simpa only [sum] using r
  · simpa only [sum] using den.symm
  · simpa only [sum] using small
  · intro p hp
    exact (by decide : 4≤5).trans (r.future p hp).2

theorem present_start {a : ℕ} {T : Finset ℕ} (h : InitialPrime T)
    (bal : ElevenPartitionStart.balance a T) (no257 : ∀p∈T,¬257∣p+1)
    (budget : ∑p∈T,cost p=5) (h37 : 37∈T) :
    let parts := encode (partition (T.erase 37))
    parts∈jobs true ∧ Realizes true a (start true parts) (T.erase 37) := by
  obtain ⟨s,mem⟩ := present_state h bal no257 budget h37
  refine ⟨List.mem_map_of_mem (f:=encode) mem,?_⟩
  have setEq : ([37]:List ℕ).toFinset=({37}:Finset ℕ) := by decide
  apply initialNode (opens:=[37]) (b:=5)
  · simpa only [setEq] using s
  · decide
  · decide
  · decide
  · simpa only [show (excluded true).toFinset=fixedPresent by decide] using present_exclusions h

theorem absent_start {a : ℕ} {T : Finset ℕ} (h : InitialPrime T)
    (bal : ElevenPartitionStart.balance a T) (no257 : ∀p∈T,¬257∣p+1)
    (budget : ∑p∈T,cost p=5) (no37 : 37∉T) (h23 : 23∈T) (h31 : 31∈T) :
    let S := (T.erase 23).erase 31
    let parts := encode (partition S)
    parts∈jobs false ∧ Realizes false a (start false parts) S := by
  obtain ⟨s,mem⟩ := absent_state h bal no257 budget h23 h31
  refine ⟨List.mem_map_of_mem (f:=encode) mem,?_⟩
  have setEq : ([19,23,31]:List ℕ).toFinset=({19,23,31}:Finset ℕ) := by decide
  apply initialNode (opens:=[19,23,31]) (b:=4)
  · simpa only [setEq] using s
  · decide
  · decide
  · decide
  · simpa only [show (excluded false).toFinset=fixedAbsent by decide] using absent_exclusions h no37

end OMA.ElevenReplaySound

namespace OMA.ElevenReplaySound
open Finset ElevenCensusReplay ElevenPartitionBridge

/-- A checked root replay excludes precisely its input partition under the
original normalized balance. Both branches use the proved analytic cap. -/
theorem present_job_excluded {a : ℕ} {T : Finset ℕ} (ha : 262≤a) (h : InitialPrime T)
    (bal : ElevenPartitionStart.balance a T) (no257 : ∀p∈T,¬257∣p+1)
    (budget : ∑p∈T,cost p=5) (h37 : 37∈T) {parts : List ℕ} {fuel : ℕ}
    (data : encode (partition (T.erase 37))=parts) (yes : run true fuel (start true parts)=true) :
    False := by
  obtain ⟨_,r⟩ := present_start h bal no257 budget h37
  rw [data] at r
  exact ElevenReplayCap.closed_of_replay ha fuel _ _ yes r

theorem absent_job_excluded {a : ℕ} {T : Finset ℕ} (ha : 262≤a) (h : InitialPrime T)
    (bal : ElevenPartitionStart.balance a T) (no257 : ∀p∈T,¬257∣p+1)
    (budget : ∑p∈T,cost p=5) (no37 : 37∉T) (h23 : 23∈T) (h31 : 31∈T)
    {parts : List ℕ} {fuel : ℕ} (data : encode (partition ((T.erase 23).erase 31))=parts)
    (yes : run false fuel (start false parts)=true) : False := by
  obtain ⟨_,r⟩ := absent_start h bal no257 budget no37 h23 h31
  rw [data] at r
  exact ElevenReplayCap.closed_of_replay ha fuel _ _ yes r

/-- All twelve successful root jobs imply the desired exponent-eleven
exclusion. The computation premise requires a Lean proof for each job. -/
theorem normalized_exclusion
    (complete : ∀ present : Bool, ∀ parts ∈ jobs present, ∃fuel,run present fuel (start present parts)=true)
    {a : ℕ} {T : Finset ℕ} (ha : 262≤a) (h : InitialPrime T)
    (bal : ElevenPartitionStart.balance a T) (no257 : ∀p∈T,¬257∣p+1)
    (budget : ∑p∈T,cost p=5) (without37 : 37∉T → 23∈T ∧ 31∈T) : False := by
  by_cases h37 : 37∈T
  · obtain ⟨mem,r⟩ := present_start h bal no257 budget h37
    obtain ⟨f,y⟩ := complete true _ mem
    exact ElevenReplayCap.closed_of_replay ha f _ _ y r
  · obtain ⟨h23,h31⟩ := without37 h37
    obtain ⟨mem,r⟩ := absent_start h bal no257 budget h37 h23 h31
    obtain ⟨f,y⟩ := complete false _ mem
    exact ElevenReplayCap.closed_of_replay ha f _ _ y r

end OMA.ElevenReplaySound



/- Reuse the proven remaining-weight cap on progressively shorter candidate
lists. A larger supplier horizon sharpens this cap while the next prime still
obeys the original smaller horizon. -/
/- Independent kernel-checked checkpoints for the extended-horizon pair search. -/
/- Each minimal future prime is charged to one ordinary open child. When every
ordinary prime is at least 23 and the ternary budget is spent, only the five
dyadic multipliers below 23 can lead to another future prime. The exact
integer effective floor applies the Graham path bound used in PR #42675 to this restricted
set of multipliers. The full forest decomposition uses the earlier path
inequality and ordinary-prime uniqueness from the accepted reductions. -/
namespace OMA.ElevenRapid
open Finset ElevenCensusReplay ElevenPartitionBridge ElevenReplaySound ElevenForest
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

def factors : List Nat := [1,2,4,8,16]
def parentReject (p : Nat) := (excluded true).contains p || excludesComposite p
def multFloor (p : Nat) : Nat :=
  ((factors.filter (fun k=> !parentReject (2*k*p-1))).foldr min 23)
def shifted (p t : Nat) := 1 + 2*(t*p-1)/(t+1)
def enabled (s : Node) : Bool := s.parts.isEmpty && 23  ≤  s.first && s.openPrimes.all (fun p=>23  ≤  p)
def effect (s : Node) (p : Nat) : Nat := if enabled s then shifted p (multFloor p) else p

private theorem factors_ok : ∀ k : Fin 23, k.val=0 ∨ k.val∈factors ∨
    ∃c : Fin 23, 3  ≤  c.val ∧ c.val.Prime ∧ c.val ∣ k.val := by decide

private theorem default_lo (xs : List Nat) (pos : ∀x∈xs,1 ≤ x) : 1 ≤ xs.foldr min 23 := by
  induction xs with
  | nil => decide
  | cons x xs ih => exact le_min (pos _ (by simp)) (ih (fun y h=>pos _ (by simp [h])))
private theorem default_hi (xs : List Nat) : xs.foldr min 23  ≤  23 := by
  induction xs with
  | nil => decide
  | cons x xs ih => exact (min_le_right _ _).trans ih
private theorem item_hi (xs : List Nat) {k} (hk : k∈xs) : xs.foldr min 23  ≤  k := by
  induction xs with
  | nil => simp at hk
  | cons x xs ih =>
    rcases List.mem_cons.mp hk with rfl|h
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih h)
theorem multi_pos (p : Nat) : 1 ≤ multFloor p := by
  apply default_lo
  intro x hx
  have h := (List.mem_filter.mp hx).1
  simp [factors] at h
  omega
private theorem mult_max (p : Nat) : multFloor p ≤ 23 := default_hi _
private theorem first_le {p k : Nat} (mem : k∈factors) (h : parentReject (2*k*p-1)=false) :
    multFloor p  ≤  k := item_hi _ (List.mem_filter.mpr ⟨mem, by simp [h]⟩)

private theorem parent_possible {a s S p} (r : Realizes true a s S) (hp : p∈S) :
    parentReject p=false := by
  apply Bool.eq_false_iff.mpr
  intro h
  rcases Bool.or_eq_true_iff.mp h with fixed|bad
  · exact Finset.disjoint_left.mp r.fixed (List.mem_toFinset.mpr (List.contains_iff_mem.mp fixed)) hp
  · exact excludesComposite_sound bad (r.state.future _ hp).1

theorem edge_mult {a s S r p} (st : Realizes true a s S) (en : enabled s=true)
    (hr : r∈S) (hp : p∈S) (dv : r∣p+1) : 2*multFloor r*r  ≤  p+1 := by
  simp only [enabled,Bool.and_eq_true,List.isEmpty_iff,decide_eq_true_eq,List.all_eq_true] at en
  obtain ⟨⟨zero,lower⟩,old⟩ := en
  obtain ⟨rpr,r5⟩ := st.state.future _ hr
  obtain ⟨ppr,p5⟩ := st.state.future _ hp
  have odd := Nat.odd_iff.mp (ppr.odd_of_ne_two (by omega))
  have even : 2∣p+1 := Nat.dvd_of_mod_eq_zero (by omega)
  have co := (Nat.coprime_primes Nat.prime_two rpr).mpr (by omega)
  obtain ⟨k,form⟩ := co.mul_dvd_of_dvd_of_dvd even dv
  have kpos : 0  <  k := by by_contra! no; simp [Nat.eq_zero_of_le_zero no] at form
  have mult : multFloor r  ≤  k := by
    by_cases kbig : 23  ≤  k
    · exact (mult_max r).trans kbig
    rcases factors_ok ⟨k,by omega⟩ with zer|good|⟨c,lc,prime,dc⟩
    · exact False.elim (kpos.ne' zer)
    · apply first_le good
      have e : 2*k*r-1=p := by rw [mul_right_comm,←form]; omega
      rw [e]
      exact parent_possible st hp
    · have dp : c.val∣p+1 := form ▸ dvd_trans dc (dvd_mul_left k (2*r))
      have small := c.isLt
      by_cases c3 : c.val=3
      · rw [c3] at dp
        have costpos := Nat.prime_three.factorization_pos_of_dvd (by omega : p+1≠0) dp
        have limit := (Finset.single_le_sum (f:=cost) (fun _ _=>Nat.zero_le _) hp).trans st.state.total.le
        simp [zero,cost] at limit
        omega
      · have live := (graph st.state).1 p hp _ prime (by omega) c3 dp
        rcases Finset.mem_union.mp live with ho|hs
        · have h := old c.val (List.mem_toFinset.mp ho); omega
        · have h := st.lower _ hs; omega
  rw [form,mul_right_comm 2 r k]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 mult)

theorem shifted_ge {p t : Nat} (hp : 2 ≤ p) (ht : 1 ≤ t) : p  ≤  shifted p t := by
  have h : (p-1)*(t+1)  ≤  2*(t*p-1) := by
    have zp : 0  <  t*p := Nat.mul_pos (by omega) (by omega)
    have e1 : p-1+1=p := by omega
    have e2 : t*p-1+1=t*p := by omega
    have h := Nat.mul_le_mul_left (p+1) ht
    nlinarith only [e1,e2,h]
  have hl := (Nat.le_div_iff_mul_le (by omega : 0 < t+1)).2 h
  unfold shifted
  omega

theorem effect_ge (s : Node) {p : Nat} (hp : 2 ≤ p) : p  ≤  effect s p := by
  unfold effect
  split
  · exact shifted_ge hp (multi_pos _)
  · exact le_rfl

theorem shifted_cap {p t : Nat} (hp : 2 ≤ p) (ht : 1 ≤ t) :
    AW p * BW (2*t*p-1)  ≤  BW (shifted p t) := by
  let E := shifted p t
  have e2 : 2 ≤ E := hp.trans (shifted_ge hp ht)
  have tp : 2 ≤ t*p := (Nat.mul_le_mul_right p ht) |> fun h=> by simpa using hp.trans (by simpa using h)
  have hn : (E-1)*(t+1)  ≤  2*(t*p-1) := by
    simpa only [E,shifted,Nat.add_sub_cancel_left] using Nat.div_mul_le_self (2*(t*p-1)) (t+1)
  have hq : ((E:ℚ)-1)*(t+1)  ≤  2*((t:ℚ)*p-1) := by
    have h : (((E-1)*(t+1):ℕ):ℚ)  ≤  ((2*(t*p-1):ℕ):ℚ) := by exact_mod_cast hn
    push_cast [Nat.cast_sub (show 1  ≤  E by omega),Nat.cast_sub (show 1  ≤  t*p by omega)] at h
    exact h
  have pp : (0:ℚ) < p := by exact_mod_cast (show 0 < p by omega)
  have tq : (1:ℚ) < (t:ℚ)*p := by exact_mod_cast (show 1 < t*p by omega)
  have eq : (1:ℚ) < E := by exact_mod_cast (show 1 < E by omega)
  have height : 1 ≤ 2*t*p := by nlinarith
  change AW p * BW (2*t*p-1)  ≤  BW E
  unfold AW BW
  push_cast [Nat.cast_sub height]
  have rewrite : (1+1/(p:ℚ))*(((2*(t:ℚ)*p-1)+1)/((2*t*p-1)-1)) =
      1+((t:ℚ)+1)/((t:ℚ)*p-1) := by
    have nz : 2*(t:ℚ)*p-1-1≠0 := by linarith
    have h1 : 1+1/(p:ℚ)=((p:ℚ)+1)/p := by field_simp [ne_of_gt pp]
    have h2 : 1+((t:ℚ)+1)/((t:ℚ)*p-1) =
        (((t:ℚ)*p-1)+(t+1))/((t:ℚ)*p-1) := by
      conv_rhs => rw [add_div,div_self (sub_ne_zero.mpr (ne_of_gt tq))]
    rw [h1,h2,div_mul_div_comm]
    apply (div_eq_div_iff (mul_ne_zero (ne_of_gt pp) nz) (sub_ne_zero.mpr (ne_of_gt tq))).mpr
    ring
  rw [rewrite]
  have rhs : ((E:ℚ)+1)/((E:ℚ)-1)=1+2/((E:ℚ)-1) := by field_simp [sub_ne_zero.mpr (ne_of_gt eq)]; ring
  rw [rhs,add_le_add_iff_left]
  exact (div_le_div_iff₀ (by linarith) (by linarith)).mpr (by linarith)

end OMA.ElevenRapid

namespace ElevenMinimalRoots
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

def roots (T : Finset ℕ) := T.filter (fun p => ∀ c ∈ T, ¬ c ∣ p+1)
def sockets (O : Finset ℕ) (p : ℕ) := O.filter (fun c => c ∣ p+1)
def W (p : ℕ) : ℚ := 1+1/(p:ℚ)
def B (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)

/-- Use a child in T whenever possible. Every starting vertex then has all its
ordinary children in the already open set, independent of the first-prime cutoff. -/
theorem path_roots (T : Finset ℕ) (β : ℕ → ℚ)
    (hp : ∀ r ∈ T, r.Prime ∧ 5≤r)
    (uniq : ∀ r ∈ T, ∀ p ∈ T, ∀ q ∈ T, r∣p+1 → r∣q+1 → p=q)
    (solo : ∀ p ∈ T, W p ≤ β p)
    (step : ∀ r ∈ T, ∀ p ∈ T, r∣p+1 → W r * β p ≤ β r) :
    (∏ p ∈ T, W p) ≤ ∏ p ∈ roots T, β p := by
  classical
  let g : ℕ → ℕ := fun p =>
    if h : ∃ c ∈ T, c∣p+1 then h.choose else 1
  have one : 1 ∉ T := fun h => by have := (hp _ h).2; omega
  have ga (p : ℕ) (hg : g p ∈ T) : g p ∣ p+1 := by
    by_cases h : ∃ c ∈ T, c∣p+1
    · simpa [g,h] using h.choose_spec.2
    · exact (one (by simpa [g,h] using hg)).elim
  have hf : T.filter (fun q => g q ∉ T) = roots T := by
    ext p
    simp only [roots,Finset.mem_filter]
    refine and_congr_right fun _ => ?_
    by_cases h : ∃ c ∈ T, c∣p+1
    · have hg : g p ∈ T := by simpa [g,h] using h.choose_spec.1
      obtain ⟨c,hc,hd⟩ := h
      exact ⟨fun h => (h hg).elim, fun h => (h c hc hd).elim⟩
    · have hg : g p ∉ T := by simpa [g,h] using one
      exact ⟨fun _ c hc hd => h ⟨c,hc,hd⟩,fun _ => hg⟩
  rw [← hf]
  apply path_bound g β T.card T rfl
  · intro p h; have := (hp _ h).2; omega
  · intro p h hg
    have le := two_mul_le (hp _ hg).1 (by have := (hp _ hg).2; omega)
      (hp _ h).1 (by have := (hp _ h).2; omega) (ga p hg)
    have := (hp _ hg).2
    omega
  · intro p hp' q hq hg he
    exact uniq _ hg p hp' q hq (ga p hg) (by rw [he]; exact ga q (he ▸ hg))
  · exact solo
  · intro p h hg; exact step _ hg _ h (ga p hg)

end ElevenMinimalRoots

namespace OMA.ElevenRapid
open Finset ElevenCensusReplay ElevenPartitionBridge ElevenReplaySound ElevenForest
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

private theorem apos (p : Nat) : 0 < AW p := by unfold AW; positivity
private theorem bpos {n : Nat} (h : 2 ≤ n) : 0 < BW n :=
  (apos n).trans_le (one_add_le_B h)
private theorem bone {n : Nat} (hn : 2 ≤ n) : 1  ≤  BW n :=
  (le_add_of_nonneg_right (by positivity : 0  ≤  1/(n:ℚ))).trans (one_add_le_B hn)

theorem path_effect {a s S} (r : Realizes true a s S) :
    (∏p∈S,AW p)  ≤  ∏p∈ElevenMinimalRoots.roots S,BW (effect s p) := by
  apply ElevenMinimalRoots.path_roots S (fun p=>BW (effect s p)) r.state.future
  · intro x hx p hp q hq vp vq
    obtain ⟨pr,ge⟩ := r.state.future _ hx
    exact (graph r.state).2.1 p hp q hq x pr (by omega) (by omega) vp vq
  · intro p hp
    have p5 := (r.state.future _ hp).2
    by_cases en : enabled s=true
    · have mp := multi_pos p
      have step := shifted_cap (p:=p) (by omega) mp
      have h : 2  ≤  2*multFloor p*p-1 := by rw [Nat.mul_assoc]; have h:=Nat.mul_le_mul_right p mp; omega
      change AW p  ≤  _
      rw [effect,if_pos en]
      exact (le_mul_of_one_le_right (apos _).le (bone h)).trans step
    · simpa [effect,en,ElevenMinimalRoots.W,AW,BW] using (one_add_le_B (p:=p) (by omega))
  · intro x hx p hp dvd
    obtain ⟨xp,x5⟩ := r.state.future _ hx
    obtain ⟨pp,p5⟩ := r.state.future _ hp
    have ordinary := two_mul_le xp (by omega) pp (by omega) dvd
    have height := effect_ge s (p:=p) (by omega)
    have small := B_anti (a:=p) (by omega : 2 ≤ p) height
    change AW x * BW (effect s p)  ≤  BW (effect s x)
    apply (mul_le_mul_of_nonneg_left small (apos _).le).trans
    by_cases en : enabled s=true
    · have m := edge_mult r en hx hp dvd
      have t := multi_pos x
      have h : 2  ≤  2*multFloor x*x-1 := by rw [Nat.mul_assoc]; have h:=Nat.mul_le_mul_right x t; omega
      have hB := B_anti h (show 2*multFloor x*x-1 ≤ p by omega)
      rw [effect,if_pos en]
      exact (mul_le_mul_of_nonneg_left hB (apos _).le).trans (shifted_cap (by omega) t)
    · rw [effect,if_neg en]
      apply B_step (by omega) ordinary

theorem root_old {a s S} (st : Realizes true a s S) {p} (hp : p∈ElevenMinimalRoots.roots S) :
    used p ⊆ s.openPrimes.toFinset := by
  obtain ⟨mem,leaf⟩ := mem_filter.mp hp
  intro c hc
  obtain ⟨pr,c2,c3,dv⟩ := used_iff.mp hc
  exact (mem_union.mp ((graph st.state).1 p mem _ pr c2 c3 dv)).resolve_right fun hh => leaf _ hh dv

set_option maxHeartbeats 1000000 in
theorem owned_forest {a s S} (st : Realizes true a s S) (F : Nat→Nat) (smooth mers : ℚ)
    (hf : ∀r∈s.openPrimes.toFinset, 2 ≤ F r)
    (charge : ∀p∈ElevenMinimalRoots.roots S,(used p).Nonempty →
      ∃r∈used p,F r ≤ effect s p)
    (hsmooth : ∀R⊆S,(∀p∈R,3∣p+1 ∧ ∃k j:Nat,p+1=2^k*3^j)→(∏p∈R,BW p) ≤ smooth)
    (hmers : ∀R⊆S,(∀p∈R,∃k:Nat,p+1=2^k)→(∏p∈R,BW p) ≤ mers) :
    (∏p∈S,AW p)  ≤  (∏r∈s.openPrimes.toFinset,BW (F r))*(smooth*mers) := by
  classical
  let roots:=ElevenMinimalRoots.roots S
  let A:=roots.filter (fun p=>(used p).Nonempty)
  let E:=roots.filter (fun p=>¬(used p).Nonempty)
  let E3:=E.filter (fun p=>3∣p+1)
  let EM:=E.filter (fun p=>¬3∣p+1)
  let wt:=fun p=>BW (effect s p)
  have rootmem : ∀p∈roots,p∈S := fun p h=>(Finset.mem_filter.mp h).1
  have eb : ∀p∈E,used p=∅ := fun p h=>Finset.not_nonempty_iff_eq_empty.mp (Finset.mem_filter.mp h).2
  have esub : E⊆S := fun p h=>rootmem _ (Finset.mem_filter.mp h).1
  have e3sub : E3⊆S := fun p h=>esub (Finset.mem_filter.mp h).1
  have emsub : EM⊆S := fun p h=>esub (Finset.mem_filter.mp h).1
  have eform : ∀p∈E,p+1=2^(p+1).factorization 2*3^(cost p) := by
    intro p hp
    simpa [eb p hp] using candidate_shape ((graph st.state).2.2 p (esub hp))
  have bound3 := hsmooth E3 e3sub (by
    intro p hp
    exact ⟨(mem_filter.mp hp).2,_,_,eform p (mem_filter.mp hp).1⟩)
  have boundM := hmers EM emsub (by
    intro p hp
    obtain ⟨he,n⟩:=mem_filter.mp hp
    use (p+1).factorization 2
    have zero : cost p=0 := Nat.factorization_eq_zero_of_not_dvd n
    simpa [zero] using eform p he)
  have effnonneg {p} (h : p∈S) : 0  ≤  wt p := by
    have p5:=(st.state.future _ h).2
    apply (bpos _).le
    exact (show 2 ≤ p by omega).trans (effect_ge s (by omega))
  have effle {p} (h : p∈S) : wt p ≤ BW p := by
    have p5:=(st.state.future _ h).2
    exact B_anti (by omega : 2 ≤ p) (effect_ge s (by omega))
  have e_bound : (∏p∈E,wt p)  ≤  smooth*mers := by
    have decomp := (Finset.prod_filter_mul_prod_filter_not E (fun p=>3∣p+1) wt).symm
    change (∏p∈E,wt p)=(∏p∈E3,wt p)*(∏p∈EM,wt p) at decomp
    rw [decomp]
    have le3 := (Finset.prod_le_prod (fun p hp=>effnonneg (e3sub hp)) (fun p hp=>effle (e3sub hp))).trans bound3
    have leM := (Finset.prod_le_prod (fun p hp=>effnonneg (emsub hp)) (fun p hp=>effle (emsub hp))).trans boundM
    exact mul_le_mul le3 leM (Finset.prod_nonneg fun p hp=>effnonneg (emsub hp))
      ((Finset.prod_nonneg fun p hp=>effnonneg (e3sub hp)).trans le3)
  have assign : ∀p∈A,∃r∈used p,F r ≤ effect s p := fun p h=>
    charge p (mem_filter.mp h).1 (mem_filter.mp h).2
  let g:=fun p=>if h:p∈A then (assign p h).choose else 0
  have info (p) (hp : p∈A) : g p∈used p ∧ F (g p) ≤ effect s p := by
    simpa [g,hp] using (assign p hp).choose_spec
  have gold (p) (hp : p∈A) : g p∈s.openPrimes.toFinset :=
    root_old st (mem_filter.mp hp).1 (info p hp).1
  have inj : Set.InjOn g (A:Set Nat) := by
    intro p hp q hq same
    obtain ⟨pr,nt,nh,dv⟩ := used_iff.mp (info p hp).1
    have eq2 := (used_iff.mp (info q hq).1).2.2.2
    exact (graph st.state).2.1 p (rootmem _ (mem_filter.mp hp).1) q (rootmem _ (mem_filter.mp hq).1)
      _ pr nt nh dv (same ▸ eq2)
  have hA : (∏p∈A,wt p) ≤ ∏r∈s.openPrimes.toFinset,BW (F r) := by
    calc _  ≤  ∏p∈A,BW (F (g p)) := Finset.prod_le_prod (fun p hp=>effnonneg (rootmem _ (mem_filter.mp hp).1))
           (fun p hp=>B_anti (hf _ (gold p hp)) (info p hp).2)
         _ = ∏r∈A.image g,BW (F r) := (Finset.prod_image (f:=fun r=>BW (F r)) (s:=A) (g:=g) inj).symm
         _  ≤  _ := by
           apply Finset.prod_le_prod_of_subset_of_one_le
           · intro z hz
             obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
             exact gold p hp
           · intro z hz
             obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
             exact (bpos (hf _ (gold _ hp))).le
           · exact fun z hz _=>bone (hf _ hz)
  have first := path_effect st
  change (∏p∈S, AW p)  ≤  ∏p∈roots,wt p at first
  apply first.trans
  rw [←Finset.prod_filter_mul_prod_filter_not roots (fun p=>(used p).Nonempty) wt]
  exact mul_le_mul hA e_bound (Finset.prod_nonneg (fun p hp=>effnonneg (esub hp)))
    (Finset.prod_nonneg (fun p hp=>(bpos (hf _ hp)).le))

end OMA.ElevenRapid

namespace OMA.ElevenRapid
open ElevenCensusReplay

abbrev Prices := List (Nat×Nat)

def spent (s : Node) (p : Nat) := s.openPrimes.filter (fun r => (p+1)%r==0)

def lowerAt (xs : Prices) (r n : Nat) :=
  xs.map (fun (q,L)=>if r==q then (q,min L n) else (q,L))

def bestSlot (D : List Nat) (xs : Prices) : Option (Nat×Nat) :=
  xs.foldl (fun best x => if D.contains x.1 then
    match best with
    | none => some x
    | some y => if x.2 < y.2 then some x else best
    else best) none

def prices (s : Node) (ps : List Nat) (C : Nat) : Prices :=
  let rs:=ps.map (fun p=>(spent s p,effect s p))
  let base:=s.openPrimes.map (fun r=>(r,C+1))
  let unary:=rs.foldl (fun acc x=>match x.1 with
    | [r]=>lowerAt acc r x.2 | _=>acc) base
  rs.foldl (fun acc x=>match x.1 with
    | _::_::_ => match bestSlot x.1 acc with
                  | some (r,_)=>lowerAt acc r x.2
                  | none=>acc
    | _=>acc) unary

def coverage (s : Node) (ps : List Nat) (C : Nat) (P : Prices) : Bool :=
  P.map Prod.fst==s.openPrimes && P.all (fun (_,L)=>2 ≤ L && L ≤ C+1) &&
  ps.all (fun p=> (spent s p).isEmpty ||
    P.any (fun (r,L)=>(p+1)%r==0 && L ≤ effect s p))

def upper (s : Node) (ps : List Nat) (first C : Nat) (P : Prices) : Ratio :=
  let start:=P.foldl (fun v x=>includePath v x.2) (mersenneTail first)
  [1,2,3,4,5].foldl (smoothCap ps s C) start

def cut (s : Node) (x C : Nat) (xs : List Nat) : Bool :=
  let ps:=x::xs
  let P:=prices s ps C
  let v:=upper s ps x C P
  2^s.twos*v.numerator*(threshold+1) < s.denominator*v.denominator*(2*threshold) &&
    coverage s ps C P

def keep (s : Node) (hi C : Nat) : List Nat→List Nat
  | []=>[]
  | x::xs=>if hi < x || cut s x C xs then [] else x::keep s hi C xs

def run (scale : Nat) : Nat→Node→Bool
  | 0,_=>false
  | k+1,s=>
    let N:=2^s.twos
    let hi:=ceiling s
    let C:=max hi (scale*hi)
    if 2*s.denominator ≤ N then true else
    if threshold*(2*s.denominator-N) ≤ N || 2^128 ≤ C+1 then false else
    (keep s hi C (ElevenCensusReplay.choices true s (floor s) C)).all (fun p=>run scale k (after s p))

end OMA.ElevenRapid

namespace OMA.ElevenReplayCap
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay ElevenRapid
theorem rapid_upper_value {a s S x xs C} (r : ElevenReplaySound.Realizes true a s S)
    (cat : Cata s.openPrimes.toFinset S ((x::xs).map (tag s)) C)
    (P : Prices) (F : Nat→Nat) (hP : P.map Prod.fst=s.openPrimes)
    (hF : ∀w∈P,F w.1=w.2) (pos : ∀w∈P,2 ≤ w.2) :
    val (upper s (x::xs) x C P)=(∏r∈s.openPrimes.toFinset,BW (F r))*
      ((∏ j ∈ Icc 1 5,rootCap (ElevenRemainingWeight.smoothFloor C j) (ElevenPartitionBridge.count S j)
        (ElevenRemainingWeight.smoothList ((x::xs).map (tag s)) j))*(Core243Large.mtDynamic (x-1)).val) := by
  let vs:=x::xs
  let rs:=vs.map (tag s)
  have bounds (p : Nat) (hp : p∈vs) : 2 ≤ p ∧ p ≤ C := cat.bounds _ (List.mem_map_of_mem (f:=tag s) hp)
  have hh := bounds x (by simp [vs])
  let sm:=fun j=>rootCap (ElevenRemainingWeight.smoothFloor C j) (ElevenPartitionBridge.count S j)
    (ElevenRemainingWeight.smoothList rs j)
  have jset : ([1,2,3,4,5]:List Nat).toFinset=Icc 1 5 := by decide
  have valJ (j : Nat) (hj : j∈([1,2,3,4,5]:List Nat)) (v : Ratio) :
      val (smoothCap vs s C v j)=val v*sm j := by
    have jmem : j∈Icc 1 5 := jset ▸ List.mem_toFinset.mpr hj
    rw [smooth_value vs s C j v (fun p hp=>(bounds _ hp).1) (by omega)]
    simp only [sm,rs,smooth_tags,r.counts j (mem_Icc.mp jmem).1]
  have jint:=List.prod_toFinset sm (l:=[1,2,3,4,5]) (by decide)
  rw [jset] at jint
  have ws : P.map (fun q=>BW q.2)=s.openPrimes.map (fun r=>BW (F r)) := by
    rw [←hP,List.map_map]
    apply List.map_congr_left
    intro q hq
    simp [hF q hq]
  have sint:=List.prod_toFinset (fun r=>BW (F r)) r.nodup
  have mt:=congrArg Core243Large.Frac.val (tail_frac x (by omega))
  change val (mersenneTail x)=_ at mt
  unfold upper
  rw [fold_factor _ (smoothCap vs s C) sm (fun v j hj=>valJ j hj v),←jint]
  rw [fold_factor _ _ (fun w : Nat×Nat => BW w.2) (fun v w hw=>inc_val v (by have h:=pos w hw; omega)),
    ws,←sint,mt]
  change _ = (∏r∈s.openPrimes.toFinset,BW (F r))*((∏j∈Icc 1 5,sm j)*_)
  ring
end OMA.ElevenReplayCap

namespace OMA.ElevenRapid
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay ElevenReplayCap ElevenReplaySound

private theorem lift_prices (xs : List (Nat×Nat)) (nd : (xs.map Prod.fst).Nodup) :
    ∃F : Nat→Nat, ∀x ∈ xs,F x.1=x.2 := by
  induction xs with
  | nil => exact ⟨fun _=>0,by simp⟩
  | cons x xs ih =>
    have hh := List.nodup_cons.mp nd
    obtain ⟨F,H⟩ := ih hh.2
    refine ⟨fun r => if r=x.1 then x.2 else F r,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · simp
    · have ne : y.1≠x.1 := fun h=> hh.1 (List.mem_map.mpr ⟨y,hy,h⟩)
      simpa [ne] using H y hy

theorem coverage_bound {a s S x xs C} (r : Realizes true a s S)
    (cat : Cata s.openPrimes.toFinset S ((x::xs).map (tag s)) C)
    (within : ∃p∈S,p ≤ C) (P : Prices) (guard : coverage s (x::xs) C P=true) :
    (∏p∈S,AW p)  ≤  ElevenReplayCap.val (upper s (x::xs) x C P) := by
  classical
  simp only [coverage,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at guard
  obtain ⟨⟨rep,good⟩,cover⟩:=guard
  obtain ⟨F,desc⟩:=lift_prices P (rep ▸ r.nodup)
  have pos (w) (hw : w∈P) : 2 ≤ w.2 ∧ w.2 ≤ C+1 := by simpa using good w hw
  have get {t} (ht : t∈s.openPrimes.toFinset) : ∃w∈P,w.1=t :=
    List.mem_map.mp (rep ▸ List.mem_toFinset.mp ht)
  have lower (t) (ht : t∈s.openPrimes.toFinset) : 2 ≤ F t := by
    obtain ⟨w,hw,rfl⟩:=get ht
    rw [desc _ hw]; exact (pos _ hw).1
  have ch {p} (hp : p∈ElevenMinimalRoots.roots S) (hn : (used p).Nonempty) :
      ∃t∈used p,F t ≤ effect s p := by
    have mem := (mem_filter.mp hp).1
    have old := root_old r hp
    obtain ⟨t,ht⟩:=hn
    have ot := old ht
    obtain ⟨w,hw,wt⟩:=get ot
    by_cases hi : p ≤ C
    · have v:=cat.cover _ mem hi old
      obtain ⟨q,hq,eq⟩:=List.mem_map.mp v
      have equ : q=p := congrArg ElevenRemainingWeight.Entry.p eq
      subst q
      have ok := cover p hq
      have spentt : t∈spent s p := List.mem_filter.mpr ⟨List.mem_toFinset.mp ot,
        beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd (used_iff.mp ht).2.2.2)⟩
      have ne : ¬(spent s p).isEmpty=true := by
        intro hh
        rw [List.isEmpty_iff.mp hh] at spentt
        simp at spentt
      have alt := (Bool.or_eq_true_iff.mp ok).resolve_left ne
      obtain ⟨u,hu,check⟩:=List.any_eq_true.mp alt
      have ck : (p+1)%u.1=0 ∧ u.2 ≤ effect s p := by simpa using check
      have ho : u.1∈s.openPrimes.toFinset := List.mem_toFinset.mpr (rep ▸ List.mem_map.mpr ⟨u,hu,rfl⟩)
      obtain ⟨prime,gt⟩:=r.state.old _ ho
      exact ⟨u.1,used_iff.mpr ⟨prime,by omega,by omega,Nat.dvd_of_mod_eq_zero ck.1⟩,
        (desc _ hu).trans_le ck.2⟩
    · have eq := desc _ hw
      have large:= (r.state.future _ mem).2
      have ef:=effect_ge s (p:=p) (by omega)
      exact ⟨t,ht,by rw [←wt,desc _ hw]; have h:=(pos _ hw).2; omega⟩
  have hh:=cat.bounds (tag s x) (List.mem_map.mpr ⟨x,by simp,rfl⟩)
  have lo := ElevenRemainingWeight.first_lower r.state cat within
  rw [rapid_upper_value r cat P F rep desc (fun _ h=>(pos _ h).1)]
  apply owned_forest r F _ _ lower (fun _ hp use=>ch hp use)
  · intro R sub sm
    exact ElevenRemainingWeight.smooth_bound r.state cat (by omega)
      (bounded_cost (r.state.total.le.trans r.small)) sub sm
  · intro R sub h
    apply Core243Large.mersenne_dynamic (x-1) R (fun p hp=>(r.state.future _ (sub hp)).1) h
    intro p hp
    have := lo p (sub hp)
    change x  ≤  p at this
    have hx : 2 ≤ x := hh.1
    omega

private theorem no_prune {a s S x xs scan} (r : Realizes true a s S)
    (ha : 262  ≤  a) (cat : Cata s.openPrimes.toFinset S ((x::xs).map (tag s)) scan)
    (within : ∃p∈S,p  ≤  scan) : cut s x scan xs=false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  have yesParts:=Bool.and_eq_true_iff.mp yes
  let P:=prices s (x::xs) scan
  let v:=upper s (x::xs) x scan P
  let W:=(∏p∈S,ElevenForest.AW p)
  have h:=coverage_bound r cat within P yesParts.2
  change W   ≤   (v.numerator:ℚ)/v.denominator at h
  have hQ : (v.denominator:ℚ)*W   ≤   v.numerator := by
    by_cases zero : v.denominator=0
    · simp [zero]
    · exact (mul_comm _ _).trans_le ((le_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero zero)).mp h)
  have low := (div_le_iff₀ (by positivity : 0 < (threshold:ℚ)+1)).mp (weight_bounds r ha).1
  let N : ℚ := ((2^s.twos:ℕ):ℚ)
  change 2*(s.denominator:ℚ)*threshold   ≤   N*W*((threshold:ℚ)+1) at low
  have rat : (s.denominator:ℚ)*v.denominator*(2*threshold)   ≤   N*v.numerator*((threshold:ℚ)+1) := calc
    _ = (v.denominator:ℚ)*(2*s.denominator*threshold) := by ring
    _   ≤   (v.denominator:ℚ)*(N*W*((threshold:ℚ)+1)) :=
      mul_le_mul_of_nonneg_left low (Nat.cast_nonneg _)
    _ = (N*((threshold:ℚ)+1))*((v.denominator:ℚ)*W) := by ring
    _   ≤   (N*((threshold:ℚ)+1))*v.numerator :=
      mul_le_mul_of_nonneg_left hQ (by dsimp [N]; positivity)
    _ = _ := by ring
  have natural : s.denominator*v.denominator*(2*threshold)  ≤  2^s.twos*v.numerator*(threshold+1) := by
    dsimp only [N] at rat
    exact_mod_cast rat
  exact (not_lt_of_ge natural) (of_decide_eq_true yesParts.1)

private theorem mem_keep {a s S hi scan p} (r : Realizes true a s S)
    (ha : 262  ≤  a) (hp : p∈S) (least : ∀q∈S,p  ≤  q) (hiP : p  ≤  hi) (wide : hi  ≤  scan)
    (xs : List ℕ) (mem : p∈xs) (cat : Cata s.openPrimes.toFinset S (xs.map (tag s)) scan) :
    p ∈ keep s hi scan xs := by
  induction xs with
  | nil => simp at mem
  | cons x xs ih =>
    have ord := List.pairwise_cons.mp cat.order
    have xp : x  ≤  p := by
      rcases List.mem_cons.mp mem with e|rest
      · exact le_of_eq e.symm
      · exact ord.1 _ (List.mem_map_of_mem rest)
    have no := no_prune r ha cat ⟨p,hp,hiP.trans wide⟩
    rw [keep,if_neg (by simp [no,not_lt_of_ge (xp.trans hiP)])]
    by_cases eq : p=x
    · exact List.mem_cons.mpr (Or.inl eq)
    have more := (List.mem_cons.mp mem).resolve_left eq
    refine List.mem_cons.mpr (Or.inr (ih more ⟨ord.2,?_,?_⟩))
    · intro e he
      exact cat.bounds e (List.mem_cons_of_mem _ he)
    · intro q hq upper old
      have seen := cat.cover q hq upper old
      refine (List.mem_cons.mp seen).resolve_left ?_
      intro eqtag
      have qe : q=x := congrArg ElevenRemainingWeight.Entry.p eqtag
      have := least q hq
      omega

theorem run_sound {a s S} (ha : 262  ≤  a) (scale fuel : ℕ)
    (r : Realizes true a s S) : run scale fuel s ≠ true := by
  induction fuel generalizing s S with
  | zero => simp [run]
  | succ k ih =>
    intro yes
    have below := below_two r ha
    simp only [run,not_le_of_gt below,if_false] at yes
    let hi := ceiling s
    let scan := max hi (scale*hi)
    have big : hi  ≤  scan := le_max_left _ _
    change (if decide (threshold*(2*s.denominator-2^s.twos)  ≤  2^s.twos) || decide (2^128  ≤  scan+1)
      then false else (keep s hi scan (ElevenCensusReplay.choices true s (floor s) scan)).all _) = true at yes
    by_cases bad : threshold*(2*s.denominator-2^s.twos)  ≤  2^s.twos ∨ 2^128  ≤  scan+1
    · simp only [Bool.or_eq_true,decide_eq_true_eq,if_pos bad,Bool.false_eq_true] at yes
    have gap : 2^s.twos  <  threshold*(2*s.denominator-2^s.twos) := by omega
    have limit : scan+1 < 2^128 := by omega
    simp only [Bool.or_eq_true,decide_eq_true_eq,if_neg bad] at yes
    obtain ⟨p,hchoice,hp,least,short⟩ := next_live r ha below gap (show ceiling s+1 < 2^128 by change hi+1 < _; omega)
    obtain ⟨lower,upper⟩ := choice_bounds hchoice
    have up : p  ≤  scan := upper.trans big
    have within := mem_candidates r.state hp least s.openPrimes r.nodup rfl lower up limit.le
    have mem := choice_mem r hp within short
    have cat := choices_catalog (present:=true) r.state r.nodup (r.first_two.trans (le_max_left _ _))
      (fun q hq => lower.trans (least q hq)) limit (fun q hq raw sh => choice_mem r hq raw sh)
    have child := List.all_eq_true.mp yes p (mem_keep r ha hp least upper big _ mem cat)
    exact ih (after_realizes r hp least short) child

end OMA.ElevenRapid

namespace OMA.ElevenRapid.Guided
open ElevenCensusReplay
inductive Plan where
  | node (scale : Nat) (rich : Bool) (codes : List Nat) (kids : List Plan)

def decode (C : Nat) (suff : List Nat) (x : Nat) : Nat :=
  if x==0 then C+1 else
  let v:=x-1
  let p:=suff[v/6]?.getD 0
  let t:=[1,2,4,8,16,23][v%6]?.getD 1
  shifted p t
def getPrices (s : Node) (xs : List Nat) (C : Nat) (codes : List Nat) : Prices :=
  s.openPrimes.zip (codes.map (decode C xs))

def effectGe (s : Node) (p L : Nat) : Bool :=
  if enabled s then
    decide (L ≤ shifted p 23) &&
      factors.all (fun k => decide (L ≤ shifted p k) || parentReject (2 * k * p - 1))
  else
    decide (L ≤ p)

def valid (s : Node) (xs : List Nat) (C : Nat) (P : Prices) (rich : Bool) : Bool :=
  P.map Prod.fst==s.openPrimes && P.all (fun (_,L)=>2 ≤ L && L ≤ C+1) &&
  xs.all (fun p=>(spent s p).isEmpty ||
    P.any (fun (r,L)=>(p+1)%r==0 && (L ≤ p || (rich && effectGe s p L))))

def failure (s : Node) (scan : Nat) (rich : Bool) (codes : List Nat) (x : Nat) (xs : List Nat) : Bool :=
  let ps:=x::xs
  let P:=getPrices s ps scan codes
  let v:=upper s ps x scan P
  2^s.twos*v.numerator*(threshold+1) < s.denominator*v.denominator*(2*threshold) &&
    valid s ps scan P rich

def run : Nat→Node→Plan→Bool
  | 0,_,_=>false
  | k+1,s,.node scale rich codes kids=>
    let N:=2^s.twos
    let hi:=ceiling s
    let scan:=max hi (scale*hi)
    if 2*s.denominator ≤ N then true else
    if threshold*(2*s.denominator-N) ≤ N || 2^128 ≤ scan+1 then false else
    let ps:=ElevenCensusReplay.choices true s (floor s) scan
    let n:=kids.length
    let suff:=ps.drop n
    (match suff with | []=>true | q::qs=>hi < q || failure s scan rich codes q qs) &&
      n ≤ ps.length && (kids.zip ps).all (fun (t,p)=>run k (after s p) t)
end OMA.ElevenRapid.Guided
namespace OMA.ElevenRapid.Guided
open Finset ElevenCensusReplay ElevenPartitionBridge ElevenReplaySound ElevenReplayCap

private theorem foldr_min_shifted {p L : Nat} (xs : List Nat) (acc : Nat)
    (hacc : L ≤ shifted p acc)
    (hxs : ∀ k ∈ xs, L ≤ shifted p k ∨ parentReject (2 * k * p - 1) = true) :
    L ≤ shifted p ((xs.filter (fun k => !parentReject (2 * k * p - 1))).foldr min acc) := by
  induction xs with
  | nil => exact hacc
  | cons k ks ih =>
    have hks : ∀ m ∈ ks, L ≤ shifted p m ∨ parentReject (2 * m * p - 1) = true :=
      fun m hm => hxs m (List.mem_cons_of_mem _ hm)
    have hrest := ih hks
    simp only [List.filter_cons]
    by_cases hp : parentReject (2 * k * p - 1) = true
    · simp only [hp, Bool.not_true, Bool.false_eq_true, if_false]
      exact hrest
    · have hpf : parentReject (2 * k * p - 1) = false := Bool.eq_false_iff.mpr hp
      simp only [hpf, Bool.not_false, if_true, List.foldr_cons]
      have hk : L ≤ shifted p k := (hxs k List.mem_cons_self).resolve_right hp
      rcases le_total k ((ks.filter (fun k => !parentReject (2 * k * p - 1))).foldr min acc) with hle | hle
      · rwa [min_eq_left hle]
      · rwa [min_eq_right hle]

private theorem effectGe_sound {s : Node} {p L : Nat} (h : effectGe s p L = true) :
    L ≤ effect s p := by
  unfold effectGe at h
  unfold effect multFloor
  by_cases hen : enabled s = true
  · simp only [hen, if_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at h ⊢
    exact foldr_min_shifted factors 23 h.1 h.2
  · simp only [hen, Bool.false_eq_true, if_false, decide_eq_true_eq] at h ⊢
    exact h

private theorem checked {s ps C P rich} (pos : ∀p∈ps,2  ≤  p) (h : valid s ps C P rich=true) :
    coverage s ps C P=true := by
  simp only [valid,Bool.and_eq_true,List.all_eq_true] at h
  simp only [coverage,Bool.and_eq_true,List.all_eq_true]
  refine ⟨h.1,?_⟩
  intro p hp
  rcases Bool.or_eq_true_iff.mp (h.2 _ hp) with e|a
  · exact Bool.or_eq_true_iff.mpr (.inl e)
  · apply Bool.or_eq_true_iff.mpr ∘ Or.inr
    obtain ⟨x,hx,hc⟩:=List.any_eq_true.mp a
    obtain ⟨d,room⟩:=Bool.and_eq_true_iff.mp hc
    apply List.any_eq_true.mpr
    refine ⟨x,hx,Bool.and_eq_true_iff.mpr ⟨d,?_⟩⟩
    rcases Bool.or_eq_true_iff.mp room with small|eff
    · exact decide_eq_true ((of_decide_eq_true small).trans (effect_ge s (pos _ hp)))
    · exact decide_eq_true (effectGe_sound (Bool.and_eq_true_iff.mp eff).2)

private theorem no_failure {a s S x xs scan rich codes} (r : Realizes true a s S)
    (ha : 262   ≤   a) (cat : Cata s.openPrimes.toFinset S ((x::xs).map (tag s)) scan)
    (within : ∃p∈S,p   ≤   scan) : failure s scan rich codes x xs=false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  have yesParts:=Bool.and_eq_true_iff.mp yes
  let P:=getPrices s (x::xs) scan codes
  let v:=upper s (x::xs) x scan P
  let W:=(∏p∈S,ElevenForest.AW p)
  have h:=coverage_bound r cat within P (checked (fun p hp=>(cat.bounds _ (List.mem_map_of_mem (f:=tag s) hp)).1) yesParts.2)
  change W    ≤    (v.numerator:ℚ)/v.denominator at h
  have hQ : (v.denominator:ℚ)*W    ≤    v.numerator := by
    by_cases zero : v.denominator=0
    · simp [zero]
    · exact (mul_comm _ _).trans_le ((le_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero zero)).mp h)
  have low := (div_le_iff₀ (by positivity : 0 < (threshold:ℚ)+1)).mp (weight_bounds r ha).1
  let N : ℚ := ((2^s.twos:ℕ):ℚ)
  change 2*(s.denominator:ℚ)*threshold    ≤    N*W*((threshold:ℚ)+1) at low
  have rat : (s.denominator:ℚ)*v.denominator*(2*threshold)    ≤    N*v.numerator*((threshold:ℚ)+1) := calc
    _ = (v.denominator:ℚ)*(2*s.denominator*threshold) := by ring
    _    ≤    (v.denominator:ℚ)*(N*W*((threshold:ℚ)+1)) :=
      mul_le_mul_of_nonneg_left low (Nat.cast_nonneg _)
    _ = (N*((threshold:ℚ)+1))*((v.denominator:ℚ)*W) := by ring
    _    ≤    (N*((threshold:ℚ)+1))*v.numerator :=
      mul_le_mul_of_nonneg_left hQ (by dsimp [N]; positivity)
    _ = _ := by ring
  have natural : s.denominator*v.denominator*(2*threshold)   ≤   2^s.twos*v.numerator*(threshold+1) := by
    dsimp only [N] at rat
    exact_mod_cast rat
  exact (not_lt_of_ge natural) (of_decide_eq_true yesParts.1)

private theorem take_covers {a s S hi C p rich codes} (r : Realizes true a s S)
    (ha : 262  ≤  a) (hp : p∈S) (least : ∀q∈S,p ≤ q) (hhi : p ≤ hi) (wide : hi ≤ C)
    (n : Nat) (xs : List Nat) (mem : p∈xs)
    (cat : Cata s.openPrimes.toFinset S (xs.map (tag s)) C)
    (ok : (match xs.drop n with | []=>true | x::rest=>hi < x || failure s C rich codes x rest)=true) :
    p∈xs.take n := by
  induction n generalizing xs with
  | zero =>
    cases xs with
    | nil => simp at mem
    | cons x xs =>
      have ord := (List.pairwise_cons.mp cat.order).1
      have xp : x ≤ p := by
        rcases List.mem_cons.mp mem with eq|tl
        · exact eq.ge
        · exact ord _ (List.mem_map_of_mem tl)
      have no := no_failure (rich:=rich) (codes:=codes) r ha cat ⟨p,hp,hhi.trans wide⟩
      simp only [List.drop_zero,no,Bool.or_false,decide_eq_true_eq] at ok
      omega
  | succ n ih =>
    cases xs with
    | nil => simp at mem
    | cons x xs =>
      by_cases eq : p=x
      · exact List.mem_cons.mpr (.inl eq)
      have tail := (List.mem_cons.mp mem).resolve_left eq
      have ord:=List.pairwise_cons.mp cat.order
      have subcat : Cata s.openPrimes.toFinset S (xs.map (tag s)) C := by
        refine ⟨ord.2,fun e he=>cat.bounds e (List.mem_cons_of_mem _ he),?_⟩
        intro q hq upper old
        apply (List.mem_cons.mp (cat.cover q hq upper old)).resolve_left
        intro eqtag
        have qx : q=x := congrArg ElevenRemainingWeight.Entry.p eqtag
        have xp : x ≤ p := ord.1 _ (List.mem_map_of_mem tail)
        have := least q hq
        omega
      exact List.mem_cons_of_mem _ (ih xs tail subcat ok)

private theorem zip_cover {α : Type} (xs : List α) (ps : List Nat) {p} (h : p∈ps.take xs.length) :
    ∃x∈xs.zip ps,x.2=p := by
  induction xs generalizing ps with
  | nil => simp at h
  | cons x xs ih =>
    cases ps with
    | nil => simp at h
    | cons q qs =>
      rcases List.mem_cons.mp h with eq|h
      · exact ⟨(x,q),List.mem_cons_self,eq.symm⟩
      · obtain ⟨z,hz,e⟩:=ih qs h
        exact ⟨z,List.mem_cons_of_mem _ hz,e⟩

theorem run_sound {a} (ha : 262 ≤ a) (fuel : Nat) (s : Node) (t : Plan) (S : Finset Nat)
    (real : Realizes true a s S) : run fuel s t≠true := by
  induction fuel generalizing s S t with
  | zero => rintro e; cases e
  | succ k ih =>
    obtain ⟨scale,rich,codes,kids⟩:=t
    intro h
    have below:=below_two real ha
    simp only [run,not_le_of_gt below,if_false] at h
    let hi:=ceiling s
    let C:=max hi (scale*hi)
    have wide : hi ≤ C := le_max_left _ _
    let ps:=ElevenCensusReplay.choices true s (floor s) C
    have eqps : ps=choices true s (floor s) C := rfl
    change (if decide (threshold*(2*s.denominator-2^s.twos)  ≤  2^s.twos) || decide (2^128  ≤  C+1)
      then false else
        (((match ps.drop kids.length with | []=>true | q::qs=>hi < q || failure s C rich codes q qs) &&
        kids.length ≤ ps.length) && (kids.zip ps).all (fun (t,p)=>run k (after s p) t)))=true at h
    split at h
    · cases h
    rename_i good
    simp only [Bool.or_eq_true,decide_eq_true_eq,not_or] at good
    have gap:=Nat.lt_of_not_ge good.1
    have limit:=Nat.lt_of_not_ge good.2
    obtain ⟨p,hchoice,hp,least,short⟩:=next_live real ha below gap (show hi+1 < 2^128 by omega)
    obtain ⟨low,top⟩:=choice_bounds hchoice
    have raw:=mem_candidates real.state hp least s.openPrimes real.nodup rfl low (top.trans wide) limit.le
    have mem:=choice_mem real hp raw short
    have cat:=choices_catalog (present:=true) real.state real.nodup (real.first_two.trans (le_max_left _ _))
      (fun q hq=>low.trans (least q hq)) limit (fun q hq rw lim=>choice_mem real hq rw lim)
    obtain ⟨pair,next⟩:=Bool.and_eq_true_iff.mp h
    have cover:=(Bool.and_eq_true_iff.mp pair).1
    have member := take_covers real ha hp least top wide kids.length ps (eqps ▸ mem) (eqps ▸ cat) cover
    obtain ⟨⟨t,q⟩,mq,e⟩:=zip_cover kids ps member
    change q=p at e
    subst q
    exact ih _ t (S.erase p) (after_realizes real hp least short) (List.all_eq_true.mp next _ mq)

end OMA.ElevenRapid.Guided

namespace OMA.ElevenGuidedChunks
open ElevenCensusReplay ElevenRapid.Guided

abbrev Point := Nat × Node

inductive Tree where
  | ref (index : Nat)
  | step (scale : Nat) (rich : Bool) (codes : List Nat) (kids : List Tree)


def same (p q : Point) : Bool :=
  p.1==q.1 && p.2.first==q.2.first && p.2.twos==q.2.twos &&
  p.2.denominator==q.2.denominator && p.2.parts==q.2.parts && p.2.openPrimes==q.2.openPrimes

private theorem same_sound {p q : Point} (eq : same p q=true) : p=q := by
  rcases p with ⟨k,⟨O,ps,D,z,f⟩⟩
  rcases q with ⟨k',⟨O',ps',D',z',f'⟩⟩
  simp only [same,Bool.and_eq_true,beq_iff_eq] at eq
  obtain ⟨⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := eq
  rfl

def refMatch (refs : List Point) (i : Nat) (p : Point) : Bool :=
  match refs[i]? with | some q=>same p q | none=>false

def fill (witness : Nat → Plan) : Nat → Tree → Plan
  | 0,.ref i => witness i
  | 0,.step _ _ _ _ => .node 0 false [] []
  | _+1,.ref i => witness i
  | k+1,.step scale rich codes kids => .node scale rich codes (kids.map (fill witness k))

def check (refs : List Point) : Nat → Node → Tree → Bool
  | 0,s,.ref i => refMatch refs i (0,s)
  | 0,_,.step _ _ _ _ => false
  | k+1,s,.ref i => refMatch refs i (k+1,s)
  | k+1,s,.step scale rich codes kids =>
    let N:=2^s.twos
    let hi:=ceiling s
    let scan:=max hi (scale*hi)
    if 2*s.denominator ≤ N then true else
    if threshold*(2*s.denominator-N) ≤ N || 2^128 ≤ scan+1 then false else
    let ps:=choices true s (floor s) scan
    let n:=kids.length
    let suff:=ps.drop n
    (match suff with | []=>true | q::qs=>hi < q || failure s scan rich codes q qs) &&
      n ≤ ps.length && (kids.zip ps).all (fun (t,p)=>check refs k (after s p) t)

private theorem all_zip {α β γ : Type} (f : α→β) (a : α→γ→Bool) (b : β→γ→Bool)
    (step : ∀x y,a x y=true → b (f x) y=true) (xs : List α) (ys : List γ)
    (yes : (xs.zip ys).all (fun (x,y)=>a x y)=true) :
    ((xs.map f).zip ys).all (fun (x,y)=>b x y)=true := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => simp
    | cons y ys =>
      simp only [List.zip_cons_cons,List.all_cons,Bool.and_eq_true] at yes
      simpa only [List.map_cons,List.zip_cons_cons,List.all_cons,Bool.and_eq_true]
        using And.intro (step x y yes.1) (ih ys yes.2)

theorem sound (refs : List Point) (witness : Nat→Plan)
    (known : ∀i q,refs[i]?=some q → ElevenRapid.Guided.run q.1 q.2 (witness i)=true) :
    ∀k s t,check refs k s t=true → ElevenRapid.Guided.run k s (fill witness k t)=true := by
  have hit (i k s) (h : refMatch refs i (k,s)=true) :
      ElevenRapid.Guided.run k s (witness i)=true := by
    unfold refMatch at h
    cases e : refs[i]? with
    | none => simp [e] at h
    | some q =>
      rw [e] at h
      have eq := same_sound h
      subst q
      exact known i (k,s) e
  intro k
  induction k with
  | zero =>
    intro s t h
    cases t with
    | ref i => exact hit i 0 s h
    | step => simp [check] at h
  | succ k ih =>
    intro s t h
    cases t with
    | ref i => exact hit i (k+1) s h
    | step scale rich codes kids =>
      simp only [check] at h
      simp only [fill,ElevenRapid.Guided.run,List.length_map]
      split
      · rfl
      · rename_i alive
        simp only [alive,if_false] at h
        split
        · rename_i bad
          simp only [bad,if_true,Bool.false_eq_true] at h
        · rename_i good
          simp only [good,Bool.false_eq_true,if_false,Bool.and_eq_true] at h
          apply Bool.and_eq_true_iff.mpr
          refine ⟨Bool.and_eq_true_iff.mpr h.1,?_⟩
          apply all_zip (fill witness k) (fun t p=>check refs k (after s p) t)
            (fun t p=>ElevenRapid.Guided.run k (after s p) t) (fun t p=>ih (after s p) t)
          exact h.2

abbrev Closed (p : Point) := ∃t,ElevenRapid.Guided.run p.1 p.2 t=true

theorem join (p : Point) (refs : List {q : Point // Closed q}) (tree : Tree)
    (yes : check (refs.map Subtype.val) p.1 p.2 tree=true) : Closed p := by
  classical
  let witness : Nat → Plan := fun (i : Nat) => match refs[i]? with
    | some q=>Classical.choose q.property
    | none=>Plan.node 0 false [] []
  refine ⟨fill witness p.1 tree,sound _ witness ?_ p.1 p.2 tree yes⟩
  intro i q h
  cases e : refs[i]? with
  | none => simp [List.getElem?_map,e] at h
  | some r =>
    have eq : r.val=q := by simpa [List.getElem?_map,e] using h
    subst q
    simpa only [witness,e] using Classical.choose_spec r.property

theorem atRoot {p : Point} {fuel : Nat} {s : Node} (eq : p=(fuel,s)) (done : Closed p) :
    ∃t,ElevenRapid.Guided.run fuel s t=true := by
  subst p
  exact done

end OMA.ElevenGuidedChunks

namespace OMA.ElevenGuidedChunks
def decodeCodesW : Nat → Nat → List Nat × Nat
  | 0, b => ([], b)
  | k+1, b =>
    let (x, rest) :=
      if b % 2 == 0 then (0, b / 2)
      else
        let v := (b / 2) % 64
        if v == 63 then ((b / 128) % 8192, b / 1048576)
        else (v + 1, b / 128)
    let (xs, tail) := decodeCodesW k rest
    (x :: xs, tail)

def decodeNodesW : Nat → Nat → List Tree → List Tree
  | 0, _, stack => stack
  | k+1, b, stack =>
    let tag := b % 4
    if tag == 0 then
      decodeNodesW k (b / 4) (.step 0 false [] [] :: stack)
    else if tag == 1 then
      decodeNodesW k (b / 8192) (.ref ((b / 4) % 2048) :: stack)
    else
      let n := (b / 4) % 64
      let mode := (b / 256) % 16
      let scale := ([0, 1, 2, 4, 8, 16, 32, 64][mode % 8]?).getD 0
      let lenC := (b / 4096) % 32
      let (codes, t) := decodeCodesW lenC (b / 131072)
      decodeNodesW k t (.step scale (8 ≤ mode) codes (stack.take n) :: stack.drop n)

def unpackWide (n b : Nat) : Tree := (decodeNodesW n b []).headD (.ref 0)
end OMA.ElevenGuidedChunks

namespace OMA.ElevenFirstPairs
open Finset ElevenCensusReplay ElevenReplaySound ElevenPartitionBridge

def validWindow (s : Node) : Prop :=
  2^s.twos < 2*s.denominator ∧
  2^s.twos < threshold*(2*s.denominator - 2^s.twos) ∧ ceiling s+1 < 2^128

instance (s : Node) : Decidable (validWindow s) := by unfold validWindow; infer_instance

def accepts (fuel : ℕ) (s : Node) (keep : ℕ → Bool) : Bool :=
  decide (validWindow s) && (choices true s (floor s) (ceiling s)).all
    (fun p => keep p || run true fuel (after s p))

theorem accepts_sound {a fuel : ℕ} {s : Node} {S : Finset ℕ} {keep : ℕ → Bool}
    (r : Realizes true a s S) (ha : 262 ≤ a) (ok : accepts fuel s keep = true) :
    ∃ p∈S, (∀ q∈S, p≤q) ∧ keep p=true ∧ Realizes true a (after s p) (S.erase p) := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨upper,gap,bound⟩,all⟩ := ok
  obtain ⟨p,hp,mem,least,short⟩ := next_live r ha upper gap bound
  have next := after_realizes r mem least short
  have good := List.all_eq_true.mp all p hp
  change (keep p || run true fuel (after s p))=true at good
  simp only [Bool.or_eq_true] at good
  rcases good with yes | closed
  · exact ⟨p,mem,least,yes,next⟩
  · exact (ElevenReplayCap.closed_of_replay ha fuel _ _ closed next).elim

end OMA.ElevenFirstPairs

namespace OMA.ElevenGuidedChunks
private def p_x0 : Point := (73,⟨[47,61,3407,131071,149503,524287],[1],77371285789779369900711369,87,524288⟩)
private def t_x0 : Tree := unpackWide 125 0x13d1a64621e0145a020e858d2043524046212090b968280596818009442802040166902008300a60c01021a010c424029437099038b8168cd6040146b02002310100434610a03234c404250132630a027ff0d190266124a0681318f008184080990694828086992089008d10858020c01020597164280b16818020402cb40c010600810164906160920c0102021a2085191a02410a05892041a0242020108204c404691008025c920c0a124180204021a420600251020046944082cb85d020d002711a1af4ca5493185350b465e6a02014a34c4c40c00434e2040b03c811ea53101390717058690292624be409d01802040102008308100418408580d20434c804a614010a2040234290100b1a80864013101004080b8b34851702cb40c1606902017167b021a01148283402c4c60c340428830022881191a02420200132720a32004c40c016690200b1e40802a335010d0206202026588d0c41c010b204010200830813d3101188382a1635810680861064a1a04310149629404640600810a82c69020b059020262646948286a51902520e1a0465894838020c0106008125027a34a414020a204020a2040102251a05894c4802148185816c081a0251120105102008510200451020045102008100828810012881257ac4681290300b2c810582c830b171d2d01310294c8d19018323408c40c964991a046502
private def p_x1 : Point := (73,⟨[47,61,73,131071,218047,524287],[1],2417857764833721759446559,82,524288⟩)
private def t_x1 : Tree := unpackWide 130 0x1a324a04c63c1a02298300a2d0100a34b20c088b2d81013206988480681308906204c9884988d020c41c6408d6229090162d8111858b604320468a60c0d01188180b0d2041a02946206008308100228810059a409899004c634943404a64416124382c248102c4a0605859020585a020b059120505906120920c041040844585a0a008520202835010e8b0b40c01062061205a0602051021d160d40402324116058941401020105102004822c0b12408012085002430a02c940402cb4040090408658811a520e010511200810162d0100b1a808021440801144085816408658812101004085c2683004180b164080221030c408a60401192901251a108381624830162d010c811082802040d0229030022881010c08eaf0b1681845185b06029716418052e358117970b2d010c810a614170b2d8106408a804170b2d0100b2c812f08c59a808059640805964080b8b348124e1190265065e170b35050582c850b8b0b6042e2c1ac080414418160d204002610204458d40c0146a06004308103a5c59a80928cd51a04c60cc435281c263060d0132c4c40cc43404c98c08b918296808050d3501310264f4698c08050d1e41835460639f818058b9e82802cb9f01802c790a0b1731360300aa0c01020b170d40c8c161ac185c2f368302c1a4180b119f0080caf167b063b05c59e8086808c8c41c2c069a818c84a04c40c0166906162a23360117028b204028d2c8117028c9a40868045102
private def p_x2 : Point := (75,⟨[47,61,73,3407,131071],[1],72058244504372817,57,131072⟩)
private def t_x2 : Tree := unpackWide 124 0x36b14902542a01051121a3a165a060122168180516418b8145c02168e097973503252322166b0e00b348100428048d60401a418482a3581068286a0600834c40c0b859a8180167902170a260104604b40c54462cb20c02cb40c0b8b40c01021903240abfcaa34008a21c0234290500429030092d0305970b204f408d024ff154080434820c021a4102008100040894694c4802040e812f0500b2c8500b20402c810222cb4040292409886409481864025202028c9735011705192c810044102008822c5c144a0200482142e74592408c80a52101017a34cd529890081a61064216ec5cd60404c86b1290500234a21402104083402510200811146142d010d028b404010a20434084102250d02522202869640868085106090590602859065e242e5c020ca50254120203087058d1d2d0300444b6041a320461021a0528cc9318100a49021a01325302014348100141a04861434024206002510200451020081190d0129030021a6102008308100b2c850041858443581171d059ac080b2e590a016590616110d40c2e46146a022e3a0b350305888b40c014b20c014b20c01021d0b96c08c4c8694c392988d0131890582c81251a3204620a058887a026266a8d0324ca041603c8149f2946ed026602008125191a290101c264c46990486528d02520e4a1a640948280b0d20494c8681298102c1a40988c8d0253020105102aa0648d25320302c0f204020388118a5024502
private def p_x3 : Point := (70,⟨[61,73,6143,131071,262111,524287,854263],[1],324519004088262945783741753859449,109,854264⟩)
private def t_x3 : Tree := unpackWide 140 0x4a02c434e42c619205eb1398900b8b3d030b17119b4080894c8d1c878058790e0b02e7a022e2c3b467a020b01e418680832720e09034810480f20c5c240f4041202e89062e128e2345810192f46468e82c32c7cb6813a0505c0b3d030063020582e7a0201030810080d39090946996204e62c01024a0d0132720e2e0b07a0202c1e4089434c811d0080d021c43a48026469061400e21c020388106a50cb13a030b1703c81011a038810058890201a04c6040681326202da19023529081400468e4145c058f2040163c8101a9409939030d004388103204698808011a1c818008d32721200810008d39052501a64820a460165d14042c05c8902008100c811a820a00810100810200810004e20464040d3901011a064e4241a0528398902cb83d0125010d7a398500834cb13b0701250cb139890d00138810d31920294e42401a04e20400238810080d3881058089020201c408080710206804c9c828c8941a41070d000a0408c8d024ff7b54087fc0b14205000281020b00ba640808040810040a48689409942050040809044810010e4045c2c8c3d030080e224010200810040e40c0102008104042c03c830086839031516460f8040165cf40402341939032519020d39010040e2041a008e41400b3c81034ca50139810482e6a021502cd204341902620632041a31030c810698808043235e9cc1803409c818c80d0273020112991a740200246790603a2cb9e81808a3167a060051e81801071062e0587b0262494a04c9c8183d4a04c9c80868cc97ac409cc380b1135030029b40812990272062a08c59e41928b8167a0a0009c82801a720216035810c8b034f20c1a040e40c01038830160f20c242e0f60464024a34e21404c835ea53a8305a1172f3d010160f2045c8c146a021182869e808014a1a7202
private def p_x4 : Point := (71,⟨[61,73,6143,106783,131071,524221],[1],154742900796975228346607277,88,524222⟩)
private def t_x4 : Tree := unpackWide 137 0x699024a621a3212d502721a021ff4a0205bfe1a731a0155311a7322012519310725aa6435e99028010c204010200b34810042901170486b0200b348305c2cb2040c8698c4aa8cc9023285017166c0602c5a026201193103004086802510a0b05a021702cd404010200b3481190680a5390b00834620a00810008e20402191a620a0049e408340852020081004080165512040106206008155c2076a56264020013081000984185816c0b08d01aa32010680262120092948298bd024a5506251a32540602e5b0231024a53020b059020b074d4041a6102620202f46831010009840918145cd2140184082c0d40c2c0690600d31030059a81802041611973c83190442cf4140143d0300408340a1e818020720608c2e7d020021e42848465c7a0e162e0d4140b069060b11c736830465cbe140b8b2e8100b2c83004080b0d20c01841802cd20c00b3d0105c163d050160f2040b03c8108c2e2cf40c17058f40c2e165e3f010b148ba33d013d020d92c4e81c5a01768cf4149424465cf61c0163d050348c2cf80400e4041a058f4142c05cf60400e20c00e40c010600810680b3d030d01064e404210b5e5cf60c8c122e6a026264014a720a7a66a80529d4192b102f26469d828090d2041a64013903250d32013a813132044a34e41400861022532041a730205834810ba6af8e04f604008d2907002288300a2c8100a2d8119620234a804110ba664fa0c0eaf2e2cf4145c1d166c020222c7a060051a7a0600830b00f604014a1a620e1a1281310500128830052e811902251a620602341931030581a408b814590201434d404940468c98818051640868085102
private def p_x5 : Point := (71,⟨[61,73,6143,106783,131071,262111,524287],[1],40564922996263424893300184723409,106,524288⟩)
private def t_x5 : Tree := unpackWide 68 0x8699129c878340264c424068118428028d20c01a6202324a3408c40417051b408051735010041a610602c34810c809886a08380eaf2e2d141c014b992284800272060009c81808c09f8080014105008c5a301801a2d160444004f80400b1a8b0616011214540168b0609006a700829701f008014bbb47811703a2cf8040222c8a060028d45030041858045810008890a1208cb9141c5cec0b3e8319001390302c5e8cf614016690a0583481002cf40402e2cf21402e2cf40c00b1a8a0602e167e0200b8b4501002c8a0a00050404940046a080802e2d140c00b1a8a060b0112042c2917468a0211829d8d47010004c813ff811af76a53b871902926234e61c2c06a061203481251a188139050c84a04e40432128139010004e2045c0a1a40801069c8092b1011a32720a00a348100a0d3c810d00861020041a7102
private def p_x6 : Point := (72,⟨[61,6143,8191,106783,131071,149503],[1],4951768041866345722501060137,93,149504⟩)
private def t_x6 : Tree := unpackWide 117 0x2343262161a88c09f418a82f167c0a160350301018408002720a00810100d388136c9310263061a624a04c62c941a02630e01320d310700408b808368100418808c8d013131090059a808340894c41c010610602c348309462e1ac08b808350105c086a020d020c404020610200b34810482d010d023229810a82cb2041a4b540998081281310d0162191a631e0bc2cd40c058690600810a4166a0a1702cd60401061060b8516c080596418160d20c05bb2e6e020a4617350308cb82cf40c17160f20c2e16233d0302c173c83002cf20c01a04e204026648d2a0306468098818170b34810099069881832340272060059e408c5283409c81802c79023d326204c42c640528630e1a040c424160690600b34830a80b3d0100818838582335030059a4282a8c2cd40c02c3d03004081546167a0200864c40c76b45919b018bd085cd80cbd195059b01834481e8180027106160b87a060103081005298988180b11925310509468c988184a3464c60412119a809197020d6041a041880802cd4041a02646306008310100a2c81044bc59a8280516818020c2c0b404028b9ac180204046468a404313202640203404c20c2c111b4098b080a531871680519a818c8485cd4140166a020103083170106c022d00a334832515059a8181217358300408c8d31013103069280988081181350101902620233864810d3203311a0098818640131010141a6902
private def p_x7 : Point := (72,⟨[61,73,6143,106783,131071,196583],[],19342874899054521734192957,85,196584⟩)
private def t_x7 : Tree := unpackWide 103 0x11a9165cc4d41c16441a828058d4140b06902161723350100a1a8181a01308300b1a42816153501016153c83002cf2041644193d0703abcb8b3d0700a5c8cf424008610600810160d3d83002cf61400138810004e2140102002d14040163d030b05c3c830100e20c12ec474a8e0200b327a062e0587a060b05d19ec18040c20c01022e2f3a2cd8040445a33d030028f40c00238830b0173f810010f21c4579e69813d8501c8b3e83005913d010b8b47233d0700b1a4385d0858d4140b2a426b060b82cd4040b2a213d8305c0b3d010b82c69060595109e8180487a060059e4085d082c7a02762e5e2cd40c2e0b2c8305d0bb166c0205918d40424232ebcf41c5ced7859b418004c20c0b235a6a0e01659060b82cda0402ca9a438024d20402ca9a8180127c0200b2a7b0202e358300b1a41802d19e80802cb9e82800271020059e40805c59e81802c7a06170587902162917467a0223053b1a7e060581e428aeb08c59f81876be2cb9f8280b231e818b80b34830b8462cf4042c5cec8cf41c01669021a058d41c01669061603503004288100818c1802040205cf80c01025e118b35031185c6a0611979737010b0ba9233d810b9d0b2d83001288300b2c8300ac0c0102
private def p_x8 : Point := (72,⟨[73,6143,8191,106783,131071,499711],[1],19807165016343480861734019717,95,499712⟩)
private def t_x8 : Tree := unpackWide 101 0x3d0234c8c81464c5e80a53909058e85c8a0a0221645050b11bd22bdda3429d8058d460523160f4ba28182cbbb129ec18585c1e848542c1e828080c20c165c1a418161734830b88c59ac18058d414010200b3481022163d010a8583d050051a408110b1e40854161141400a3c810110b224082a10b8d40c02c6a0616088d2042cb811a28182cbaf1d9f418b88c5e7c060b1707906058b88d160402c22418480c97460300046a1429180051604010601a04408501716228180b8289b020171626808008699410300028106120645d18045c1d0b228182c221140c064288a0601a742d1a0432620294e8146404343909191a92052bd3b870d0324958993a8700d3204e41c34004e4145c580f40c9459906a0a0105cd604010620a00130830581a418161736810004e20c00b3d01171603d032516641b428040c20c01039010341900800911e81800272062e00a7b0201a7459e808681094c9cc2804191a71020106469c4080204340832c4e4140642973e0125023d1ac4e40c1a009938810008d3901191a4a023905191a4af40b139830008d39010028f204640434c4e40c00a3c810008e2049584c808d3b832532923404ec0404cf94ac46ed3a85314b846990354ea14c529992046bd3a0325323402390325323408390300409299011a1c81800871027a046e13296a9d409e92b101327302148b1a8c7a02
private def p_x9 : Point := (72,⟨[61,73,6143,106783,131071,262111],[1],77371597991679032463708207,87,262112⟩)
private def t_x9 : Tree := unpackWide 76 0x4ac408698879088858d40c2a0abdd9ac08329408c624004610e069d0b34811931014a620609195e5cd40c03459a818008c40c0106162e0d604004698408080d1c4481a3a167a06008887a060011c818b8051f008640b2e790602e8c59e8382c0d2040166a060081c40802cb9140c0d004e40464c6480a53905048c97973d050022e3d0700418020c8c02cf40c462505a2c0802c790a0b01e4085807a060081c419dad0167a0a17124a1ec18004c20476b492168c020059e418b8059f00806859e818008720600830b1703d813d02658928d39050046861023102652869c8082c171e408110b1ec1802c69f02868009c4182c1935830b01a8182416808580b9e8182c2336030b01a4182c0b9e808011a310501018418681256264c604014690200080143294094828110b35030009841802cd20c0190180204068129830d004a6041d165c94f40425021a6302
private def p_x10 : Point := (72,⟨[61,6143,106783,149503,262111],[1],1208932355761798284002487,81,262112⟩)
private def t_x10 : Tree := unpackWide 113 0x468a42c05972d0500828830242e010481a4182c8835030b01a40800944480d02530e06804c204004a204340129010103462160b320b9e80804cb10d31030b01a80809962f434c614010610200130810d329402630600810040805973601001290100228870106c93263160b03579e81858b8467b020106a5310700b2e6a06160590232026234c40cc4049469940802144081281310901320d9263220132f4550a0085102008510a02e2cd60c19009880816164082e165d021702cd41c0b06906016350300408160790602e2c7a0600b1e8082c0d20c2e2c8c6c020d021444802144398868192328301321a18828020400438810040832045202311a04318500408323408c2145c322c6a024a0d02310100b2d0103408a404323404a61c010a21c940218c0817165d02004510206810c41405c59b408011a31031702c69020165902191a01310703402620a0041c428020400439010059a80a48c8daa0276060059e80802cd204020d6265060680529c81802d19e808946805e9c81802c790200130830b01ac080c8131010190262021a64013105000988081a013081000984080b2e64da040099290119128162620e0b05cc9ec18460b1a7c0600b2e7b0616034810c805299018080d30850d002620600131010009840928640b131810165c6902
private def p_x11 : Point := (73,⟨[61,73,6143,8191,106783,131071],[1],2417871661814433407641167,82,131072⟩)
private def t_x11 : Tree := unpackWide 86 0x12408d324a622200080140120b1a8c6a06163a171e8282d69d171ec185884887a0a0542af767b06015497467c0208ca851e81817125e7a064205915e7a062e0167a0a0d03272023204069c8182c079065e16461f80918b72a45c7c0200681935435e99398900b17a1a630e059d0b9e8280b3a2e7c06160447a0a0009c41800272060681cc28160790a0081c40801040810040e20c0582240805c29e81802c89ec08b83a167a060b0887a06058447f020ca501310525069902630e3234023107191a04c52994286811299328501018438080c20c020610a02c3483170586a0200868720209035010481a408020464681063060081191a9205299418014d40400a69024a640234c60c646894098818014d20464023462060013081250c8098c0808ca56234c614c52869902620a6294c808d3103314a64046994098a50d3204ca04f4086994a62021752028c450302ce8b92a2819182d49731458112bd016234e4143495899013a0531023234f4e614f52810d3139030162269020583481491a32976813a013d31014a34e604658bd920434e60d246a5626404e60d55e8d329404e604620469929830163519a8081635187a02
private def p_x12 : Point := (70,⟨[61,71,6143,131071,144383,149503,524287,1048447],[],10633836406883350178758638313244136811,124,1048448⟩)
private def t_x12 : Tree := unpackWide 96 0x6402c435042417b502468b067a05915f45181405c2d0a2c380d00a5410900b0f2040583c8500b232e8b020a0b8d6040b8048a06016172641802c5d140c8c058ba34080b8057a6808168c5e7c022e009450501608a0a165407a022d0b461160c0d010e20c0a85889020b2f05d140cbc2c5cecfc04320b855a8a0a0080d4103170bc128a060b0b845050058f4141603d010580f20424177622c1805a33b46050058890a1702c8d14044602c5d34040023883002c89023a1a059ec081677046af4505238168cba2c581605d161ce42f05a300858461f008001410105c0b3d070b8583d0100d0e4040b03e0300d0e4042f08c5a3038008408300584d0105e05a2c28b8461f0182c2e1e8081708d161402c3c83002889020021020c00212404000a0808460b8b4505170b022c2805844830a81613404160228080b0450300688202a6ec2f2e2d1a0c462c08a28280b87b060161e8082e01514055698591a92e8b064705ce8b45030bc4614ba282817059140c0402082802e450100b88a0205c0b45032305c168d020b979a81450503b0a468e0a0011040c5c02c8c02002d14140053d8117005a2818068c9cc09082c1744830a82c8c8a060902e4503002d0a2819180595450111a985761a8e02
private def p_x13 : Point := (71,⟨[61,71,6143,8191,131071,144383,149503,524287],[],83076926166779552341903793347477483,117,524288⟩)
private def t_x13 : Tree := unpackWide 68 0x110b1945090ba09780a3c1968012346850d00b22808542f0b45850b00f40c010600d1c8180047106005912040902e8c060081000401250d410500051a24291c16465d162417058f41c4602cf40400464e4040b2e2f3e0300b0f4042fbe46168c0e002d1214005a28180165c9a0600589a060081000b4d0102e3b168c0e0059e8080465d1a1c00b3d05004080204005a242800b450300044881000b4d01005c5a2818017169c0200b9ec180167906002d14040bc168a021185c2d14145c2d1822c2800b448700597224088402d140c00b2e4c8110802d3404161708a0202c1140c002328202a6ec085fcbc5c5a34188c5817450500398500408020c01020b9d82d16042e988d48ba2c08194a01410315005a241859508c45010c804c46a08181a4a0141032d6b2e76028d02
private def p_x14 : Point := (69,⟨[61,71,73,6143,131071,524221,524287,577531],[],10384607821826716234751706270956051,114,577532⟩)
private def t_x14 : Tree := unpackWide 127 0x2f1117ac6518241aa38e028b064205af17458519016bc8a0e00151424010388500b8b3d01005cca280802071060162e6516042300a8a0605c02a68084600a9b025e0168d1414b40542a284855180545010a91824f40c017168c0200491214212f5f12ed3c04bc548c24f804420124c832f152304a30088c58765d1414175e0b3d83016293e8700630e020308100408020c01020009c84834009c43816461e80816231140c0b858f40c8c5e163e830020e2042c5c1ac08020c0b03c810014f40c01020418585c1ec0800545010044fc14010600810014f40c002a3008aa38e1d8b460304970a4f80c0586b0600c40c01060081c4080405d140c08c168a061500545090240f2040903c810548c148e060245c2680812026418b824114048c482e3d010b8be9c1028a0673ac586c72f4603492b1c168c8b0a1788c59141c0190282060bc1245010160890605c0546030010488108c16228188c2c1746830100810a090232e9c022e2407b02312f231645050342c2281800b450109518588b06230105d16140b03a8a020b80b45030160ea30280054503000148810039030041802041717c7028a06737c2c363af45833d2aec0b468b0a1182e2d141c0582e8c065a00946030010d38810160890a1601746050004e20434039030080e20c0101a820200408105c0b468a06170b0450302c0890225230b8b45050342c468a0a4600b4583058475a8f0a002d120404038830080ba380801042030020808325c16bd140c461a2c22c1802040851085822c080104103090b822c08b9182af3583250b1d2e6a02
private def p_x15 : Point := (71,⟨[61,6143,131071,144383,262111,331711],[],158456941427721679719632883683,98,331712⟩)
private def t_x15 : Tree := unpackWide 97 0x1a058d224f4687459b018340b348100868c988383b228c59ec5801a7a1200b2e7a0a0059e80801655140400139031701a808581935010004e21401a620216035010170a6b0a00c20402c6a020024a7a120072020089e428031010b01a808058d6048c05973d830b2e0690204614b9ec180167b060069c8080297467a0600b35030b01a40800a334850059a819680b35810111669060222cda04017644c9b809281068c9c8382c823579e8280167a065a00a7b024a04459e82804459f41801a720219014b9e81802071062e0107c0200a1a7a0a046027a0a0069e848bd182e7b0a0041c42817161e40817161120406804e20c119705a280846059ec1858b834850161a8080b07b0216035012fd3760d3f01150462cf40c3402cf40c02c3d010b05e34f40ce6991d1813d83168ec0a33d0331090ba33d0500b8b3d050b00f20c00e8140102008300408020c04038850480f204020688202190167a06068167a060b05c7a020051a79062e5e05327a020d1d1694d60c02869a428028d3583000984382c5c8cd21402c6b022e02cd4140166a0201034c4042311166a02168c1135011702bb326b02
private def p_x16 : Point := (71,⟨[71,73,6143,131071,144383,262111,499711],[],20282509059328623916689004878049,105,499712⟩)
private def t_x16 : Tree := unpackWide 93 0x170b3c8703a5c2cf41401422438622c8d346042fe8d0603579d164585001228c8b0a2200519f018041a1c80800a450301006a0818580448300594a28188c04518140103883002081020015140c0b8054d811900468e40c00b3c830b1d05cf405ac598a3825d7a2c085cf51857647010222c3d850013234e20c54622d18f40400234e20c5425168cf4042fca9a947acba34188c222c45870c4162289060123f8c978bbe8d0a0009021c2311c5a303808c59ec08016790e0085002c8b020013081004180204005a28080465d181c00e60c010600810004e40c005a280802e2d140c00b8b4d8100168902165f0baf45810058890e238e05af45830238ba38580bc2d1604010200810002810a0170b4501005c2d340c00b22808020c002d34040106162ebc3601178e05a3a68b020b05c448315a662168c8b061d992f16450502e04228280b044850580ba28085c162345030580ba24188c059141c0b0548a020b8127d021180b8e9b020161120c2c0b91a30085e342c458302e0b22818b9d9185c7468102c1722418a84a168d140c2f0d23168a0a08c342d1e0c058224285c16116042dd85c468c0211808b9140c5e46022e8f021629462e7b02
private def p_x17 : Point := (72,⟨[61,6143,8191,131071,144383,331711],[],4951798311533923713936129923,93,331712⟩)
private def t_x17 : Tree := unpackWide 109 0x12816a351bd35850c804690a1632522e7a0a2f0d3a167b0e0051e4580d1d167a0205990b9e41801c4182e059e80817320a7b064600489e8185c029ec18b8581f01808d01c8180b8b1e4185c462d49160c0b0b88c06008300588a020b81519e8180b322e790a0059e82808072020071020024519ec2802040053d030b00f4045c460abcf4040143c870340b3c830040e20c0165cf4141702cfc04170168e02034147a064600911e808b80a467a02be8d881225e7e060b8147a065e0b1a747a022e1929167a060b0d1d1ec1800889ec1803409c81858325c7a0612bc192e7a021632173483170ca9166a060b0d3a3503001226a0600534831700a6a022e94028c7a062e2d2b5237a7b062e19522d89e8282c34e929ec2802869e43801469ec2801679063217029e808002710e0b17119e82805971ec0918059e8282e0b1e8085c5e167b0605c2cd80423088b3d010b46044f40401434f40c04604f414b5d8028cf41405bb173d832d02e2cf60c02061060481e8098892e5e467b0a0161e82802c7c020009c808642c5c7a061601e4180167a0a0041c4280407202010104041182cfc0409409939033117888b3d030460a5cf40c00439030b00f20c00b3d8300408b80aecc9ec080091327b060011a72061601a7a06320027206150167906162a07b020b0d3a4a7a060bc091327b060640469c81858461a7a065a05c09e81802c790616422f2e7b02
private def p_x18 : Point := (72,⟨[61,71,6143,8191,131071,144383,149503],[],158456963775145201658450034709,98,149504⟩)
private def t_x18 : Tree := unpackWide 90 0x2e2c791a17b502467a067a0b22bc7b0a05c2c7a0e0011c838004c2040026106008100097468d0200d31811702c8cf60c00b3d03003d03004184180907902251185767e060081a72061601e4182c0b9e818480b9f01801a730a0201a710200830040846145cd60524ece8b8b3e070c85913b22c28230a2e45090010820a0201a40830004810e0059745010004e20402f165d340404094ca08180465d1c040145c8b0a0a01e808b83b1647830b4602e8b023a0b859e81844161e8280a07a0a2501a72020081c8182a059e80a99105bb8e7e02462f0a2e4681034bc288c060044446030100e20c34080e40cbc28233f01005913c830042e3d0500418b8059e80802c7a06168c0b9e8185c581e8085bd08a31ec28322e167902128b851ec080021d171694f8142c22ec64f61c08da813d050310b3d830059b0096802467a066255782c7a060946b45c7f0602c2a7b020626409c828002710a025167c0601a32810b01a8096801467a06625578167a0609460b9ec180b07a0200a1a7b06011167906160447c0208858c9ec1806409c818004790616840b9e80918a4b8b627a02
private def p_x19 : Point := (71,⟨[71,6143,8191,131071,149503,183487,524287],[1],5192315549466013738922388459502101,113,524288⟩)
private def t_x19 : Tree := unpackWide 122 0xc8940472162f0e8b8b45850b022228383b052e458102e05468b06230585d160c8c5c05a30185c2c1160c3402081824044830001488102e05228180b045120c0162280808859160c00a2e8a024a34320473163234021c858880a8c7b0a0051e40800469c42848171e81802042c115e3e03002a33e030004e20464092834e42c02aa35899398705c2c3d03230baf163e0123170b0f40c8cb8583d030b8b03d0302cc83d030068e40c08cb8fa0405c14f2041a324a04e41c31014a64e824230b173d030b00f20c08c5cf61405c2cf204001388300b85a240819011a720e00b1e418080710600730a0081004180204641a01398500b0f4041ac2064993a030058f20400438810485c8cf404c49404c8d3a0302e0b3c81002cf20400138810014f60464680138850680138810680138810004e204646814a6239850d0233552c939850d02197ac4e6141203c810080e2040013881191a0494390300408c8d62029473060011c80801479023a2c221e828448c147a0a0161e4280b07a020581e81800871063b028b9ec080b0790a4276162e7b02468e2ca4b9ec08448c147a06029707a0642052e1f809e9903243589cc386a502641c8386814a658d57a750a762f460a7c02320d0294720a0161e40805879020009c80988d4a04cbd1cc086b132014a720a0340272020051e40800a79024a640bd0d1cc18c8d4a011c818014790232041a1c81800471024a19011cc28e8442c7a06110287a060011c4280b2e1e8081607a060b88c59f00834021c82869902072064a34c81621c8080147902521d17167a0292644a027302
private def p_x20 : Point := (68,⟨[71,6143,131071,149503,499711,524221,524287,770047],[1],696898306383061129676376830907394207795521,140,770048⟩)
private def t_x20 : Tree := unpackWide 126 0x629234092a108b0d56d010ff813a01003901250d1240a08886a5010410b002cf2041202240868101041c02341899490701c2da9432840e2e77a6462d1a0c02c2243802040810002810600b11204000a04180b0b91604161d0ba281874220b4503058ec5d1a2c280584509034013881004081060041c41800271061601ec1802041d0168a021d0025d1614110168a020081c40815059e80b0aa8c835040db6ac90d00a0818044169a022e090bd1a6808000a4408c811a0720a2e8c241e80804071021a0204081009901241464087fc0a5923d428317461208a022e12026408c814a072061a64081c4082c065160c2c02e8a06170523767b028e2c129d4605118b03e030320d3a0300418001408100648a301801a15140c00d46153804c494191a84122302e1514140b220f40423820b854e011962034e604760648a2c1864681cc098990d073021601e40800b448100168902002d12040494f5e46a1049286401418d00806a0849280c91b5589c8481182d160432016294e4242205a33e01259234193987014173d010c81034e4140013881000281020009c4081407902926402c529d00802c7902aa940648d627402011a0c9c428028450125011ac464e4042c3b1c2e8b062f11760b4501000281020234071060b2a0450110808a2818020244280922114045c127422c0884045140c0101221417123a22808b91892911604420228c020d008248281a011060494340220c082c08d180c34002810617005a6408b802d160c8e0bcea3028020710a0145c7a0202c884501008c8a28183508c8a70082c05d14054c02daa3008324a0235042424022808080650204040388100408080408100028102
private def p_x21 : Point := (68,⟨[47,71,6143,131071,149503,499711,524221,1048573],[1],85070623385548009427942302423063127859,127,1048574⟩)
private def t_x21 : Tree := unpackWide 98 0x3192640ed024ff4205002352b1aa82121a1e8132720e63b46812a9d068160790e0581e8080b07a0202c1140417014f4342e16466d02010308302c5d19ac08160b9e8481723167c0201a0271020460b45010b01a8088c582e7a0e0581e4082e02d14042c5c1a4080b07a0a058112042c5c1a41802cd60446160ba281858b81e41802c7b0232340a50731a0d0264320500468640a4a0132c4730e0c404c9c81802c79020011c40805971ec08010c6040d0264390700234390500408b8161e408020434020e204946810640e0b8b0d40c058b8f80402340e4240b8b0f60462046a57a3a8300408020400838810161a4082e029e828465c0a7b0605c588d140c010211970151804323408f4e8140d0218a0c28c83408730e1705879060b82c7d020d00872060581e408040710201611204c43408620601634810681190820a62026708d1d028058790225010d1cc080b044813d1a046462060043081002cf20400b3c81002cf204040388100408061fe011a964a1019280192350424c46832f40a0c482c079020b0112041602240834c4640abfc0a100808071021903409cc080205540132946a0c28008720232c41a029506140163c810cb1030ff0d02950a04004388109474588b02
private def p_x22 : Point := (70,⟨[47,71,6143,131071,149503,499711,524221],[1],81129900717973864888703316243183,107,524222⟩)
private def t_x22 : Tree := unpackWide 134 0x940869d068c802344115000401518aa6c3804d129c023a02e251c0c0a02282908b01180400820617016448502c2e5e75380c00b228082c045030008e2045c02c4d03232e02f2b94e8100145973129464583210b251722818001410119024a6235ea08488c029546030b17022818ba30b0460305808b020347459140c465c053d830b232e0f60c5d1bb160f8148c5c0f6040b460f40c0583c850160f40402c22808681027ff194af70a143832011a720e02c64993d1a750e00830100e20c5c160f40c160b88a02023324f469cc480990d621dc685c581e80816079020131321c8388c5c1ec185c2c1e808c81a1c8188d78b87d020081c8086409887212059187a0602e1ec18058790600b1140417165e3d810046439010340839010b00f20401038810160f40402c3d010c86988139030100e20464940434e41c16170f404160b8f404194a0434e60409068f60495e99aa0234e604c584046a5aa820e2555011b250414048688a02aa33240235060c35889404ca0c28040d1c4082c0448102434bc8a02dac70808d4b55080403541a664a0818020d104041a046494e4042e4a0a8cf4040468192083800991a730a001327212465e029f81801e40868013272121a047a1c8482cb81ec08b8b4607a0262044a1cc18c80d1c8185d182c79020b01e4082c07a020b01e80800469c808c924c409cc1804071020081001113d01470c8288c021a023225410302c089020101a710e0581e418480d1ec18020c04039010320a5cf60465281310d39010680220808008d1040465243408e81c00a5c8a060029161416220f4042c0528b023204069c83808d62324a720a0262643529c8282518347a020903479020021a71020029e80929902069c808c8d00473022a94971646812f074b8b3d813d06408e6040166902
private def p_x23 : Point := (68,⟨[61,71,6143,131071,149503,524221,770047,1048573],[1],170141366301059730352802637175024272009,128,1048574⟩)
private def t_x23 : Tree := unpackWide 140 0x8319235042d2494f46b102821a8ebc05465d181c2e2c0f6042e0028a0e06acf70217f468f1232010d1cc0801072060009020401060081002082060021a24c081a0720601a027102058174503170583f0111970168b062e160450301a0820a0005020c03a0b4d0100206a04180081a92020294199235062c340099208686814ac455428b19004210383402c44189024228c8b0200d102142c238ba2c188c1d8b4583008c5a2c09e8c928d624101314a00991241c2c11c5d360c460762d360c053462d38042c0451af4f01494a64c435e9240c340144c8100408540458300408106024099022105845810b05c228180588d160c006a0c180014083000148813d021a18a0c48001408500b08a060052e7b0200b09a060760a5d18043403283060100d408302c05d32040082081800d41830002810600169902004254101058b822808041a104040b0228186402104040265281a82120206840830842c22c181a041830020810601209902034014107002240800840810020810200810040816045010080d20828020401020081128d9201628412008d04101190d0028212230d16116042e1608a02230d1611404321ac402830206810410102c089021900a5d1404f58990340a0c28325c0b448105c05a24086402d12041a004e2040588c928d3903058113c811e92988d0283060088b448100885a240809eaa9992350624344a7ac40a10391802d1414160468a02765c388b4601010191a830e49f2040d418b00108206320d0418306804204182e0b09902461782d1404005a240800b4481000281021a940abfd8805ea1438020408100408680810204020204085402d140401116890632002410300148a060a0b87a020088b44830b011228080895246bd41030581122808014351605240ed1886a0c18c41901410100028102
private def p_x24 : Point := (71,⟨[47,61,71,6143,131071,149503,524221],[1],9903572152296839089415486733,94,524222⟩)
private def t_x24 : Tree := unpackWide 135 0x92640872123225021a419119020daa4a841611815d86a6c18022169a0600291a6c1800526c180104040019205287a3504241af40894ca085800b4483000a8906170b04503170b0228182c045030010810600b2226808c80b11e8d41090a978168c06016174583003881190262344a831219125c1141401060081002080928640835041c32f708d00a104802043405ea50821e462c04501058089060d008408305416744d01058089060b08c45830008810a00b1120400b1320524680b10840e0081040404020808020410100808102020102040202040802c448100b089020481140494c868028206002102046468c4092a0c281a2411404940bd1906a0c280d01102040042040812044811082c2e8a0262352529e81410305405a24080b05d120c2c5e5c3a8b020232c46a4a542030585c3a8a0202c11204118146a2c0801435140555e8c8c40a0818f4344a050404640a501a820a0010d41013d32052b6e11a84020050d448123874592974e0500506a34d070208b5e4d0514c013bf8b278098af0222c9a0a0041021446bc5822c080b04483095e2e08c022300a5c9a0605806a68080640492062a00b26418595471956a78080c4c81410325001328206168405d18042f0286a34d0301a310249032102c2e4c830b425e2e13604941a0192821a46088b25468305882bc6a2c285f035160cbe8e0123f8b4785002cf2045c8c0f60c1603c8302c5c22809c81181458316d30051a2c19284a305d16140089020d0584501551a016264830a1a640090414c46992a81da8606190024101000482020011a41010111664f404c4c80434830a1902069c8198bd32055469d808004c2041a011939030028d3c810010d204097c70e9716c51805b468640a5210192bd020d324181011163c813d1a190120c18940834c9c80834320529cc0928640989c8280e97169514044a1902c4e40405c58890202e2c7902
private def p_x25 : Point := (71,⟨[47,71,6143,131071,149503,262111,499711],[1],40565027740378290262776414763653,106,499712⟩)
private def t_x25 : Tree := unpackWide 121 0x7a6408e42c00133b40abfc087fd28d02430f190206b120c582ec40a8c9a060014ba6c282c044810b005d3804340bdda043fe94cf942893101194a1a8212190046b14109000a8a062e2f01518043464017a830e620434194187118b1708a02058b8448102c5c224082c5c11204162e089026232008d41830020810200810204008451a28092b10699aa05061432940234820a0b80b448124994a011a8302002d120525880e132946a100800140890021a94ca0c3800b450500128a0200129a024a004c8d41850d32005ea0c382c04481058089020b01120401024a004c8d41830080810203402410101a05224080d00902040c8148a023204069040c1a00481024a046819410906b102644a82124a32020d4101013d321a958a083825183445030160890a020104042c1708b024a3d1a04cb141850241a22809e99024ff620768d4a850632c409283504140206881020103440810481a224080b1a1d45010160890205c0545010014ba28098a50235ee1da650c04340990208280024101251a04cb10830200291204760e8b174d850f422bc2d3c151c1a1d164d030b802a281858b81140c2c022429791858460300340a040816bcb845030160890e02c114140102008100108206008100b04d010320513805dcbde844593a04640d02208591811164583058c82e8a062a00b448304af0d11a2c1817011140c058224185c161140c1602240988d004c9041434c814b54c5ea0c18c811a4a1040c0202040800241010088b3d01191a00882060d02072063294681072020d00472060029e4097bb074b8b4581491a0c8120c18cb10206906040222cf204946c9f384c8121809283204720a01d2e2d14044a0c8139010292e2c8a02017167902
private def p_x26 : Point := (71,⟨[47,6143,131071,149503,262111,277183],[1],316913770079141677126200210579,99,277184⟩)
private def t_x26 : Tree := unpackWide 93 0x4a1902310d011166b020d0119310b00098438046528d32050011a630a02034cc1c16069020103081008184080204640234630a00b34815532011a65020222cd404016690200b1e418a80b1e81802045c051a818004c204340418818c8d010c40401469024a340232721e4a064bdaa6469cc48580c9e81848079021e991a9409cc48004721a369e809d4080167b027a325502770e0201c40802040102008100408020412810d39870d0c804e42c1603c810d02038810080e20402038810100e20401020081193d021a3987002cf2041a004e41401020081004080027102011167a060052e7a06008102c3a5cf4042e148b22818a8059141401020902e458300408064b14a347312dac40237c9d8486801327212165c0d4041603c810580f2041603c8101018408020401020011c41802046400a53905108163d01108163d01002cf2045d180a3d0302c113d010d32040e41400a3d01251a640bd623a810028f2040143c81194a0d02640a0051e41800a7c024a34c804c60404458f2040166902
private def p_x27 : Point := (72,⟨[47,61,71,6143,131071,149503,262111],[1],4951795522137947145508826703,93,262112⟩)
private def t_x27 : Tree := unpackWide 106 0x2aa51a027222000817163c87011163d030008d39030040d38810222c64f40c01434f40c001388505c0b3d050008e4045c250b3d050040d38850160f2040582e890200c414018c18580d60c02038811701b40858089e808088b1945050055e1a8a060110b448319128148b022301435140c0b02e890a0b80b4505000882022e1281514140101a811a0083017168cf804005a281800440810160f4040582e8a020041020c02c2e4d8101605d320400e41400e40c2c03d0300408b807b024a0b045140c002a2418173205470106a8cb8b3d051c9497163d052f150546026ff47857700b348a380804459ec280167b022a0167a062e2407a060b01e818b807a0210888b1f01809119e819080a2e7a061a01c808e4525c5914145e84222c8c0a048a519160c2405c8a0a2a0164503173b0168b02097605d1a04171217a2819080a1745050d008202155e02d140cb425182e8b0615058450110844168a0a0a81519160c460a11228082a051140c0483d03150143d01001401324aa640ed20c4989912813d41070ec3a5c5a54d830088b194d03001578d4d03000b4c8300054c831d97460153e04c5286409ea10186468049504149588d020ca0c19e994a040d4103000281020028d44816d4a3432058a0c198c932041a9506041635465de934058492640ed21019783a5c5b1450100b8b2240988946811c81805c59120405c588902
private def p_x28 : Point := (72,⟨[71,6143,8191,131071,149503,183487],[1],9903574853975043704921900523,94,183488⟩)
private def t_x28 : Tree := unpackWide 103 0x4c464699478052e358317888b1ac08050d20c160690612170d8044a1a04631200a5c7b0222050d40c0046102324a0234c4147a940b11a620a005348101a02610200535810d00462020c808c42435e808c8e624c46804c8e42c01a04e434010202e167c0200810d6265e86406008109402620200813d1ac6a804e61c34080e2142e241a4085c481140432034e4040013901003c810081af4e41400264e40400e204010206b1024a720e010f469c87804646872020b02e7d0600b3501002cf21c465c166c02232e059e818162e350300b1a4088c059e818162e35810d010c984380b16808c814a1482868119148280114408008c20401024a058834c4040b0b9a4082e0b467a027b540834c804168c443e01250d7a04c4e6042ebc143d8100a2e3d01022163d050052e3d0305c1578f60c00a3d0501018808020c2d180f6040145cf40c1603d030582e3e8119921a04640e010308900868610e0cb10234c61412171b008c86b1013103491a0294c98c18058d204008698408010d3081013294c4698828462c44d4043404cb14a620a15230b34810680994a6302005350125320588698808c8d620231830d02943262061a04643103008184086804c8c40c014690262f7099013281000429028cb9ec08cd5311a04ca0c4617166902
private def p_x29 : Point := (72,⟨[47,61,71,6143,131071,149503,196583],[],1237947306202898852910359453,91,196584⟩)
private def t_x29 : Tree := unpackWide 91 0x11970b3c870b8e8b1a428b80b1e82802971ec08a80b1e828058d204120ba33d83002cf2040b111a818014d80c01023b41465c59ec182e3a0b45090b80a8c8a0a02e0a45850580f2042c1708c020582e448315a6190b23c1876022ebd1814005a24091978171d160c2c6523768d0e00850028f4040052240800240872f074168a0a0b0ecb9ec180167a061601e4085c3b167b0600810350b468a020410b469a020009021400132810617874169b061182e2d140400099488102c44468a0e0687459140c2e014f40c2c5c0f40c2c0b8f214bc8c2c3f030b8583d050004e204000a040816bcb87a0a02c1e4380b07a0a0081000281020161e818020402c228080b87b0a0161e4280047206008100588a0200b1e41800241010640a2301afa38111394703110093d03029703d0302c5c3d030b8583c870008e2040012040802041902973d8301a3a2cf6045e1622468a060b99029160c3b1634748b0202c44450308d28b113e810b76828cbc92281846525c5b1458305c74592a3018014351414005a2418005448302c089062e0b5e464601018990282064a00265040c2d09d82e8b02
private def p_x30 : Point := (72,⟨[47,61,6143,8191,131071,149503,218111],[],158457334753150454655329500621,98,218112⟩)
private def t_x30 : Tree := unpackWide 60 0xd46167a0e04458791262460a5c7c02230b811e828035e9ec0a28b85bb1e818bad0b231e8185d0858da04bc8c2e048a0a006bd4583059797463e0151462e171c8a062ee51859791a0c1684b83e03064a8b0fa0c0483d810050d3c8301a0139032d05c04f805563948d462cfa0c2cec745c8b0a2f7a8c442d1a140b32292e8a0601a3a2d140c004451a2c1800545030b008a061601120c6406882060b07489140c023168a020c8b291745010b022468a0a18a3052e460300422bc8b0a000512040052a8b061600d4503011a19082064605c4683001689060b81626c08462e0a450305c2c22418a82cc845830481a22c1800945030b017a2c08b8a40a3624583058745d2a2818b81d1695140c165e231cca2c1806805041402ca4ba2c1808041030b05c22818231611614058e97228080b044812d02e028c02
private def p_x31 : Point := (70,⟨[6143,131071,262111,331711,366973],[1],19807092940266675043967021079,95,366974⟩)
private def t_x31 : Tree := unpackWide 134 0x49326204a81c320234a624013234a80401061217168086802510a0d0132520e068094c28059681802043404290325020a40c4a042981048ba32d0119020d29030c810d2901310d3204a80402972d0101018468191a04c414008c98848c9e810d32890c808d62631632010c41c9234f409902928c8694c0802071021a644ac4c80c2c0690202030810581a418162e1ec08170d80417231ac081a320472060041c408080c204018408480d204652404640a010308100818408020401021e991a04c604160690612170d60c010232052d56234cc1c8c582e6a0a1702cd8141a06206010308302c5c3d010061060b804d60c0583d0300428004c204002610605c2cd6048cb8166a0617160d40c3406206010308300408340529931890d004621a008700218408080c204010200b3503006102020310b190262188185a30358100818839280831030b4206e02058348102c1a408040c414340418408020c2040102008100818838340990c814010610a0203081006102008106813218c18020401020d320232030041881802041a0098c08020d310700b1a81802043400988298810c8c414620464650602c348100408349404c804940264698c08245c8cd404940bd191a63061906813103249962340998080294699310525623204698c2834c80a5310500468c988286802308500818408040c20401024a1a6404ca0432946b1026206069902310312869902620225013234c40446052e6b02175e0a8cd60464081a610200888d60c002620616035030905c6902
private def p_x32 : Point := (68,⟨[71,73,6143,131071,366973,524221,1048573],[1],649037683086168651035214209038161,110,1048574⟩)
private def t_x32 : Tree := unpackWide 98 0x4251ac4e42404c83524e6240d190139870008e614010200810010d390500940a08283432947206008100408680131030d00262020043649942031903404e41400438850b00f20402038810100e204046a50c8e8247646093d8303418808093fc08d614a6702aa046894c804008610202646b0bd033ff3b050d128cbd398d0c98808d398d0240f404001390b002cf204048b9ac08153b127f0200c20c018408002720201a01410d001689020242e7b0216017450523160b8fa0402e168a061900435040c00b3c8102a3b128f020021c81988c8d251c81808071020005041404038810d000a040800271020083081054093c810081a620a0083081034013983004098810d1932050c8d0098829880c93d1cc38b80b1e80801069d01868009c4080d0710a00810d62644a3903128d3d3239810041840864698809cc2802071020689079022102a7b06068027106054094481108583d8106832c4e8040d004e41caa349408e60c250d32620231023294c80400b3c810c8d008e40de5e8d49023a01032046b13909253204027ffda730e02c1ec197bb462c1f80803481008d1e988282c1680aa811af2f4c6051c4614b8f80402c89a408230a5c7a0200a8c7a024a49320472060d0087102
private def p_x33 : Point := (71,⟨[6143,131071,183487,262111,331711],[1],9903573457259011981242153501,94,331712⟩)
private def t_x33 : Tree := unpackWide 111 0x25017a34a424001193102520e32021a310f058173c83005973d050034e6040403885002cf20c005a2808680c9cc18240790202190d3109000984080834cbd310701034611200864c404340a50630a7a046524c60c00862060085004080204f408c9898c18010c40c2116ed79bc08041a310301a02620600810081a620217230abcd40c2e0b1a828b858358102c1a408041a64c60400261062a118b35010d064098418540b3481052e119a8382c0d2040b0b9a4382d185cd604160b9a828020c0434184182e059e42846059f018002710205c8c59f808b80b35030581a418680c40c12069020222cd60c0166a0602c3503006306008102c1a4197a1161735810d329294099038c811a4ac4c61c002610617058d40c0b069060b03503006a021a0419310719002620e00c204046818838086bd0c614020610e00d40c00461060a82c7a02160348100418408040c2040102011a0c4046529e8099008542c34813d1a04326202008699310302c1a408014d40417029a808014d20c5c8c0a6a021a64f40a532030b8146a0200a34810347459a8081a1659024a647a04c61c5e343a2cf60c0108a33d830014f40c001388308c2e14fa04c46f99294099428e80888d60c22029a818b82874d60c54581a818b89460d404c5281c2f4c994094868e8b3501068026102
private def p_x34 : Point := (72,⟨[71,73,6143,131071,183487,262111],[1],154743801770135627394865053,88,262112⟩)
private def t_x34 : Tree := unpackWide 106 0xd7a9464c624001128d0131070946e102640a020d313272161702a31140400562340265e9c83834092b132730e2e160c9ec382e07b020009c8282c0790605a3055140464b81ac08b8009f0282cbc1a7c0a0041c41805844810d0190082c0a9e818680c41403466020d032810340264e42c00b3c8502c1a40800b4501016264683a090004e80464046839870b8093d050024f20c150b089062e0907a060b05c790232160d40c010a06808c20401038810092839050100e40c3406406008300b1a808020c40c658811298c1803101230013e010358810e60c02c3d811900139050004e40c01061603501068c804e40402e2cf40c01634f60c02038810d01064e2141a020e40cf4370814a3b810680864e404069901398102c173c8105c0a3d010052e3d01194a920468e60c004c8e4040143c8103a5c2cf404644a04c4e41c5e1d2e168b060222c450300297228182c035141c1a020c18020408301604c810160aa28292a30b1d9f4088d78587b022facec014685058b8768b0a1a01cc18040710600810404118b0f8042cb9183d01250c813139833d320d0324e60c6528d7a02c4e60432250239810170b3c8100b1321a620a4a311a02730e0b14a3174581250c81313905290e970b3d01554a190324e60405c2cf20405c2cf204c405e990d3985058462e890262251a02720602e167902
private def p_x35 : Point := (72,⟨[71,73,6143,131071,183487,196583],[],38685901244610835409635303,86,196584⟩)
private def t_x35 : Tree := unpackWide 59 0x5e6a8c5cd61434c804a2140b222c8501644b60c2c0b4142e052d830b8b0b60c0b0b40c160b2142c0b40405c59ac08485c59024616445a020d46522cd60c0b111a828014d414002610601634831708c59ac08020c0166906020308300218428058d40402c3d01170146a060b03483210b3b2e6c0205c2cd20c23525c2cf60c173a2c3d830052e3d050580d3d070680e61400b3c810040e20c0582240a382d18a9f018c8d03185068b06b0a00130810004e2041a04184181a041c808580b9e4280b171e828680c6140106160358100818418020720205c2c7a0608c2cde042cb8466a020640469c41849d91af2e7b0608c5c59ec18170b3a7b06172316bc7b02
private def p_x36 : Point := (73,⟨[47,61,71,73,6143,131071,262111],[1],2417885080005552675345273,82,262112⟩)
private def t_x36 : Tree := unpackWide 121 0x16ffe13d0234e63c1880988380b8d40c0e97766f0261aac404c60c05564990d39870582e69027a052588d1cc18161d2e45010582e224086e1554a04ffe64ec1402069840a48daa7a64087fcec042f6699d8b3d831905c6a0a0d004c2140d059a41801111e828014b9e8180d059e41806859e828160c9f02858069e838002720e0087002c89020011c408280d604010a000902041403d8100418280d40400139050042800240810500f60408c08fe04000a081808c091e0400d39830004e40c0011a83020081c82802e7b0a0059e4080027106002d12048c162f3d810014f20c2c5c643d030160f20c12068f40c00234e80c04034e4042c64525cf4041a011841858c9497627a027a250131091288cb9a81802cd20c5d152b5462cf8047a2502620a18c93234ca14c5e52c91a04ea1d252b6997a04ea1401a745a28180048a34583000282061601a450309006a24180d005080c2c0224098a500991c8298a532011a73061a94c81072067a35299029274020011a72020b0ca92e45013d0cb10239032f034e8b3d014912bd1a65020262aa6469cc2aa8125491a7306058c94974501058c85c89023d250131030131aa6708d398555024b2468e40c0b19525d8a28082c645c44810162aa6434e415540a5491a390302cc85c89020b01120416765e8cf40424988139050043ff24c409cc1809e588c8d4187058173c8149023d321a8306058a518ba68082c23172640868043fef494ca14282c07902aa34929409ffcca1408aa63b409c8280809ffde8cd51a82120161626469cc2a4809e991a720602c465d12040b05c89020b01e40b081554a1ac5040c0b0324c8105819132041ea50262023202dffaa63b40a142835b5ea5327306aa1a9294c9cc080432347102
private def p_x37 : Point := (73,⟨[61,71,73,6143,8191,131071,144383],[],77372081868494944723964419,87,144384⟩)
private def t_x37 : Tree := unpackWide 103 0x34663978b3d0d000405aaf197a7b1a01634870222c6a020222c7a0608c2975e7b0204458d40c0286a0623088b3581001401225320239074714a30d628c0e0222c7a0a08c2971f4082e5e1519ec0801a088b0ca282800a50d410302f0aec6a3008482235030b80a6a060023083068166a060105cd40c0106162e46350317058690202e2cd20c088b1a828052e35030583a6c0200a5cd40c1606a06010308302c0f20429461ac4f60c11160f214088b193d81150e8b2d810b1aaf197a8a0a0b14a32e7b060222c7a0e00a5c7a020b82a31e8182c0b9f0081705467a060b01e81804071060581120414a30d628b0a0445865141c088b0ca2c281e996205040c002224185a102ebd14045c05466a0a05835030b05c6a02001308305c166b0616230d60c3a161a8180318300418020404458ca2c08a83a2cd804088b0ca28285e222c65160454ec7459ac080b8b34830b14a32e6a0201523518d60c5c520518f40c5c594918f40c8c5bb292e3e030b8745bb3e030052e3d05118222cf6040165cf204011010d5e467a062e00af23450317166a5e468a065e2c6a8c5d140c46292e168a060b8e8b1140c058888a060008d4103000281060bd1868b45030465c052a2c180b8b1120c02e2c8a060b82c4503238b9d8b468f021a7a0588c904142e01233c83170b17a33c833b2e17057a33e01232f340c731aa8b02
private def p_x38 : Point := (73,⟨[47,61,71,6143,8191,131071,149503],[1],154744200441156323347218543,88,149504⟩)
private def t_x38 : Tree := unpackWide 98 0x79332588127f813a13000400a0090068c40991a621207409735030b0745cfe0c2d1822bcf6140222cf60417014f80495e98868139093132f49404e41c0b0e8ba2818b8bc3a2d160c160451a2c180054601314a35e8c8139872532358808e41c94681190e41c94c810d313985253234c408e61401020081004098a51a0464730600810040928d02641c82800a7902251a04c989c80800271027a94c81621a730662946bd320272060009c40989902943472060009c4098a57a320273021714814646010d4b24c408e414f46c925023a0305c3a2cf2042e02cf204c5e92868139813112811a62060320469c80800879020045c790a0028cb9e8185852465d140c8c1497168b061707459160c0011a820a0020d408100028106125e1a23450302e02228180b044830b82c648a060069120c5e0b812301802c450317118230182c2e1140c0b0b84d81171a815e8dea2c080d059e4191dd4d1aed78b46011540b13234e41d24aa4a340a0c49ea5188681410702c52465d340cbc1635465d380435ea518812082a48d622502418318a5320d02820a624a646805040cc52bd32340283026325299068141816d1af52f9310285027ac44a1a0506042e4102bd193604c64954c8120c2b0b1249902420308c1716890200b8b44815524928d0283027a31026469c818005197450100117224080b698990d410749027a3234820a0b9a815e8c9a02332589e8d0241035532f4c4681c283021700af4626809ee16d4a3405040c043fef58528d024ff028302
private def p_x39 : Point := (74,⟨[47,61,71,73,6143,8191,131071],[1],75559197020825077786713,77,131072⟩)
private def t_x39 : Tree := unpackWide 114 0x18ed490234e46c001002990d1298478012291a8c6b0a03408c21c02869062f170a8cda04088b1a808088b1e818028790602c2e7906017167a0a00810058d3d03058b83d0106408d1881858745c7a062e0e8b1e8182c8c8af1ec182f2e1519f4080d465a0a002510e0b9d165a0201659062e02a335030582e6906120ba336830059ac08591949735810022c830b02e69062e02cd20c162e746a0601644d40c00a6a0600230830059a818582e35010035e990d4a520a0046944280ed4b2434ca141632a45cf40c5cee999522cfa0c0048a33d8500d0139050010d38830040858171e8184a302e7a020011a72061602e7a062a01679060905d19e8180167a0600813d321ac40988398a501323107314a6404698c292991a013105014a646bd9265066294c8d02f4c60c323409298818020400261020294c8d0c40cf40a53236498c098a5013231030011a620200244d204f588d014a62067ac4680a531813d321ac4098c08329408d3101016236a8c988285d280519e808cbd6206a8d310306a50098418190b348103528c988186aa814a055fe64ea0c2e015e468a021a64058929c8185c0211205dfedf052eecf80c118b9a808620b5e7a061aaf17467b0a0a518b9ec180b859e418583a5c450305aaaf3a5e9a340802cb9e4191afb55e165d1804250b466a06162f2335030232e6a0600b34831717b5462cf60401179632434c60c069918808637c14b9ec084af434c414623294698809246588131031949da358a53a836d327b846a53a010658928d390100abfd8e1491a7302624bb524087fc0a08189466abd027202
private def p_x40 : Point := (74,⟨[47,61,71,6143,8191,149503],[1],1180613563955080249233,71,149504⟩)
private def t_x40 : Tree := unpackWide 77 0x638648132631e4a32f5895848232e5a060340944185979197350101a8cb41446172e8500b2c850b82cb40c02cb20c01061a0414418545834810b8166a0a00b348300419097036010582e6b0600c20402cb20c8c5c166b02004694418b9780a33601069299290703234a6140681290519004620e00b1e82800471020081a71060b01e808c9e808c80c020610a01068c214004610200230810040988d004c60c352810620202e2cd204940d02620a0b08cb9e809281a04c6041a4a64ac0cc404646998282c232e7a024a06813103017166902021a4a64c60c1605cf2040d1928830d00a53262061700919e4083b16bcd404250b466a062e3b16bcda0449621a621692311a540a059196c0825025206020c8d310531020698818160b9e4082c0790217178b3501058bd19a808496234c80c1ea50262060218991a720a7a04191a7206058465d12041605c890224b1021ff1a640212bd1a5206034c9480832c52813101006902
private def p_x41 : Point := (74,⟨[61,73,6143,8191,106783],[1],18447037573638969777,65,106784⟩)
private def t_x41 : Tree := unpackWide 61 0x2562f434a63c1634490a059725050164b022e0596c08b8051968182c2e590646162e5a0200086994a290b02cb8b2142e0b2c850b320b9a4081616418020c010217058d2140b069a828059735030b02c8105c026a0602c5cd8042e0b326e0200282c68b20c5c01466a060b05cd20c8c2d68b9ac080234c9482808c434c41c2e00a33d8302c173d031700b3d030580f40c010201034c60c34940264064a04f6a8d3283253204c464021a946204c40cf46894098c080b1a8cd404340264620a230b1abc7a020d0132f4c6045e0b2d010ca501290905a30b405b4087fcca5c257060699148186804c8c60c2e0b463d010ca5012a030d01324a620a0d013253060b85a334810b8583c81190d4a626306190d4a54020d32945202194ac45202
private def p_x42 : Point := (72,⟨[47,61,71,9343,36857,131071,524287],[],1237944568264696532021019523,91,524288⟩)
private def t_x42 : Tree := unpackWide 138 0x5b50bc95e7a0a0e89459e84846151c69f008020d1c8481d0b1e418085c8c7a0a2e02c7a0e02c1e818020710a0041c4080b04481058b83d0700b0f41401020009c4080587a0a008100408485c1e8180b07b0600850080e204020204082c2e1e81800472060041c428008710600810010810201765c8d29f409188978b1e8186815187b0e0a232e368300218439182cb4da0c5c23166a02016350300408485c350100b4694f40c7a5c193d05064583d890008e21c2e16ed78f40c0053c830029a4085c2cbc450300680a080858171e80801144280094818020c2c2e1ac08008c40406863060a0696c18340132030b01a40828343485028346a06028347c02050687a023116069f028322c5a06321a14c1801144181a0231010c8b03d050c8d063060a0d168180d0231031711811b00888c83583028686906028687a0201190d31810320262062a02cd20c34481a808190131031501669061a240d40c02cb9a408320434720a0585c790a058ba9467a02625d78b3b1c7c060b4622bc7b0600b1a7a060059e428280d40c020388100168a0203404c40c02c69061502cd40c2a46bc59b408640834720e251a01310502216690a01518d40c0166902014348300098418b80b37010161a418548c58d40c122e1a818059735030059a408c4692813105022166a0a014350500b1a41858168182c26810052e6a0601441858545c06012348100a1a81802a337010161a418548c58d40c122e1a818058d40c0026106322c0d40c1a0a60c010a40c0102323462047206728cba3811ec08220b4a7a0602844c9e8180c809c81801e41859508c7a02
private def p_x43 : Point := (74,⟨[47,61,71,9343,36857],[],18014636215501699,55,36858⟩)
private def t_x43 : Tree := unpackWide 83 0x1905af2d090b0490e0b0940c0210408581a5a0a0b0b9641868585a0601069440834025102020d218300241062e0b248102e1669167614b919680874165b0a029546350300a5c6d0200830582c811a85c59a8283a29167a0e0b01e4284894ba31f418012a8c7a0e0121e4382c119e8180167a0a0021c40800b45810581a418580d20c0b03c830028f404bd1824b8f60c2e058f40c2c03c8305971491a3408004710a00810b02e3d010049a41858153581170b32a46a02490a451c7b0a069d1635010642971a8088c14227a0605990d2041d059a438050d4041922166c06161a0d20414441ac2832145a0601659020145a06014b96828020c0102160b9700800235a85bd5e6b0601221935830021a610601434d40c5c009a81908b05cd20c6448b86a0a02c5cd6041a16466b02010d2085008b92c18582e5a06008700408021440804144185918b964182e165906059716c1802045c048cb6041a464b02
private def p_x44 : Point := (66,⟨[131071,499711,1048573,1572511,31178647],[1],2596148486873473658405436743825391,112,31178648⟩)
private def t_x44 : Tree := unpackWide 127 0x62043252164a0214c48021445858168280596c0802cd604010e0a0b97408011a510202c3481004290500864a2041a024a62060285cd40c0166a0602034c204010600430810340862022e05b06010510605835010162d831102e03004180a1734810342983068298103408a42c0528d0a41c160b21402cb2040166902013214818012531051881a630a00b34810059a408004c2041a6408620606810c404010a40c2c0b214160b404160b9ac08059062e05b0601051060583481250d022983235e2c2d0100b2043408c8a434029850042802040102008300408083451120d3205e94c4806948382816818020402cb204340b2d0100d290500b2c8100128813101a620e00b348100098408680b348100468a20c040a204640868a4141a0429030191a610e00d30890465c59b408008c2040102001308100098408004c204023464610a0086a5310301018408080c204020a20c013218808052868c4042e2d18b604162e2d010b8b232d0102c2c81008c8d290d0162d8300408caa81154480434510a004510616059020205102010510e008102c2c8300408160d204021a288702c2c850162d810161ac08021441928043201004346302230597408165c5a0602c5a06015018020c010201191a54065e165c5a0205859020b059020905902
private def p_x45 : Point := (67,⟨[71,13723,499711,1048573,1572511,4194271],[1],2596148617300409718946353038837349,112,4194272⟩)
private def t_x45 : Tree := unpackWide 108 0x320d026216048348521016690602c8cd61c0d0a614010a0d01144083404308100418008c2040d0a60c01060d010c204d5782e6c0600b3503074b82cf604160b9a8291910bcd61c050b2140b0b20c040a20c2c0b4040b0690602030830b01a8080a16418160d20c540b1a418582e3601004184182e141e8088c5e2cd40c2e119ac48161643816164080214408160d2040b0b2140b0b2040b0690200830850161a4080b0b9e808020c20c0583c8100428850040809168180094418ba305c06011a14418165c3501191ada05898c39e81490d3107251a02188684617358b02e16690200451020013087088166a060285c021102cd4043a02cf604002610a02c348102e0b3c810041805879020b765d1cd81c011602c5a021a004c2040d0098408010c20406804e204068a614010a0105102010308100418008c204d4165e6d06291d9737030041811059e808845970d404058b2040166902251a0431810901a4080204358810c98858a82434830aa312bc6d0225020d310705c4919a8081a0431030b01a408080c2040486902da340990c80401021a020c2040340988180c9629468ca0c160690202321af4c40c1606902
private def p_x46 : Point := (69,⟨[71,13723,49141,131071,499711,1048573],[1],2535303600813577137176543989719,102,1048574⟩)
private def t_x46 : Tree := unpackWide 103 0x68052bd310b0d008c98839197028d40c2d19706a062e160d4148c444a6e06014348305c1464f8040b525d89ac18050d3507310f4099c08004c604001398100218818b8143581011a6232620662046864c404b434286a024a62640c93107011a2529090004c81251a530a02641a520e0106948581a14c280214020a20402061020083001184080694848b817c282c16428020c010a204010600830810582c8302c1b40800944386802520a011a1480804c834c40c041a18408020c004610203404c404004a214020a20c010d18808346404c404068a4042e248cbc040b172d0100434a804051955e2e830b170b2041a4a04a404040a20c160b20c5c5a15e2d01010d31298525320354a6140469925290502c5cb4142cb82e0100b2d0500428850162c810161a4085c16c1802144180b0d2040b0b20c2c2e8cb40c16ecba32e8106808a40c011929011916542c81250236ac92a01001454c814d204340829050d020a2141a0428852f150264b80c1a0129050042885110b0ba048cb858b404010a20c058b20c008a214160b20c01020d008c4041a0464a4041a0428810102883058d0b204c40bd191a63060294c468c40c1606902
private def p_x47 : Point := (71,⟨[71,13723,49141,131071,499711],[1],2417860845943560569628003,82,499712⟩)
private def t_x47 : Tree := unpackWide 104 0x9408c948498869901310f09460b9a428aaf16643585170086a0601030831716179a818058d414004b9ac08004b9ec0825186974180b168085c72e94e8d80c068118828340231050502c8317058b40c8c582d0300408b91828d80400911a81889180970088c021e828680830851502191b418241a35830d004630a1a040c20404061060503483006206160348302c0d3d01068599526a0601069d3583001226a0600535051100a6b060503483006206165c0d40c0b05cf4042c06906160348302c1a818340c40c01061060041c4082e059e4185a1174a1ec080021a0118448163434812532058bd1a630a8e2578d3a3581011a9465898c38698990294c4241097026a0a05458d21484b8b06a061516a436030b1706a0600811197091a8285c58358317028690a0b2e0d80c040620609035810ba3050f404465c586a065e163a3503118446e060b828d20c0b828fc0402c69061646173501012346b06461502360300418160d204c40a51a32620a19010d3105190d00988382c2e3501034026206188d0132010cbd1a02630200430813d4a32046988282c2e3481128c811a63020d190294c6041254326a02092a32350106428d1ac098a51a0264c40408829a80a4990d0231830220a6a020899053481074a8b2d010a4a859a80832045202
private def p_x48 : Point := (75,⟨[61,71,6143,13723],[1],281495943249189,49,13724⟩)
private def t_x48 : Tree := unpackWide 138 0x550162430e0099208906809045848248100a4a02011a2083011a18830086204014b404c4c814a4202623528862cc4680bd290f028d192c830012c8302c2c831742b458b404946816244120294c8694c38021a520a1605a021a94025606008103408a21c013234a4142c0b40464c408d29810132358a5290517014b6040d0264a40c010200251020b22168080124850946224e02010820c5c244902028d16818020c24a82e8100441020a859641a3a1229414d61c22059a4480516c08480d604bc74166b0202910d40c0286b020b220d21c540a1a81824b83503150586906020310102c1a4188cb828d4040b22746a0601488d40c014690642170a3601454654286b06321644590a122a164380916838053022e0916808b8245a024224545d060915164290971216c0888245a0601052063234148185c585a0a17058d404160b40c008a20444242d0302950b40c010605859064624168185c1681816164180b0d4041a845a92d810004cb1029554c8251474a8b626b0639222494d60c15009a828090d2142d0af3b2e6b0a320b173483231a059ac185c091bb360302c1a4180318500408020c01025e2a8c2cd8045d0afa6246f022e090d20c8cbbb09526c0214950b7a7a060e8911627c060021a720a2a01679064a84b8147a065a64bbb051f808c8009c818bad0027b027a6408d4932051281321a620a01434d20492640bd1a630206808c205b46990385299018010c20415162c810542c690202c94043204620c34644206010d20810c86908089409920830d25192903008c8d28810188305c4a023d63540948180094408cb10d21830d04106010694818bb50223360101a4202
private def p_x49 : Point := (75,⟨[47,61,71,73,6143,8191],[1],576475322693998503,60,8192⟩)
private def t_x49 : Tree := unpackWide 109 0x30813ff808d7a63360d05964282e165c0a01659022e0b5e35011701461ac182c2e35031702c6a060b0350300098408002031dda32d8303416690a35232e2cd414522e2c6a0a460a2e1e82805351f008110b35830059ac082216358300a2e6b02148b8b1e8288c442c7b0a0011a71061205c7a0609760b9f408160790642ec2c2e7b020e858b9f818050b9e81834021c4091cd0d76bc59ec0800af64f711166b0a0d32ed78d61c01465c6a12004b978280596428083234c20401021605cd40c02069840801465cd61405c59a4291817167b0a0b05c790200b1e818191716790202e2cd40c02c6a0600130810b0465cf40c02e2cf4140163d050008e20400138810058f40c01034e20401465d29ac1858465d29e8180b8b327b0a0161a7a0a0320272020190272020161a7a060b8bc09e80858465c79062e2c5e8d89e8080234c94818b80234831716119a419797162335810046a53262062e00919e41919700bb5e7b022ec40b350505995e2d8131166578b60c4a1a8cb60c190234a40c2c321a418b8b12a3350100240a5927a52161702968085c0bb174085c0bb2581014af4c4a414194a420a3119210301a41060206944182c325cd204194a42020163b5295808052bd21010222e39a808042eecd404021a94a40434087fd840b1310900c919290300b20446052e6a02017a32520a01640802f4c94808034811e804a4040146902
private def p_x50 : Point := (75,⟨[47,61,71,6143,9343],[1],9007562493297903,54,9344⟩)
private def t_x50 : Tree := unpackWide 108 0xcbd02521a0162646948998991a04087fc651e0d029648c634623408a614041060088204958810a40c4ac408a6040d022905129902298706468a6041a0464a414068a4040d023262020148080204052e2e81190d0294620e170596808a816348106808a40402cb2043401184080464694838682c5a0200991a5206028b96c08142e59027a36a99025312320b2e5a062e641659060205106090348112817a34a8143404410201492041a0241020088204004610605c58d4040166906420b771cd8040a2e2e8119021ac4620a0d023253020d01144080b168180094408171659060165cd4140b0690223178b358302c1a408059641858465cd6040b8b2c830b1197766a0602e2cd40c02c6a06001308155614a34098c585cbd18b3501494b5588d02630e0588cb9e80968591973501032046106314a3204c40416232eecf20416465c6902c2626408c40c05c59a4080596408026469481802cd20406814a61021a0940c0b8b2c850882c6a0a01321a31030445919a8080a0d20c0b171a408442c590a050590a465c16590a0165a02171616418bcb8b465d020025106058590a0d0c94c182c16408020c1a02410600451060083004080a164188d785765d0200081041805902004820c62f404a404c2049fe0529931852501669021a62025202
private def p_x51 : Point := (75,⟨[71,73,6143,11467],[1],281491907961633,49,11468⟩)
private def t_x51 : Tree := unpackWide 76 0x310d324212194a320a4a0234841c0a12418242483008d104185c2c5a021a64c4094c488c8b90b360302a1669021a0464520e028b9680868192c4c94c18c81311a520601051020285902088596808c811a6252020165902068c808cb101210b009925288d0ca50234a42c5c142d010442cb60c004a2040434c86116010d32310908c145cf404040d18839180a350125013234620e005348100118408004c204940bd0d18808028d20c05869024a1a0264c40c0046202044167a060141e41800871023202343085022166c020d00a53103188d014a62020442cd404021a64620206809482802cd20402cb2040166902292e325b020b8940417232d0300241061634164180222590600a59062e02968092809921030132f434a4140265e8d298302c686902011a0c20434324a62060d926494ca041a958910282e250105d1928083420810188100a4902624a648604c45c4b02
private def p_x52 : Point := (70,⟨[73,40037,131071,499711,524287,1048447],[1],81129697982493469319063986603239,107,1048448⟩)
private def t_x52 : Tree := unpackWide 109 0xc402f4c42c026528698c68020c2141a04ca518878118b34830058f41401020081058bd19ac082c168081a04c9483816465b02621a04c95418940588d32830009840892340993181058466a02c2340994a3183248c811a39050004e20400138813c8d026528e60401021619525cd60c00911ac28028d414010216035030b2e06a0200535030b01a418580d20c8c581b0080d3204c41c069d166d0a00a368300690200a350500610216035030059a43802040166a060c80272020059e808ca5011a318500834620e0013087190d3102670a1a008c41402061060581e40834011cc080308101193d4a62060203081004080b10c8c414340a50620a0b0348300698818004c20c00b3c810099062020b034810d4a041880834c804c60c3404c9898c19281068c40c0b0690200468c40c12811a630232011a510a004896418029681858168182c168180094409299011a55020b32a45cd4040b32a4b9a8084ac409931031512859ac18461a2cd414010610e08c54d414008a214058b80402c6a02004308300b0f204018418058d20c02c3e0300418054a2e7b0216170d80417011a8180b0d20c8c5c2c6b061a004c21400261021701679020ba50a8cd604c4964817a630a0b82cd20c5c845b11a4080b0d2040046902
private def p_x53 : Point := (72,⟨[61,73,8191,40037,131071,524287],[1],77371537892068307625024117,87,524288⟩)
private def t_x53 : Tree := unpackWide 72 0x1ac528c81318900991a298708c28d1ac08098869485834099148186a502f6494c182c1640808c869485801144185a30896c080b16418051021a0114848ba1059700804144382ca85c0600810d4a0464a60c020d2903014a0d29030040804345202150b16408541659021a01144086804c948185c2c5902014696808029640988940948180d025102020d1482805164098810d14c082c8a50c9e8185a3914a327b061346bb027d0a53050d5e7c0e058bd19ec1802cd2042302cf40c64021881805cd60c00261060059e40802cd20c008a40c2c0b214168c2d03024b919a8082d183501210165cf4142ca8233d850c80b3d850b8013d0302c0f40c5c168c6c025e1aeef809f808344835010b4217973d0125026469e98838c8d02976b13187230b2294b604f40868c98828010d31015562021a620603404c2040086984082c1640aa813234c4c60494c8d017a62060085102
private def p_x54 : Point := (73,⟨[61,73,8191,40037,131071],[1],147574778493589022091,68,131072⟩)
private def t_x54 : Tree := unpackWide 86 0x629408694879346bb025c0a350b2e5a0a3222165a06052f170083a5c5968180264520a002510200252061617465c0202c590a1654465a0a0d0596818c808d14808344894042d097972c810681252907010d104280820850b1792c180b2483004082c2481004089a35d81360300b1a42859508cd61432059a819186804da041a242d010b422f2e6a021a02208108808b40c2a14c86a0a0442cd414010212034831712119ac08220b35030901a418b89460d8044a6408a415543409e988588d880979e818a85a5119ec2806859ec38002720600790600850040802040013887002cfa0c00b3c850040800b45010038811900139030004e20c15181b408c8021a730600830040e20c5c03e030580f404120d1a818008cc0c2c06a020008024a62120025206020d14418241a590609461a5d020c850d404f409ffea81021ff4a6706216204bcd4040086102008d0c204008a204010610616113235010014646812103044c812e01068086202
private def p_x55 : Point := (74,⟨[73,6673,8191,31231],[1,1],288232158452755617,59,31232⟩)
private def t_x55 : Tree := unpackWide 129 0x69910c68340482141612408340484040110448042085034090c1808340600810d01190119c205eb12987004288700234a814340bc0c0106008100b2c830059a808022087010410200810044102004694809eb1aa34094c485c165a02008119623409082868108204021040805964086810840c0b12409e809921810d1901290300128810106908580204f4699012a0906404a42c010a40c01061a05202160b96c2802042c128080d165906190d165c02058d2501190d012903191a024202310094c386810520601051061a324a52060b0b9681802cd4042c172d830b04a020685964086402520e2e0596818022083002288102c4a020585902008119021a44061609404020d2a030b044b40c02cb40c1a0441060b8b168080994a2103011a65e918186808820c1a0589080804688414040d29090581a40808d25325212188d02520e00810585cb80494c408a40c324a04a8040b0b204004a20401104080894694838009440802040102008100429810106a52907068099290702c1a818585c8cd604943408a61434082907010288701a04a20401020081004080204640434a40c01024a011a530262340264c41465281621a620e021a6431090d310325e98848014d2040102001308100098408004c204010200813132052f91a66060081004092b17a0234cc0404c868a40cc40bd1b84a804023441060085202
private def p_x56 : Point := (72,⟨[61,9343,16381,106783,131071],[1,1],302232356772869847274767,79,131072⟩)
private def t_x56 : Tree := unpackWide 138 0x34c808a23c0528c8a424050b40c010202641a540e00251020206948280214428041a5216008100610e19010d30830010e204008610200810582d030040802645306014418011440800944180204008d28850172d01064046988080928520e004694839883204ca1432011a6106008101028810082a0100234a4040b0b20c0586a02034520a05c5c02004510606408c404004a20c643404a40c02cb2040a74b8b404646808a4044a01290700b2c830d028b404340129050012a0300129030344402020510a0234148280596808046852021a044a520200251061611168092811a645506004694818680251060d0094408c80bd0d31090c8f4098838021a520200834c40c008698809e469881328100098438128131032d08c59a41929502cd40c122e1a818058d204c5e928098818e63afa604da04128098808346204c414f434c4098c180b0d20c2cb45d19a8081a6204c404f46988098818cc91af404c4049408d0c9883804c464c41c064098428004c2042c1d2e6b02620296a8d3285191a6205e98c38344835050059a808020d30830059a4180970350302c1a41848b835810d02324a620a048350300098418580d4041a04652994082a1635011691859a408086a53231030581a4080a7634da0d1cd4bc09b418aa3058d614125c2d81049706b0602c35010141a69020d013252061a00944387a940948186a501148380868520a010510a02c5a02008d1480808d0520a0585a020d0214818b8085a0201082041a6404a804c40928d28850b02c8305a1172d030542cb40c090b60c010219021a520619021a52021a310252020234ce1625302
private def p_x57 : Point := (70,⟨[71,9343,16381,131071,144383,499711,524287],[1],41538437768593754461386474179951103,116,524288⟩)
private def t_x57 : Tree := unpackWide 123 0x6292652811cc582dea3525ced140c000a081800b4505004082e0169c020b01e429d8c8b221ec285c8c287a12058b87a120069c808030830b01a8182c07c020161e83802140102000502040203883011893d010038830080e20c01020408b80b1e8182c119e8180167a060005020417050f6141406b021601e82859701fc082c2d1f808e858b8d40c220b1a8280a0d414018808020c4040a06a0600c20c2c5c1ac180b07a02462ebc287d022f0d76147b061180911f0180b0d20c2c881a818340831030061061603483059703d011512a3163d03048c972f3f8300d168cfa0c02e2cf2142e02cf4045d78462cfa0400438890074f20c0097233e07005973d011702c8cf40401060009c438016790200810016890203404c20c068b1ac2823025cda145c46166b020081232f025c6e0601030810d49320494e4142ac518b2f3d8100834610206808c9c40868101c4380d011c4185e34587a0a17a3025c7a0a11970b1e4288c2c2e7c060081c81801c818020c010205c5919e8288c2c2e7a0a0b8167a0a0681c8180107106016112040583d030160f2041702cf40c0583d030160f204230b173d0302e0b3d0302e2c3d0300398500408020c010205c5879061611975e7c022f4604b87a060b8b0790616768cb979fc0816079062a8e4a8c59f0182f1a2c7b0a04604b9f429182e167b062e2c07c0200b1e81801e409788c0971f8180587a061a02072024a340c9626769d0080507902
private def p_x58 : Point := (67,⟨[61,9343,131071,524287,1155061,1163263,33548287],[1],1361129506752571792388952341293184383581,131,33548288⟩)
private def t_x58 : Tree := unpackWide 117 0x24811a94e42454059d3d07048113d8500408020710a02c2e7a0202c464501005913e030d01881802042ca81a818120d40c01a818080c20464093ff09e809d0386aa997a0273260354069d0685807a020081002cf6040102014a0c8040102c294c46409d098031811e8d320239910500f60c01020009c42804071021700b448100428020401021a320231090581a4082c0d204021a0e6140b03d8102c0f404160690200730600830040801a7306008300408011a1c8280d011041404020408020404038810c408d082060201020434039010014f80400b3d010014f604943464620a0d031010681880800272020009c808160d4040b06a0201923588c9d84868072020009c80800a7a027a02c468c60434038810004e40400138810004e40449010d398b04a3204e434251a02390d0500f40c010200850080e20402020408020c01021a4a6408c40d240bd32343b0302c0f4040c8d0139030323408820602010204314a340482021a01c80800a7c020059e80803101190346202058350130bd310139850d00e40400139010d00e204001390106ed7a3204e8140b0690230b10d0273027ac2c40869c838946402720e02321a318301a02620600494c40c018408321a0272060009c40800271021a976bd3204c80462aa9408d3981009ffcf408d627402
private def p_x59 : Point := (69,⟨[61,71,9343,16381,131071,524287,1155061],[1],40564856452374560323898697173151,106,1155062⟩)
private def t_x59 : Tree := unpackWide 127 0x3528caa81390b0d02324ac4e43c16118d3d831700b3d050004e21c010200830040800b4481058113e03006206008300408191a04c42454059a82825183681118166e02024a323107014932c465120d1901310f00818438580d404010232020c40405869060161e808058d20c0163d010161a4180587a0205c35010171a8089468c809d408652868c42406862020683101034188080d0c4040184080308109404620e62946434c81c1a041843808069c83800140810040802042c06a020083083004080b0d20c02c3d0100b1a41802c7a020c868c40c068620200c205540c94a3265024a7a6468131830c8681188181a02310300408191a04c4040c8d0139091500b3d05048423e810108b3f01017a9464390701251ac4390b2532021a398f0080e21c01021601e808020400e8043403a01003981003901003901034012081802044a346439090039010039010039010039010038810038810038810640439870c80868e4241a041939070d0261aac4ca1859299034730600810002488100408020401020009c408580b9e80801a74023201a74022532021ac506040d190e40c00e40400e20402c4c868e60c251a02390125aaf4c8d0139830cbd1a0439830358810e40c00e2040c8d01390100048cb82af3681232e0a771cf605240b68699390379920768699398104a6204e40ce6fd35e8e04f8040d317a04e40d154cbbb013e0108c2c71a6c029204c8d556272061ac6499027a74060b1707902
private def p_x60 : Point := (70,⟨[61,71,16381,131071,144383,524287,896927],[],162259666334082547132776274511839,108,896928⟩)
private def t_x60 : Tree := unpackWide 61 0x2a1d0b4a7a0609110c9e818312502720a00790a1776161e848168c5cd214040610e008108c166b060b836830161a4180587b0211858d40c1706c0602c348300b0f60402c6a061182cd4040b462e3d0700b2e3e85004080167a020201c43802040163d0300398300418020402c3d0300398300418020402cb8f60c002390102d7868f41400b3c8900b0f614010e008100408020400e60c010600810582e6a020b08cb9ec18031030041802041623173d8300620600830040805af2e7b06023167b020b5e1a1e818bc2e38b9ec184676167f021611a92e7a0200790616842f2e7a02
private def p_x61 : Point := (71,⟨[61,71,9343,16381,131071,144383,524287],[1],5070620226259215871062624046653,103,524288⟩)
private def t_x61 : Tree := unpackWide 94 0x92868711692f4cb1024a731a0b9da08145033905af0ba241929502c8d14141202e8a0a005a34781002c8a060009020c1603d010c8902e8a06068164503190083482060b01e4188c581f0182c0790211858fac69f41af8bc176027e065aec46167a0a1a1607a021546161ec28125c3501024b83d0300b0f20c00d39830040864352409c84812b10272060079061684171e80812813103390bc09b00a48c8d024ffaa04ea0c725e8e04f404129881390100052991a9202720ebf4c15d869f4080d310272068aa62eec09f00aaa532364809cc080a069e408110599450300206a08183b2f0145032d0ed185a281929182ced141c0082081801060c010600810c8b82d7a2828b8460b45870020810a0161140402c1340400820428058448100b04c810585c22828020402c230280804085058089020b00990200850002810200029102002d14140022081805845010102e22c18002410300d0840a161184501004180022440864b82cbd140c2e0168a0a058b84503001082020086841050162e22c1801081c2c0468a0200050204010600029102122e46116040054a3202f589c818340432720600a1a790201190d4a7202
private def p_x62 : Point := (69,⟨[71,9343,16381,131071,366973,524287,786431],[1],166153664779510698778918610243062653,118,786432⟩)
private def t_x62 : Tree := unpackWide 137 0x132034e23432624a04e63402640e42c0b03d030b00f2045c8c166b020b82c7a024902670874060059e40800271020d4a013105251ac40263060b82cd4040166a0200868c40c4a646b118c38340bd323207188d3204640a1603481004080234c872121601e408b82c1e40802040083881004184088c5836810646a51980928041a721a46bc5836011e811a553a0f08c58ecf80c05869060161e809e8699021cc78160790a0009c40800b46010161a428058da0402c3e810004e21c01020081000281021a640528c414c408d0cc93a850100e20400868e40c0102016348100218428058d20c01020161e408643409e9d4181a0264410300588a0231011a1040c02c224081a0c40c010610602c1e8086528d189cc58462c358102c0f6046434086206190d021cc08462c35010646894e6040b03d010069020081c808a8059e80802cd2040163c81128dc20464e60400261062e02cd40494c8106bd3a03154602cf204640234390b058173c85002cf40c2e048f20c1746092280918582e7c020234c98929c858160b9e829182aec7f022e0167b0600740200a2e7a0a0059e8080167906168c07b060581e808023494c9c83928c40991a730e0266a92bd1cc3988ca50d1cc386408d0720e00815592340464840a2e05846810020d2081802040583c8105c0f40400e4041603d0301a0e40c0b83e010041a94e41425620264e40c00e40400e2040585cf60432311a04e60c00b3c811900434e4144616173d010c80434e4040b03c813d0234cb1253b8325008d193903016173c81310234c894e4044616443d0305c0a8cf40c0b82a33e8102e7458f40432964811ac4e8040283d0105c143d0105c146a027a04cd51a927202
private def p_x63 : Point := (69,⟨[71,9343,16381,131071,366973,1048573],[1,1],1267652264389825346054103832731,101,1048574⟩)
private def t_x63 : Tree := unpackWide 83 0x340432620e02068c21c4a1a64098c28b858350300818818002710205ce8b34810d4a3205898c28020d30890b81669020d004c414c5ec90234630e011a64310b00218818004710205868d40c0023a830041802040b0d1a81800469cc18020c00138810c808d0e41405868f604190235e8e8040b0d1a4080994a343209006302068318105c1a8081a640872060081c40803081034c80988080997a0d318501311a18c480434310b004280434308300b2c830040802cd20494680bd1902800bd1a720e00131030009840802040102190234308300432620a01a94c4140026102001308100408010c40c001388102c346a060011cc18020c010219021a1c80869903289004184180b07a0232046b1aa3307004080b0d20c02c3d810020e40c0583d010063020b83501069906202194a04310303418808646804c40c17059a408640434c4041a320529900804ca51a310106bd026709900834045202
private def p_x64 : Point := (71,⟨[71,9343,16381,131071,366973],[1,1],1208930865461751681622647,81,366974⟩)
private def t_x64 : Tree := unpackWide 88 0x4a1a04a424190229070bc2a38e6d020145a060680944086804520600a5a02024ac468c62400102640d310b0646817a6312001308123028b9a838040c40c0d232f81052e0b4042e059a8188c58358502c5c6b02011a0c40c00869939830008e20c0163c83017093d8101644b204230b22690202194a34c42c323404620a6204c894c414018808034c404011298818030810081845803083004080204010d18818ca5020d310b232e5e1bc08031010b81a8085c0d4041a640139030040e204043218828c89468c62c2e119b808040c2140206984181617358102c0f2041a3204620e00830004e204010610602c1e808021a1c818b82c1e408031010b81a808046431810043462022f173a2cd41417051a83802cd20c010202c350300620202c3483175e0b1b8088c2c88d60c17029b019182c36813102329469901802cd204068098408244435010cbd023463027a04c868c4040054a65e8d6204c60c1a0218818028d204190118428a8742cd604321a0262021a32025302
private def p_x65 : Point := (72,⟨[61,71,9343,16381,131071,144383],[1],9671459002911031307399619,84,144384⟩)
private def t_x65 : Tree := unpackWide 117 0x18808d7a6322460a0d3501190d01290706811929051705232d030585cb40c034a40c004a20c0166a02008510632011a52020143501092f228cb604016690a4654141e80854283485470a74b979ac080a74b8d40402c690e01434830b02e6a0e16035010b01ac180204160b9b80918141a7a0abe118b1a7c0e0b0ecb9ec38004c21401020059e40805cda0402e3e0700428020401020059e4280167b02002d16040163c83002c8a02160ba3350305c2cb40c010a4045e0bbe34f81423059a828c8045206015018020c010208c2cda042c5c1a8182c5cecdc051c2e742cf40c5e1a163c93d8505c2c8cf60c5c02cfc040b118d3d03170013d85058173e05002cf2140102002d1604018c082c0b9e818885836810141a690a01a04c2142e168d89b4280b8b350300b2e6d060345502460b0d35050581a438162e5e0205979735030172e030040828b85b02170b1680858448cd404bc3b1c09b41849711a5368302c2e6a0212868131890004320294c424310a5cbcf8040286a0600234c20c2e021a828160d20c2c0b9ac185c0b35010581a418597035830b8b06a0202034c21c0286a020145a024a0434c4c40464680a518818028d4040882cf404543a166a0200292868162620e0b3b4c5d29f408058d20c124432690601434d40c094098819283204c20c2d082e690219010c20c4a3404c9880802c7902
private def p_x66 : Point := (72,⟨[71,9343,16381,131071,183487],[1,1],604467079896832820959293,80,183488⟩)
private def t_x66 : Tree := unpackWide 100 0x1af404c94c581a02511202329468c42423222c6a060b05cd414018818010c2040166a0602a358105979d2e6d0605c28d40c02c6a061603483004180204049468620e00464c41c04641a63120043083188052988080894310500620600830010e204021918c18031010059a808004c20c01669020023085011286988285c0b350100894698808004c2043402326206001308119250262630a0d190294c414340232620e001308106804c98818004c20400261020013081251a6409898c18004c2040c811881928640b1310100994a346202014348109088b20444142c8100044a34094848089468c42c0143c850014f2040b03c8309460b8f40c0b05cf40c00b3d0300398109044690a00a35830051a4082e05358302c1a409298990232050501a818a8511af37810d023218828014d6043408646106010308111028690611460a36010c834098818028d2040166902016590201659021a623204c424024a1a3889210b29173e01250c808e21474220b3d813d3296a8d9204e60400b3c811281190d3901191a4a02630a010d0c214a454e859ac08940868c4040166902624a1a04c40c9464046106194a3404c404f46b11902630201623234c40c0166902
private def p_x67 : Point := (72,⟨[47,61,9343,16381,131071,218111],[1],9671481645643059654222411,84,218112⟩)
private def t_x67 : Tree := unpackWide 68 0x921b84c98c68021400861062e0b079062a320b1e8282434467b0a0009c419181a167c020022e7a060009c418c810347206170027b060081c819182c1f00824681e81801069c818002710616128b9e8085844327a0200b3483178a6a0b3d810059a4281d0b3503046442cf41400b3c810160f20c24340f40c008c8e60c8cbc2e24f80c2c2e2f3d83005cf61400b3d05002cf40c0102002d1404001390300168a022e2931167b021e808d310725617a6204e62494098990d3987002889060161120c240d08a0a002d120c5c4605a300800435040c000a04185a33b05d160424088f20c12970a8cf60c0c8b525cf40464692816239830028f20416290ba280908b148b9e809eaaa51a04740600a1e409286404c40c00438810004e2040524f434e41cc40928cbd390502c44328a020581e4082c05d12041603c8131250d7a6302
private def p_x68 : Point := (73,⟨[47,61,71,9343,16381,131071],[1,1],9444849597324168457113,74,131072⟩)
private def t_x68 : Tree := unpackWide 84 0x32c404c44c00100280276d51902530e0c80948380114418028d20406ab14b24c994282c221e808a8b0e8d404010218811a520e327ac528131092502626469883816111ec08a85874d604646928118818004c204161d173d010581a409298990231030d00461024a190252060023081000984086edaa049fe04c99429e8d92c70813283496205ea51939830160f205b40e1927a34e60c0b03c8101a6462120e85cd6041d174a6b0600b34830b0745cf80431011a620a023d251a740a0b0e85d14048458a45cf40400138810d49013354e80c1605c8902024fff21a94c98c3882465cd60405e584c8d3907490355e928d390502c0ba2408160b9e4082c0b91204160b8f2043d0d326202791a9464c61c610264698839e98648d0273127a34626409c838161d174501210b14973d013d62251a04e8041635175e8a020b05c7902c2049feaaf46813a813d18811a62060009c408004c9c4080bce1321a720e9204f528d1c828160b912040b0b8f204160b889020b0b879021e8d3231010087fc6588131830d010ff8187f814a64ea15546a480993a03559204f4946a0c180b05d1204049fe05e584c8d418302c172240868127f80a5193905551b2404c8e40db6a8d9202670a0c080c3fc68127f80a502dff328302
private def p_x69 : Point := (74,⟨[47,61,71,9343,16381],[1,1],72059033633100903,57,16382⟩)
private def t_x69 : Tree := unpackWide 89 0x18c90264a454041a4116008c428163902008c40858248302c720402188300408020401021a32210b0005e8d19218510971340869880948285c2c348106b1012a01069910c2802348414044a64a41c2e0b1ac08043253062a16168082c164080b1640869881148285c2c34810680b12981068c90c18c80d51a55067a34c404c60c010c988180b0d204640868a40d54c810d92630200281194a290d06864a80c010a40c2c069062e2c0d4040232430a008840c5c022e01197a0d29830d022529050b8b0690217161640834325302192f165d0201194a53063206a532030d023132620a1716119e4085c588cd204641a94620632340528c40c0b03c81251962420e190d208701a420a021810d004a60c1606902021010d19012903008184083294860c0d3241061a013252060b05cd204323529041868c814a520601034c204049fe6204c95838009480806948080b465a02128d21050324206021010946908084ac409482805102016590212bd1a5206016408c6481325402
private def p_x70 : Point := (75,⟨[47,61,71,8191,9343],[1,1],36031716286473933,56,9344⟩)
private def t_x70 : Tree := unpackWide 98 0x18bdda04a43400102f64d51a521a0348814010a0088204041a2881002420600850040802042562f4098c6a3cd2e762cda040b252e6b062e02cd60c01a828021400461062e3216a47a060041a720a0059e80800271061602e7a02160447a0200830b04464f4040ca5188586232530a0946948281902520a020c8d3087058223d0115160e9a808c98a51a04c404010202f58929931050580f204160690201a52061a310131030580f20406991884816a48cd604034c98828310234c414347ac4c8139070583a2e8a02422c292e7a02623d4a3409cc0800271021aaa9204c9d4182c05d120406991881808f528d1c8282c0b91204160b8f204349204c8e40c1605c89020b08cd40449194a630601a64c40c34920264e40c1602e890249194a318103294a40c06992883190046988185c009e40954ca562318500d326202034ca53103190046a539030b80122408030810b82cb2042e028cb40464f64812905008410600a5210100a562290500b204014ac4a40402958908092d50264840c1af6481290500128810d1881290500b20402c813df234c8129850c809041924cd502520231da046a53203250d9204620a00c2043200988081a648404191a4202
private def p_x71 : Point := (76,⟨[61,73,6673],[1,1],68730491997,37,6674⟩)
private def t_x71 : Tree := unpackWide 137 0xd6204662404c9290878021401020081010d624216620494860c1a2c4902323554095458c405294c49840d51a5312068841414138080d22010d0290101240800948080204241280832f4094c180204165c2c830162c850162e0106858bc04bcb804ba04340991102816248102c49021700968080b24830164902050b96c182e025d02323404841c021a410e0235899210702cb9281808208101062140b1c8100864043404c908185c5892041a0241020d0231024a0434821400904092990232020048204001aac4048834011885004085868940c2c1a4a06008100146468842c041a4102008822c1413c0988048604c204c914098804694829e834095008340252020025102004820c2ca8c8b40c2d795192d83175e142f81002410a0219150282d2868d80c1732026a0232041a530a02621a530e06990252120085102160d1680801144280114818020c2c2e2d0100234a404010a204010200251024af4025206002510200252021a4a05e958182c0d20c5c2c94c9a8080b250100242120b0960419110181a2103010c8a40c160d1a8089404860c049434a4140232420605859020b034810d31192903069290c081a21010099190318a502420a020810125108180920404ffe04c92950187a0469482800948180590232009481988d0094c180590201329486041a64641435e811983491a95890c2928099210506842021a6402520a011a14408046830810644202008c41862048404022102010c818023202
private def p_x72 : Point := (76,⟨[47,61,71,73,6143],[1],70379113990233,47,6144⟩)
private def t_x72 : Tree := unpackWide 124 0x1e808d291b000400a00900688c2cb4141a32420a160921401020125906108b2e5a0a0205106010510e05892040b0b2040b06902008102c4a06002510a0505a021674765cd80417232d0505c58b40c23029ac280b173485044166b0600430810b1d05cf40c0882cf40c028b8f4040b919a81868165906163474350300434620600a3483170146b020585906118b1735010164a0612462583016490a020820c2ca88cb404230b2d0100bd32440e188d21070d7a02420e1a01208d00841061a021481848168182416418485e5e0a1605a0e2116168080814408020c204010a002510200830810a859241812168282c164180204011a290119020a42c16542d030122d0306408d2901191a0588a61c0486a0600434c4046408d0a21401020d026452020081059506a024a0414818121640802144080b248100841060085102010510201624a530a1a23168080d14408682081190640c8468760c44484a02128121033692812981250690818c82101018810c81024ff625316462444940412112d030052d8300a2145c1281888c82968287408b96c18a81659060905a0600810282c831742142d810828cb9a80b0813ffa56204a60c9234c81290549aa64690c087a046a5310300b1a408251894041b2404a40c0d104086804820405912d01001288300b20401020025102
private def p_x73 : Point := (76,⟨[47,61,71,73,8191],[1,1],281527912759563,49,8192⟩)
private def t_x73 : Tree := unpackWide 110 0x55014a5226000834410e626404841c3402421a00830b072040a124180a26810d027b24a62c1a01288117858e466b06460b2e35830581a408c817ac4530e008d144180b24810d194a04a41c008a204011a2881002288119008d288306804a204050b40c011a28813d0236ab12983010d19288300828810164902110596408442c9204626404a60c0d02f4a40c068129810c8d024202251a3202311a6484044ac4090c19886a52105011a9649102a4990d62550e251a02530e0148080520233258810c80c02061023d0d4a550601a520206814a520632920494c60c0206984089409922030104083528c808640989487a4ed02970948581a048414004a41c6201298500a40402cb4040290100129010340908085a33b26011185cb40c220b2c8500428830b0b92c08220b35830141a81817168cd404c4cbd0129050c814a1a630e0086bd310500b1a408011af4c604058690200451020d026452060045102190d2101004420e160e8080d21030684206220a1680801208306a53204a4047ac46908292988d2281034640434c4090808093ff681c294a614c6abd3234a60c1a3242020208161256204a404041023d63240948380820cc4946908080820810642cb404629409082802040592808f40a5210100409570814a5302
private def p_x74 : Point := (77,⟨[47,61,71,73],[1,1],34370395893,36,74⟩)
private def t_x74 : Tree := unpackWide 95 0x640abfde81220f6d016244220b8e81816390600810005282c9a14010e0081001288305c2cb20c64162d010b0692c08042107004285816c085825010b02c850584a021606968181902520200830b072044a02411e021a32120081004660c01021a0121870582d81010410a0a092040410408082081004083234862c01062505964080b24830d020a20400908380814848680851063234092948082c68348101029010b02c81010410600810040868640948386810510a06804c204340864a604160d1a80868640950086821010164c0205c940c0592418b8165a0205c94042502420602191a530a4a041a530605834810581a408681cffa5f264ae0d246816ff99c257023294320e0d0c4280c81808208500828810104102021a21830582c810587604321a010046908480b250101a42020348804947a04a40c320242020248101240800a009006b08d02440a00810024202010c808023102
private def p_x75 : Point := (70,⟨[73,191,487,1531,8191,13487,131071],[],38685872747309026725178229,86,131072⟩)
private def t_x75 : Tree := unpackWide 123 0x34462cf434222c0f41401061020011a710a0049e82802042c03c81090173d830059ac18580d2043a5c246906088b0d41405089ac28680430810029a408050d40c4652146e0229462c1e838143a5c7a0a0011a710a1708c49e83805c59e42a38462e99f018040c2040163d030059a80816173503170166a0276165e5c7a061702cd20c2e06a0605835830004e20425d8173d0305c166b060583501011163c83150163a33e030482e6b022e0a2946450505817224285c025141c0b08cba2c18016450102c0f40c2c03c81230b0228182c079061701e8181607a060081097602e8b0a118762d181402c5d7a3028008720e00810040802445810210ba2c29480b9f80805459e81802a2d1604005a24082e059ec181607a020b074b9120c540291a302824ca765d1c1401021601e41803101048173d81074b891a80802cd214bd191160f41416221ac088cb8507a060b8b07a061201e4180b0b9e41918059e8182c07b0600c60c010602c2a7906016350301018408594a32a350308c88b2d0305c28b40c058b20c240b604528c0951a8183a5c24790a2311165e7b0a0b01e4385807a0a00a9ec08b8059e41808459ec18024b9e828008c204005a281800240850585c3d030058f40416170f40c0163d010110b3d81090173d03002cf40c01020b8287a0602c2e7902088b119ec180507a0601a02710216d578b845050580f20c2c528ca8f20c0e97123d0311ce97123f01231705d9708b02
private def p_x76 : Point := (68,⟨[73,191,281,15583,48991,524287,1048447],[1],1267651489141961836127785149981,101,1048448⟩)
private def t_x76 : Tree := unpackWide 101 0xcffccc91a02c4ea2400aaa53909118bc2cf61431238b3d070059a818081440802cd21401021605a02049322d1c1402c34f8040625c5a3c08160d2044609173d8505c0b3e8100418418a8b0350300d18828058d20c00a3d030004e204004610617460b1e8098c90f409c848040c21c1a04ca5188080214408080c20432c44a04e40c01329434e4041a640262020059e408008c4040130a5390f02a093d85002cf41c2c0b9ac180167a060009c418020404061021a00271021205cda0c54581a80815049e818e424467c062e420b3601054093d05024233d85170166d0a1705e021703581170166b02120ba33703118166a06010308300a414010a20c2e161ac082816818020c04341840aa80f961327312629401318906810620e1a64083105008d062060088cd80c01a62060a05cd40c00b3c83230b2a0f6140483d8500118408010710201235030043461020105106068114408646817a320103408a40494c802620e0d0214818021441802048c059a8083408310106810a20c0d0229010059a4098a5021ff02f466060123501012233d011887a04e404f40232620a6204f434c804f40232630262049ff846811980809119e40800879020b0687902
private def p_x77 : Point := (66,⟨[191,1531,82051,131071,524287,1048447,1994623],[1],2658458104229981667456723535149185517,122,1994624⟩)
private def t_x77 : Tree := unpackWide 61 0x4a3202721a3d1a940b11d458028790600790a16064b9e84800469c4080b811ec18058d40c2c06a0600430810b08c69ac185c1674d40c0b0b9a81802cd404034098418058d40c2c06a0600812f17188b3d05170163c870581a81802040165cfa041605cf40c00b3c830bc0b3e810588c68f40c05c09a818058d20c5c059ac081a011c8580b0d4040583c810c80868e41402c3d810162e3d01048b83d810df2658808ea040583c8102c0f2040586902320d7a0473160d00871020161e4086990047216092e07a0602cb87b021546bc2c7b0215460b1e8092811ac5e8730a0481e40812079020101c4080b079020021c4080507a0205c287a0262191a04730a02c1e40834021c4080207102
private def p_x78 : Point := (67,⟨[191,1531,15583,82051,131071,524287,1048447],[1],20769214351892966402161272003897357,115,1048448⟩)
private def t_x78 : Tree := unpackWide 86 0x17a626434e45425023588e444f64a51a023a0501329768093fde9d4382c5c35010d16460f604162e0f40554c811a313a87004080204040388100a0f204070bd251a3a8b0100e2040106162ebc35810480f6041203d010480f40401038810040e20400838810020e204010206b10264c434008610202c34810d004621a09035810481a8180b0d20c06810e20c02c3d010a82c6b0215058d404340818828120d2040906902090348102c1a408160d20400861020b8507b021191091ec280b07906125c07b020581e4184807a06008100046b1aa940991cc58c86c90294741a0041c4080b079060901e808699008721e1546161e8085518587a0215462c1e80854161e8092811a0720e0481e40812079020481e40804071020101c40801071020041c40802071020281e8082e141e809e8c8d4a04730e0d01071020d01071020d02071020081c4098928c8d0272120141e808170a1e80a4a5191a04720a0041c40800871020081c4080a079020141e40b0817ac4ced1a7402
private def p_x79 : Point := (68,⟨[191,1531,8191,15583,82051,131071,524287],[1],162259641885908670443143982465421,108,524288⟩)
private def t_x79 : Tree := unpackWide 107 0x4c8d622539951286804e424068c813907016448cf40405911a809280434710600230810d189901398b0b8283c81011a0390d049703d0300d0e404125c0f40c05970f40464058894e424092e8c6b020481e808125c1e808c8d02c52872060041c408240d2041203c810480f2040583c810160f204f40928d0e40c01020281ec0928099311a720e02c1e4080b079020d010c20446440922848050b9160400b228185a302e450102c883d0105c2822c19182c884501044123d0902c0f20c0b03d030100e204020388302c2e3d030100e20c0b06a06017360300418020401061062a462c350117a322123e81000409899069c878623408c42400861021a010c42c5c481ac08240d404120690209034810481a408020401020281ec0822091ec18020c251978b8fc0403252aa8d3987191e810d39090010e20434c804390b049703d010480f2041203c810081840804071020081004080507a027a19009c81804071027a076a5321a750a0041c80aab1191a02730600810140f205840b1320d39010d620529918848050d20c0b851b00804c868c41c0286a0205c28d404c404c8d18c080a0d2040286902088587a020e8b151e808f46810c9c829e9281321a720a0141e40802879020281e40aabd1a0528c9c8180207102
private def p_x80 : Point := (68,⟨[191,1531,8191,15583,131071,656407],[1],2475886599402781423205493831,92,656408⟩)
private def t_x80 : Tree := unpackWide 98 0x320435298c583a2c547b0e0141ec18b80a1e408050d40cbc162e6b0608c2cd6040503d0500a0f20401060b01e41868009c4185c481f008680a519310d0d026264aa24c46408d290301028831716a42d810043808d253253020025102002510202191a520e020520e0025102004510602c5a020905a020045102008125020d2983004082c44368500a1a408028d80402321a621206528131070d3201188285c0a35010051a408081a310702c1a408240d404120b2040102024a6468c824041a4a62160b035830051a8180147c02425c0a35810b8286a0201434810b81469021a013231890481a408240d20412069020905902008100408c8f46813185251a0119028040c204020610200813106809881802041a0232630a1a004c414340894620a02349588c61c0b069062e02cd40c1606a060d032030041840824ba30d4041206902008119020d18c18040c20464041a6206323401310300818409280990d318325320d02620662646808c40c0102623405299318119923408ae0c1a04c8a80c010a40c040a20c120b2041674b86c020d4a0264c40c0d01326502
private def p_x81 : Point := (69,⟨[191,8191,15583,82051,195967],[1],302233474940883558637161,79,195968⟩)
private def t_x81 : Tree := unpackWide 124 0x620528d14858b82c59060081069902c4a6340294c8d2a89004080d02520e010694408020401020081004092864681308f0d154098c380590200d20404b85a6a02010308106928118858040c2040102058348102c1a408020c2040206102008100818408040c204014a64a81c0102034094838c86811480802040102004694c18020402c690202c590200451024a6408d0c42c3234098988482c2e1e828585c1e83802040583c810010e20c021a0e20402c3d0300409286817ac4c824340894c988580681310d0d128118808010c22400261061205a02008100408020401020081004080204020698848081a310700408020401020081004080204640d02620e00810040802040102008106b10294c98848026434c4243588ca502640e016350100408008c2040046102008100118408c9286813087002184080204008610200810040864046a531851912811a620a0023081004080204c4046a532620600811901624a620a0d029464c4140d02326406008100408640494c4041a05892988181a0494c6042e23023f010b91811b0080991a9524c41cc52811b25e988382e16348118a50235e98c1988c8d0294c40c0102929408d7ac4c4042e0b1a40804c8d4b24c804f4c811a926302026468520a17230235810d19022903069902f4a6040046902
private def p_x82 : Point := (69,⟨[73,191,281,1531,8191,93497,131071],[],154743379081095162465283837,88,131072⟩)
private def t_x82 : Tree := unpackWide 82 0x1a8c167a1a052e109f408451848d4143a44586d0246d429717008a5d8b07a0602970d4142c222d0100b1a818480d2040583c890b8506a060583483095e76326c0600b35012f46442422848350251414028b88a0a01d1645010004e204232205a2c3808194a720608c447b0602d7991e808170ad44601170283d810d51c128a0601617450702c5e688a020b918b1f4085805d120c05864f40c05834f60c0188082cd42a7a06074127a06044167a062e028da045d18b03c8321165c313d830a8588cf40c0905cf40c00b3e030b0233d81074146a06119112350517058b20c240b20c02cb6045e5c286c0600a3483058b86d061605cd4048e3b5160f6043a02546a0608a3091e8285c16467a0a5e163a2e7b022a16119e4180167a060081016173d050220b3c81090173c8300b8b3d03005973d010b6a1708a0a0b52ec447b06161d5e547a0a014b87a0e162322350108c88b0f6040163d030900f204014b9a41802cd20cb45c8c59ac0919ac7161140c2ea5d8522a3018052e1e818058a9e81908162a7e02
private def p_x83 : Point := (68,⟨[73,191,1531,15583,107903,131071,262111],[],316913683809076902379832423789,99,262112⟩)
private def t_x83 : Tree := unpackWide 58 0xd46a3161ec4822121e828110b350100a173d8301d0b3c810e85950f61c010610202835010b1108cf61400138830b8462cf4145e98d458f80c0145cf21c5e110b3d8505c16bf0a2c18282e4a7b06016327b022e462f167c0200a54d40c17058f4142c2e313d012f0bbb166d0200517450102c6a5cf6040285cf40c0e82cf204bc742ca9da30482c079020281745832f0e8168a021705119ec085a3110bd16140b0224188c1d8b46030b0828cba281af81dee5d1a1c8e08df168c0e0583519e808160d1e4082e0289a12000974503005c5a2818bc700b47010b0b8464d0101606a241801679020041a40831102c3d010c80239050041a61021180a45811d8222cf60c2f23852a8e060041a71020b8288d160c762ca42e8a020e8595348323148b2a6b02
private def p_x84 : Point := (69,⟨[73,191,1531,8191,15583,107903,131071],[],9903590402845164481434229709,94,131072⟩)
private def t_x84 : Tree := unpackWide 104 0x4aec6918b3d0d0280f60c5c140f20422160f2241d0168b0602f8a2d1404bc442c6d06008302c1a418580d2042c440f6140285cf60c0e82cf2040283d03118285cf4140b03c8302e6224f60c01902840a00850580f4042cb80f4040011a83060009d8082e0ac4da045c74583d8114812e426b0e0083044166a0602030830141a83802469e40918145e0202034c20c04b81ac18020c2c06c022e0a07a0e0b5244467c020b5244467a020101c418aa316a41ec0858e854d4145c3a126b0a00a35070221469020083034646202008305c14690611844d414148b326a020b814d20c0ba35e14f6040286a0a0083058446b0200830946221ac08110935031da922126e020009aa3025c3d050b35462e230281d162a7a0a1188849f0280b0790602c1e418b8b01e81918a41a7a020581e41848b81e81812869c80811049ec18020c462e0b3d03171603d030048d3c811776522d088b0a0442445070110b3d010050ba2c180742d12040282e8a0603a0b448105a3110f60c0b828f40c46088b3d0302c754cf604292e0509a8085c132bc5c450505b51a8cb4f40c8c6a04bad3d830b9485a13d03230b29153e030b83a24f60c00a3d050004e20c16465e5cf804010612bc8c5c7b025e823518b1140c46d40975a22c182e742c79064617522c7b02
private def p_x85 : Point := (67,⟨[191,281,8191,15583,131071,149503,195967,524287],[1],10633852099236814563719559239907456021,124,524288⟩)
private def t_x85 : Tree := unpackWide 109 0x1a0465ebcb1418f1184458f6140b088f40400438810111613414010c869240c540024d8304804c83150908a8e0200a0d27c08baf0e8b11614170288a0e2e3202c546030080ca08082c11114040b02241801120401422828bc732055d460305808a020021020c0089021ac4089465043c01a02821e034044089058089062e168c1160400a2240801444810004810212b13204f504355409fff08d016241890004810200090204010200810010820200a1120c5d180a3d030580f20c25024f2142524893e05002252e8d060009c41800272060009c4085807912058350700408020401020b918b35030162d03004082c0d348302c1a6b0600830830162c830012883004085970c519e808250251404022028c020011020403404830201a02410309008a061601e80988093fdec91a02850e0d0024101068012080834009040400120408002408100048102722d18447c062d17029f0083528192c4650824346400a08480b04483090b88c8b020051160464086a50820a15058448100b08902004102040b8288a02001104049404c81a8206002102049588155321a830e0b828c914040043482029265283405040c00834810200a112040142240aa8d6204946506043408943282125a088b1f0083409e98994185001082026202128d4103004080504481611a049554ca0c08088b1e40804c86a4a5418300108102
private def p_x86 : Point := (65,⟨[191,281,1531,15583,131071,149503,524221,1048573],[1],10633835366346878540950236860707917297,124,1048574⟩)
private def t_x86 : Tree := unpackWide 104 0x20c9e8d410f04a6408e41c34010e40c2c681a81802341c8180b079060161e418016790600810050f20c2c06a06230b0d40c1606a0a008100408004710201a0241010041849501ec08684a04720e1a0c811c8482407a06170167902151607b02151607a020d0c819274020b01e4082c0790204a6405041c0431327a820e6294087fde8340a105988d4a0432410d0320434e4440528d19188385c8c58d4042e462c3d01310294699188080167a0605c16790230c91a02741208c167b0216034810038870191a620202030810008e2043402cf4040c5280a08782302d18042c03d011e9899024a83160462c5d140425191a3903010465cf40404038810008e204002204086802d14045c0168a02493d620469cc0802040585cf4045c0b1a80800869cc1801679020009c40968f4594d180432046839050320f4041902347a8302188b045011281320d208184a04c837ca4c08c46a5021902aff4a01172a8b4522829daf02a2d181c2ebc0b468b02232e0591404465c0593404762f1684f814230b9b01802cd20c23170b3e01023153e0300b893d03005c4a2c080b2e1ec08085fc168d44ba380894cb1009040c191a0554e60c00238810b80a224083400902046431022082824044810080810200812501a02820a626401104141a64012080800144810004810292069881410300048102
private def p_x87 : Point := (68,⟨[191,281,1531,15583,131071,149503,262111],[1],5070632016736315499380256318199,103,262112⟩)
private def t_x87 : Tree := unpackWide 130 0x2abd1a0709d459286408d31090680a5188480287c061601f008008c40c01060b0348103404630632010c40c64680462060103081310d014a630262340294721a0b0112142c022c0808041030480ba3408040d1c859e8652811a72062e8c051e80808f64a51a72160106996272161201e4082407b024624b81ec08cd5008d62730a00810680294e40c010200810680238810680238810008e20400138811900294e41c02038810080e20402038810040802042e028f40c0b03c830080e4044a364d502f4e81494640d53d39850014f40494c86819354e60c02c3c810008e404c5281064e41400a3c814962940864e4040143c8101d1654f2040166902128d0262721e020d4aaa6504542e050f60c8c2c223d010b814324d070b170e9da3008160264182c08cba68092808643492062a8c0049b06090099062a128c3b46010b461108b0e0101c408160448717469405768b060b2e08d140c8c160ba28182c94116145c0168a0202e1ec08014448302c0ba281823088b4503023088b4d81155e8c588e8c020b814450302c0890605817450100046a500991cc2804681c82918051f00868041c8180b079020021a720223088b116051578745953f012562013234e4141a6401390505c0a3d01250d320139010050f20402c235e8ca101928c80435040c0022080a48106a519420103a2ca9a40835462c45012f1a97163d01190681188080587902016348125188d027a831e0b1497427b0206a8c589a060525c289c060111647012f0d4b8b228188c522ca9160c0b088f40c0053d030004e204943204698a0c48c8d00a51c81864680472020222c448101d1654f204f4c8340a53981251a190239010058890200b1e408008d308102311168902
private def p_x88 : Point := (68,⟨[281,8191,15583,131071,195967,223087],[1],158457396073007065985681824677,98,223088⟩)
private def t_x88 : Tree := unpackWide 113 0x352b132046212311a6408c82c1a05e99194480d0131030901a808026468c61c068118408080c21412111a808240d204010201434d404c40434620600130811901068e43c1a058c97a39090011a621a02c4c831090d0b06a0e0023087004184080207102008100834620a00b1e4180107102016348300408040d1c81802c7906008100468621a03408c20c040610205835050040802040b06a0a02c35830010e2040583d810021843802140d3d0294e4040d014a620225008d1c8181a024a720a1601e80802044a0234620200431030011a398100234390100418838080c21416232e6c020b08cb9f0081a0c40c018808160d40416069020b035030b2f2e1a8082c0d4041606a0616034830059a4086801310506a592026506058348100818408008d31012f08828f60524340b17bb4e60c0143c810020e204161d0d3d030900f404020388b1d8b1d223d810008e20434058a5323905048223d030460a3d010aa3160f8040b03c8102c0f2042e05193d010050d3d013d33840c91a3a030040d38810080d3881011163d011707459a8081116348125026588d0e624161d2e228191858a4b91604160b8f20c8d78b1a973e010132f46a50e41cf58a5023648e41c171d163d011eb14a0468e80cc494c8d0239830008e205258a50235e8e8042e058f2040265e8d4a3a813d6234c810e40c02c3c810323408e4040026902
private def p_x89 : Point := (69,⟨[191,281,1531,8191,15583,131071,149503],[1],158457855065552991882918608919,98,149504⟩)
private def t_x89 : Tree := unpackWide 107 0x248d3204721e324a3402731e01a02721206808710a0b01e418b8581ec0800471020340472061201e818580d40494c40439050680239010004f204002388125021af46312024ac4c8d1cc58011ac4720e25010d32731200710200810040802045c48293f010d924a058e13983004082c221ec082c221e8082c079020b01e408088b1f008681094c42c023418858086528d310906494098828c80868c4242e161a8080b0d2040b0690202c348100218408014d204002610200130810029b0086804310700818408040c20402061020081004092819355e9933070051ac0928d004c41c0206102010308100818408020401469027a340894c60c010200810c8d0118818008c204001074b81360103a5c088b0246292e047b021a64940a49d4185c0b3481046222cf21446522ca9a418580790e161707c0200810100e40c01062e0b119ec08ed0518b1140c46522ca88b0a05888c9ec180147c06170147a024616221e8185c051e818160790612465c1e80800a3132046988292bd311a02720e171aa302b51a04352bd310264e614f40a5190d390505c3a2cf2047a0528c8d39810b80b3c813d624a3404e6040023c8101617a1a4a83121711811e8085d35d8146268085c5e05191404f6ab0b102328406aa94f4c8d0142050340238810340220408008c2040042e8902
private def p_x90 : Point := (69,⟨[73,191,281,8191,15583,131071,195967],[1],9903631647948726375980499453,94,195968⟩)
private def t_x90 : Tree := unpackWide 98 0x3d31320434e43c00b3c870b8e8b1a8083402308305c7458f40c0b110f40c00a5cf40c0222cf2045d79aa305a280800262f52811a3a0b03404610e311a6408c614c434092c9398d01240a10083d6204c9cc5b6810ff8664813a87150b08cf4045c02cf40c1603c8119005ed539050081a64e40c010200810110b3c810110b3c81002cf20403404e204320225390902c0f20c2405cf40c0b82cf40c00838830170f40c02c3c8300588a020052e7a02321a024a720a02c1e4080b079020081c408340232720200a1e409ea501199272060081c408088b1e4086b1013324720e0b074bbb468125321a05e8e4144a64340bd3a030028f204004388106b10132398100d02388112b132023989190d4a04f76a0c682c3a5c7b020b0e9709b061184459140c320680a081816045012316292e22c185d787459ec182e051ec1801479020d0132c4730a320d0294740a0d00991cc280147a021a020720600810050f20401191a39830008e20494046bd3120828088b1e4089404698bd41810058f204004610202e0b44810170b3c81251962340483160b05c79021714a305a68097971aa30b4501008cb11a3a813d194a34076a1008008c204005a2408946468c40c370a5926408e60c2e2946048a0232f70b11a0241870b8023c81118bc682d3404460685a2408008c204034168902
private def p_x91 : Point := (70,⟨[191,1531,8191,15583,82051],[1],2361211071938095333773,72,82052⟩)
private def t_x91 : Tree := unpackWide 125 0xd54ac4521a460b1781800944098811a3231113d4a046b118869886808c41c04c862630a0b05a021a2c0d604f43404630e02031010040802040102008308106805298868080c20401061605b0209035810481a808240d404946988118c08020c20401020081000400a522e163d0317290b423d83058886a0600a3503001184082e0b3483172916846a060b1116818168c8974080a5321af4c424323408a21c173a2cb4044a646812903190d0294a40c004a204c4c8d0294a4042e742c6902170b42348112991a0589881988c8d0294c604c52811a290106808610200480a3172d030b02e69062e768c58d40c16bcba11a81817165a0602c5a06008106bd32298700b11a290725011a64621a19011a94c82c02ca8f41c0123d8100218419182c3583235e2e1b0082e091e8180b07a021a250264c424340864a814010602051021a04645406008100b1a818020402321a620a03204c41404c818818040c2040102320681318300408040d3103190106988086808c94828041a510a008d14c18020401020d01148082c2e350106928132630600834c40c94021a64020b11971ec082c8cb8d404c4046997a670a4a6434094c180596408058d204c4c808d298100118408c92817a550617231635010059a408092b11b84c81c052869962631223165e5c7e0232011a94c41c004a20c323404a6040b171a40864046a5310125026434a60416171a4082c0b9e4082c17348119250229030b8166902320648d4a3105311af4099c265062f2e02467902170087902
private def p_x92 : Point := (70,⟨[73,191,281,8191,15583,48991],[1],18889533222878381475939,75,48992⟩)
private def t_x92 : Tree := unpackWide 105 0x1a013263221b25280950281a05294848c848b96c08122e5a02048b9640809164080528c94c180120813119068139130242e6a0600b3503090466c06014c082d68351d14042cba10ecf6041ac409e98828080c21462009881802cd60c01060083081008d12988082a0135010005546b08132740ec21a024a741a5e8c059ec282d78f47b0e0083189010288100408020c010216059061605a0600810340121068022c01020009c40802042c06a021601e8080b129f008010c6140106001308100418020400839830041802040081a83020041c8084a6435850162d8100229030041858174085c5864d4044612173d8300418418a8b118d40c02c6a0a008502c1a40816079020085008d06102011a07102024348102a126a0200431011e80434e6040d011840864021c4085c2c350112c9551a04e60c0013881004082c0d2140b0b4042c1a1a818004c2040b0b20c2c0b40c008a20c46125cb8040b03c850161a818150135011739162d3d81170b0690a170b16818011441816164180a16408ba35a2d1cd804010a40c04f4c8a60c020a20c041a28810dc20496498c185c2c5902
private def p_x93 : Point := (70,⟨[73,191,281,1531,8191,93497],[],1180607297427311628547,71,93498⟩)
private def t_x93 : Tree := unpackWide 85 0x258a6971ac58002010b9a458020c20c058690600b350109408621216036010162c83010288105c486a0a008117058b6048c2e243d05000984085970348302c1a8180204012e1a82800944182e125a060585a0216ec2e1f8185af462a1f0381607c020b8b0d6045c8c5869020c811a520616231535030b08ca9a818058d40c04061022e8e05187b020c85cd6240d022905010288306810a2042c2e1a8185a30b8d60401669122e02cd604008a21402cb2042c0b9a8082e0b3503170583c81171182cfa040d059a828011481858b835830b85869022e0107b060b035030b01a418010c20c010610600b34810022883170046a020699148285e445d0a014590a0105106020d14408b8b0348301190d184182e0a358300098c28581d360302c2c810061060148080114419788c28d60c11161b008021a51062e013a358117bf042c6c061185cd614462a2e830022883230b891a8081d2e2cd20c2c2e0f40c165e446d02
private def p_x94 : Point := (70,⟨[73,191,1531,8191,15583,107903],[],75558974928436988208179,77,107904⟩)
private def t_x94 : Tree := unpackWide 75 0x164a23350b0004652810d308900468620e02c36011702c3d070040802042cb80f6045c0b1a819197058da040d059a43817163581004ba11ac2808071060201c418002720201659062e0597408012e847b0a016547a0a0081170123d830040802cd20c2c069060043083232e161bc08011734830b118b8f40c8c17163d030b82d08f40c17059bc08b92bb028c7b022576645cd61c0d3204a41c02cb20c2c0b20c010205c096c18b81635010b06a31ac191af6a025cde0c2e059ac18580d4140102008103416690e05c2cd214058690600810b05e3af3f83008184081a8c2cd40c8c025c3d850b8166a06058348100b0f40c2c05cf6045c32bc2cfe0406859a41918bc6859ec082dd9916c181a8d696c28011a510a02ca96418580d2042c17426b02008d14418012e84d40c02ca9a818b80935030581a81802045c5d3765e6e02
private def p_x95 : Point := (70,⟨[73,191,281,1531,8191,15583,131071],[1],77372517071800354557788529,87,131072⟩)
private def t_x95 : Tree := unpackWide 51 0x3cbd1a04c4e43c001002835163d03046226a0262926528d31050cc9623409883835ea5023107253d623408e62c163546448b025e2c6a5d09e809892990234730e0222c79020a4b851e8089464681310100d023881017053c810014f204004698409e86c94a04730e0b08c4512041603c81550d7a9408ea0403404e2043529e813239050b802224083432047102010ffed1a0588ea1c12811882925ea502318301497a6468e61464581a4082c171120436aa4a5323a030081a61026daac46991d0386b6c94a0241890083438810083438810b829462d32042e08c5a24080204010232f3552810d41870080e20402038810b8118b4c8130bd4a3463026204fffb52bd1a32830a0d00871020d0087102
private def p_x96 : Point := (68,⟨[1531,16381,82051,131071,372067],[1],77371608013030899062165067,87,372068⟩)
private def t_x96 : Tree := unpackWide 83 0x65e8d01298b03404a2142c221a808051681802043494c8098c783404310d01a04c98418c8d010c40c0b069062e1623358305928e9ac18034c60c160690205834831523059ac180b0d204023235298838686408c4240d0118448092bd3232050111a8185c0a360302c0f4040206202921a6408c6140d0610200c204010200810051a8180a0d40c028b8f604029434c98828a80535811906b1026206190d6204c604014690204458d40404321a620a1a190131050692990263061a190231050040802046408686206008100864698808891850d40c0a2e466a0642bc165cd40c2c5d186a0a02cb8d60c0346206008300409185970d60c1606a06008300408c8680a531830051a808050d20408824f40c028b8f40c0442cf20408849a418bc451893601190d0218848050d20408849a80822093481251a0264620600a3481002184081109348103402610201321a520e0b1d1535010582c8100990d29810340261020025102
private def p_x97 : Point := (70,⟨[191,487,1531,16381,82051],[1],147576153313415990127,68,82052⟩)
private def t_x97 : Tree := unpackWide 121 0x34c4290b008b8b80c2c171ac185c1235030040aa8d1961320b0132376989905809ffe4b11a6404ea3c2403c831d84a2cf4142385bb3e8307622bcf4044606893d0505c1ac08460689458100432388d0128b3d816d02c4c816ffe11dc6978111f418040c20c0b03c810503a6b0201535010128b3d0118814a18808034812a8049fe3409d08918171ec285c0b1e408040c20c0b03c810501a818034c60c3400984185c059e40968b084da04160c9ac0809459e8082c312e7c0202dff02640abfd24770e00d310103418808c80d3101006988080204040610200810442c3d850090f41c0586a0200810016890200830b01b00918b29173581058e8b8f40416528c5cf40525ea502343a0312991a0262060222cd204128098838170b348131554a02630621170b348101a0261020281e4080a0d204010610200094812e1ac185948b87a06044487a0e01116790a2e460a767c022a0147b06090350105c146b02170529467b06058e8b9e8098c932021c8480994a1a62731217290b1160c0b3b1ca97a3018008d1c81802046434043887191a0218418646814a318102c883d010c8d01253901250234cbd19c082c079020b5217114041605cf20525e9901553901196202188185c059e4098810520e4ac468841c009081858164185816818020404ca51a29870c811a29070b8b06a024a0234520619011481808144086408d14c082c0d204160b204046991041804144081a32550232c46984c80c34099062061716079029234c4880c0d1080834325202
private def p_x98 : Point := (70,⟨[73,191,281,487,16381,48991],[1],1180599516937827361761,71,48992⟩)
private def t_x98 : Tree := unpackWide 96 0x464c45c040a4349204c8698828125c350300b1a828080c204010601a530292f4c8d01328318a51a026302021a64841409124080234820401020081004085816408c805294c68041440808d4a2101011ac5e8c990397824bbb35830582e6a0e12461735050162e0300b60c050b6042ca82e810940262020585f02008d0c41c092e1a41802cd4141706a0a020308102c1a4180b07a02058348100469e98818092e35810125c6902058590201051020081004086804531200810d02c5e9298c482c1534810080d38810b01a408080c20c0406984080204010200b3487004085807a0a010d253081059086c022e42165c020d0540600830125cb40c02cb40c040a204340a414046818438040c2041642bcecf80434081880802043769e40d53a0d011b26aa5f264120b2e0d61405972d010021a61020b01e828011a3081004083408520a021a958948080265294c0808d0308300990d188085c059e8082c0d2042e0168a021702cd4048cb80b3d010d008a6142e0b2d010b8166a0200b3481004080167902
private def p_x99 : Point := (70,⟨[73,191,281,487,1531,16381,131071],[1],4835797433501219658186171,83,131072⟩)
private def t_x99 : Tree := unpackWide 67 0x3c86809cc68043fe921a049fe75127a9201c274161a649404c61c00461062e0147a023204692c91d0382c11116045c583a3d8125010d6239830d00438810010e20406808e61400461060051e40858221140c2d18223e030028f604c468c862061ac408c8720a0b0444501314a0434398101326206a0c583408c8710e17161d11604958810d3d390312810d7ac4e6041a0464c4e4041603c8105804c810580f2041602240808d190c40c1603c8131064698828251a31010d62aa3204e60c16022890220a30d1ec18068c404f4c4646302c3b41b24741a62f64804c614068098818b83a027c0232958c9009cc280a51a6588c4142e2c0f2052408d32946402010102046201188381d0b35813d926528a80464c64868e60c02061024ac5e8c8c60c0188080c8b1ec0802cd404320620293b4f434c60c01a6202793d02318302502620203528c40c0346202032047202
private def p_x100 : Point := (68,⟨[191,281,487,8191,73483,131071,149503],[],79228620901797077944367762021,97,149504⟩)
private def t_x100 : Tree := unpackWide 97 0xa341e85802071120890859ec1805463681022431c5a2c2817970b450311d18b0217f1f0080027106160bcb9ec080d0130810004e21401060059e448178b467a0a17918b36010ec2cb9b408004c20c0013881000984180167a02017462d14040083903004082202350500a0f2141603c810020e2045c0a1a4182c0d40c040610206808c4142c220f60c2e050f40c1611213d8117028690617028d40c1606a061203501171d0108b0a161107a0e162e3a1ec18a82c1ec085918887b0a022167902058e8b9e8080507906034027102462c441140c2d1af111da2c1800b44850041800b448d05c46bc5a2848050b9e40852170b450900b8b5a8a020145d09e808110b727a0600b3581022171cf8041a82e3974d8900597134040145d0a28080885c545830210b3e010110b230086a0b2e7b06023167b06001308105c462cf41c2e0a1a808020c05c59a818058d20400b2e8a0a0680871021782e2d14040585cf2140585cf40402c2e8a020046469c4280b0b9e4180285d120402c8cba28082e230b448302e235e2d3604118bdd8b4d01001082060009c4180167a060009c418090d4045c74046a06462c4435030b46111a818160d40c2406902
private def p_x101 : Point := (69,⟨[73,191,281,487,8191,73483,131071],[],38686108812740792425161011,86,131072⟩)
private def t_x101 : Tree := unpackWide 83 0x8a501233d0f000402343107044286a0e00830870100e20c54594908fa04028b4045ca4286c02161107a0a17028d6042cb80f40c84597290fe042c0b20c5c052d8123290a343d83232e52026d065e5c58e8d80c2d18226a0a0b814d60c00261020ba30535830161a4091814696808a4880919ec58050d41c462214b614028b20417051a4082214350300a0f20c0b03c83090173c830178b3d810b00f20c5c050f20c165c0f40c54160f40c1203c8300408050d214110a1a81858441e8185970427a0642160a9e81802d19f408b874287b020e913b3783044286a06161107a062e8c0a1e8080a0b9e8291948505d180c5c58e83d05170143c870161a4082c0b9e818480b9e8082cb8467a062a0b119e8082c2235030051a4188cb82bb378123290a2e6b02460505d140c8cb9482cf40cbcb8b1d0f40c462c226a060b814d20c002610602c35030b01a408a48990d80c028d2d03170e809a8182c0d20c2c089a4182e05348302c5c6a06420b173601044c86b0208990d604ee0914a02468c02
private def p_x102 : Point := (71,⟨[73,191,281,487,1531,16381],[1],36894487975991788101,66,16382⟩)
private def t_x102 : Tree := unpackWide 136 0xd027ff3d0264ca640e971669160093483230f459b428b8b4ecd6142e13008597059060b2e0d60403459a4181181350300d290500d2a030b0490600811704b02001308100a2d0100228830b1795766c022e23059ec08002390b1ac5888241e81874b82cd60c050a9a828050d60c002610200935030101841918b5e16c080b0d404016690a00810b00f40c020d184080114418582a35012f0b8ba0400505919737854d1a858f61c520b0f40c2c745c22808016790a00830810b1105a8b06170507a0200230830b29088f6040a459a8180320300418080d30812f08c59a83ac97510b1f048a468587a0e089189358300118418020411090f40c02971b40822091121c05074ba28281116114140143d030161d3d81170143d8302e0b3e81001689062a8c0b1160c125c0f60c0583d010b8283d0302c74b8f4042d1888d48a060b8288d140c0b02e8906425e170b450310bb5e2e168f02191a009c8580a0d40c220a1ac1802043404184185a3110d4040d02188281d165cd6045c0a463d010440b3d03170288c8a02163a341160c08810f40c0283c830052e3d0300d0238830580f20c05864f60c00b3c8300408a46c74237030340461060442479060151889e81806811c40a3b5322e36030059a41859da9171f0085c0b358303418c28011442802045c011ac18020401061601e8085c16350502c2d8102c2d0102c5cb40c0166a0600d40c010616114635810024070868c6158401188292b10c94818052020322cd604016294a404043fe046409ffc69983a4d502325602550234530200a51480aa81923252020192345202
private def p_x103 : Point := (71,⟨[73,191,281,1531,8191,15583],[1],590309962324239187599,70,15584⟩)
private def t_x103 : Tree := unpackWide 126 0xaa940a4988c80025e348c59a848004c204462c54b80c940d290105c586b060125a064608970085918b87a0a0b17213503172f762d09b418024d4148c089a8185c05348305d1814f4040b06a060081230b8b0f40c2e16843d8302c1a81806813081001401200d310294530a825e3518d6143abcb811ac19788a3161ec285c74587b060161e808222c1e8180b07a0200b3485148b8b1a8191829707b0a0141e4185c16467a0646160b9e8182c1d627a0a0111ec1805971e81802040646988180b85348300b853d012f2e3a2c3d830585c8cf40c2c03d810a45c58f40c1d5e2ca8f60c02971a818088b358106468a40c2cbd18b804011797b2408c61d24f528118848170d40c46172f011e988118c3988c86948281a02510a1a4a04f4c81c2e02cf40434044a620e9234052b1330500408020401020081008c8d18c180204002610232c43404c4141605cf404c52868098808946408c41c94643404e624160b9a8082c17114048c582e3d01250d0131390300098408009440800871021a624a06a9d4282c0d204160b8890201a51061a4a3204c40c2e004f20465e988d0239050680261021700444810059a808c2c468c614f44a64a60c034a20c04191a62060b01e408aa9408c40c34926408e41402061020b017448112409e98838762e2cd604c4f529929030c834a21432c528d2983010d4a64620a0b01e4082c0d20434658a5026206010347102559234c4c615240b14a2a0124bd024a62064a92f46991d018040c20405c59a80805106319294c94818c64a532520202043fe94ca498c1804645202
private def p_x104 : Point := (71,⟨[73,191,281,487,8191,18371],[],73789463870963701717,67,18372⟩)
private def t_x104 : Tree := unpackWide 78 0xcaabb166a0e8354c4b89350b0d0a642d89000984180a8b3505004097848ecd80c034ae0c004a204020a624010200870b02e6902160b9680802042c06a0a165c2335010081a610202051060b059060165902010d220517004b6145c582d0502c2d010582c8302c2c810b02d050b170b40c0b0b604160ba0434024206160920c2c5c4a0605896045c021a4285c04350317462c1a818b8b46bc3583058b919ac1802cd4048cb8086b020008ea50d1ac381a0231090222e0300a2c830b01a418b8b035810222d8300a2c83170146c0208808d60c5c0a0f40c5c581a419197160da048c22023d81044c8b40411322d010ca50d29030b29192e812382622c6b061752165a024a022e5a061976942cd60c4a34c8630a004590a004b9681858745cd40c5d787459bc18028d214010602c34810051b008b8a40a33601148d46766e02771a92bc59ec1966981312e7d02
private def p_x105 : Point := (72,⟨[73,191,281,487,1531,8191],[1],18448370124616857111,65,8192⟩)
private def t_x105 : Tree := unpackWide 77 0xf5880ed4a622e310b89358b0004ec6a30d81c010610a1602e790600810b0b86a0200b348702e24b60423161ac09788c587b0602c74b9e81800271060b01e8080114418580d20c2c232a6a0602e24d60c02c6c06162e0d60476942e99bc381a04520a02c5a0216170d40c2c171a818058d40c010610200b3489002288100228850162d011702c6a0200b34830160f2141606a020011a71065f17a3167c022e23059e8080114418baf23023601034290306468a60c0d0228830b11951ac08ba2858d60c05cb40c004a20c2c5e5c6a02002802401a325d246a060083483002625cf40475ebb610a6c0605327a5cd414941468b40c3201188192868c8c40c32946863060d010c40c5c8d4810f60405327a5cf804be4bb029a8188d8a397358302c68b20c4a16346a02252a8131090942e6a020692948180d148084a6234c4052494f4698808c4ca48d31011299022901006902
private def p_x106 : Point := (72,⟨[191,281,487,1531,9343],[1],288260121908434911,59,9344⟩)
private def t_x106 : Tree := unpackWide 61 0xc468114c682e465c060165b0622160d404010a2345e162d8505c0a69062917051e81844094a7a0a2e0a0d40c16221a8082209467d021608964182d1888d40c17051a818162a8cd40c5c162e0119c32408a6249449d8b60402cb614150b1a4280b0d42484161a808010c204008a204008a20c0b1a4a0229124635030142d8101a29830041802144182e251970085816818882c34830b2206a0602950d40c00861062a090d4043d4a04620e0646948286c97a3204c61416069020b01e4080114408cd5311a04730e010d0710201068c204020d08102008100229030bc2c6b020585906150b233501230b8b80449023462020a3d465b023a161680816168080234520601a5202
private def p_x107 : Point := (65,⟨[1951,4583,6121,8191,131071,143743,149503],[],324520981176102116951466233047969,109,149504⟩)
private def t_x107 : Tree := unpackWide 90 0x3a1a2c3d09044e815ee4fc1c2e050f204014224482c1d15450300206a08285805d12141711b1168d020b846169b0a0582e949b0202c11404bc165f1a8e0223014bad458308c22128a0a05c0a45030b05c228082e051120c5c1608a06165c463d4503251901a830a171604485000b4c83000282061da3178b4581170b022828580b9120416022408040408502c07534042c5c08a0200a2e8514045d78148dca2c0805221e81858111e818580a9e818a846127a060161e40822a45919e83802c790a0069c4082c3d1a7c0204416790a00a547b060049e40918457b9167b020220b44870b80a848b060583a5514040451ad168b0246ec22be28b4681045481233d853b029d2f2e8b0e230442d140c0588c6a301804a35040c02312890623823129b022f04518b45070088b22828019448117858f46a30085918a4b9161405a311628f0600b1160424170ca282802c35160402c1a89062e06205160c160548a0605e8c35180c08cb80a2c1801626418016264182c1709a022f8e11462d1a040448c5a2818583a2e45050028890608c585d1604242e0ca2818058351604029d173d030b03a5cf40c8c088b3d030b80a3d8302c113d03003881171d6a04228182c45488d140c8c2c45ad15e8c02
private def p_x108 : Point := (67,⟨[73,1123,1951,4583,6121,8191,131071],[],1237966192259776219181080219,91,131072⟩)
private def t_x108 : Tree := unpackWide 122 0x2c8d768c587d0a6a4a8c587a0e00094b5325c3d850442c3c870227458f8140143c830ed79d165cf60c232e143d0302e2c3d031702d1bd3d83058193d010028890a2f23110b45010583a2e8a0a118b851140c0b8588a062e0591bd45830580ca28082f23222d140c0b8588a060201a950414bc2e05a2818bc2f1c169c020bc168d160c059708a0e05846458102c0653414641617228080b1186a6c1801645010058f204113a2c3d0300a442282801444850024890602e0b450517230588d020161120c020204180b08d140c4602e8b06002d120c0b80b4d010b170857a2818a82f128d161402e168c062e02e3a34601048462e8b06005912145c5823228085c02d1a04530a451ad768e022e1d522c45810743458f40c5c3aa4088b060b089d1140c5c029d228182c089140c5c0148a060b03a5d140c2417a32e8c0216a60a307b060eb52ebc7d0608a9161e81858454bb46458317814e97768c0601116450300b0d468a0a00819410300ba3168d022e46009160c162e08a060161141402c2282800140850010ca0808058268080b87d020161140c0343a0109518b0f4140c970f4140e970f61404458f4140143c8305c58bcf40c2c05cf414340390100b0f41c010a008100408034ca0400e80c010600810028890a0b858bd140c2c178ba2828680410503b2e2c8a020b0114040022083801060c010600810039810020c18020c01020059120c24022418170b2f450100b0f20c5c1d17148d020646811c8191852345916042c460f40c1497463d8300b0f20c5c29168c8b02
private def p_x109 : Point := (68,⟨[73,1123,1951,4583,6121,8191],[],9445004556765235781989,74,8192⟩)
private def t_x109 : Tree := unpackWide 114 0x198ebcb859ac3805183589034583c8b0285c3d030058f20c02e2cf40c0163c810888c58f6041a020e4142c444622c282c0448304605a2828175f8e2d1c140462cf40c1785c5a30080462d1414017168a02005c5a68080b04485118bc168a020b01e41801679060b02a45030024f204460a2e228182dda905d160c179d47168b0608c16ed140401038830b0883d010e85970f414220b0f20c0505cf40c0c804e20c02e2cf40c76178b468b02163a5e5d1d180c2e0a11a2c181605d120c02f168a0a230167b02005c5a68280124483004082e178b4601236a1a2d788b023a1a2c34890288cb9b428020405c59a818004c20422021a838058d2042c4446ecfa1402038870160f4040b05cf4040b46173e810b02e3d050058f2042c8c2ebcf40401062062e050d60422161a828142e35052305c58f40402c69061605cd40c0166a020285c7a0a00b1e4280027102162e119e8180167a020291975e7e0246a4345bb1ec08325c358501a2c6a0a00230810b00f4141603d8302c0f2042c03c8305a30b8fa04058690a02cb8d40c0163c811702d18fa04191a18818588c3701000668d768c58da0c6a9518b1a8285264b8d4140e971ac28088b35050051a8280b079060041c408020400a3d050080e2040013883002cf40c170b0f204088b1a41858221e8182cec4569f8081d1a2cd20c8c291a2cf8042ca5186a06074baf35830222c69062e0e8b5e7b02
private def p_x110 : Point := (69,⟨[73,1123,1951,3061,4583,8191],[],4723273803015583520449,73,8192⟩)
private def t_x110 : Tree := unpackWide 107 0x5d184b58e6b0631161d350523012e1ac380d0c61c010200870040802042c064f40400861062e0087b021725161ec286990087212052207a0e014547a02028547a022e0510914040a440f41c0283c8505a3110f4040e814f20c170abc8cf61464162e6b0a00c2140206106058d079020d031030581a418008d1c408580d414018808580d80c0106008102c8c5cf40c5c0b0f4140d039050040e20c05822808010c20c02c3c810581a818010c20c02c3c8100a0890e0b088450102202a240859776a54c75180c02e2d1a2c288c5a98b9f018058d20c01021180b468117053a0f8042274043d030ba644e8e60a3418582211414014548a060b8e84914045c8c14b48a0605a3522a450302e7578922c180b228c4581173aa403148c022ea4581ec181a0730a0041c4280107106161a835140c5446bdd85a2c280b2e8c4505002cf40c00e40c010600b11204ec0b2e5e8b062e01160c16022408582e8c7b064605971ec18c8101c80858221140411064fe04d4b928b1ac18ba9160d60c0d0630a004308500a1a418080710a0581e4082c5c1e8180b2e8c7a02160887a0200830830b0883d0108c5c29ac28058d61434008e20c8c8a382d2a2c08280d20c8c29785cf80c00b3d0102e163d031d6a0b2f3e03089d168fa0c05220f40c2ddaf1d2f1c8c02
private def p_x111 : Point := (63,⟨[73,191,6121,6143,8191,131071,143743,499423,524287],[],5444526516349728885787249129660102995119,133,524288⟩)
private def t_x111 : Tree := unpackWide 115 0x442d189a160b02e264182317bb169b0e002dda6c18001248080585d1a6c385835a32e9d020026408020c2c460ba2c080b0ba326c288c0169a0a2e046a5da6c282c0b9d264280164581015459146ae06000b5505000b4c83004085802e9a020101a408302c0b934040b013204005a2818020408315005a281855184a2d1c042e01689064216bc2e45030abb2305a281812bcb88d140c05c588a060161140c160228088c0abcb89a06179a8b532e9a0a05c757bb169d0e002c9a120581145030040a39d802bcba68485c2c1e418bcb8588d1c045e46012e8a0a0b858790605c2c45010bc8c045d38045e460ba2c091cec015e5d54045f1945974d850ec41462d341c0b8168a0a0081000b4d0104605a2818005a68082f00a9fda9716ae0601608a68080d07302000491020029726c388e0169c02118054703190682080800b268185808cba680800a5d1a6c1800b2e9a0646005a68182c0264182317114042329768e2d360c058891936140057a5d3a0c0188b4d8311800974d870040820205811214058174d010b0b822c082e00b55031711805ab8080588a5460100a465c4d01175e0a768d1d360c11a9470b4d854700b768d340c4602e8a0611af762e7e0200680a483802e2d16040462c4d03318e0b8b23028162e1e818582e8c7a060165c790600b2e7a0600b1e418020416022438162e1ec08162e8cbc9b02162e46bc46011700b474d833100b2283834059e4181a230b458100046a0828020c0162240811804ba700864008d41050040e20c0086883020c8012e9b02
private def p_x112 : Point := (63,⟨[73,191,6121,6143,15607,131071,143743,524287,1048447],[],21778128900135365858601208924029046379207,135,1048448⟩)
private def t_x112 : Tree := unpackWide 75 0xb8742c268282c445e429a0a46053b5e2a9a0a08216b4aa6c28014448101d2f12c5361400a228080145c9a0600830b2e1198a28082d648cbc55a9b0a03ba6844a6838118589b060b0112140162240802c26408299795169d0a5e238bdf169c0e02017450d00046a08180462d12042e058f404046168a0a4602e2d14042c11af2e8c0600b1e80808c169a0e005912048c05c2d34042c1197974e0300588a0201034c9cc18580b9e8185c059ec08b802d140c5c585e468c060b05c7a0600b1e80829894ba7038019169b0e00110204002d321c02305aa8288ebc294cba74080059540c002cbaac1802040012041800b44811702f0b4d810005aa4380022441800b264080022441800b26419180169a022e05e0b558100688306008300024881001a2d340c03b0d16ab02465c0b7a45010040b58048fe5f1ca8b4f830058890203a5c59140c044588a06179d852e460102c44be8a14e812f16223b214d03119d852f154d0305d788c25340cb4168c5e8b94d033b5a0b465c8d02
private def p_x113 : Point := (64,⟨[73,191,6121,6143,8191,15607,131071,143743,524287],[],170141794311976458273811172426190278471,128,524288⟩)
private def t_x113 : Tree := unpackWide 95 0xb22a4471ce5361c7614e85f4ad4e8708c44168b0e02c745d140c2e02c89060b80b3a9b02002d120c0162242802cb9d45030bc191645360c058224080165cea6808585d488d140c54bc05a38181702d16042cbc44214d0704d177225340c5402dca14d033b134c17468d06172f02d16045c462f094d05002e9af4e012102c5e2ad4d0547420597238188c059140c2c7408a0602c112042a02dca14d8300ed0894d8500124d0701004881010081020081008c49341400b2280800b2681816044810460a154d0302e9a7225380c002d320c2c0ecba3008110590a6c18b81184a681908b02f156a701854059140c4602c8a06166a5c1140c8c0b85a2c282c044830008e2040201240c00120408ec29d0baf45850b044468a0e00a465d160c2f110b768b06006512045d7d7853b468c0a002d140c321a00a081846ecb8029b021d8b3a2e450508c145d7a2828002410500680524142c05c4d810500ba2c085804483111603e010160ba2c1858065140c0106008105e22168b0602e0b45031701622c182c045010460a2e8a0605c0b448315118b08a06090b8450300588a02044168d140c5c0a2f468b06002d140c1a002820e06802720a53765d7809f818058448129bb2ebc028e02068014103002048830b05d184d010340052404001
private def p_x114 : Point := (65,⟨[191,1123,6121,6143,8191,15607,131071,149503],[],5192326795515750421310865854302643,113,149504⟩)
private def t_x114 : Tree := unpackWide 98 0x290d462c45070442c2283805af2b1d1424016468a0a0009c428058e914042c05cf40400d168a0a008300048102019011a930600830b008a020059e819cc509459f408058b9e8185a30c4b9ec0a3823125d160c5e0595468b060b8c459e80802d79526848016469a0600345a6828020c0102001a2d56040168c8b0200b1745030b460c4ba2c0a380b5e57ba700805171140c014548b0a00810004e20c168c0f6140b03d030241722408010710a017167a0205458450107409708b0a0442c268385c0a46268088c0abcb89a0a0ba3291626818058557a6c085c231626419085af1728a6c18544617149c060162e5a9a0a00249b0276ee05a1be9e065e2302e9a0a0b017469a0a002d1414010200830040800b2e9a0600169a06002d1204462e02d320c231717d116ab020148cb89a060b8e8589a06238b119527008110b1120c5cec74588d02163a1709a0a0b1d0b89b062e5e3a171e8a7418028b89a0a0051526c280204000a04182d79776118140b1708a0e0581140c001204180b85918040b8b08a0600468710205c2c26818010d1020406808810e05c2c4501017162241804888990600169a0a2ebc0b0ca70182cb809a0602c5c2680828230ba681805845030016890202e1626808148597429a02462ca45dd89b02
private def p_x115 : Point := (65,⟨[73,191,6121,6143,8191,15607,131071,143743],[],324520337738636392422110737871033,109,143744⟩)
private def t_x115 : Tree := unpackWide 85 0xeb50d5f4c2d182c0503c870e828baf3d03014173d830b0193d0302e1ac08220b1e428440b467a065e0a0b9ec188c059e818580c9ec28020c20c0483d010340139050240f4040a8028b020e850b9e8180507a061601e418588d787f0602cb87a020059e418a8e8167c020885885141c02e1289062a02dca145033b120ba33e830b80b3d8100a465cf4048c14ed78aa2818410b5a5516140143c8103a5e258a2c280287a0200a2e4503171d82a53f81029d1708a12000814e8b88c0a1788859f028171d167902171c8d48b9ec085822114142c0b889062a1d8b23450301746168d0e0040812f016228281707d0602c1e80a38b5305d180c2e231ac18162e348308c163e830160f40c00438830b0b83d0300b113d01002c8a0600408300408014450304652168902029d175e7b061608919e828580b9e4285e2c8a31e81817051ec180587a0616bc0c9ec0968b53768cb9ec08014b9e818016790612232e1ec08b87458450323162208a0617028448305e385465e8d0200288a90146728d06029d0b9e818b83a167a06462c221e8185c051e818168c447b02
private def p_x116 : Point := (66,⟨[73,191,6121,6143,8191,15607,143743],[],2475912579736451178537668423,92,143744⟩)
private def t_x116 : Tree := unpackWide 122 0x4116c48cbcf41c3a1abc58f41c05170f42403408e20400238830024f20400b22418009448505e17028a0a016ec7d02016c47b0200b8b45810058f40c2c03c810440a30f614028b88a0e0059141c0b05c89020680240810b1708c8a022ebc0b46458500681204182e0b2f450301617468a06002d140c0340281021602e448500b0890600050204175e462c8b0605c2c450500b172281800b45810162e22818058b918040165c8a061602e4483016089020145c7a062e02c7a06465cec2c7d021622231141416222322c18b805914142e02d6a30185804483298aabc5a2c282e1664042fe8d0a001767c0203204720602e047e020b82cc8085fd3a14001768c020190241030762e048e02465cbc17151804bc58891bb2300874342cd21c1123166a0e014b8d41c02cb9ac181674b8d40c01060013105004184080d009cc09180b2e7b06058e971e818020c00139050040e20c0583c810002820200b3503010184180b1135010145c6a0a4602cb9ec29d8e82d79f4082ca45dd9ec28110b467a0203a167b0600710200b3503010184182c2236010b0891af3e83002cf4141482cfc0404340e20c05888f40c00239010746af166a061611231e8282c22467b06465e052e7c06170167b060201a710a00b227a020b11b52e7b025e2c228c7b0246521aec59e808a4ecb919ec283a162e790a0eaf162e7a061611461161446052e22c282e059e8280b859e4080b232e7a062f05c59e818460b2e7a0602c1e81801c40802c45030b02e224080297467b0600b2e7a061602e79024629762c5d1a043a0b173c8323293b162e8c02
private def p_x117 : Point := (64,⟨[73,191,6121,6143,16381,131071,143743,249727],[],10384640661055725337955056124030483,114,249728⟩)
private def t_x117 : Tree := unpackWide 107 0x8a92305a2829d829d175e26c388c22ec589b0e058a51974501002c4c83152985bb8e8d340c123b17974d03017918b4d030118b8b4d830b80b1340c010204180164503068083060081020c008122042c5c5e8ced340cb4177d1973b4d830a91c5bb234e0502f230b4d87005845360c0012080805c589a0e0002920e008100094d0500408280450100be1aae02000892020059160c000a080a382e16529c0a0b05c268085c0b1160cb42c1722c08122f0ba6c18046169b062e016268182c05d16040442d1a282802af465d16042c02e89068a2c8ced7974581022168c4d03170297a31340c1da916174d0502e14254d8700460534141191c35363400b174d05005c2d340401020472e169d060058ba68080a65c2d5a0c0058baa8080584483004080597974503002cf40c0b82cf4042c1708d3814168c0ba2c080404083002081020162eaa9a067a0b859160c46178d168c0e0581e408020408501617134042c2e08a020080910a02c1120c5c0168a0216170268080582681811970b2681853163127028118b11a0c02e23418002408300164d01001a2d3414032024903006404a30202f068b5501001082062e178b49460102f3a0b4d8300b85194d85002c4d0307617164d0302e02d321c05d182d34140165d19340c0059746ad0200b2e8c550300165d340c005974e8100b04c8300597462a8080ba302d540400120818b91e9978b4681014e8b88a06bed614ebb2e7e02
private def p_x118 : Point := (61,⟨[1951,6121,49141,131071,143743,223087,524287,1048447],[],348449554452595509204700257123456988095533,139,1048448⟩)
private def t_x118 : Tree := unpackWide 115 0xec226578b45890110b2281811051945010b236aa45e4a3038088511404241112a281809235160c11f089468c0a017027a060059120cbc5c8e8c5a2c18162f2e7516042faf92345a302802c69e4185c762d191414005a2808b858bc75140c1608c8a281802e15140c00b228188802d1c0402ec425341400b2241801644830581722c080bc5991a9a0a628c0b80a6828342f0b268288c0b82a68282c026408b9181626c18e8b17026818441609c02471a178b769e02192e178b2681858c970bc9b0603458469c0600169a0a00169c0600810b004d030040823a36a340a6c1802e049a06160465c9a06462cec2f2e9d0202ce912545070110af4ca3008044299450312800a0c18462f15450305c46128a06023161a9a0a4a02e2d1a7018340745a70180052e9a0a00810b005d340c002d340c2c01320401a94c814903005d1814e810110a328a0601281418303b095a8c06046025516140163c830581d2e8a060088b450300148a06008300418580450100b825340c0462c35341400b132145c00a8d380c160174d030040864b805a6c180201a920a00850040802040005220c2c0174d0100b91814d03002cb9320c2cbc0ba34e812d23029722c28247444c5180c004a2429191c025516141603c830b81622418161197450300168b0217004a681858b8bd1cca6c19882c2e469a06190162e99020320d4183001081064602c5d1404422e29168a0604844450323150298a2c18a8b0254501118025c8a0a0b80b4485210ba905a2c182411116045c46d4a45a2c082e059120c5d691b50b7a8b02
private def p_x119 : Point := (61,⟨[73,191,6121,49141,131071,143743,249727,524287,1048447],[],2787597768597649943123168741644195298219749,142,1048448⟩)
private def t_x119 : Tree := unpackWide 115 0x2c1132bc4d07000971341ce45e22462d3614421702d3414b54c091fcb9e45a74185a1470217f762ebd38048c54161340c2e1208a060083495040cee9858bc74a8e0208c145d7a6c1885deb2e0b551c040a42c5d340c77763a04ffebc5a740801626418ba10165e9a022e5e014626839082e3b50ba7028842e1426c382a0b23270180c80492120011021400b228080162680811835181401622818168d485d1a0c02c2281858111120c02e1689060005040c010200b0ba68281605d140c44168c2300859182226c0805c049a06005854830b00b8ab02023069540402c13414020698a08085ad0ecb91a681846160ba6838460b8b45030b805a2418165c1ec080ec5975e9a0e0b82ce9140c0053d030004e2042f0b8b1361400b1a8a0600b1e4080b089120c00b3c811d3b02c5d360c224605a2c180a2e1e81802cd604044ed78b4d03005c5a28082a0b1140c5c12237a8c060035140c2e058890a058222680918b816458302c1122808242f3a2e9c0a04809a06002c9a021082e149a0600589a06160099060491826818058b8990a522e231626818742c5c268183a162e5e9e0211af0b765c550105cd42c8d341c242f3b174e8300b17534d81016ed485d361c05c284d0500585d340c00099490700428020401020004ba6818002d520c5c005aac08006a3550100588a061601120c006a0818040408502c05d34042c5c08b0202f3a169b0600b17a6c08179d05a6c18058ba9a6c082f1da8591a7c0968b230b9da6818bad11859da68182d08b85e9a060542c469a060245e2e9a0601185a6819180b85a7018044a0d2480a28b5fdc451eb769d02
private def p_x120 : Point := (62,⟨[73,191,6121,8191,49141,131071,143743,249727,524287],[],21778128338946413775919884517584201860197,135,524288⟩)
private def t_x120 : Tree := unpackWide 136 0x8e0a74a9d89b122f088909b120581120c2e23052280816026428a82e38ed1a7808585e99ac7469c020002910a123b0bcba680858290ba680858b811a6828a82c11a682808c169a0a001091024605c169b061701627008245e0ba6818118169a061a0082482802d1af26c1802e8c9e06005972641800b2e56810b81725da3408585cd4469a0602ca42e9a0605e74169a0605e74169d0202224bd141c768e394812e8c0a17230511404842e05a2818548c5af1161409172322c08245c8c458101d022e8b062a00b44830b2a46bc768d06048ba3116045e3afa6d4091a341968b2305d140c2d097977622c28120448700b1722818580b91404058b91a2818b8230b47810125d197a34082a462d79140c09172322c1832009040400104449789a062e009189a0a2a14816990a21170a5e769b0e04817268280192e9a16008700408020401020005061c0106021a0408100428020404020408021401020200910200345a6c2800124c18020c2c0172a8080009460c010616011a740800124818000946040064baac081d978b469a060462e2c9a061700b448502c0890602cb8268082e8c05a68080b0b91a682824bcb91c945030248cb8f8042d68bbb23010bfa6c28b9188e169e020a85a35345030248cba3a281802c7b060073060083004082a1623450317005a282802c65161401020101021c0b0224080201a9202162e045015316232e7a8b062f05c59e818020710e02c1e4280204010202c1e418020405822408245e742e9c061085c289a0600b09a0616009906049d8b89b06230b8169a0e522e168c268381402681802040a00aa0600810e8585c8a060281140c01020b82c264180b2e231540c02e1646ac06000b548108d78bbb05ab0082c0b8990646b4582e769b02
private def p_x121 : Point := (61,⟨[73,191,1951,6121,49141,131071,143743,524221,524287],[],10889045457763958516770731009563668226191,134,524288⟩)
private def t_x121 : Tree := unpackWide 105 0x5e051a8c769b0e006af2682806225140c00d02820608c5e340a7008b82f1604efeed38245f0c85a34388c2c2e7a0600830b8586c02002d1414058174d030162e2281802c450300588a0216170450500b0f20400438830162e3d03118163d8302c0f20c5a162e8cfc040173d03004180047102005d32e9b0e031025d14140023885005889062e01645810004f20c0163c831700b3d81000b4c83170764a2d36040014a3524240b170bd340c0165e8d340c01d165d36140052e4d0100028102002d12140013c8100322d340402e048a0600589906160bdd972700805e045d54046b1d8dee8d3c14005a242806809c408019169a0200d024103002c4c830b05e2e4d01058252e8b0203d125d140c02abc5a2c1803519ec18004c40c1711813d812d2e4117869a34d8501245af4d832f0085fd7c0c72e9f120b02e45030004e2041608cba28180462d140c017168b0600810b805a282802e2d2a681802e2d14040b05c8a0a1708c59e8080024081118538eec5aac181608cb9541c2e00b4c81002e2d3204002ca9065f02c1a9556141704605360c0582e8d320c02c2e8a06002d140c01022382fb4099568301a0052404001474d341c004a281868c80140830b2e462f2280801121402ae45a2808581297460101e80b149031704916bd36044600971340c1702c4c830b422e23af4d830542c768d360c0905e5d360c0059340c008102
private def p_x122 : Point := (61,⟨[73,191,1951,49141,131071,143743,262111,524287,783487],[],696899349211708884003965342650455203108707,140,783488⟩)
private def t_x122 : Tree := unpackWide 61 0x3b0e892e26c38020408711858448a022a8c2c1140c000a08180104042c2e1d22808128106a482806402910a1202f2e9b0216052ecba6c080801a910616541ebb469c022e4682045e9b0e1201aa69b0a1180945032382f165d36141708dd814e070040817238b5e9f0202c465d140c5c0b233e8105c05a2c08ee228b2e9d1208c0b4505000235240c230165d3414058228081604483002caa24085c161e808020c00420408042169a1208c0b46010bc19168b0a0059e8180167a02320b045010460922808530842d5804238168c060bc2e7c06008302c0f404162e6a234d051502c234d8500014901000b4d0317002d360c0059320c0118b2ac08582e6a469b06016522e9b0600e85a6c0908b1705e9a0616842e7a5e9b060a859891a6c1812128ba7c180462dda6818580469b02
private def p_x123 : Point := (62,⟨[73,191,1951,6121,49141,131071,143743,262111,524287],[],5444533114812205025722535105704927201381,133,524288⟩)
private def t_x123 : Tree := unpackWide 99 0x552563a31361c00103a245d141476051a8e4a3828491844c5140d1c8c00a34285c025121c02034e204170128a060b82f029b0604717169b0602f05a68280014081008c353604170094d0105c05a28185c5811214171608a06001699020b8b0268085e1d025d180c540168a06090b84501172f00a322838a978b1d11414128c22628b060128141051714e3f7128e0600b8b44830b4602e8b020005040c00052404124611628a060a8586514146400282061500b450301708a0652762e8e9c74781230481a8b060b0112140b02e8a062305c45010b17022c082c8c1744852d0b768c2e8c0615118b1141c091708b020485c45050680820200591404121708a0600b114048c2cbcd4ba2c082c8c2e448323722cbc5c8b0207448b89a0646051abc769b0a5a2c825c469a0a150a4169b06048b88e9b0212841e8ba6c1812069da68294c168a469b121716461e8082e049141c00b3c81290b8e8c348c0632445e2c45010bcbdf76124e8123af3b17234284605af4505208bd376168c060888c592a681805171140c00b224185988bc5d1404822f4dd82d380c2902cba28181123169514040b81689060bcb8169a023b05a5c5a68285e1085a6818cabd7c842d56043b05a5c5aac0805c2d14142e08c5a28180ec597458301785a2c08020408501608906002c990202c0990217005189a0642160b97a6818ba10165e9a060b2a0469a060240ba6819dc24ec2e9f02
private def p_x124 : Point := (63,⟨[191,1951,6121,8191,49141,131071,143743,149503],[],664615216533099131280906046741906333,120,149504⟩)
private def t_x124 : Tree := unpackWide 112 0xe890b9141c06810820a00850900ba2808581123458101008106165412a3458100a35188b12010bf8048feec691a04541d162281802c5d141c2c5c19768b0e0b850217f18d34d852f05a997768b0a462c0b9e8294970167a0a0501e828002710a0161e40817029e8180b0b9ec080a2e1fc0874582e7a060085004085807a02170167a060582e790602c1fc09a9711c5a345830e85e168a060e8be38b468147058357a2c1a6bb0028d140c6a8c0b2e8a06163a5c35012f5382054fe025d1e1d7c5c2f719768b062e0b119e819a8b460b9e818a45cec59e8183a2cbcb9f0180204170bac65da2c2816be1abd16142c17973d051d05e2cf60c0a0b9d3d83002cf40c04038810118b3d0300b8b3d014d17c051a2c18a476462d1414050b9a41802cd40c04061020e8bc2d18045c16233d03291605cf40c3a178b3d03044462cf40c00b3d830b00f404467653168b06002d121c00120418bc05974601002cf404012328b060059ec09e82c17450318d38229168a020340241090010e20c01622808010710a016114042c170f40405c04f60c016224180164503017052240806804ca4c0819069c80802c44870110b468a022a02d8a3458300b8b5e8c060008d4107004180204001390300418580450100023526045c1d16c57a2c08004b9140c00b22418ba1016bd16048c1469788b0a422ca45c4505048442280849504a45030002820a76bc059160c2e2c23224182e2e3bb235e9c021601745010b8048c8a0642160b9140c8d68585c8e02
private def p_x125 : Point := (63,⟨[1951,6121,8191,49141,131071,143743,223087],[],5192317834758100107118041240851027,113,223088⟩)
private def t_x125 : Tree := unpackWide 94 0x28a83c8b170a08cf40c8c58173d03232e02cf40c16064f41401a818020d30810c89434e60c0d190139030021a2041805869140c00120818020c2c022808110b1e818220a327a02074485d142446051a22c28160448105c01228180b044830b4217522300800208992f168b0a161d0b9141c088508a02121109514042c3a444a8b0a0144635140cbc8e148c6a30080885194501210145c8b06002d120c091108a065e2a0a23458315164618a2c180587b0a0b88c7c0a0011c428140b9ec08140651804008388300b172280803473060083000481025f1c44c9d8b4583392ebc148c8b062d168c17450315210b528e8c0a054148d140c540168a0600051414340028106160b845030b008a281802040101220c0581320c8c162e13404048448a060540a4503058089060b05c4581015495233d83170a44a33e032301468f41c54583a3d050483a44fa041208a53d030a80a64f40c64680139030b1703c830545978f61419251a39870058f2040163c8300b2ea48c020011c4187417164501024463d830462e3d830008e20c3a0b8b228082c0790e058447a060110a7a022a1607a0609044c9ec08b858747a02170027a060581e418ba10b149ec09182b52a5e7b02
private def p_x126 : Point := (63,⟨[191,1123,1951,6121,49141,131071,149503,262111],[],166154326133859888663127567614909673,118,262112⟩)
private def t_x126 : Tree := unpackWide 116 0x52545a311414292a2d188b06761132bc589b0a0442c26818028c8aa68096a30297aa2701884b8a4589a06048215e9b062e0462d7a7038b808c4a68480ed7a3169a120310af5143c1a00a539870141ac08220b35010041841858445a020d12805043402c3c810140f4041d034f4041102cf40401068e20c2c22466a022e3a5e027b02290c85927c0e02834810041a610e2e050d804050b9a80858445b022e140790e462c129e828041a30812f2e064f40c2e004f4140b0690600b358102c0f20c05971a818058d20c0086202170a1935010b46441a80904197695141c11118b3d030b02e3c810440b3c89170283d010440b3d850040802040286902161d173601310d1280a08388c44027a020d01071022eec74bc09ec0904250a7a020029e408bc109429e80800b44830b85a168a061601a7a0616035030040802c5d14140203c81011a064e2040128cbc74e0300b8b2281802c7a02000502041605e5d1aa828002d521cbc0768c5aac38c80169906010212e9a0a0005020c2c0bcaa340800140830b4602a8c021702316bd581c055165d3a0400593414000a040802040b01340c020204088c0127fdd5e2d3e0401d8b2eab0a6200b4a9a020024bbd560500166534040059340c0102170165e9a0605817458102c08a02165c08d7a68086800504141602e8a06020102042e0014e01058195e8b060035080c000a0c18000a4418005a640858a4a9189a0603a24b89a0600a3426c28080d0910200d022481808024418595009a02
private def p_x127 : Point := (64,⟨[73,191,1951,6121,8191,49141,131071,143743],[],324521319350890862280396657004603,109,143744⟩)
private def t_x127 : Tree := unpackWide 130 0x2939322c2e8a160008014454a10211624004b88a0a725e22462d1614422e05a2829685cc22d180c2d08ec5d7a2c0918a85845030b8483d033b1709253f0108c145c8b06211705927e0200b1120c5d08165e8a02004814e9508a0a014e951f4185bb4711327d0a160447a0a1217231ec08588cbc89ec180b171e818b8059ec182c0b9e80800a7a062d2e460a7a06058b87a062e02c7a060b01e4180907a06172307b060081c418442d18450117074488a065e2c226445830b80a228188458d45d140c151785a2c1979085c2d18142e1208a060581745810b816228080a74a87a062e0e891e81978b08991e8185c051e418160b9e418a908167a06091546bc7a060422cb9e828580b9e8080167a060901e40845aa12f0b450702a92b1d188b0e00683a24b88b0a022047b0a0d00471021201e41801c41801cc08b8021141c2406af230281a190272061702c790a0582e7a0600810b8168cf40c2e05a33f810168b768b12460b07a0202c347a0632058b9e418040c40401060161e4080542d14148c5c023d83008184181617348102e091340c0340282060201745810580890a120174485002c8a02002d140c8c05c5a2c1801644810b0522e8a060b0a5d97470105808906165408d140c09128ba28180642d140d1c06af168b0619001410317230168b0207448b9e818b8028c7a0e2a0e8b1e81825188989ec085dd9481467c0642160b9e8185951187a0a048b87b020485c7a060d01c80969776028e49f408022055255188a0603a24b9e419d83a24b9f0091a99ae46eb8e169c06173b0568176274181645aa12f450323015a955e8b06170a44a345032f022645a28296a30222d160c2a2c1d22828122311450109151198a28088c051a458305c00a28180b0448317420b08a02
private def p_x128 : Point := (64,⟨[191,1951,6121,8191,49141,143743,149503],[],5070650384395473684345935002723,103,149504⟩)
private def t_x128 : Tree := unpackWide 101 0xa5c992f1c7c0a0ead1a2c7b0a0121e82846012e7c022e00a31e818a88c2c7b06150b07a061a00271061a004720e0103085110b06b020597079024a34013273060080d40832f1d160ba2c1918170944810b80122808584508458517814a88b0a2e5e049181411804ba3008585c1120c5c588d788c020091140c5c4602238091c702957646030b812bc8b062e00519141454230b22c1854161140c341900a041811868b450906802388705c163c810058f20c05972922c1802c448105c0b22408bc461a2d161402c22428525c2c469a062e050e96a6c180054503000a8d021623172f450100584c8502e1622418111611414028448a0217028448302c08a061601120c0102166a8c2e5e9a02194a1a02410308d78b80bb4d8117bb11868b4d810581722818582e114140041a82020011020411422c3c8504508b5e3d8300917228385c011140c0b0224180b05d140c000a041800b450100d462c8b0a471b508b450505c163d0300698c18004c40c00139010b2305c8b0602c327a0600d02720a0643409d01806809020c2c02e8a0608c0946810320d0284022a02c450123760d5e2c8b065a2d185c4583048089060481745010b08a12f22c18ec0a5519160c0125c8a062e004450508c0b2e8a0a0c80141070040e204000a04180b8169a0208c05a68080b07a020b01120c5c2c08c02
private def p_x129 : Point := (65,⟨[73,191,1123,1951,6121,8191,49141,131071],[],2535340445315948869446758769583,102,131072⟩)
private def t_x129 : Tree := unpackWide 78 0xb3140a3a62f46890005056992eec46050a508d1622c28051a8c45030058890612548c39450302415228180128d160cbc8c0b22c085874a826828088909a0a0686408920e12238549c061780b2e9b06170b08d140c163a0ba281802e2d14040b46221340c0049340c0059340c2cb808a0202c0990616842e09a0217828d1ca74184df4729952781b5978462cba70185af0765d16045e38744bb1360c0146a31341400b1320c24a88c394d030240a9340c0bc128d360d1cec5e985936040740971360c5402c4d030485c214d05047162a4d810a62ceca9360400516992e1e828211a2c7a0a074a8b1e8281112bc7b027608895e4583002c890a122322114042c5e74888a06046442912045c5284088a060b0e951140c8c2c52548b021aa12ebc7b0605458790616292a46450301d125c8a060226459160c00a2281804069020c0902e8a06160b8bd160c016234180204394a5c468a061aad2e2346830a508b0ba2818b8a508169b060b0e9509b0601112450300048a060201020c122e23228180168d140c1788c5a2818080408505970468a020b2e0469a02
private def p_x130 : Point := (67,⟨[73,191,1123,1951,6121,6143,16381],[],4835815038442358215413689,83,16382⟩)
private def t_x130 : Tree := unpackWide 132 0x1da3059e82aca3af2e0b46851d02c2e89120e858b9141402a32e2281805c59120c2405d1a28280014105001a830600830040800d41850002810a00b467b0200bc5a6808020c010200597450317005a2c286806506140201a810a0059ec08005a6819180b80a6c080407106048112041608cf6048c445e2c8a060b35465c4505011162281858baf08d141402c5d1934140125e39340c16230ba281802c7902005974503002cba34080b0b9e418942d18b9f408a8164a45834900120c0845a918b5e7b0a46440b1ec2804071062e014790e46178b2e7c0600d0271060021c4080b0d6045c59186902465c29c649f8185c587a7b061617189e8188a2c4a7b0612802720a06402730602a0b4483170122281800b448104a00a0c081d0b17450711844168a06058a4b914040888c5a28285acc15e8cbe1460503a145c8a0a00a1140c2c1712a280808859160c5c230a628b060b05c951404257d491ed2e8d0a0220b458501709728a0216230ac5458300b193d8304a3234e80c001390300c8d0283020222c65140c344a3d02830a0b118ac545810b2e2f21a28b060320141070010820200d014105000449010b01722c080340292061602e26c0802a32e4583005c5a241848221160c00a2280918445e2d140c2ebec85768c8c0605a3179745032102d497234280044105019311a8302094f435060c0c802820604676029b020902245850b88c22c08001410305c8c22c18162ebc8d140c00b1380400146a4762c2e9a0208cb845030745c588a06161d1709a06022162681802a32e268191c2cea549d060b02f469c0601901410300588a0600b1e42804b836030161a8080b07a060ba3161fc0a0a9af2e167d061d2f2e1e81822462c7a061611231160c46051722c1801645030b008902
private def p_x131 : Point := (67,⟨[73,191,1123,6121,6143,8191,15607],[],19343201596210143613934603,85,15608⟩)
private def t_x131 : Tree := unpackWide 111 0x2e04bc767a120b631d18bd162400100281a163c870745c58f41c088b0f41c46525c58f40c00b3c81175e9ad518b22c1803205040400468e40c01068e20c00b3d810442c3c85171a918b5e8a061229238e5d161c0142a8b060025140c5cbc05a2c08110b5e85161c019168b02460165d141c160652a281864250d418303400a0818151180a6c0859704a450302c0ca2c1800d410300028206000292020b01e408028c9ec1801a71020225e2d140c0148caa2818040c9c80805079060009c418483a2e7a02161d175f4d180c1a01194a820a0025141c2e0168b060b01945030042800440810004488145460128d060100d40850242e948b020482e949b022e00b44833b165c4a3f0102c08906120745d140c00a2a8a0a2e00b448501610a281800d129a060058ba6c1802e2d141404038830160f20400b2281816079021a19072060b01e418162e1120401061906872060d00871060a82c450101a8c58f40c5c52051bb234182c3a2e4503172f0e8b22c182cbe6914647030010d204182f4c0b458123350d5e2c8b02352f2e23458500b0ba2428528c585d140c2c3a5c13414044584d0502c08906431c2cbcb91604014b88d3404044588a0600a8cb9140c02c888906179702a346830462c2e8b060b80b448508cb8b08a0605c5a309a060161140c0162e8d0211971609a0246355e2c2e9c0201617448323352f16174e0100242d29187a06162f461ec18232e1ec1817161e418b8462c45810b818ebc6f02
private def p_x132 : Point := (64,⟨[73,191,12241,15607,24571,131071,143743],[],316914294355811184094216880731,99,143744⟩)
private def t_x132 : Tree := unpackWide 107 0x3ad45978b9e848020c40c220a1a40844e97459f448050b9e8097814154501150503c8706a4224f6048c48886b062e028d4048c4e528953d83211622973e85411216953f030281a4180214004a204002610209034830081841858e8358100a0f21401060b8b0d4045c024f40c54587284f40c12069060103083230b5e5c6e02053a2e1e83978442c8d16242c11bb2e8a02762cb8e979e80800b448308c5eec5a28280167a0a017167912170167a0e058350102c173d0102c0ba28085c0b348505c166b020b8167b021702c79060b8168d14044605c5a28080d009c4081617464505002cba28182eec462d160c05a30ba28080b0b9e8085a30174503150b768e468b0a08cbc2d1814016ed1a2c1802cd8048c162e5e8c0a0101a9504042e02cf6041217463d0300b2e3d030100e20c0173d03002cf20c210b85a280811161e828008c40c00869840805079060b01e418480b9e41811859ec18058b9e8282c2e5e7b02010308102216690646110b35810b22a447d5ca3428110b2145070340439050580f4140b82cf40c762e0b3f010020e20c1a040e2040583c8302cb8bcf8040282a890a0d442251214014b8f2040e97892282802971e808028b9140c00b3d03174647762cfa04004a2418a81c89468100a0aa24185c8c094503210b17455a8e061502c7a06171207b022f0a742e7d06044167b061601e8184807902
private def p_x133 : Point := (66,⟨[73,191,1123,12241,15607,24571],[],18889839469421034540721,75,24572⟩)
private def t_x133 : Tree := unpackWide 127 0x23af320b3687118b179ac4888059ec2800495043c00b2240801a72024602cb9ec0802dd9745032f0173d830081841816079020049f80918091e818b80d40c16069060581e408b8092f4503531605cf8040a054f40444059ac38004c2040093c81028e4a9b0180114408160d41401020201c4180247a02058590a02c5a0616230d8045c161a8088c585e7a1200082c5c3c87044583d0700a0f20434021920818050a91414010388103401388311af2e0b3d030ba3160f40c0b2e0f40c02c3d830039830041802040503c830482e84f40c240ba13d010745970f40c088588a0a0b01120c8e162e848c062ebc231645032f0b08cf61446a4173e8502c0f214010202c88458105c0b3d0301608a0600810b80f40c010388301608902014114045ca459188c02292e463585050b86a0a04458d4140143c83008343883118b82cf404857c1222c6e022e1d161ec1908b1107a0615460a5e7b0202c348317148b463d81116a8c2f3d83028b88cf20cbc15a9711a3009aa3162f3507088b0690e088b0d41c0286b0a1203501004080507a0e125c109e80804071020081150506a0601030830b02a6b02088b46350323028b8f6142e058f60c058b8f20c0163d033b0b858f6040163d030b00f2045c745978fa043a5cbcb4141474b8b214088b2d050051a838480d2040206102008302c446a020145a0601051062e1216808b87458d60c8458886b0601030850241a808b84a30d40411162c83170e8b5e6b0222d518bcd60c0aa4b919a419782b52e467c02
private def p_x134 : Point := (67,⟨[73,191,1123,1951,6143,24481],[],1180690436693394357509,71,24482⟩)
private def t_x134 : Tree := unpackWide 117 0xd20c3b22466b061182cd414722e0b3d851d82b4ec5cf61c1d12ecb8fa0c2c170f21c163a2e3d850008e4040043885004180c869cc08004720600720601a027102422c2ef47b060901e4280047102002347202462ca4b87b0205150d20c0e89173d050011a3907091d115ef4f40c00f20c00438850058f20c02c8cf40404635da281802c8d140c0163c810a4740973e031500b3d03048448cf40484a404bc93e01175e01463d07150b52743d0516888546c4f40c028b993d032301634f40cbcb84604f40c0b03c830b232eb43e01048748b13d030541464f61404038850ba3a37604f8042ca80f4045c004f6145c582d3d8500b813d03011163d03046163d810034e60c00138810580f20c0b03d030680e40c1717a33e0105a305cf214b42d1b5173e030a82ce8f41c00a3c83190013903235e02cf80409044f40c0053d81048228cf40c00a5cfc048c2d79a973d810582e3c8323722d78b8f60422a5082cf40c088908a0e2f028d467a0e1702879022316221e83805909e8181a0730605c467e0217230a5e7a020b814790602cb87b061605c7a020b81679062a8578b07a06092a8cbc7c060542c7b060125c7b060201c418040408102225aa3a3018590474bd1414245e762e8b0a002d120c02c5e8a060d00271060b81644810b17970f8040a40a8a0e35af3aec2d1e040bce85a281800b448300b17a2818040710600834408105e75d85a281858bcb87c061611971e8097d30217f22260afa34089468c872060041c4185874abb11604d628b859ac1845083503014a86906161142ec7c02
private def p_x135 : Point := (68,⟨[191,1123,1951,6121,6143,9343],[],37782679987729647366779,76,9344⟩)
private def t_x135 : Tree := unpackWide 135 0xd18438682c350705c1a8288c5c5bb36010161a41805991e81806811c40834641c838a458ba31e8380a2f25d9f018110b5e7a0246220591424052e46f57a281808c68b450523016bcba28382c8c17450700b08b0e2380dd2346830160f204212497168b020681cc18020c010202e722d160c390545a2c3815009ec08210097450319006a30280204000a042858d01e818340a5321d0085a5017450104200974d030d05502c52e1c000a0408c8004920a1634045030040ba3008640052a4c18340169a060080d41030b00ba2418297023458100806a10080087206194a069cc18020c000a04082cbcb87a0a02e2c7b0a00b1e43802040163d01002c8a020011c43802040163c8300408002410102316e4f60c04654f61c01020049e4280127a0600050204004a280805c49e41802e2514045d185e2c8a0201702450301a0239031708c2cf604167578bc922c180b765d29141408c2c8b0a00b1160c05c588b0200b724603170462cf6051c2f16648a062f0b809141423058ba2c18585c1140c02c22c181a0410300908a02a64617027e020b05c44850110b5e8a060231c5af468115016f57a28182417628d140c00d1689065e05c09140c2e058f40c2c5c0f60c0583e03004082c0448502c45197a2808a859198af45013b522c5d18f804525c8d88f80c14745c3d0302216948a0a17910b114142f234c5a2a2c18230a5c7d0a0081002cf41c2e03e0302c0f20c058228080087102008305c1a808b8ece8b1f0088e148c69180445a91af0f60434c928620a11465e36030511231ac1918145c7b0a1201e4181607a06220b231e818141735030059a818580d4040163d030b02e3d01113a5eec6b02463b22358109475e746c02
private def p_x136 : Point := (68,⟨[73,191,1123,1951,6143,12241],[],590369332770877020149,70,12242⟩)
private def t_x136 : Tree := unpackWide 98 0x40610e0b1d2f3505118166a0a822eec167d0a22a446167a0e0297233501029d170f4140282244802d29ec08bcd42e997450508ca5dc7168b0602c451af458505e052e8f060460b45810462c44fa051c5c745bb3d8111d3b24579da3428118b4745850058f40405c168a06235302d161400b3d810465c8e2d38042f6a162e8a0e05ceaf0b46070188b468b06720465d180400a2283801020401020005020c5e0168a0a0009c418160b9e8280204010211a39ac5a78180044081002972281801645032300b23009782c8a31e8285c0b8e7d0a0071021601e8085c051e8181607a061601e4181a072060059e40846a69bb0b458301645188b0a0052eed1c0c00b22808014b9ec1800272060059e8185c07a060581e4088c111120cb48e988df768b020442cd40c02869060b05cd20c5423166a0605c58d20cec2e2d19b40814e85c45050220b3d0500a0f2140e8b173d030bc8bb0b3e010bc14b8f8040283c8305918b8f20c8417163d030a918b0f40c09170f40c0163d0104416428a065e22ec2faa147010eaf170f80c02c3c830228c588a060161120c84bc2cb88b026a2f1c2cda0c22231b0180a2e34832f02a32e3d83017163d0308c2cb8f40c17058f20c058b8f40c0b8b0fc04001002892e52766a02
private def p_x137 : Point := (65,⟨[73,191,6737,8191,12241,131071,249727],[],79228573167624578509921598249,97,249728⟩)
private def t_x137 : Tree := unpackWide 73 0x6a8c6978b3d07044163d0500418008c214040610605a30d40c0586906008100118428040c20c05918f4040163c8100a0f40c17852e6e020882c79122e05045030580f20c2423173d0300b0f2145c168c3d030b85a31b4080587906461d8b1f80908882c7a0a46257910d6041211973d050059a418320d3103004288305c5869021208cb9e4185e069ec1819009c8180c8050604008610600a35030051a40858745c7a0216525c464505058e970f80c2c110f41400438830008e2140b85a33d0705971d0f60c0586d060083008184082cb9d079020b2e3a1140c0b850f40c058b8f40c04038812f118b8f6141a010e214170b0f404170591a2808170b1e418462e16450102e0a3d030028f20c05970f40c5c058fa0c00239030c80d3a03004180d00502045dd948b2322c182c742ebd180c0142282802e2d120c0b8b1ea2c0817852e7e02
private def p_x138 : Point := (66,⟨[73,191,1951,6737,8191,12241,131071],[],618975706471609207946505737,90,131072⟩)
private def t_x138 : Tree := unpackWide 107 0x9abcca3bb2e7b1629160b9e428b828114141603c8105808906121185d140c05c168c062e05d37646810b2911973e03022163d0500a173d850051a6a0201a02710200a3503004180204525c086a12008310311910a1a408220b3503004280d0c60400262061605cd40c010602cbd19e8081a0130870b00f20c01064e40c05a30fa0c00438812111059ac0858745cd6042ca4b88cf40c5dd948b233e030220b3d050010e2140b46ee38fa040d004e40c2c2e0f40c00238850058f20400b2e8a020141ec18008d1c4080021702cf21c29232e2cf41c110b0f40c0286a060013083023166b062e058d40c160b80c0106008123088588a06170287a060581e41811859ec18b816467b060b0358300640600812d1d17163d030481a828008c20c1406a0600c204040610622161937811a972f462cf40c1d0b8b228385c141ec1816228c7a020281141406804e20400d028106121d9197458111888588a060b8287a0602c1e4180167b060059e40859a972f464503059497233e01051917973d031735025e8c8a0a0b52232e4505168b3a173d030b2d76745cf60c0483d050008e20c1403d030026439010100e20c14034f40c0a471c34fa042c52465c8906169d1716450308488588a06054287a060122e7a061202e79060a01e4180027202172902467d02
private def p_x139 : Point := (66,⟨[73,191,1951,8191,12241,107791],[],75558433417710144721321,77,107792⟩)
private def t_x139 : Tree := unpackWide 55 0x1a0b348d00b1a418160d20417028cb614170b2d012f23162e6b0a170b0d4040b06a020b810d41c010610605970d2140586a060b835830021841805879020b85968180b168080b07a0e02c348106808388502e8c2cf80c0163d031906839010bc716ec8cf604010388305d182cf60c02c3d030160f404058b20c5c462cb60417059a4380b0d20c041a64a2040b2e1a81805964180434510202cb87a0a23170b350300834c98408058790602c2e7a020682cd4142c03c872116bc5c3d850aaf46166a02155e8c587a0609465c5e7b0602d78b9ec180167a020b05cd40c2cbc8cb9ac181619348117165e8c3d812d76351859b0091978d76167b02
private def p_x140 : Point := (68,⟨[73,191,1951,6121,6737,8191],[],2361415844279350581407,72,8192⟩)
private def t_x140 : Tree := unpackWide 118 0x248b0bcd41c052832621e0d02cd224004a2142c06902160b96808022e3605170163d0100418020c2e8c58b4041197166a0a05c58d6048c1716bcf6045c04bd18f40c2e02466b020008014646894c41c008690e02c5cd2140106058b96c180b1680808069c4180b17358300b1a808011735050b0173d85092e08cf4042e02cf40c1603c810d002610616841735011711812f3e0105cbd19ac2828465cd41405c59a418a816350304834ba042c11973e03154605af3d8302c1a418080d31010041a610616172f467c020a1a0d20c8c2869daf3d81009931298508c68b414008a21c140b614170a2c8102e14690202c5906020308302e14690602c35010b05c6a02020d14818b8023583151606a0616034830241a418128c88d8042c8c2d031108cba0c0a0b20c2c0b9a818a80b348100a547466c06165e768cd60c140b9a42814465cd40c5c118b3f03150163c8502c1a418c81068c20c0a06a0a00d204018418040c20c0023881048465cf40c016690676162f36030082881230a17973e011702a71d79b008640b350517998e166b060b815e767b0a02d2a31ec183a171ec2802c790a0442c7a0600a1120c23292e2c8a0600b174501170742c8b0200b1e418b8741645810169519a81859488cd60c0e8b9ac1802cd20c5c1d0b3d01179902cf404475e2e6b0a2e160d214160b20d7d8858bc041747166d0a00b360105e166e0602c5cd20411859a8183b46167b02
private def p_x141 : Point := (61,⟨[8191,9343,24481,131071,524287,1149943,381584383],[1],43556142995086333226391136680957744535419,136,381584384⟩)
private def t_x141 : Tree := unpackWide 70 0x92f5b43409cc782c2e327b0e016348108c166f020161e8180587a020d020c424020a20c01020b8b1640802148081a04520292044a0d41110058f60c0163d01011a3231390d008d3218848161736030059a408160d2040b03c810d010a20492070996234ea2c011a0e4240583d0101608a0202c1e4080b0d20434041840802040810040806a50272060081002c6499390b251900988183401308302c2c81064012081801644830040800472023c816324c9cc1800471020011c4082c0d34810580d2240800471020b8b231f0082e2c8c7a023d0c809c828620d31050621a630609404c40c00b3c810c41a62021e8c809cc080bd49191c82805e86473060c43472060c4347302017b24647302490354087fd28d3a830f43204e60c1ee13204e8049204941a830200b34810b8e5c5e64f40c16bcb86a020081494a34026302
private def p_x142 : Point := (62,⟨[191,1951,8191,9343,24481,131071,524287,1149943],[1],42535296005109219314710842251447106213,126,1149944⟩)
private def t_x142 : Tree := unpackWide 135 0xd49623205047c19f21a040cffd0a5c2c1749228185c16327b06017027a0276230b0217f3f010236d124d0500598974e010173d168b064602c7d0200406dfe652a0ca801679060b034810004e41c0c8d188280d0130850011840800471020081004080014081002cf4040aa545a2c180320502040191a83161601e40801a720a0081010184080204010200811700b3c8102a813985002cf20400261020009020400238810012539010760b3d01002cf20400b468a0200528720a0059e40801679020059744810004e20400b2e89020008090890a0585c7902059d918d26c1919d8b11d18040bd88922818463b4a2c9b06328e5c16769b0a0101020c05c2cf20c02c3d05002cf204010216340c9140c01230ba28180b82d140c02c2e8d0a0005020401060009c408008710a00830160f404230488a0202a2479060151245010250234e42c013d1a3a090165c3c8500b2ec4f6042e058f414160b993d0102c2e64f404c40233b4e60c1a059a408068131010b01a4084612347a06170b0790616034830b01a6a06001308102a123d8500b0890203404720600830581a40802321a41852302a248a02004344181015123c810c811e8d20c781784914154dd9184eb3f011d918164d0325170b46474d830681622818020d1040c01061601746010b015228280247a061900529cc08009268181182e3a70080127906011894501150092241854178926808320434750a0340241850024f4045c178922808024d2040d0c4092614004a2408009264080027102532d0b424601230b6baab48d020321a72025a108a914040d313204e40c0127f8d3132050a040d49623205260c001204080047102
private def p_x143 : Point := (63,⟨[191,1951,9343,24481,131071,143743,1048447],[1],1298076585514407845770474599382083,111,1048448⟩)
private def t_x143 : Tree := unpackWide 136 0x652811a313a090118864e43434c40813ff991d48811161e81801071060011cc0808641a711e00b1e41801a72060162e7a0606804c40434026528e40c0168cf80404323708e82c0165cf4042c0b9a418ba302cd40c160b9a8180310119020d4a39070058f20c2ca82f3d830034e41400b3d01002cf20c2e0168a020011c418b80b1ec09281320d1cc1802c7902014ba31e80801071020222c7b0246088b35810083439030050f20400838810d0cf902398f017023c810d12128f40c05c08f60c02cbbb3e050069939030041804341c40858119ec180167906046bc2d1404041be4c8e63402d18d3d010b05cc9a4182c2e34870b82d69b0085c583503004180204462c2e6b061702cd60c0b06b0600c80c010262647a04730e7a63b408d1cc885c0b767c0a00b9f0180167a02015467b060092e7a060be125d18042d182e6d021702c7a0200b34812f05c08f404bc17023d01194a1b8408157f9d8185c0b1e408058b9e40806811c408080d3081024baf323e010245c6a02935407c8d1cc1801071021505bb4a7c02465416c4d60402068e41409068f40409069020901e408b859d07a0202c1e408692804c9c84805879020163481068c808e40c008388100408058790201634810b82a30f40c0b0b8f40c54058f40c120b8f40c0023883002c89026205252869d048ca56d1a0475162e842c1ec08842cb87a020161e40928d32021cc282a0b1e80802cd2040163c81170b03c8102c5c3c810010e204f4092b08d3a0702c0f2040b2e0f20400838810d02038810580f204f4680864e61c08a3163d011881250d39053125190139050100e20400438810100e205258814a0d39030100e20408858f2041a640494e40c011ac464e40c0102
private def p_x144 : Point := (61,⟨[191,1123,9343,131071,249727,524221,200548351],[1],5316912009585769376647942842451707003,123,200548352⟩)
private def t_x144 : Tree := unpackWide 40 0x894c9c898004c214034098408004c20405a31b009289236a9d428250162720e2e0587d023200469c828080c20400b22408004c20435280239030080d2041802040188280b46bcdc0434063020a01ec1802142c2ebc8cf414010616119535010585c6c0200d02408100432630a020510601a3083010346102008501064630200710202c1e828020c00238810042800471020009020401a6202004327302
private def p_x145 : Point := (61,⟨[191,1123,9343,131071,249727,262111,524287,200548351],[1],1393796582175554460022831640070902840127351,141,200548352⟩)
private def t_x145 : Tree := unpackWide 72 0x18868052a0c9808641c839299034720e323d038529c85802d1914040340a539090902e3d8300408020494043266020011c408a8161e40802c79020011c40800471021a004710292940699410700b172282802c7a020059e81802071027a35b4c80b1410b0016890a0059f00802e2d1a04046165d3c04620524692a0c181a250272060059e4089469e990273060009c408004350204640046a0408b8b01e8080587b0a00810004e204f435892d52105b0811e99aa730a1605c79021a00471020d00929060400120428016448100164c811700f60c020388302c08a021af4058929040c0201a48830b004c81034c83987170463f030041816232e468100b0f60434020e40c1a0132208082804583004285817114040102016114145e17233f810190d21418020c0011220419034e40c00e40425620648ca1418058450100208202
private def p_x146 : Point := (61,⟨[9343,24481,131071,249727,262111,524287,219640831],[1],174224572847460411703088285856794431669827,138,219640832⟩)
private def t_x146 : Tree := unpackWide 42 0x620768d497a75120d020c9c8489408c8720e02320d1c44a4a50c8350424640862364a08680165d160c004388100164c8301d02d3e041b542502830a2a00b45010016890200591204000a04080014081000281021a0014081000281022e0587a020081008c86b1390109408c9ea0c18b816114040583c8105c093c8502e093d030040d20428b82c467c0202c8cb918040b8128a02621a04327206257a04c435040c05c128902068106504041403d0305c0f40c34040e20c2e16089022f0b8b1f00894c80872060c8087202
private def p_x147 : Point := (62,⟨[191,1123,9343,24481,131071,249727,524221],[1],649037113781450240444601255913893,110,524222⟩)
private def t_x147 : Tree := unpackWide 121 0x2519017a73320121e42804a31e808025191404c4323408e4241aaa0384e61c02c690602c348300408160d204f4046bc9900835852811cc28021a6585061408c58fa0c0845973e010165c3d010041a6102310c8d0241830008e2040046102321607a160b85991ec082c0d2040206984381617350102c173d010b02e6a0201031030043239810080e414010c8e60c0582241803409020c05c597a2c18004710200894c906040014a1a023187311a0c98c2864083105010d624a620a001308100218418004c20401038850004e20400864e20401069841895881069c808280d40c0d0c98c18680830830b8588cf4040586a061185af36810bc166b0602c350500408021401669020059e40876bc2cd60c0b8b1ac2805206008100b1b01802040d014a390b1102c3d8500d32630a00130810091a4185c09467a02050847b0600d3274060201c4185c0b1140c0b05c8c06008100464621202c35850b8166a020083002cf204034a40c020a20c0106102128119320301a18c18080c20c00238830004e204008620205c587a0a016360100b0f40c00e60c01060081250046302310d011d00868c808c41c440b1a8180694828020c002610246151740804692948280b16c1802140102008100468a8040b8b1a808e85c2c7a061dbe5c2cde041a02188385e8c2cd804008a4040d0118c085e8c2c7a02
private def p_x148 : Point := (63,⟨[191,1123,9343,24481,131071,249727,262111],[1],324519175939860677029678093378263,109,262112⟩)
private def t_x148 : Tree := unpackWide 115 0x34c81aa94e6340011a4a0232f5067402e2c890a02e6459e408230b6245050175e05da2848058da0402d18ba2c380167a0200bda5d161c34024f604ec02cf80401020202e7c020b02e7a020168c5d140c0476173d01023163d010008810a0091120c0059320c5c16465e8a020048990292370a51901420b068c80482169202194a2486805c5a345010132db252d502aff42870b2e0468b020b0112041605c4c810161722808f4aa34cc92482918170b26808623d1a410100164c811e8086482020b8247b022e46125e46010040e204010d0e20432058a51ea0c3858b81e4180b1723458103496a80924140582e8902161708c9a020081a71020d008408305c12132048c150f4047a06a8c8d92498300048102320b045090582e228082c0790e00b1e408002408300b175e8b0a0059e8080167a020011c4080407206008104041a17bb2341802041030024a644a8100140121782cf60c02c3d0500418002710200850040802041daf0b3d83017163d8500620600830040802c7b06008500408020402327a3483162202c45830282122c1801060c040204182c05c9a0202e2c45050058f8040162281801647013101128e60c4af40b10e8049205e8d312101819011040c016228084a1a024103001082021a04641c838880b1e8080b8b1e808340bd321d008e82e16450105e8c2c8a020d00929cc08346404c50804029719228084845187b020281e4080507902
private def p_x149 : Point := (64,⟨[191,1951,8191,9343,24481,131071,143743],[1],10141232996945496209828400904899,104,143744⟩)
private def t_x149 : Tree := unpackWide 65 0x313294086bd390d31038529e46a1068002052e08a060161120c24bc8dd8ba28088c14b8450305c74588a0612017450500168a020170b448323016228185c0b1e8181607e027a9554c805061c652814906a0c58ba10b3b2f4601108b8b08a0221170b11404422e163d01069900282063202342541030020e2045c2c089020b8584481494a326d02830a2e160448105c5822408681010204010388500a5c3d8300b2e3d0500118838582a35010021841805971e8082f0b3681017168cf40c00b3c8305c8e8cfc0c05869060161e808b82a307b0208816448500a5c228280512974481005889061208d797450117054608b060b0b845031502c22c18242e8c4781091d0b8f21408a3163e050222c3d013b029792bcf80c04458f4048c457858f80cecb8546923f03178b3a5c3d8302c5c3d010014c811a189c828220b1e40b0990234627302
private def p_x150 : Point := (65,⟨[191,1123,1951,8191,9343,24481,131071],[1],79228933969444023316873129239,97,131072⟩)
private def t_x150 : Tree := unpackWide 116 0x49aa34cbd4a398d0004080710a0297191e8183a2c347a06122e8c1e82876168c7a0a460b179f0182cb81e8080b0d20c46059ac182e0d80c00861060161e808585d18d80c8c0b1a8185c8c58d8042cba91188a0202958990d1c85800a3495899017a83160b1102681858228cc49a0600a5c649b0608c88049a0602e142641805c29140c01622818ec2e1645030b805a24382e02d14140582e8b0202c0ba6c18004408102c0ba24180b02e9b020b805a6808a8b1d045030b2a1d08a060488a31160c01622428585c8cb5120cec5bb9746b48c02120ba32d45030765e248b061746535e2d180ca6118b2e8b060b82c7a0602cb8d40c0166a0262046528df2f5062494c808d556284120591464a450102c45188a027a3402926506140142240aab1024a7a35040c04020408008408105888224082c221120526a8699024a8206004102049434c8118a0828020408100208102008102040d00882021a32021c808692b132047206011a07102317a0528d1c8489588d3205e9c84a4869901c295063c460a5c948a022f114616c49d022f11462c450500b322a890676298d12bd140c5f1c02ed1a2c182e8c027b0223052e1140c768c14bd1be8f021ada04043ff24ca1048052e1140c0162241848171140c05c168b0600b1160408a3162280a481614a62350814f64864940a0c2858069120402c3489020201a408155024af2f46a10180806902040882c89020882c44810221622408020710206804408101190d0e204340cffd8bd32940c9430905888228082c742e26808a8b292311404c4652811a7a8206034024081004081a0110204364d56205e992083834c804410106a5009912404646b1014a208080087102
private def p_x151 : Point := (62,⟨[1951,9343,12241,131071,143743,146683,262111],[],41538612705962339126540957515564949,116,262112⟩)
private def t_x151 : Tree := unpackWide 93 0xb85230f21c170aa48cf41c0442cf2142c2e0f21402c88f40c00a5cf404540b0f40c125e4634f8040143d830008e204022168a0e02c112140011a8206119702d14042401a8a0608c2e0514042cb88c2282816ec5ceaf46830014ba2808a80b11414125e231a8c020900d450300340a0419d8462e051c042e0292a3018160891404b42c745cf60cbd08442cf40c1611193d8300b813d85017acbaf3e0300b173d0700098408004c20405e2cf40c17058f40c0586a024602cb9e81859701e8181607a0600850010e204002204085c2b5465e7a0603a2c5d141c231105a283802971120c0168c6a2819180b8145030b88c2c8a060585c4505002c8a0a00b1120406808810251165e5d1d1c04014224080b0448500148906002d120c000a040848035140c00d02820246bcec882d14140b11462281802971120c017028a0a1605ce5161400b5e8c0600b465d140400b428b0a00b894505005c5a240804a029306005c5a640801cc08016450317005a34082cb91845050162e757a301800a5d140484162eed2a381824118d4583001a8202230882d140c170292a30180b0891404170ad5197a281816525c8d140cbc1d162e8a06230882d140c170288b0602c22450300168902
private def p_x152 : Point := (62,⟨[1951,8191,9343,131071,143743,146683,391711],[],41538665138981532503526850105395899,116,391712⟩)
private def t_x152 : Tree := unpackWide 88 0xabce8347a06164645a8bd1415145a322d45e8c062ee42ca48d141416b43a2e8a0a5e2176442d161416088ca2c18230b81458504616bc6a28391c00af458502c2e3a8a0e005912042d782e3a8b020009c41817029f0084602d160c0583c83004094c45015e9c0e058bcb9aa683802e2c9a02017163a9b0a005a34583002cba280802c229a0601182a681802e2d120400b3a8a06001516042f0842d36140585c8a0205c12450300048202002d1204c40b0ba2818c7b82c5d1c045c02c8a06165c461140c0b0b88a060462e4605002c890a017168d1c0402e168d3c040012041802e2d1a68085c2518450502c2e748a0a12017450300b85a280802c89140c222f05468c024216171140c2a0592a281814035120c3419012082919717859140c2e2c4622828017458700168a0e002d1804000a0408000a440800b448500168a0600169c0200169a02002d120c002d3404160baf22c1802d19160c01723018016448300164d0117460168a02084442d140c0a8288b0601222450309008a02762d68745d140c5e42ec885a28182e2518450502e251a923018a80591414008206000902041202e8a025a17128cc51804bc5919182768d02
private def p_x153 : Point := (64,⟨[1951,8191,9343,12241,36671,131071,143743],[],324523862269548473883722500883953,109,143744⟩)
private def t_x153 : Tree := unpackWide 116 0x94023239072f3b35d868f61c4644bc04f41c04458f4145c46143d030597973aecf80400439030008e204170a743d070028891208c5889140c0b8151a281817460b450302e08a0617058448300e8b8b4d0300284d030001488300228d3404231622228082c2e7445030462c8af22c18765c15191604160224090858887b0a1523051e818257971d1ec180b079062e23059e818b8161e8091952f0a1e808b82c747b06462c5e447b060b0447a061205c7a020b85528c45852305949722c285cbc745916145c230a228282c5e5cebb46010585c22818a85e2d19140c05c2d1a2c0816111180c00120409797768e7459160c2e460a22828162e3a450309017228180165d16040b2e08906420b2eed7c7460102c74b88a0646088b1140c2e0508a060584445030902e22808002005298202327e06163ad4bc7c060a1107a0a05113a1e81802911141455180a22818058e9745031705e745a2c186804105059711cea2808597230ed140400a2241858111140c2402241800140870170b468b0a00b1ec080585d160c01060448459e8082eec031d181c00b3d03002cfc04f4230b5e8a0e0d02c7a0a5e2315167c02008301a013881068163d050040e40402039010c82c2e8a0a0682c7b020680b45030020820202d18b9e8082e76018e9c0e002d140c08c168e029208c2d7a68383405914151c1195168c020009020c00b2a8a020d01645050042e22808040d104044a0585d34140d0168a060041a410106402d340c0083449030002810202c8c5d14045c2875488e02167407a063a2d4c107b02
private def p_x154 : Point := (65,⟨[1123,1951,8191,9343,36671,97927],[],154745713206510727846480981,88,97928⟩)
private def t_x154 : Tree := unpackWide 109 0x3458d61cd4015e3e070d4a00993907029103d050b008902161107a06161d2e1e818488cb87a02053a0b9e8280a5c1ec180d021c408b81518c5180c161d2e228085915208d140c8c5916a17a30086a500991c8382c881e82858b97865140c24170890e09462ebc45850162e768a0600210424010200730200418300b88f020762d09f8080b0790a0079020021c41802c790623016450104919708a0602e2c7b0a0206872020161ec08b892f231f40858444a7a060151869ec082ce85c7a0a170abc327b0605a9461a7a06120b87a0a00b1e41806469cc0802cd60c640d18808b9185769295180c162ed578ca28184817464587002d1a28080164483002e8a020059ec18c80d1c80859752119140c8c5976a2faa8b0200d1c8181a073060081c4185845d8951a04a401766c0a46440234870b8506a0a2e165e1f038462c5d79f018160790602dd8b9f0088c58baf1f0082d797461ec182e161e4285e0b1e8180b0790a01634830597118f414010202c35030040805844810162e3d81170b06a062e2c0d40c16171a8085c288cd414165e2e6c06162e0d20c05971a81802cd40400b3c8702c0f20c0165cf6042cb91af0f40c02cb8f41400b3d01005973d030004e40c02c3c810b88c2cf8042d19103d032f168c88ecf6043a069a818220d60c0506906167645787e025e017636030c83462060b8358302c1a418585c627b02
private def p_x155 : Point := (66,⟨[191,1123,1951,8191,9343,24481],[1],604473407309351598117609,80,24482⟩)
private def t_x155 : Tree := unpackWide 123 0x9588d7a310b0005286990c42c020610a0b034830b0b8690602c350302cba31a8085a3222f1e808c8d62940c9318906468118468190131090165d19a81817165c0601a5402016348101018408010c204941901390b00b2e3d03017166c0600c60402c3c810b8163c81171603c810b82c3c8100a5c3e010901a418b89118d604641a05898c1804343081004086816294c872160b110450317014228182c171140c2c0b88a02422c441e818ba10287a060b2a231e818b8248c7b0602e2c7a060165c7a020234f529992720e4a64c46817a720e4a646809e9cc385c2d187a02923409e929cc28020d1c40802071020101c4081607902aa6494681627302629408c8d92730a0581e40aa99c21a0589c81802071020101c409281626469e9c8192990d021c4180204c46814a6524e8040d008e40464340462020d620528c424029469918848098a51a65e9cc588c14b87b060021c408bc151df2fdd1e0c05c2c8a021205c790a0911971f008b97918b1e8182d18b8790605c2c7a060b8b07a0605c5919f408c928d0162740a02310c9c8485c462c7a0262044a1a730e2e1607902058b879020021c40868101c4082c079020011c408cd50d0162720a00b1e40834011c4080a0d2040503c810141a408680b1329472120b1107a020b11119140484588978f4040c811a3883314a32046c939010041840802071021a664b102f4720e0d32011c8085ce80445010b9d010f2041a01184080b0d4040d3218428643528c4141ac409918828086bd626649d4282c044810580f20401021a33240a5aa740601010204652808d62390306802204095528d6384c80c190294620632aa364a51cc180407102
private def p_x156 : Point := (66,⟨[191,1951,8191,9343,12241,26951],[],2417902680600613997600471,82,26952⟩)
private def t_x156 : Tree := unpackWide 89 0xc868baa6e0a03431071d004ba53d030880b328a0a172300514140b3a5c22818088b467a0a0d010710e4605171e82805c59e4085c0b1e8182807a0600d02710600b1ec1918055e7902162a2335030122e6a0600b34830b02e6a020a8588d14040013901150b4608a06090baf327b0a0d00472062e42059ec0803409c81819069c8180b849ec086468014105044582241811168c7a0600b1e80848b81120c122ebc64f60c03404e40c0b85ad3d830024f41403404e20c2c0b8f6040340281061605c458100d18c18021400261020009c418010710616232e35010b08c6b027a0232c4730a08c347a0a0e8b929ec282844327a0a0141a79023200835040c11912f028c063b2e5e1725160c8c05c5a28382c03512148c165e3d030100d3903002cf20c0b05cf2040b150f4042eecb758ba64f852f058ed1a281808190d410308c17168a06058b8450300597a281800b4503001689020121120c05822418c8175e2d140c00b22818b805918042cb80f40402c3c8302216328a060140d450304644028b0623858ba347810119068e40c8c2df520d628f02162307a062252231ec181407906161d0ba545032d163a17628c02
private def p_x157 : Point := (67,⟨[191,1123,6121,8191,9343,15607],[1],1209017497452661600251033,81,15608⟩)
private def t_x157 : Tree := unpackWide 116 0x190d188384a3588c424c4026468e43432047a34e424222f4624f60c05c58f2142c0c9a418004c414034098c18020c34004e20400139011702d78f40c1606a0600d31030009841802041116233d03002cf20411161a4185c151cda052434aa04e40c7b846a4813a8100b0f214110b0f40c8c0a2e948a0216220450305888962a3808cb1251a0472121a0528cc931410d1886808ca08682e0a192680849188af11604043d251a821208c297116045c0a192280802845013d0c4640a08180024081005089021a0104081002081020b110c49a022a2c7411404643405e92a08380104081002081020081020400820408010408106a51902c4e4140082040808341c4080204081010d03881017a049fe62646c9438706a50c8162820e0591026808a859d04501251906816283020b0099020b0112044a011a39030040810200811906a592641211058d214110b1a81918145c7c0a0b2e2f467c0200b1e40858881e8180507a060142a7e024a376813324ca1c646b12502f4e42c1a0528cb1398905c1422c1800440811523761578fa0c1203d010d0cbd0294e6140431193907171603c810580f20402038810100e20434f40294e41434080e2040203881058888c8b02422c44bc7b024a358e13205e9d818c8d00c962720a0101c40804071024a3408cd57a7206008106811918828050790201434810140f2040468c4cc93987008dc24af4ea140b2208a024216441e8082c881140416440f2041a011881802071020b230d404190294620632f4358a51c81865886a51cc08643588c60475d92d3226c02
private def p_x158 : Point := (65,⟨[73,1123,12241,15607,16381,36671],[],2417882719922667953590711,82,36672⟩)
private def t_x158 : Tree := unpackWide 97 0x5c086b1600850040801279023a0b969f02829101e8280a07a02460a055140402c3c8323110588b060020d4083153bca2e3df468c022211ad36850522109ac280a0d60c2e059a818160d40c00a6902460a0a9ec282c2e427a0a00132730a00b348500408582e5d020059745030b0173d81170166a020049e408142e348323052f2e3e030058f40c02c5cf20c0b0b9d3d05011168cf41400238830024f6040145cf20cb4b8013d85108b03d030059a80884583b4503002cf4040442cf40d4c5e442cfa045c465a6c0a0a5c0d4140b06a0605972334831d16089a838142e35030b01a4380b859e828020401020b03503004180204445918b6040a0690600b35010282c8300a20c462e2d830162c8305c2c6b020582a7a0a1746bcec49f4180b17427a0e05034830285c69060285c7a024d02ca9ec283a09227b0e02035030004e20400e40c010200c2043516893d8300a1a409340b2a7a061a8b449e818010c20c01880801279020b170d20c8c2c5c3d8300b0f40c00834e204034630a0a0350500418482e35010b00f40c24b88cbcf40400461061605c7b02
private def p_x159 : Point := (63,⟨[73,8191,15607,24481,36671,131071,143743],[],40565568269224224028271507606671,106,143744⟩)
private def t_x159 : Tree := unpackWide 133 0x6a0b811ec29da905991ec288c8a9009ec38028790a1623525c7f060011c418b80b1e81805c7b0600b1e8180165d140c02d188a06005914040163c830902e3d0105c29d0f41400a2244816089121c010a2e460b2f458308d485c2d3404768c1723c0800a5d140c005a2418582f17458305c8c2c8a0602c5c2681801626c1800a264080b08a34681058222242802145c0b17a28382c171e8085e462e2d141423170b2280801679021788c5c5a682846174a2c9a0205c0b448100b97a301802c8d120c00b234d01238b08a3234082d18ba976458502c228c8a0a0059140400132820a0108b45030b811a3018020710602c1140400b468b060035060c005a2808170b3a460301611230085d18a45918045c163abcf60c8c58ec8af3d83059194973d0300b173d032300b3d0105c29d08a0a2eec2c75791614165e228c8b0a174c46a4b91e0c00120418b9181645030231722c280b859121417970b230082f170b274083b462e4701002c89061202e45012316ed1c8af22c182c8c2e45031502c22828016448104808a02058884503005089060b05c45031501622c1802c44811191520f614170a0f214170a743d030162222828014448505e5dac70a8c0a05c7578b458702c5e768b02162e07b020052e8d16140b8168a02005974503011af168b0202e3a2d140c016448a060015140c01060059140c020204281604483002c5d36040b013204179a91468a020051120c233b82457a282805d18b46032f0165dda30081646a45d141402e745a281802c89160c002a3c1868041012f058b9d3e010b11915222c085c281e41859191523945811481664f40c2c75483e0302274bcf80c0283c83005222281801444830b11948ba2818482e234503002082062ebc8c11a0c16022418168d79709b02
private def p_x160 : Point := (66,⟨[73,191,1123,12241,15607,16381],[1],37780447724787672477093,76,16382⟩)
private def t_x160 : Tree := unpackWide 83 0x257a6402621e05d28b350708c3449a8080b1a35812f3b0b3254f80c0b16953c852305971b008118935050029a818160d60402c690a0a2abd196808120d20444161a438140d20c240690601654d60c05449b01805102110b0d40c04340e2042ce85c3e010006a8d4a0131071e86813139092531064e4241a94c83907044e83d8300a0f20c014888a060051120c2c149722818488c2e450300408c80a51a1c828c8d314a04410705844e84d01251a62640c97a85064a640868f5040c5c02889024a3408c8f5040c34008810201411204043589924a0c182c44e82680928d190c41c1d52166b0262946bd323203314a640bd1a3a050584422409e991a4a04720692f4c8d4a04740202946bd321c8182c4411204520b233d013d4b258ed33e4ec047a940588e60c00439013125017a62060023101003c813d920469898828958808c60c190118809ea562025206016408c408d0c40432c46ed01398749c234c813d3a073b9a230b3d811280588e41464c5e80d53a030e94858f40419014a39013d620236498c18cbd620131030059a409d88c167a020699021c80aa994a3404c614ec46166a023d1a6408c4040166902
private def p_x161 : Point := (68,⟨[73,191,1123,1951,8191,12241],[1],2361573435484089372639,72,12242⟩)
private def t_x161 : Tree := unpackWide 128 0xd924a05e9885805e9931310b000524c810d31090bcc859ac1a085c0d55e7d0a290599627c06088327b0a0041c42805069e409780a4635140c2e1d0b2281858b8747a0602c227b020081c41805035120c148b80a3418482315458100b326a06163a0d60c068630600430830b0448cf804231a146b063517021ec194c16b4c5991f4184549d07c0a02888790a029d22bc7c062e016448321165e2e768a06151185af458300b0ba282800b4581008c5a2819d975f05a34783118b03d8302c0f404ec0a748af2301808854645830b0172241908bc5c59140c2a461622818122e1140c04a32e2380814441e419d829d22bc458302215188a062e055e8ce5160c471146128d020a5e645cd614118d0b3d850015d85c087b062f05991e818591a907b0605ce87b0602c1e41805911140c3b0b228c8d0208c68b350302e046a063b521664d40c2cbce86b0608c88d60c0b851a4180b851e8180587a062e3b0b467d022499021a730205b123350102d29d1a809485bd3aecd4040324c9898848f588d193287046166a06046167b0205c28d40c52170a3d81111785466b0605118b9ec1805c59e81979d02c7a062322d45e7b060b853a1e8180b111141400a224280ba9168d141400b2281817059140c2e460b228280b0450300b17234080b0349a060165e5c9e0217859d17450304611168c0608c58e51e0403a2cba28180b0b91414010e0081004080204010e008100408020400a224182d18d4baf45831508c168a0e02e164503034084060083001048810058890a0044810b02e22808242e4645830058ba28081623350102c746a0252163aecd4046324c814a640a00d308100d18408040c2040206102
private def p_x162 : Point := (69,⟨[73,191,1123,1951,6121,8191],[1],1180883179364276697159,71,8192⟩)
private def t_x162 : Tree := unpackWide 90 0x92c204c8d32091298990262121bb4ca502318b000400a1528c971b038012190d163e0500352808c8720a2f820466a9f418591b55e1ec18285c1e428145ce87a06165f2e74f51c0c5518bc298a282817051121402c5dda28191805af450302e05a2c380404085004081060068124408020244085c07b060081c4180b0448101608a06008102140582e8a0202c0ba68080b829ec180087106465c0b1e8285c581e81816079060059e4085c581140c0b02241800b448100880a28288816471d180c5c1d85a302858175e4687000481020009c41802e2d140c010200050214005a2808005a68080462d160c00b22c280204010201a0440830b04644f4045c288d488b022ebe68147c27d0282321a2cd60cc52811918828ed4811936830b2f3aec6b060a232234850291911a8180b851e828a8161e82824079022e24079020bcb851f808b85179d1f008bbb52054cda040d3204620624811a1c81b0b6c902347302010d321c81bc80e11a647402008a50c8d18828068c404742f226a0200c204015daf4087fd28d02640a7b54640a5318500690200d204010224a51a04c60c0102
private def p_x163 : Point := (61,⟨[191,1951,3061,9343,16381,49141,131071,143743,1048573],[],43556184313435072176845414661196552666399,136,1048574⟩)
private def t_x163 : Tree := unpackWide 97 0x1132bc177d3a1c0217f52174c5c9d020160990a09089d91a6c182a1185a6828a80589a06090b845030002810e002d1204005a24180585c9a0600110404002d32048c12171340c2e118b2281978585c45830080810a0581120c010200806a480854530b5e9a0a04eb3b252e9d0a5e531701769c0a17118b39468517004a24382c4746351e0c340168a0217009450302c035380c040122042e05e253404016228280014081001a83060083004088cec2c5d7a6c185d32e5e11a6c188e2c8d94ba7c182e0169a1202c17469b0202c1121402c22c08005a6418005a70080b0264180583a5d56040b82316aa02054462d160c24230ba2818340050424740168b020081c4280b0b9e8080b0b914040101a810602c762e9a020b805a6808843b0b2e9b0a2f2a118b4583150b5e11a2c1834005042c0b02e8a023a00b45810040e2140583c83002cf6040582241802e2d18040101a810602c0ba68082e0169a02a31f588c345a701884bbb0b2f45030c8d004e2140583c850020d3881016233d03002cf4040582243817161ec081705912040588d7a28185a0b8b45810012e22828068090214000a042800841010b0b822c0804459140c00a2e8a06002104045405889061502c95140c023168a0a0462e051604bc7617028c02
private def p_x164 : Point := (67,⟨[191,1123,3061,6143,8191,9343,15607],[],1238034641630074298527318793,91,15608⟩)
private def t_x164 : Tree := unpackWide 90 0x320d1c82804644a720a6a16462f46030282e228283a2c15448101a013883210b9d8b3d811d0b2f3b3e811186828f414e4b8091cf814d508345e8c0e051a14a1458521290444a240822048c7d061201e4081205d121c1d120ba28280b84af458100b849340c1d8123174d830230b2240874481745030a405a14d050145e2b1d34240f42d1a2c080165d14040162e89062e00b458305ad1188c060041c418008690204028b97a2c0811025140c0282e8a06008305a3128f60c0b068f40c010204185854464601074487a5d340c051a0c93414c400295221402d7a322808ab900b5a9a062e256821450100106a081868005020c1a0028206150014581128d010ca0818594950469a062e291211a68182c7528c4ba6c18088645a6818028349a06068014083090a91889062e24431d79f808ead069d9f02814a81e4380a54467b0a0041c829085978b9e819c85918b9f408020c008610602c5cdc0434010820a122e3b2347810580f20c0b2e233d83016173e81029508cf60c34020ca082908b01545010580f20c2c5c0f604052a11a2c180905d140c34020820a422c05514042e01233f8108a1012f3d030b114217a28191814a8bd140c2e0911a28197858c85d140c2e0168a06212e5f1c2d1c04768c34148b02
private def p_x165 : Point := (70,⟨[73,191,1123,1951,6121],[1],144168377409873849,58,6122⟩)
private def t_x165 : Tree := unpackWide 131 0x46a53254161a12a4ecd61cf4623464e4242c5d183d0717118b08a0202cb8d4140b8b1ac08058d20c01061022e168c767d060b465c5e7c060009c408002005312f0a2e7a0aba65d97059f03801306881477cbcfa1c00d29192e35050743459a42811422cd41402955e6c0a0b8507a020013103210b851ac18a82c370306818c382c0d204010a01030810080e20401060041c409da9c10a5579f82834009c819082e147b062a0587d06231d8b1fc28040710200850040802040128cf60c11910b3d831185aabd3f03018993f070008e22c00138830b0173d010be1a8cfc0417c351a3808004c2042c53193e810068139050531a04fe0c0012080814c681478100c81390300946a3408b8756811e8182c22847a065e1611427c020ead2eecd60c110b1a41858450979e8180295467a060092e7a064603459e818a8b01e81824089e808d62a52e467a0614b92e467d060ead162e7a062e1d5a0b458305845088b0617814a9ec180127a061601e818585c467a0602c2e7a0239028c1ec184a64687206162d461f0097d8d35e145d160401100a97090b21c0190b05a0a321716c280b164280b16818eaf0b8d80c0a5c1a808058d4041a022903410d0b1b00816168182c8c5a0601634850882c6a065e0a8c5c7a022e75d82c7c02165c168180590a2f0b96c1846165a0608c2cd60476945cb60c02cb20c11859a80803a008d29050d12812907008288701a290503429011d044b40402c8100b2040c81290300a2040102004694809280991a520a190d02520a128d025306008100409540991a5302
private def p_x166 : Point := (70,⟨[73,191,1123,1951,3061,6143],[],147628504828989017129,68,6144⟩)
private def t_x166 : Tree := unpackWide 92 0x322a0b35030b1a03d0518812f3a3d8500040c8d1c819d846447b065a0b85767d0682840b2f4583056a542f468a068e5226988cba702800a8d7851a04d0739165e6a317934144216a4bc71380c1505231361400b174d030d0049030580b9340400b1320c2ca80ed3a0c0100d4881155a0b119341415238593a140491869360cbc0224d0500b85a34d8700bc5a28285817467b020011a7102023a3169b0a2e3bd3462d1c0c023168a02005c5a680af80b8e5d160c760168a060b8167a020b005483170b178d6faac0a38488c349c0a760112682800a5d7a68280462d180400a5cfc042e02f16aa062e160828d58041602e8a060041050041801024808020c0082040825094c5c9b06054ec2c9a068e092f1926c188c122e45010ba38205788b0a0597524645051500b2282800b45010480ba2818001408100b3a5c8a0a01116450500168a0200517458100b3a5d7a3c0968597231140c420b2e228282a0b254505005c0a2818c8059f8080462d141400b22818580450305808e02460165d140c2cb808a060581140c00840600810a8164a8a060485e5d160c00d0281062e01645030b2e02281816045830002810600169a0217460209a060597026418bb90b46bc26c0af8b1a52767e02
private def p_x167 : Point := (74,⟨[73,191,281,383,487],[1],563436088607253,50,488⟩)
private def t_x167 : Tree := unpackWide 115 0x321a02511e3235281da5522768d1cb96c388cbc596c3808208500843061605a06010d14408b812316c080b16c381a0130831509a6626e06090b96c180204010200830b02d0102c5c6b0a11728c378500418408021a5106074a8b3583022246c0600a35810682903004185844350102c490a19162503350d462e0308808ba0c2c441ac18b81435011297162d010b82cb20c172f166b020277f5edb4c29b42858465cd2440286c0600810059ac180681308105910b8142c111a418588835010124b020b2e168280924813b5e161ac28004c2041606906160348105888b20c2c225e6b0623052d36010582c830b0a86a0602434830011a6102462d782e7b062e2c8cecd8140586a0e05c496808090d40417121a8082c2a5a0601259060585902462cbcb96808495e2cd414640b2d0319021a188287408b96c1858e85cd40c4622b459b0281d125cd40416069062a02cd414016690e044358300a1a8182c07902044350101018418110d40c2a0a1a8182a0a8c7b020905cd40c01022ea409187c02e2d692bc59f00800200517165e5b024a046aa94c38282259020585902058590202069440804144084a30b9681918b82cd60c2e2c3a6b0600c2141102466a0601528b9e81919d828b9ec080a62348300a625cf40446172d011185cb40405cb40495182e6a023235e816294c40c32358814a6202
private def p_x168 : Point := (76,⟨[61,73,191,281],[1,1],552799975419,40,282⟩)
private def t_x168 : Tree := unpackWide 127 0x2c43484141a65e81290b0004c80b11484988dda97094c48ca5632469504834cb10253160a85968285c485a0e0028bd1912d030052c830170a6a022e2ca5d968285c425c0e05859020a05a0a00851020093481008288302c1a8180917348117a30a5cb6140b0b41c641a18838448d28b350300d29010161a428020c20c016690212034830011a620201030830140f20c8ed4448cf604440b41402cb20c058b40c008d28810282c830141a818008c2040290302e2f8108cb859ac194c11716360308a9119ac280a0d20c0143c85011093d030028f20c5c160f40c2cb97a30f40c5c2c0f2042eeca45a13e05178588cf80c00b3d050160f204058224084622127a0a05c147a020b8287906460b0b9ec18bc2e167b0a230587b0a00810040e2140583d0101608a020161ec180214010200810141a41808859e42808a3167b0246ee988af167d020048034022150b2c831746121a8182cb83583094586a060d03183006906004327202020d4a64c414029234c99018008d310331004698c08013234c40c00991a6202210b968092a105cd40442172d0100b20c034a40c340b2c83231abc166b02011914838048d796c08cb1aa36494c292990bbb35810c8b8b404640d4a6202034510262344a520a016408069440805102014408046b114839e98814a520a314a32520e014a325202014a32520232c5286948198994a0d310100d288100864a40435e8162290300828810046b1290300408020494099924402
private def p_x169 : Point := (77,⟨[47,61,73,191],[1,1,1],277383617559,39,192⟩)
private def t_x169 : Tree := unpackWide 24 0xf70811a450a0008d7b84c812985250264290506808a21c62340bd29051e8125290509464a41c02232d01250219290119629434a40cc4c978b9a80806944080a57a62520a01324a510201324a51020d0114418020401024a6408daa5206191a06494818c8d02925206191a06494c08c817a1a5202
private theorem andL {a b : Bool} (h : (a && b) = true) : a = true := (Bool.and_eq_true_iff.mp h).1
private theorem andR {a b : Bool} (h : (a && b) = true) : b = true := (Bool.and_eq_true_iff.mp h).2
set_option maxHeartbeats 20000000 in
private theorem ok_b0 : ((((check [] p_x0.1 p_x0.2 t_x0 && check [] p_x1.1 p_x1.2 t_x1) && check [p_x0,p_x1] p_x2.1 p_x2.2 t_x2) && check [] p_x3.1 p_x3.2 t_x3) && check [] p_x4.1 p_x4.2 t_x4) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
private theorem ok_b1 : ((((check [p_x3] p_x5.1 p_x5.2 t_x5 && check [] p_x6.1 p_x6.2 t_x6) && check [] p_x7.1 p_x7.2 t_x7) && check [] p_x8.1 p_x8.2 t_x8) && check [p_x4,p_x5] p_x9.1 p_x9.2 t_x9) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
private theorem ok_b2 : ((((check [] p_x10.1 p_x10.2 t_x10 && check [p_x6,p_x7,p_x9,p_x8] p_x11.1 p_x11.2 t_x11) && check [] p_x12.1 p_x12.2 t_x12) && check [p_x12] p_x13.1 p_x13.2 t_x13) && check [] p_x14.1 p_x14.2 t_x14) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
private theorem ok_b3 : ((((check [] p_x15.1 p_x15.2 t_x15 && check [] p_x16.1 p_x16.2 t_x16) && check [] p_x17.1 p_x17.2 t_x17) && check [p_x13] p_x18.1 p_x18.2 t_x18) && check [] p_x19.1 p_x19.2 t_x19) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
private theorem ok_b4 : ((((check [] p_x20.1 p_x20.2 t_x20 && check [] p_x21.1 p_x21.2 t_x21) && check [p_x20,p_x21] p_x22.1 p_x22.2 t_x22) && check [] p_x23.1 p_x23.2 t_x23) && check [p_x23] p_x24.1 p_x24.2 t_x24) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
private theorem ok_b5 : ((((check [p_x22] p_x25.1 p_x25.2 t_x25 && check [] p_x26.1 p_x26.2 t_x26) && check [p_x26,p_x25,p_x24] p_x27.1 p_x27.2 t_x27) && check [p_x19] p_x28.1 p_x28.2 t_x28) && check [] p_x29.1 p_x29.2 t_x29) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
private theorem ok_b6 : ((((check [] p_x30.1 p_x30.2 t_x30 && check [] p_x31.1 p_x31.2 t_x31) && check [] p_x32.1 p_x32.2 t_x32) && check [p_x31] p_x33.1 p_x33.2 t_x33) && check [p_x33,p_x32] p_x34.1 p_x34.2 t_x34) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
private theorem ok_b7 : ((((check [] p_x35.1 p_x35.2 t_x35 && check [] p_x36.1 p_x36.2 t_x36) && check [p_x18,p_x15,p_x16,p_x14,p_x17] p_x37.1 p_x37.2 t_x37) && check [p_x28,p_x29,p_x30,p_x27] p_x38.1 p_x38.2 t_x38) && check [p_x37,p_x38,p_x35,p_x34,p_x36] p_x39.1 p_x39.2 t_x39) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
private theorem ok_b8 : ((((check [] p_x40.1 p_x40.2 t_x40 && check [p_x11,p_x10] p_x41.1 p_x41.2 t_x41) && check [] p_x42.1 p_x42.2 t_x42) && check [p_x42] p_x43.1 p_x43.2 t_x43) && check [] p_x44.1 p_x44.2 t_x44) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
private theorem ok_b9 : ((((check [] p_x45.1 p_x45.2 t_x45 && check [p_x44,p_x45] p_x46.1 p_x46.2 t_x46) && check [p_x46] p_x47.1 p_x47.2 t_x47) && check [p_x47] p_x48.1 p_x48.2 t_x48) && check [p_x41,p_x39,p_x40] p_x49.1 p_x49.2 t_x49) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
private theorem ok_b10 : ((((check [p_x43] p_x50.1 p_x50.2 t_x50 && check [] p_x51.1 p_x51.2 t_x51) && check [] p_x52.1 p_x52.2 t_x52) && check [] p_x53.1 p_x53.2 t_x53) && check [p_x52,p_x53] p_x54.1 p_x54.2 t_x54) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
private theorem ok_b11 : ((((check [] p_x55.1 p_x55.2 t_x55 && check [] p_x56.1 p_x56.2 t_x56) && check [] p_x57.1 p_x57.2 t_x57) && check [] p_x58.1 p_x58.2 t_x58) && check [p_x58] p_x59.1 p_x59.2 t_x59) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
private theorem ok_b12 : ((((check [] p_x60.1 p_x60.2 t_x60 && check [p_x59,p_x60] p_x61.1 p_x61.2 t_x61) && check [] p_x62.1 p_x62.2 t_x62) && check [] p_x63.1 p_x63.2 t_x63) && check [p_x62,p_x63] p_x64.1 p_x64.2 t_x64) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
private theorem ok_b13 : ((((check [p_x57,p_x61] p_x65.1 p_x65.2 t_x65 && check [p_x64] p_x66.1 p_x66.2 t_x66) && check [] p_x67.1 p_x67.2 t_x67) && check [p_x65,p_x66,p_x67] p_x68.1 p_x68.2 t_x68) && check [p_x56,p_x68] p_x69.1 p_x69.2 t_x69) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
private theorem ok_b14 : ((((check [p_x69] p_x70.1 p_x70.2 t_x70 && check [p_x55,p_x54] p_x71.1 p_x71.2 t_x71) && check [p_x49,p_x50,p_x51,p_x48] p_x72.1 p_x72.2 t_x72) && check [p_x70] p_x73.1 p_x73.2 t_x73) && check [p_x2,p_x72,p_x71,p_x73] p_x74.1 p_x74.2 t_x74) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
private theorem ok_b15 : ((((check [] p_x75.1 p_x75.2 t_x75 && check [] p_x76.1 p_x76.2 t_x76) && check [] p_x77.1 p_x77.2 t_x77) && check [p_x77] p_x78.1 p_x78.2 t_x78) && check [p_x78] p_x79.1 p_x79.2 t_x79) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
private theorem ok_b16 : ((((check [] p_x80.1 p_x80.2 t_x80 && check [] p_x81.1 p_x81.2 t_x81) && check [] p_x82.1 p_x82.2 t_x82) && check [] p_x83.1 p_x83.2 t_x83) && check [p_x83] p_x84.1 p_x84.2 t_x84) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
private theorem ok_b17 : ((((check [] p_x85.1 p_x85.2 t_x85 && check [] p_x86.1 p_x86.2 t_x86) && check [p_x86] p_x87.1 p_x87.2 t_x87) && check [] p_x88.1 p_x88.2 t_x88) && check [p_x85,p_x87] p_x89.1 p_x89.2 t_x89) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
private theorem ok_b18 : ((((check [p_x88] p_x90.1 p_x90.2 t_x90 && check [p_x79,p_x80,p_x81] p_x91.1 p_x91.2 t_x91) && check [p_x76] p_x92.1 p_x92.2 t_x92) && check [p_x82] p_x93.1 p_x93.2 t_x93) && check [p_x84] p_x94.1 p_x94.2 t_x94) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
private theorem ok_b19 : ((((check [p_x89,p_x90] p_x95.1 p_x95.2 t_x95 && check [] p_x96.1 p_x96.2 t_x96) && check [p_x96] p_x97.1 p_x97.2 t_x97) && check [] p_x98.1 p_x98.2 t_x98) && check [] p_x99.1 p_x99.2 t_x99) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
private theorem ok_b20 : ((((check [] p_x100.1 p_x100.2 t_x100 && check [p_x100] p_x101.1 p_x101.2 t_x101) && check [p_x98,p_x97,p_x99] p_x102.1 p_x102.2 t_x102) && check [p_x92,p_x91,p_x93,p_x94,p_x95] p_x103.1 p_x103.2 t_x103) && check [p_x101] p_x104.1 p_x104.2 t_x104) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
private theorem ok_b21 : ((((check [p_x75,p_x103,p_x102,p_x104] p_x105.1 p_x105.2 t_x105 && check [] p_x106.1 p_x106.2 t_x106) && check [] p_x107.1 p_x107.2 t_x107) && check [p_x107] p_x108.1 p_x108.2 t_x108) && check [p_x108] p_x109.1 p_x109.2 t_x109) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
private theorem ok_b22 : ((((check [] p_x110.1 p_x110.2 t_x110 && check [] p_x111.1 p_x111.2 t_x111) && check [] p_x112.1 p_x112.2 t_x112) && check [p_x112] p_x113.1 p_x113.2 t_x113) && check [] p_x114.1 p_x114.2 t_x114) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
private theorem ok_b23 : ((((check [p_x111,p_x113] p_x115.1 p_x115.2 t_x115 && check [] p_x116.1 p_x116.2 t_x116) && check [] p_x117.1 p_x117.2 t_x117) && check [] p_x118.1 p_x118.2 t_x118) && check [] p_x119.1 p_x119.2 t_x119) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
private theorem ok_b24 : ((((check [p_x119] p_x120.1 p_x120.2 t_x120 && check [] p_x121.1 p_x121.2 t_x121) && check [] p_x122.1 p_x122.2 t_x122) && check [p_x122] p_x123.1 p_x123.2 t_x123) && check [] p_x124.1 p_x124.2 t_x124) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
private theorem ok_b25 : ((((check [p_x118] p_x125.1 p_x125.2 t_x125 && check [] p_x126.1 p_x126.2 t_x126) && check [p_x124,p_x125,p_x120,p_x121,p_x123] p_x127.1 p_x127.2 t_x127) && check [] p_x128.1 p_x128.2 t_x128) && check [p_x127,p_x126] p_x129.1 p_x129.2 t_x129) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
private theorem ok_b26 : ((((check [p_x117] p_x130.1 p_x130.2 t_x130 && check [p_x115,p_x114,p_x116] p_x131.1 p_x131.2 t_x131) && check [] p_x132.1 p_x132.2 t_x132) && check [p_x132] p_x133.1 p_x133.2 t_x133) && check [] p_x134.1 p_x134.2 t_x134) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
private theorem ok_b27 : ((((check [] p_x135.1 p_x135.2 t_x135 && check [p_x133,p_x134] p_x136.1 p_x136.2 t_x136) && check [] p_x137.1 p_x137.2 t_x137) && check [p_x137] p_x138.1 p_x138.2 t_x138) && check [] p_x139.1 p_x139.2 t_x139) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
private theorem ok_b28 : ((((check [p_x139,p_x138] p_x140.1 p_x140.2 t_x140 && check [] p_x141.1 p_x141.2 t_x141) && check [p_x141] p_x142.1 p_x142.2 t_x142) && check [] p_x143.1 p_x143.2 t_x143) && check [] p_x144.1 p_x144.2 t_x144) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
private theorem ok_b29 : ((((check [] p_x145.1 p_x145.2 t_x145 && check [] p_x146.1 p_x146.2 t_x146) && check [p_x144] p_x147.1 p_x147.2 t_x147) && check [p_x147,p_x145,p_x146] p_x148.1 p_x148.2 t_x148) && check [p_x142,p_x143] p_x149.1 p_x149.2 t_x149) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
private theorem ok_b30 : ((((check [p_x149,p_x148] p_x150.1 p_x150.2 t_x150 && check [] p_x151.1 p_x151.2 t_x151) && check [] p_x152.1 p_x152.2 t_x152) && check [p_x151,p_x152] p_x153.1 p_x153.2 t_x153) && check [] p_x154.1 p_x154.2 t_x154) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
private theorem ok_b31 : ((((check [p_x150] p_x155.1 p_x155.2 t_x155 && check [] p_x156.1 p_x156.2 t_x156) && check [] p_x157.1 p_x157.2 t_x157) && check [] p_x158.1 p_x158.2 t_x158) && check [] p_x159.1 p_x159.2 t_x159) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
private theorem ok_b32 : ((((check [p_x158] p_x160.1 p_x160.2 t_x160 && check [p_x160,p_x159] p_x161.1 p_x161.2 t_x161) && check [p_x155,p_x156,p_x154,p_x153,p_x157,p_x161] p_x162.1 p_x162.2 t_x162) && check [] p_x163.1 p_x163.2 t_x163) && check [] p_x164.1 p_x164.2 t_x164) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
private theorem ok_b33 : ((((check [p_x131,p_x130,p_x129,p_x128,p_x135,p_x136,p_x140,p_x162] p_x165.1 p_x165.2 t_x165 && check [p_x164,p_x163] p_x166.1 p_x166.2 t_x166) && check [p_x105,p_x106] p_x167.1 p_x167.2 t_x167) && check [p_x167,p_x109,p_x110,p_x165,p_x166] p_x168.1 p_x168.2 t_x168) && check [p_x168] p_x169.1 p_x169.2 t_x169) = true := by decide +kernel
private theorem h_x0 : Closed p_x0 := join p_x0 [] t_x0 (andL (andL (andL (andL ok_b0))))
private theorem h_x1 : Closed p_x1 := join p_x1 [] t_x1 (andR (andL (andL (andL ok_b0))))
private theorem h_x2 : Closed p_x2 := join p_x2 [⟨p_x0,h_x0⟩,⟨p_x1,h_x1⟩] t_x2 (andR (andL (andL ok_b0)))
private theorem h_x3 : Closed p_x3 := join p_x3 [] t_x3 (andR (andL ok_b0))
private theorem h_x4 : Closed p_x4 := join p_x4 [] t_x4 (andR ok_b0)
private theorem h_x5 : Closed p_x5 := join p_x5 [⟨p_x3,h_x3⟩] t_x5 (andL (andL (andL (andL ok_b1))))
private theorem h_x6 : Closed p_x6 := join p_x6 [] t_x6 (andR (andL (andL (andL ok_b1))))
private theorem h_x7 : Closed p_x7 := join p_x7 [] t_x7 (andR (andL (andL ok_b1)))
private theorem h_x8 : Closed p_x8 := join p_x8 [] t_x8 (andR (andL ok_b1))
private theorem h_x9 : Closed p_x9 := join p_x9 [⟨p_x4,h_x4⟩,⟨p_x5,h_x5⟩] t_x9 (andR ok_b1)
private theorem h_x10 : Closed p_x10 := join p_x10 [] t_x10 (andL (andL (andL (andL ok_b2))))
private theorem h_x11 : Closed p_x11 := join p_x11 [⟨p_x6,h_x6⟩,⟨p_x7,h_x7⟩,⟨p_x9,h_x9⟩,⟨p_x8,h_x8⟩] t_x11 (andR (andL (andL (andL ok_b2))))
private theorem h_x12 : Closed p_x12 := join p_x12 [] t_x12 (andR (andL (andL ok_b2)))
private theorem h_x13 : Closed p_x13 := join p_x13 [⟨p_x12,h_x12⟩] t_x13 (andR (andL ok_b2))
private theorem h_x14 : Closed p_x14 := join p_x14 [] t_x14 (andR ok_b2)
private theorem h_x15 : Closed p_x15 := join p_x15 [] t_x15 (andL (andL (andL (andL ok_b3))))
private theorem h_x16 : Closed p_x16 := join p_x16 [] t_x16 (andR (andL (andL (andL ok_b3))))
private theorem h_x17 : Closed p_x17 := join p_x17 [] t_x17 (andR (andL (andL ok_b3)))
private theorem h_x18 : Closed p_x18 := join p_x18 [⟨p_x13,h_x13⟩] t_x18 (andR (andL ok_b3))
private theorem h_x19 : Closed p_x19 := join p_x19 [] t_x19 (andR ok_b3)
private theorem h_x20 : Closed p_x20 := join p_x20 [] t_x20 (andL (andL (andL (andL ok_b4))))
private theorem h_x21 : Closed p_x21 := join p_x21 [] t_x21 (andR (andL (andL (andL ok_b4))))
private theorem h_x22 : Closed p_x22 := join p_x22 [⟨p_x20,h_x20⟩,⟨p_x21,h_x21⟩] t_x22 (andR (andL (andL ok_b4)))
private theorem h_x23 : Closed p_x23 := join p_x23 [] t_x23 (andR (andL ok_b4))
private theorem h_x24 : Closed p_x24 := join p_x24 [⟨p_x23,h_x23⟩] t_x24 (andR ok_b4)
private theorem h_x25 : Closed p_x25 := join p_x25 [⟨p_x22,h_x22⟩] t_x25 (andL (andL (andL (andL ok_b5))))
private theorem h_x26 : Closed p_x26 := join p_x26 [] t_x26 (andR (andL (andL (andL ok_b5))))
private theorem h_x27 : Closed p_x27 := join p_x27 [⟨p_x26,h_x26⟩,⟨p_x25,h_x25⟩,⟨p_x24,h_x24⟩] t_x27 (andR (andL (andL ok_b5)))
private theorem h_x28 : Closed p_x28 := join p_x28 [⟨p_x19,h_x19⟩] t_x28 (andR (andL ok_b5))
private theorem h_x29 : Closed p_x29 := join p_x29 [] t_x29 (andR ok_b5)
private theorem h_x30 : Closed p_x30 := join p_x30 [] t_x30 (andL (andL (andL (andL ok_b6))))
private theorem h_x31 : Closed p_x31 := join p_x31 [] t_x31 (andR (andL (andL (andL ok_b6))))
private theorem h_x32 : Closed p_x32 := join p_x32 [] t_x32 (andR (andL (andL ok_b6)))
private theorem h_x33 : Closed p_x33 := join p_x33 [⟨p_x31,h_x31⟩] t_x33 (andR (andL ok_b6))
private theorem h_x34 : Closed p_x34 := join p_x34 [⟨p_x33,h_x33⟩,⟨p_x32,h_x32⟩] t_x34 (andR ok_b6)
private theorem h_x35 : Closed p_x35 := join p_x35 [] t_x35 (andL (andL (andL (andL ok_b7))))
private theorem h_x36 : Closed p_x36 := join p_x36 [] t_x36 (andR (andL (andL (andL ok_b7))))
private theorem h_x37 : Closed p_x37 := join p_x37 [⟨p_x18,h_x18⟩,⟨p_x15,h_x15⟩,⟨p_x16,h_x16⟩,⟨p_x14,h_x14⟩,⟨p_x17,h_x17⟩] t_x37 (andR (andL (andL ok_b7)))
private theorem h_x38 : Closed p_x38 := join p_x38 [⟨p_x28,h_x28⟩,⟨p_x29,h_x29⟩,⟨p_x30,h_x30⟩,⟨p_x27,h_x27⟩] t_x38 (andR (andL ok_b7))
private theorem h_x39 : Closed p_x39 := join p_x39 [⟨p_x37,h_x37⟩,⟨p_x38,h_x38⟩,⟨p_x35,h_x35⟩,⟨p_x34,h_x34⟩,⟨p_x36,h_x36⟩] t_x39 (andR ok_b7)
private theorem h_x40 : Closed p_x40 := join p_x40 [] t_x40 (andL (andL (andL (andL ok_b8))))
private theorem h_x41 : Closed p_x41 := join p_x41 [⟨p_x11,h_x11⟩,⟨p_x10,h_x10⟩] t_x41 (andR (andL (andL (andL ok_b8))))
private theorem h_x42 : Closed p_x42 := join p_x42 [] t_x42 (andR (andL (andL ok_b8)))
private theorem h_x43 : Closed p_x43 := join p_x43 [⟨p_x42,h_x42⟩] t_x43 (andR (andL ok_b8))
private theorem h_x44 : Closed p_x44 := join p_x44 [] t_x44 (andR ok_b8)
private theorem h_x45 : Closed p_x45 := join p_x45 [] t_x45 (andL (andL (andL (andL ok_b9))))
private theorem h_x46 : Closed p_x46 := join p_x46 [⟨p_x44,h_x44⟩,⟨p_x45,h_x45⟩] t_x46 (andR (andL (andL (andL ok_b9))))
private theorem h_x47 : Closed p_x47 := join p_x47 [⟨p_x46,h_x46⟩] t_x47 (andR (andL (andL ok_b9)))
private theorem h_x48 : Closed p_x48 := join p_x48 [⟨p_x47,h_x47⟩] t_x48 (andR (andL ok_b9))
private theorem h_x49 : Closed p_x49 := join p_x49 [⟨p_x41,h_x41⟩,⟨p_x39,h_x39⟩,⟨p_x40,h_x40⟩] t_x49 (andR ok_b9)
private theorem h_x50 : Closed p_x50 := join p_x50 [⟨p_x43,h_x43⟩] t_x50 (andL (andL (andL (andL ok_b10))))
private theorem h_x51 : Closed p_x51 := join p_x51 [] t_x51 (andR (andL (andL (andL ok_b10))))
private theorem h_x52 : Closed p_x52 := join p_x52 [] t_x52 (andR (andL (andL ok_b10)))
private theorem h_x53 : Closed p_x53 := join p_x53 [] t_x53 (andR (andL ok_b10))
private theorem h_x54 : Closed p_x54 := join p_x54 [⟨p_x52,h_x52⟩,⟨p_x53,h_x53⟩] t_x54 (andR ok_b10)
private theorem h_x55 : Closed p_x55 := join p_x55 [] t_x55 (andL (andL (andL (andL ok_b11))))
private theorem h_x56 : Closed p_x56 := join p_x56 [] t_x56 (andR (andL (andL (andL ok_b11))))
private theorem h_x57 : Closed p_x57 := join p_x57 [] t_x57 (andR (andL (andL ok_b11)))
private theorem h_x58 : Closed p_x58 := join p_x58 [] t_x58 (andR (andL ok_b11))
private theorem h_x59 : Closed p_x59 := join p_x59 [⟨p_x58,h_x58⟩] t_x59 (andR ok_b11)
private theorem h_x60 : Closed p_x60 := join p_x60 [] t_x60 (andL (andL (andL (andL ok_b12))))
private theorem h_x61 : Closed p_x61 := join p_x61 [⟨p_x59,h_x59⟩,⟨p_x60,h_x60⟩] t_x61 (andR (andL (andL (andL ok_b12))))
private theorem h_x62 : Closed p_x62 := join p_x62 [] t_x62 (andR (andL (andL ok_b12)))
private theorem h_x63 : Closed p_x63 := join p_x63 [] t_x63 (andR (andL ok_b12))
private theorem h_x64 : Closed p_x64 := join p_x64 [⟨p_x62,h_x62⟩,⟨p_x63,h_x63⟩] t_x64 (andR ok_b12)
private theorem h_x65 : Closed p_x65 := join p_x65 [⟨p_x57,h_x57⟩,⟨p_x61,h_x61⟩] t_x65 (andL (andL (andL (andL ok_b13))))
private theorem h_x66 : Closed p_x66 := join p_x66 [⟨p_x64,h_x64⟩] t_x66 (andR (andL (andL (andL ok_b13))))
private theorem h_x67 : Closed p_x67 := join p_x67 [] t_x67 (andR (andL (andL ok_b13)))
private theorem h_x68 : Closed p_x68 := join p_x68 [⟨p_x65,h_x65⟩,⟨p_x66,h_x66⟩,⟨p_x67,h_x67⟩] t_x68 (andR (andL ok_b13))
private theorem h_x69 : Closed p_x69 := join p_x69 [⟨p_x56,h_x56⟩,⟨p_x68,h_x68⟩] t_x69 (andR ok_b13)
private theorem h_x70 : Closed p_x70 := join p_x70 [⟨p_x69,h_x69⟩] t_x70 (andL (andL (andL (andL ok_b14))))
private theorem h_x71 : Closed p_x71 := join p_x71 [⟨p_x55,h_x55⟩,⟨p_x54,h_x54⟩] t_x71 (andR (andL (andL (andL ok_b14))))
private theorem h_x72 : Closed p_x72 := join p_x72 [⟨p_x49,h_x49⟩,⟨p_x50,h_x50⟩,⟨p_x51,h_x51⟩,⟨p_x48,h_x48⟩] t_x72 (andR (andL (andL ok_b14)))
private theorem h_x73 : Closed p_x73 := join p_x73 [⟨p_x70,h_x70⟩] t_x73 (andR (andL ok_b14))
private theorem h_x74 : Closed p_x74 := join p_x74 [⟨p_x2,h_x2⟩,⟨p_x72,h_x72⟩,⟨p_x71,h_x71⟩,⟨p_x73,h_x73⟩] t_x74 (andR ok_b14)
private theorem h_x75 : Closed p_x75 := join p_x75 [] t_x75 (andL (andL (andL (andL ok_b15))))
private theorem h_x76 : Closed p_x76 := join p_x76 [] t_x76 (andR (andL (andL (andL ok_b15))))
private theorem h_x77 : Closed p_x77 := join p_x77 [] t_x77 (andR (andL (andL ok_b15)))
private theorem h_x78 : Closed p_x78 := join p_x78 [⟨p_x77,h_x77⟩] t_x78 (andR (andL ok_b15))
private theorem h_x79 : Closed p_x79 := join p_x79 [⟨p_x78,h_x78⟩] t_x79 (andR ok_b15)
private theorem h_x80 : Closed p_x80 := join p_x80 [] t_x80 (andL (andL (andL (andL ok_b16))))
private theorem h_x81 : Closed p_x81 := join p_x81 [] t_x81 (andR (andL (andL (andL ok_b16))))
private theorem h_x82 : Closed p_x82 := join p_x82 [] t_x82 (andR (andL (andL ok_b16)))
private theorem h_x83 : Closed p_x83 := join p_x83 [] t_x83 (andR (andL ok_b16))
private theorem h_x84 : Closed p_x84 := join p_x84 [⟨p_x83,h_x83⟩] t_x84 (andR ok_b16)
private theorem h_x85 : Closed p_x85 := join p_x85 [] t_x85 (andL (andL (andL (andL ok_b17))))
private theorem h_x86 : Closed p_x86 := join p_x86 [] t_x86 (andR (andL (andL (andL ok_b17))))
private theorem h_x87 : Closed p_x87 := join p_x87 [⟨p_x86,h_x86⟩] t_x87 (andR (andL (andL ok_b17)))
private theorem h_x88 : Closed p_x88 := join p_x88 [] t_x88 (andR (andL ok_b17))
private theorem h_x89 : Closed p_x89 := join p_x89 [⟨p_x85,h_x85⟩,⟨p_x87,h_x87⟩] t_x89 (andR ok_b17)
private theorem h_x90 : Closed p_x90 := join p_x90 [⟨p_x88,h_x88⟩] t_x90 (andL (andL (andL (andL ok_b18))))
private theorem h_x91 : Closed p_x91 := join p_x91 [⟨p_x79,h_x79⟩,⟨p_x80,h_x80⟩,⟨p_x81,h_x81⟩] t_x91 (andR (andL (andL (andL ok_b18))))
private theorem h_x92 : Closed p_x92 := join p_x92 [⟨p_x76,h_x76⟩] t_x92 (andR (andL (andL ok_b18)))
private theorem h_x93 : Closed p_x93 := join p_x93 [⟨p_x82,h_x82⟩] t_x93 (andR (andL ok_b18))
private theorem h_x94 : Closed p_x94 := join p_x94 [⟨p_x84,h_x84⟩] t_x94 (andR ok_b18)
private theorem h_x95 : Closed p_x95 := join p_x95 [⟨p_x89,h_x89⟩,⟨p_x90,h_x90⟩] t_x95 (andL (andL (andL (andL ok_b19))))
private theorem h_x96 : Closed p_x96 := join p_x96 [] t_x96 (andR (andL (andL (andL ok_b19))))
private theorem h_x97 : Closed p_x97 := join p_x97 [⟨p_x96,h_x96⟩] t_x97 (andR (andL (andL ok_b19)))
private theorem h_x98 : Closed p_x98 := join p_x98 [] t_x98 (andR (andL ok_b19))
private theorem h_x99 : Closed p_x99 := join p_x99 [] t_x99 (andR ok_b19)
private theorem h_x100 : Closed p_x100 := join p_x100 [] t_x100 (andL (andL (andL (andL ok_b20))))
private theorem h_x101 : Closed p_x101 := join p_x101 [⟨p_x100,h_x100⟩] t_x101 (andR (andL (andL (andL ok_b20))))
private theorem h_x102 : Closed p_x102 := join p_x102 [⟨p_x98,h_x98⟩,⟨p_x97,h_x97⟩,⟨p_x99,h_x99⟩] t_x102 (andR (andL (andL ok_b20)))
private theorem h_x103 : Closed p_x103 := join p_x103 [⟨p_x92,h_x92⟩,⟨p_x91,h_x91⟩,⟨p_x93,h_x93⟩,⟨p_x94,h_x94⟩,⟨p_x95,h_x95⟩] t_x103 (andR (andL ok_b20))
private theorem h_x104 : Closed p_x104 := join p_x104 [⟨p_x101,h_x101⟩] t_x104 (andR ok_b20)
private theorem h_x105 : Closed p_x105 := join p_x105 [⟨p_x75,h_x75⟩,⟨p_x103,h_x103⟩,⟨p_x102,h_x102⟩,⟨p_x104,h_x104⟩] t_x105 (andL (andL (andL (andL ok_b21))))
private theorem h_x106 : Closed p_x106 := join p_x106 [] t_x106 (andR (andL (andL (andL ok_b21))))
private theorem h_x107 : Closed p_x107 := join p_x107 [] t_x107 (andR (andL (andL ok_b21)))
private theorem h_x108 : Closed p_x108 := join p_x108 [⟨p_x107,h_x107⟩] t_x108 (andR (andL ok_b21))
private theorem h_x109 : Closed p_x109 := join p_x109 [⟨p_x108,h_x108⟩] t_x109 (andR ok_b21)
private theorem h_x110 : Closed p_x110 := join p_x110 [] t_x110 (andL (andL (andL (andL ok_b22))))
private theorem h_x111 : Closed p_x111 := join p_x111 [] t_x111 (andR (andL (andL (andL ok_b22))))
private theorem h_x112 : Closed p_x112 := join p_x112 [] t_x112 (andR (andL (andL ok_b22)))
private theorem h_x113 : Closed p_x113 := join p_x113 [⟨p_x112,h_x112⟩] t_x113 (andR (andL ok_b22))
private theorem h_x114 : Closed p_x114 := join p_x114 [] t_x114 (andR ok_b22)
private theorem h_x115 : Closed p_x115 := join p_x115 [⟨p_x111,h_x111⟩,⟨p_x113,h_x113⟩] t_x115 (andL (andL (andL (andL ok_b23))))
private theorem h_x116 : Closed p_x116 := join p_x116 [] t_x116 (andR (andL (andL (andL ok_b23))))
private theorem h_x117 : Closed p_x117 := join p_x117 [] t_x117 (andR (andL (andL ok_b23)))
private theorem h_x118 : Closed p_x118 := join p_x118 [] t_x118 (andR (andL ok_b23))
private theorem h_x119 : Closed p_x119 := join p_x119 [] t_x119 (andR ok_b23)
private theorem h_x120 : Closed p_x120 := join p_x120 [⟨p_x119,h_x119⟩] t_x120 (andL (andL (andL (andL ok_b24))))
private theorem h_x121 : Closed p_x121 := join p_x121 [] t_x121 (andR (andL (andL (andL ok_b24))))
private theorem h_x122 : Closed p_x122 := join p_x122 [] t_x122 (andR (andL (andL ok_b24)))
private theorem h_x123 : Closed p_x123 := join p_x123 [⟨p_x122,h_x122⟩] t_x123 (andR (andL ok_b24))
private theorem h_x124 : Closed p_x124 := join p_x124 [] t_x124 (andR ok_b24)
private theorem h_x125 : Closed p_x125 := join p_x125 [⟨p_x118,h_x118⟩] t_x125 (andL (andL (andL (andL ok_b25))))
private theorem h_x126 : Closed p_x126 := join p_x126 [] t_x126 (andR (andL (andL (andL ok_b25))))
private theorem h_x127 : Closed p_x127 := join p_x127 [⟨p_x124,h_x124⟩,⟨p_x125,h_x125⟩,⟨p_x120,h_x120⟩,⟨p_x121,h_x121⟩,⟨p_x123,h_x123⟩] t_x127 (andR (andL (andL ok_b25)))
private theorem h_x128 : Closed p_x128 := join p_x128 [] t_x128 (andR (andL ok_b25))
private theorem h_x129 : Closed p_x129 := join p_x129 [⟨p_x127,h_x127⟩,⟨p_x126,h_x126⟩] t_x129 (andR ok_b25)
private theorem h_x130 : Closed p_x130 := join p_x130 [⟨p_x117,h_x117⟩] t_x130 (andL (andL (andL (andL ok_b26))))
private theorem h_x131 : Closed p_x131 := join p_x131 [⟨p_x115,h_x115⟩,⟨p_x114,h_x114⟩,⟨p_x116,h_x116⟩] t_x131 (andR (andL (andL (andL ok_b26))))
private theorem h_x132 : Closed p_x132 := join p_x132 [] t_x132 (andR (andL (andL ok_b26)))
private theorem h_x133 : Closed p_x133 := join p_x133 [⟨p_x132,h_x132⟩] t_x133 (andR (andL ok_b26))
private theorem h_x134 : Closed p_x134 := join p_x134 [] t_x134 (andR ok_b26)
private theorem h_x135 : Closed p_x135 := join p_x135 [] t_x135 (andL (andL (andL (andL ok_b27))))
private theorem h_x136 : Closed p_x136 := join p_x136 [⟨p_x133,h_x133⟩,⟨p_x134,h_x134⟩] t_x136 (andR (andL (andL (andL ok_b27))))
private theorem h_x137 : Closed p_x137 := join p_x137 [] t_x137 (andR (andL (andL ok_b27)))
private theorem h_x138 : Closed p_x138 := join p_x138 [⟨p_x137,h_x137⟩] t_x138 (andR (andL ok_b27))
private theorem h_x139 : Closed p_x139 := join p_x139 [] t_x139 (andR ok_b27)
private theorem h_x140 : Closed p_x140 := join p_x140 [⟨p_x139,h_x139⟩,⟨p_x138,h_x138⟩] t_x140 (andL (andL (andL (andL ok_b28))))
private theorem h_x141 : Closed p_x141 := join p_x141 [] t_x141 (andR (andL (andL (andL ok_b28))))
private theorem h_x142 : Closed p_x142 := join p_x142 [⟨p_x141,h_x141⟩] t_x142 (andR (andL (andL ok_b28)))
private theorem h_x143 : Closed p_x143 := join p_x143 [] t_x143 (andR (andL ok_b28))
private theorem h_x144 : Closed p_x144 := join p_x144 [] t_x144 (andR ok_b28)
private theorem h_x145 : Closed p_x145 := join p_x145 [] t_x145 (andL (andL (andL (andL ok_b29))))
private theorem h_x146 : Closed p_x146 := join p_x146 [] t_x146 (andR (andL (andL (andL ok_b29))))
private theorem h_x147 : Closed p_x147 := join p_x147 [⟨p_x144,h_x144⟩] t_x147 (andR (andL (andL ok_b29)))
private theorem h_x148 : Closed p_x148 := join p_x148 [⟨p_x147,h_x147⟩,⟨p_x145,h_x145⟩,⟨p_x146,h_x146⟩] t_x148 (andR (andL ok_b29))
private theorem h_x149 : Closed p_x149 := join p_x149 [⟨p_x142,h_x142⟩,⟨p_x143,h_x143⟩] t_x149 (andR ok_b29)
private theorem h_x150 : Closed p_x150 := join p_x150 [⟨p_x149,h_x149⟩,⟨p_x148,h_x148⟩] t_x150 (andL (andL (andL (andL ok_b30))))
private theorem h_x151 : Closed p_x151 := join p_x151 [] t_x151 (andR (andL (andL (andL ok_b30))))
private theorem h_x152 : Closed p_x152 := join p_x152 [] t_x152 (andR (andL (andL ok_b30)))
private theorem h_x153 : Closed p_x153 := join p_x153 [⟨p_x151,h_x151⟩,⟨p_x152,h_x152⟩] t_x153 (andR (andL ok_b30))
private theorem h_x154 : Closed p_x154 := join p_x154 [] t_x154 (andR ok_b30)
private theorem h_x155 : Closed p_x155 := join p_x155 [⟨p_x150,h_x150⟩] t_x155 (andL (andL (andL (andL ok_b31))))
private theorem h_x156 : Closed p_x156 := join p_x156 [] t_x156 (andR (andL (andL (andL ok_b31))))
private theorem h_x157 : Closed p_x157 := join p_x157 [] t_x157 (andR (andL (andL ok_b31)))
private theorem h_x158 : Closed p_x158 := join p_x158 [] t_x158 (andR (andL ok_b31))
private theorem h_x159 : Closed p_x159 := join p_x159 [] t_x159 (andR ok_b31)
private theorem h_x160 : Closed p_x160 := join p_x160 [⟨p_x158,h_x158⟩] t_x160 (andL (andL (andL (andL ok_b32))))
private theorem h_x161 : Closed p_x161 := join p_x161 [⟨p_x160,h_x160⟩,⟨p_x159,h_x159⟩] t_x161 (andR (andL (andL (andL ok_b32))))
private theorem h_x162 : Closed p_x162 := join p_x162 [⟨p_x155,h_x155⟩,⟨p_x156,h_x156⟩,⟨p_x154,h_x154⟩,⟨p_x153,h_x153⟩,⟨p_x157,h_x157⟩,⟨p_x161,h_x161⟩] t_x162 (andR (andL (andL ok_b32)))
private theorem h_x163 : Closed p_x163 := join p_x163 [] t_x163 (andR (andL ok_b32))
private theorem h_x164 : Closed p_x164 := join p_x164 [] t_x164 (andR ok_b32)
private theorem h_x165 : Closed p_x165 := join p_x165 [⟨p_x131,h_x131⟩,⟨p_x130,h_x130⟩,⟨p_x129,h_x129⟩,⟨p_x128,h_x128⟩,⟨p_x135,h_x135⟩,⟨p_x136,h_x136⟩,⟨p_x140,h_x140⟩,⟨p_x162,h_x162⟩] t_x165 (andL (andL (andL (andL ok_b33))))
private theorem h_x166 : Closed p_x166 := join p_x166 [⟨p_x164,h_x164⟩,⟨p_x163,h_x163⟩] t_x166 (andR (andL (andL (andL ok_b33))))
private theorem h_x167 : Closed p_x167 := join p_x167 [⟨p_x105,h_x105⟩,⟨p_x106,h_x106⟩] t_x167 (andR (andL (andL ok_b33)))
private theorem h_x168 : Closed p_x168 := join p_x168 [⟨p_x167,h_x167⟩,⟨p_x109,h_x109⟩,⟨p_x110,h_x110⟩,⟨p_x165,h_x165⟩,⟨p_x166,h_x166⟩] t_x168 (andR (andL ok_b33))
private theorem h_x169 : Closed p_x169 := join p_x169 [⟨p_x168,h_x168⟩] t_x169 (andR ok_b33)
end OMA.ElevenGuidedChunks

namespace OMA.Eleven3147Triples
open Finset ElevenPartitionBridge ElevenCensusReplay ElevenReplaySound ElevenFirstPairs

def root (parts : List ℕ) : Node :=
  ⟨[37,31,47],parts,257*3^4*37*31*47,31,48⟩

def s211 : Node := after (after (after (root [2,1,1]) 61) 71) 73
def s1111 : Node := after (after (after (root [1,1,1,1]) 61) 73) 191

def closeLeaf211 (s : Node) : Bool :=
  ElevenGuidedChunks.same (77, s) (77, s211) || run true 26 s

def closeLeaf1111 (s : Node) : Bool :=
  ElevenGuidedChunks.same (77, s) (77, s1111) || run true 26 s

def leafCheck (leaf : Node → Bool) (s : Node) : Bool :=
  decide (validWindow s) &&
    (choices true s (floor s) (ceiling s)).all (fun k => k == 127 || leaf (after s k))

def level2Check (leaf : Node → Bool) (i : ℕ) (s : Node) : Bool :=
  accepts 26 s (fun j =>
    ((i == 61 && (j == 71 || j == 73)) || (i == 71 && j == 73)) && leafCheck leaf (after s j))

def fullCheck (parts : List ℕ) (leaf : Node → Bool) : Bool :=
  let s0 := root parts
  accepts 26 s0 (fun i => (i == 61 || i == 71) && level2Check leaf i (after s0 i))

set_option maxHeartbeats 24000000 in
private theorem chkBoth : (fullCheck [2,1,1] closeLeaf211 && fullCheck [1,1,1,1] closeLeaf1111) = true := by decide +kernel

private theorem chk211 : fullCheck [2,1,1] closeLeaf211 = true := (Bool.and_eq_true_iff.mp chkBoth).1
private theorem chk1111 : fullCheck [1,1,1,1] closeLeaf1111 = true := (Bool.and_eq_true_iff.mp chkBoth).2

private theorem same_node_eq {a b : Node} (h : ElevenGuidedChunks.same (77, a) (77, b) = true) :
    a = b := by
  rcases a with ⟨O, ps, D, z, f⟩
  rcases b with ⟨O', ps', D', z', f'⟩
  simp only [ElevenGuidedChunks.same, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨_, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h
  rfl

private theorem closeLeaf_sound {a : ℕ} (ha : 262 ≤ a) {target s : Node} {S : Finset ℕ}
    (ht : ElevenGuidedChunks.Closed (77, target))
    (r : Realizes true a s S)
    (ok : (ElevenGuidedChunks.same (77, s) (77, target) || run true 26 s) = true) :
    False := by
  rcases Bool.or_eq_true_iff.mp ok with hsame | hrun
  · have eq := same_node_eq hsame
    subst eq
    obtain ⟨t, ht'⟩ := ht
    exact ElevenRapid.Guided.run_sound ha 77 _ t S r ht'
  · exact ElevenReplayCap.closed_of_replay ha 26 s S hrun r

private theorem two_one_one_counts {R : Finset ℕ} (total : ∑ r ∈ R, cost r = 4)
    (small : ∀ r ∈ R, cost r ≤ 2) (one2 : count R 2 = 1) (j : ℕ) (hj : 0 < j) :
    ([2,1,1] : List ℕ).count j = count R j := by
  have value_four := (partition_value R (fun r hr => (small r hr).trans (by decide))).trans total
  change count R 1 + 2*count R 2 + 3*count R 3 + 4*count R 4 + 5*count R 5 = 4 at value_four
  have zero_gt : ∀ k, 2 < k → count R k = 0 := by
    intro k hk
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro r hr
    obtain ⟨mem, e⟩ := Finset.mem_filter.mp hr
    have := small r mem
    omega
  have h3 : count R 3 = 0 := zero_gt 3 (by decide)
  have h4 : count R 4 = 0 := zero_gt 4 (by decide)
  have h5 : count R 5 = 0 := zero_gt 5 (by decide)
  by_cases j1 : j = 1
  · subst j
    have hone : count R 1 = 2 := by omega
    rw [hone]; decide
  by_cases j2 : j = 2
  · subst j; rw [one2]; decide
  have zero : count R j = 0 := zero_gt j (by omega)
  simp [zero, Ne.symm j1, Ne.symm j2]

private theorem all_ones_counts {R : Finset ℕ} (total : ∑ r ∈ R, cost r = 4)
    (small : ∀ r ∈ R, cost r ≤ 2) (zero2 : count R 2 = 0) (j : ℕ) (hj : 0 < j) :
    ([1,1,1,1] : List ℕ).count j = count R j := by
  have value_four := (partition_value R (fun r hr => (small r hr).trans (by decide))).trans total
  change count R 1 + 2*count R 2 + 3*count R 3 + 4*count R 4 + 5*count R 5 = 4 at value_four
  have zero_gt : ∀ k, 2 < k → count R k = 0 := by
    intro k hk
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro r hr
    obtain ⟨mem, e⟩ := Finset.mem_filter.mp hr
    have := small r mem
    omega
  have h3 : count R 3 = 0 := zero_gt 3 (by decide)
  have h4 : count R 4 = 0 := zero_gt 4 (by decide)
  have h5 : count R 5 = 0 := zero_gt 5 (by decide)
  by_cases j1 : j = 1
  · subst j
    have hone : count R 1 = 4 := by omega
    rw [hone]; decide
  by_cases j2 : j = 2
  · subst j; rw [zero2]; decide
  have zero : count R j = 0 := zero_gt j (by omega)
  simp [zero, Ne.symm j1]

private theorem triple_of_fullCheck {a : ℕ} {R : Finset ℕ} {parts : List ℕ}
    {leaf : Node → Bool}
    (ha : 262 ≤ a) (r0 : Realizes true a (root parts) R)
    (ok : fullCheck parts leaf = true)
    (hclosed : ∀ (s : Node) (S : Finset ℕ), Realizes true a s S → leaf s = true → False) :
    ∃ i j : ℕ, (i, j) ∈ ({(61,71),(61,73),(71,73)} : Finset (ℕ × ℕ)) ∧
      R.filter (· ≤ 127) = ({i, j, 127} : Finset ℕ) := by
  unfold fullCheck at ok
  obtain ⟨i, hiR, hiLeast, hiKeep, r1⟩ := accepts_sound r0 ha ok
  simp only [Bool.and_eq_true] at hiKeep
  obtain ⟨hiVal, hl2⟩ := hiKeep
  unfold level2Check at hl2
  obtain ⟨j, hjR, hjLeast, hjKeep, r2⟩ := accepts_sound r1 ha hl2
  simp only [Bool.and_eq_true] at hjKeep
  obtain ⟨hijVal, hl3⟩ := hjKeep
  unfold leafCheck at hl3
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hl3
  obtain ⟨⟨upper, gap, bound⟩, hall⟩ := hl3
  obtain ⟨k, hkC, hkR, hkLeast, hkShort⟩ := next_live r2 ha upper gap bound
  have hkGood := List.all_eq_true.mp hall k hkC
  simp only [Bool.or_eq_true, beq_iff_eq] at hkGood
  have hk127 : k = 127 := by
    rcases hkGood with rfl | hbad
    · rfl
    · exact False.elim (hclosed _ _ (after_realizes r2 hkR hkLeast hkShort) hbad)
  subst hk127
  have hi_cases : i = 61 ∨ i = 71 := by
    simp only [Bool.or_eq_true, beq_iff_eq] at hiVal
    exact hiVal
  have hij_mem : (i, j) ∈ ({(61,71),(61,73),(71,73)} : Finset (ℕ × ℕ)) := by
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hijVal
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    rcases hijVal with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  have hj_mem : j ∈ R := mem_of_mem_erase hjR
  have h127_mem : 127 ∈ R := mem_of_mem_erase (mem_of_mem_erase hkR)
  have hi_le : i ≤ 127 := by rcases hi_cases with rfl | rfl <;> decide
  have hj_le : j ≤ 127 := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hij_mem
    rcases hij_mem with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
  refine ⟨i, j, hij_mem, ?_⟩
  ext r
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hrR, hr127⟩
    by_cases hri : r = i
    · exact Or.inl hri
    by_cases hrj : r = j
    · exact Or.inr (Or.inl hrj)
    have hre : r ∈ (R.erase i).erase j := mem_erase.mpr ⟨hrj, mem_erase.mpr ⟨hri, hrR⟩⟩
    have hge := hkLeast r hre
    exact Or.inr (Or.inr (by omega))
  · rintro (rfl | rfl | rfl)
    · exact ⟨hiR, hi_le⟩
    · exact ⟨hj_mem, hj_le⟩
    · exact ⟨h127_mem, le_rfl⟩

theorem triple_classification :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H1_R1.H3 := by
  intro a R ha pr bal blocked budget h3s
  have hbal : (2^a+1)*2^31*(∏ r ∈ R,(r+1)) = 2^(a+1)*(3^4*257*37*31*47)*(∏ r ∈ R,r) := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
    calc
      3*((2^a+1)*2^31*(∏ r ∈ R,(r+1))) = (2^a+1)*2^27*(47+1)*(∏ r ∈ R,(r+1)) := by ring
      _ = 2^(a+1)*(3^5*257*37*31*47)*(∏ r ∈ R,r) := bal
      _ = 3*(2^(a+1)*(3^4*257*37*31*47)*(∏ r ∈ R,r)) := by ring
  have htotal : ∑ r ∈ R, cost r = 4 := by
    rw [show (47+1 : ℕ).factorization 3 = 1 by decide +kernel] at budget
    change (∑ r ∈ R, cost r) + 1 = 5 at budget
    omega
  have hsmall : ∀ r ∈ R, cost r ≤ 2 := by
    intro r hr
    by_contra! hgt
    have hrpos : r + 1 ≠ 0 := by omega
    have h27 : 27 ∣ r + 1 := by
      simpa only [show (27 : ℕ) = 3^3 by decide] using
        (Nat.prime_three.pow_dvd_iff_le_factorization hrpos).mpr hgt
    exact h3s.1 r hr h27
  have htwo_le : count R 2 ≤ 1 := by
    have hsub : R.filter (fun r => cost r = 2) ⊆ R.filter (fun r => 9 ∣ r + 1) := by
      intro r hr
      obtain ⟨hm, hc⟩ := Finset.mem_filter.mp hr
      have hrpos : r + 1 ≠ 0 := by omega
      have h9 : 9 ∣ r + 1 := by
        simpa only [show (9 : ℕ) = 3^2 by decide] using
          (Nat.prime_three.pow_dvd_iff_le_factorization hrpos).mpr (by simpa only [cost] using le_of_eq hc.symm)
      exact Finset.mem_filter.mpr ⟨hm, h9⟩
    exact (Finset.card_le_card hsub).trans h3s.2
  let O := ([37,31,47] : List ℕ).toFinset
  have hden : denominator 4 O = 3^4*257*37*31*47 := by decide
  have hstate : State a 31 4 O R := by
    refine ⟨?_,fun r hr => ⟨(pr r hr).2.1,by have := (pr r hr).1; omega⟩,?_,
      fun r hr => (blocked r hr).2.2,htotal,?_⟩
    · intro r hr
      simp only [O,List.toFinset_cons,List.toFinset_nil,mem_insert,notMem_empty,or_false] at hr
      rcases hr with rfl|rfl|rfl <;> decide
    · apply disjoint_left.mpr
      intro r hr hR
      have lo := (pr r hR).1
      have exc := (pr r hR).2.2.2
      simp only [O,List.toFinset_cons,List.toFinset_nil,mem_insert,notMem_empty,or_false] at hr
      rcases hr with rfl|rfl|rfl
      · exact exc (by decide)
      · omega
      · omega
    · simpa only [hden] using hbal
  have hexc : Disjoint (excluded true).toFinset R := by
    apply disjoint_left.mpr
    intro r hr hR
    exact (pr r hR).2.2.2 ((show (excluded true).toFinset ⊆
      ({3,5,7,11,17,19,37,43,67,83,257,331,661}:Finset ℕ) by decide) hr)
  have h2cases : count R 2 = 1 ∨ count R 2 = 0 := by omega
  rcases h2cases with h21 | h20
  · have hr211 : Realizes true a (root [2,1,1]) R :=
      ⟨hstate,(by decide),(by decide),(by decide),two_one_one_counts htotal hsmall h21,(by decide),
        fun r hr => (pr r hr).1,hexc,(by decide)⟩
    exact triple_of_fullCheck ha hr211 chk211
      (fun s S rs ok => closeLeaf_sound ha OMA.ElevenGuidedChunks.h_x74 rs ok)
  · have hr1111 : Realizes true a (root [1,1,1,1]) R :=
      ⟨hstate,(by decide),(by decide),(by decide),all_ones_counts htotal hsmall h20,(by decide),
        fun r hr => (pr r hr).1,hexc,(by decide)⟩
    exact triple_of_fullCheck ha hr1111 chk1111
      (fun s S rs ok => closeLeaf_sound ha OMA.ElevenGuidedChunks.h_x169 rs ok)

end OMA.Eleven3147Triples

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H1_R1.H3 :=
  OMA.Eleven3147Triples.triple_classification
