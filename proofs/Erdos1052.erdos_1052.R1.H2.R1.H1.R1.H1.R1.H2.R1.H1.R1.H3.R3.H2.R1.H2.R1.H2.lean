import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H2_R1

/-! The exponent-eleven branch of Erdős #1052 with 37, 23 and 31 in its prime support.

In this registered case two distinct successors each supply exactly two of the
four remaining factors of 3. All other successors have 3-adic valuation zero.
The successor search uses the 37-present census of PR #43647 and the 23-and-47
certificate in PR #54596. PR #42675 supplies the Graham path and Mersenne bounds.
The residual balance uses PR #50486 and the normalizations in PRs #35627 and #41536.
The finite arithmetic and each link between subtrees are checked by the kernel.
-/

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

def modPow (m a : Nat) : Nat → Nat → Nat
  | 0, _ => 1 % m
  | fuel+1, e =>
    if e=0 then 1 % m else
      let r := modPow m a fuel (e/2)
      (r*r*(a^(e%2))) % m
theorem modPow_lt (m a fuel e : Nat) (hm : 0 < m) :
    modPow m a fuel e < m := by
  cases fuel with
  | zero => exact Nat.mod_lt _ hm
  | succ fuel =>
    simp only [modPow]
    split <;> exact Nat.mod_lt _ hm
theorem modPow_modEq (m a fuel e : Nat) (he : e < 2^fuel) :
    modPow m a fuel e ≡ a^e [MOD m] := by
  induction fuel generalizing e with
  | zero =>
    have he0 : e=0 := by simpa using he
    simp [he0,modPow,Nat.ModEq]
  | succ fuel ih =>
    by_cases he0 : e=0
    · simp [he0,modPow,Nat.ModEq]
    · have hh : e/2 < 2^fuel := by rw [pow_succ] at he; omega
      let r := modPow m a fuel (e/2)
      have hr : r ≡ a^(e/2) [MOD m] := ih (e/2) hh
      simp only [modPow,if_neg he0]
      change (r*r*a^(e%2))%m ≡ a^e [MOD m]
      calc
        (r*r*a^(e%2))%m ≡ r*r*a^(e%2) [MOD m] := by simp [Nat.ModEq]
        _ ≡ a^(e/2)*a^(e/2)*a^(e%2) [MOD m] :=
          (hr.mul hr).mul (Nat.ModEq.refl _)
        _ ≡ a^e [MOD m] := by
          rw [← pow_add,← pow_add]
          have heq : e/2+e/2+e%2=e := by omega
          rw [heq]
theorem modPow_correct (m a fuel e : Nat) (hm : 0 < m) (he : e < 2^fuel) :
    modPow m a fuel e = a^e % m := by
  have h := modPow_modEq m a fuel e he
  change modPow m a fuel e % m = a^e % m at h
  rwa [Nat.mod_eq_of_lt (modPow_lt m a fuel e hm)] at h
def divisorReject (p a : Nat) : Bool := decide (1<a ∧ a<p ∧ p%a=0)
theorem divisorReject_sound {p a : Nat} (h : divisorReject p a = true) : ¬ p.Prime := by
  intro hp
  unfold divisorReject at h
  obtain ⟨ha,hap,hd⟩ := decide_eq_true_eq.mp h
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hd) with h1 | h2 <;> omega
def fermatReject (fuel p a : Nat) : Bool :=
  decide (1<a ∧ a<p ∧ p-1<2^fuel) && !(modPow p a fuel (p-1) == 1)
theorem fermatReject_sound {fuel p a : Nat} (h : fermatReject fuel p a = true) :
    ¬ p.Prime := by
  intro hp
  unfold fermatReject at h
  obtain ⟨hguard,hbad⟩ := (Bool.and_eq_true_eq_eq_true_and_eq_true _ _).mp h
  obtain ⟨ha,hap,hfuel⟩ := decide_eq_true_eq.mp hguard
  have hn : ¬ p ∣ a := fun hd => by
    have hle := Nat.le_of_dvd (by omega : 0<a) hd
    omega
  have hc : a.Coprime p := ((hp.coprime_iff_not_dvd).mpr hn).symm
  have hf := Nat.ModEq.pow_card_sub_one_eq_one hp hc
  change a^(p-1)%p = 1%p at hf
  have hmod : modPow p a fuel (p-1) = 1 := by
    rw [modPow_correct _ _ _ _ hp.pos hfuel,hf,Nat.mod_eq_of_lt hp.one_lt]
  simp [hmod] at hbad
def trialBases : List Nat := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53]
def trialReject (p : Nat) : Bool := trialBases.any (divisorReject p)

theorem trialReject_sound {p : Nat} (h : trialReject p = true) : ¬ p.Prime := by
  unfold trialReject at h
  obtain ⟨a,_,ha⟩ := List.any_eq_true.mp h
  exact divisorReject_sound ha

end Core243Event

namespace Core243Large

structure Frac where
  n : Nat
  d : Nat
  deriving DecidableEq, Repr
def Frac.mul (a b : Frac) : Frac := ⟨a.n*b.n, a.d*b.d⟩
def Frac.pow (a : Frac) (k : Nat) : Frac := ⟨a.n^k,a.d^k⟩
def Frac.val (a : Frac) : ℚ := (a.n : ℚ)/a.d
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

def excludesComposite (p : ℕ) : Bool :=
  Core243Event.trialReject p || Core243Event.fermatReject 128 p 2 || Core243Event.fermatReject 128 p 3

theorem excludesComposite_sound {p : ℕ} (h : excludesComposite p = true) : ¬p.Prime := by
  simp only [excludesComposite,Bool.or_eq_true] at h
  rcases h with (ha|hb)|hc
  · exact Core243Event.trialReject_sound ha
  · exact Core243Event.fermatReject_sound hb
  · exact Core243Event.fermatReject_sound hc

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

/- Check common finite rows of dyadic multiples once. The cached list equals the
unmodified compositeness filter on its certified range. All other rows and
larger bounds use the original scan. -/
namespace RowCache
inductive Cache where
  | nil
  | node (d hi : Nat) (keep : List Nat) (left right : Cache)

def lookup (d : Nat) : Cache → Option (Nat×List Nat)
  | .nil => none
  | .node v hi ps left right =>
    if d < v then lookup d left else if v < d then lookup d right else some (hi,ps)

private def row (d k : Nat) (exps : List Nat) (left right : Cache) : Cache :=
  .node d (2^(k+1)*d-2) (exps.map (fun j => 2^j*d-1)) left right

private def leaf (d k : Nat) (exps : List Nat) : Cache := row d k exps .nil .nil

private def rowTree64 : Cache := (row 549 6 [1,3,4] (row 73 47 [7,11,19] (row 31 37 [1,5,7,11,13,23,33,35,37] (row 9 43 [1,3,7,13,15,21,43] (leaf 1 53 [1,2,3,5,7,13,17,19,31]) (leaf 23 38 [4,6,12])) (row 61 9 [3,5,9] (leaf 37 40 [1]) (leaf 71 44 [2,14]))) (row 283 26 [11] (row 207 31 [2,9,12,17,20,21] (leaf 127 39 [25]) (leaf 279 33 [1,4,12,29])) (row 367 15 [1,5] (leaf 333 26 [3,8,11]) (leaf 487 12 [5])))) (row 1097 8 [4,6] (row 713 16 [2,6,10] (row 639 27 [1,4,13,15,24] (leaf 557 6 []) (leaf 657 32 [5,10,16,29,30])) (row 851 12 [] (leaf 733 28 [19]) (leaf 991 39 [3,11]))) (row 1277 24 [2,4,6,14,18] (row 1147 31 [1,9,17,25] (leaf 1143 32 [4,12,19,31]) (leaf 1151 29 [2,10])) (row 1633 24 [3,15,19] (leaf 1471 40 [13]) (leaf 1679 27 [4,8,20])))))
private def rowTree65 : Cache := (row 5701 26 [5,21] (row 2921 29 [10] (row 2547 7 [4] (row 2263 9 [] (leaf 2201 26 [2,6,26]) (leaf 2293 8 [])) (row 2663 21 [2,8,14] (leaf 2627 29 [6,10,22,28]) (leaf 2851 12 [1,3]))) (row 4383 8 [] (row 3937 28 [1,13] (leaf 3303 5 [3]) (leaf 3967 24 [1,5,9,17])) (row 4603 36 [] (leaf 4463 20 [2,6,12,14]) (leaf 4699 27 [1,3,15])))) (row 8773 13 [3] (row 7873 24 [3,11] (row 6597 16 [2,12,13] (leaf 6417 10 [2,6]) (leaf 7659 5 [5])) (row 7933 27 [3,7] (leaf 7927 22 [21]) (leaf 8191 37 [1,5,7,37]))) (row 9271 31 [1,3,15,31] (row 8919 31 [1,7,28,31] (leaf 8803 10 [3]) (leaf 9017 28 [2,4,10,16])) (row 9397 18 [1,9] (leaf 9343 32 [15]) .nil))))
private def rowTree32 : Cache := row 1951 6 [3] rowTree64 rowTree65
private def rowTree66 : Cache := (row 18287 27 [8,12,18] (row 13579 9 [3] (row 10651 20 [11] (row 10359 17 [1,9,11,12] (leaf 10323 12 [11]) (leaf 10471 16 [11])) (row 13063 18 [7] (leaf 11743 20 []) (leaf 13239 25 []))) (row 16381 28 [11] (row 15111 19 [2,5,9,10] (leaf 14697 5 [2,5]) (leaf 15583 20 [7])) (row 17851 23 [5,17] (leaf 17837 30 [2,8]) (leaf 18019 6 [1])))) (row 22723 9 [] (row 20367 6 [] (row 18793 30 [3] (leaf 18541 33 [7,9,13,15,17,23,27,29]) (leaf 19809 8 [8])) (row 20717 11 [] (leaf 20637 4 []) (leaf 21023 20 [6,18]))) (row 25659 3 [] (row 22807 5 [1] (leaf 22793 25 [4,8,16]) (leaf 23643 19 [6,11,14])) (row 26289 23 [11,12,23] (leaf 25667 13 [2,4,10,12]) (leaf 26387 14 [8])))))
private def rowTree67 : Cache := (row 45601 22 [7] (row 36067 8 [] (row 35433 25 [2,3,10,16] (row 27121 14 [3,5,7] (leaf 26863 11 [11]) (leaf 29371 17 [1,3,5,7])) (row 35703 7 [2] (leaf 35681 11 [6]) (leaf 36037 13 [1,5]))) (row 40167 8 [8] (row 37591 18 [1,7,13] (leaf 36667 21 [5,17]) (leaf 39587 9 [])) (row 42291 16 [5] (leaf 41427 27 [2,5,8,13,14,17,26]) (leaf 42587 10 [2,10])))) (row 60443 11 [2,8] (row 51309 20 [9,11] (row 45631 13 [7] (leaf 45613 9 []) (leaf 47249 6 [])) (row 54427 25 [13] (leaf 52049 5 []) (leaf 58741 10 []))) (row 63487 30 [] (row 62983 25 [] (leaf 61249 9 [1,5,9]) (leaf 63463 26 [])) (row 70857 18 [] (leaf 70423 19 [7]) .nil))))
private def rowTree33 : Cache := row 26473 21 [11] rowTree66 rowTree67
private def rowTree16 : Cache := row 10223 23 [4,12,20] rowTree32 rowTree33
private def rowTree68 : Cache := (row 85247 26 [14,16] (row 75181 22 [5,7,19] (row 72343 23 [11,15] (row 71397 15 [5,9] (leaf 71347 17 [9]) (leaf 72073 5 [])) (row 73727 34 [8,24] (leaf 73719 21 [3,13]) (leaf 74167 21 [13,21]))) (row 83439 20 [4] (row 81437 16 [2,4] (leaf 81153 14 [7]) (leaf 81727 17 [])) (row 84087 24 [5,13,16,18] (leaf 84023 14 []) (leaf 84573 10 [])))) (row 105983 33 [2,6,10] (row 102649 11 [1,5] (row 91241 17 [] (leaf 90551 9 [2,6]) (leaf 94207 25 [])) (row 104441 34 [2,10] (leaf 103861 7 [1,3]) (leaf 105869 24 []))) (row 122497 21 [] (row 108077 5 [] (leaf 107383 22 []) (leaf 117567 8 [4])) (row 126943 26 [7,11,15] (leaf 125857 18 [17]) (leaf 131071 34 [5,9,19,23])))))
private def rowTree69 : Cache := (row 165707 13 [] (row 147429 23 [9] (row 142811 5 [] (row 141731 15 [6,10] (leaf 140863 17 []) (leaf 142693 9 [])) (row 145669 17 [1,11,17] (leaf 144271 28 [19]) (leaf 146177 14 [2,8,10]))) (row 160659 18 [] (row 150343 19 [3] (leaf 149503 27 [23]) (leaf 160533 13 [3,6,10,12])) (row 163567 13 [1,5,13] (leaf 162179 4 []) (leaf 164583 18 [])))) (row 186817 26 [5,17] (row 181079 10 [4] (row 168127 22 [1,13] (leaf 166869 28 [1,4,16]) (leaf 169137 26 [8])) (row 182431 20 [9,15] (leaf 182321 13 []) (leaf 182459 11 []))) (row 205137 17 [10] (row 189073 11 [7] (leaf 188393 19 []) (leaf 189207 6 [])) (row 207391 7 [] (leaf 205297 7 []) .nil))))
private def rowTree34 : Cache := row 140247 10 [] rowTree68 rowTree69
private def rowTree70 : Cache := (row 281657 9 [2,4] (row 241767 4 [] (row 216967 25 [13,25] (row 213233 15 [] (leaf 210937 11 [5]) (leaf 214889 24 [4,12])) (row 237483 7 [2,4,7] (leaf 235129 7 [3]) (leaf 238257 6 [1,4]))) (row 253951 25 [1,5,7,17,25] (row 244089 8 [] (leaf 241771 10 [1,3]) (leaf 253921 14 [])) (row 279527 19 [4,6,14] (leaf 262111 31 [1,21,31]) (leaf 280453 6 [3])))) (row 303067 26 [9] (row 289633 8 [] (row 285631 16 [1,3,7,13] (leaf 283463 11 [2,6]) (leaf 289591 4 [])) (row 291337 10 [] (leaf 291301 6 [1]) (leaf 294911 27 []))) (row 325733 8 [4] (row 321129 5 [] (leaf 316913 15 []) (leaf 324333 6 [])) (row 327133 15 [] (leaf 325747 12 []) .nil))))
private def rowTree71 : Cache := (row 476491 6 [1] (row 410251 10 [] (row 362203 6 [] (row 336253 24 [] (leaf 333737 18 [2,4]) (leaf 338201 9 [2])) (row 376763 20 [12] (leaf 364687 22 [1]) (leaf 404771 15 []))) (row 423931 21 [17,21] (row 417763 27 [3,11] (leaf 410409 11 [3,8,9]) (leaf 420601 21 [7,19])) (row 429823 19 [3] (leaf 426443 20 [20]) (leaf 432239 10 [4])))) (row 524221 27 [19,27] (row 489843 12 [2,3,6] (row 483529 9 [] (leaf 476513 9 []) (leaf 483551 16 [14])) (row 507811 11 [5] (leaf 503809 9 [5]) (leaf 507901 25 [19]))) (row 566847 13 [5] (row 558983 6 [] (leaf 524287 28 [1,5]) (leaf 566801 13 [2])) (row 571167 20 [1,9,10,13] (leaf 570743 14 [2]) .nil))))
private def rowTree35 : Cache := row 333629 19 [] rowTree70 rowTree71
private def rowTree17 : Cache := row 207439 16 [7] rowTree34 rowTree35
private def rowTree8 : Cache := row 71343 18 [3] rowTree16 rowTree17
private def rowTree72 : Cache := (row 663543 25 [6,11,24] (row 581561 24 [] (row 576571 5 [] (row 571383 15 [8] (leaf 571261 20 [3,7,9]) (leaf 574729 5 [1])) (row 579109 19 [1,3,9] (leaf 578671 7 [1,7]) (leaf 579583 11 [3,11]))) (row 597943 21 [] (row 587263 18 [] (leaf 584581 24 [21]) (leaf 589751 21 [10])) (row 642123 14 [7,10,11] (leaf 606097 10 []) (leaf 651087 14 [1,2,4,8,10])))) (row 730111 17 [5,9] (row 681727 17 [] (row 667503 17 [2] (leaf 667187 12 [4,6]) (leaf 672767 26 [2,24])) (row 724027 9 [1,9] (leaf 681983 21 []) (leaf 729373 22 []))) (row 843683 6 [2] (row 756207 6 [5] (leaf 732933 3 []) (leaf 814959 3 [3])) (row 847871 18 [] (leaf 847863 22 [3,4,7,10,15]) (leaf 864593 4 [])))))
private def rowTree73 : Cache := (row 1142333 23 [4,12] (row 1007491 19 [7] (row 953847 11 [1,4,6] (row 939969 10 [1,4] (leaf 939871 8 [7]) (leaf 952821 19 [15,19])) (row 976319 9 [] (leaf 966447 19 [5,16,17]) (leaf 1006729 8 [1,7]))) (row 1048573 25 [11,23] (row 1040257 22 [17] (leaf 1015423 21 [3]) (leaf 1048447 27 [1,13,17])) (row 1133851 10 [1,5] (leaf 1132713 13 [11]) (leaf 1141631 18 [])))) (row 1165321 6 [1] (row 1157341 13 [] (row 1142783 15 [4,12] (leaf 1142487 3 []) (leaf 1153183 7 [])) (row 1163051 18 [] (leaf 1158217 16 []) (leaf 1163263 22 [7]))) (row 1186561 20 [13,17] (row 1178623 21 [19] (leaf 1173343 7 [3,7]) (leaf 1179639 21 [])) (row 1202743 19 [3] (leaf 1195813 18 [7]) .nil))))
private def rowTree36 : Cache := row 867871 8 [3] rowTree72 rowTree73
private def rowTree74 : Cache := (row 1352803 14 [] (row 1311021 2 [] (row 1302101 14 [6] (row 1284263 12 [2] (leaf 1284237 4 [1,2]) (leaf 1298439 14 [7])) (row 1302991 17 [] (leaf 1302173 13 []) (leaf 1303123 12 [3]))) (row 1334951 18 [] (row 1334303 23 [6,8,18] (leaf 1325663 15 [2]) (leaf 1334947 13 [5])) (row 1345471 19 [17,19] (leaf 1335023 15 []) (leaf 1345527 17 [1,2,8,10,14,17])))) (row 1640981 13 [6] (row 1512341 3 [] (row 1353311 13 [] (leaf 1353087 7 [1]) (leaf 1448609 17 [])) (row 1513151 9 [] (leaf 1513143 16 [3,7]) (leaf 1640889 5 [1]))) (row 1681353 16 [10,16] (row 1663889 17 [4] (leaf 1641879 16 [4,16]) (leaf 1672063 14 [])) (row 1688347 8 [] (leaf 1687237 12 [1]) .nil))))
private def rowTree75 : Cache := (row 2031103 17 [3] (row 1932529 9 [3,5] (row 1879937 6 [2] (row 1705841 6 [] (leaf 1695721 19 [1,3,5,13]) (leaf 1729163 5 [])) (row 1907693 6 [] (leaf 1881031 8 [1]) (leaf 1919097 12 [4,9,10]))) (row 1959371 8 [2] (row 1934167 10 [5] (leaf 1934001 18 [5,7,11]) (leaf 1952703 19 [])) (row 1994623 21 [7,11] (leaf 1959967 22 []) (leaf 2029567 22 [5])))) (row 2284703 19 [4,16] (row 2267077 11 [] (row 2096893 25 [] (leaf 2080387 17 [5,13]) (leaf 2265299 18 [8])) (row 2267701 9 [] (leaf 2267203 12 []) (leaf 2282971 11 [3,7,9]))) (row 2330371 8 [1] (row 2285537 18 [6] (leaf 2285047 20 [13]) (leaf 2285559 20 [7,12,13])) (row 2349019 19 [] (leaf 2330611 17 [5,15]) .nil))))
private def rowTree37 : Cache := row 1695537 9 [] rowTree74 rowTree75
private def rowTree18 : Cache := row 1267767 5 [2] rowTree36 rowTree37
private def rowTree76 : Cache := (row 2727899 24 [12,16] (row 2669921 11 [] (row 2604347 6 [] (row 2405791 7 [1] (leaf 2373247 19 [1]) (leaf 2570679 6 [5])) (row 2654199 16 [7] (leaf 2642657 12 [2,4,6]) (leaf 2669903 15 []))) (row 2691053 14 [2] (row 2690047 16 [1] (leaf 2670011 18 [10,14]) (leaf 2690783 32 [24,32])) (row 2706173 8 [] (leaf 2691067 20 [5,13]) (leaf 2727603 4 [])))) (row 3023899 12 [] (row 2991103 27 [3,11] (row 2919689 13 [8] (leaf 2894711 11 []) (leaf 2920417 5 [])) (row 3003633 9 [2,7,8] (leaf 3002661 8 [3]) (leaf 3014633 21 [2,10]))) (row 3282183 12 [] (row 3237671 15 [10] (leaf 3026277 20 []) (leaf 3259709 6 [4])) (row 3342103 12 [3,7] (leaf 3318233 12 []) (leaf 3362071 9 [])))))
private def rowTree77 : Cache := (row 4063201 19 [1] (row 3759867 8 [] (row 3438569 15 [8] (row 3391441 17 [5,11] (leaf 3390867 6 []) (leaf 3438223 19 [11])) (row 3642939 9 [4,8] (leaf 3438583 19 []) (leaf 3692259 5 []))) (row 3837987 16 [8,16] (row 3811261 8 [3,5] (leaf 3785409 7 [3,4]) (leaf 3815379 13 [1,7])) (row 3868407 13 [9] (leaf 3864317 18 [12]) (leaf 3918743 9 [])))) (row 4570087 16 [5] (row 4472431 15 [5,15] (row 4471793 19 [6,18] (leaf 4194271 31 [3,15]) (leaf 4472401 6 [3])) (row 4507577 18 [] (leaf 4506511 10 [9]) (leaf 4566271 21 [3,5,7]))) (row 4632871 18 [1,3,15] (row 4597759 8 [1,7] (leaf 4571109 12 []) (leaf 4632799 17 [])) (row 4636663 14 [7] (leaf 4635823 7 []) .nil))))
private def rowTree38 : Cache := row 3374473 17 [11] rowTree76 rowTree77
private def rowTree78 : Cache := (row 5211981 5 [1,2] (row 4849627 19 [17] (row 4718583 22 [3,4,19] (row 4717989 19 [1,4,5,11,17] (leaf 4681727 21 [4,14,16]) (leaf 4717997 21 [12])) (row 4811263 15 [] (leaf 4746493 18 [7]) (leaf 4811647 8 []))) (row 5208331 11 [] (row 5136913 10 [3] (leaf 5070577 7 [5]) (leaf 5141079 4 [1])) (row 5211931 11 [3] (leaf 5211727 8 [1]) (leaf 5211937 8 [])))) (row 5302651 16 [5] (row 5234687 11 [6] (row 5234143 7 [7] (leaf 5234049 2 [1]) (leaf 5234617 28 [1,9])) (row 5261229 20 [] (leaf 5244047 10 []) (leaf 5285367 8 []))) (row 5339791 14 [] (row 5307759 18 [9,12] (leaf 5303807 8 [4]) (leaf 5338027 16 [])) (row 5381487 11 [6] (leaf 5380093 16 []) .nil))))
private def rowTree79 : Cache := (row 6782953 20 [] (row 6052537 17 [1] (row 5836927 24 [9] (row 5791327 15 [1,5] (leaf 5382107 13 []) (leaf 5835007 18 [])) (row 5978143 18 [7] (leaf 5840873 9 [8]) (leaf 6028553 14 []))) (row 6725977 8 [1] (row 6137847 6 [] (leaf 6054903 11 [11]) (leaf 6564357 9 [9])) (row 6782903 19 [10] (leaf 6755071 13 []) (leaf 6782911 17 [13])))) (row 7736759 6 [] (row 7630757 13 [2,4] (row 6912229 16 [] (leaf 6877111 16 [3,9]) (leaf 6942967 12 [])) (row 7675243 6 [] (leaf 7630839 8 [1]) (leaf 7675951 6 []))) (row 8062849 23 [3,9,17] (row 7837483 14 [11] (leaf 7810839 4 [1]) (leaf 8059801 19 [])) (row 8123383 21 [] (leaf 8117281 14 []) .nil))))
private def rowTree39 : Cache := row 5382071 16 [] rowTree78 rowTree79
private def rowTree19 : Cache := row 4681471 20 [9,15,17] rowTree38 rowTree39
private def rowTree9 : Cache := row 2358999 21 [1,4,5,12,13,17] rowTree18 rowTree19
private def rowTree4 : Cache := row 571231 20 [15] rowTree8 rowTree9
private def rowTree80 : Cache := (row 9362313 11 [7] (row 9070783 12 [] (row 9012953 19 [2,10,16] (row 8126431 23 [1,3,5,15,17,19] (leaf 8126401 18 [1]) (leaf 8697287 15 [])) (row 9061823 3 [] (leaf 9061069 10 [3,5,7]) (leaf 9067419 4 []))) (row 9195517 19 [9] (row 9142241 4 [] (leaf 9138807 13 [2,6,8]) (leaf 9187561 11 [3])) (row 9265741 16 [3,13,15] (leaf 9233407 17 []) (leaf 9306041 20 [2])))) (row 9492991 19 [15] (row 9396187 16 [1] (row 9386743 11 [3] (leaf 9363329 18 []) (leaf 9395077 8 [])) (row 9436023 23 [4,16,19] (leaf 9435977 15 [2,8]) (leaf 9437157 20 [1,16]))) (row 9623167 9 [] (row 9621943 8 [] (leaf 9568183 21 []) (leaf 9623161 11 [3,7])) (row 10274111 7 [] (leaf 9698107 19 [1,5]) (leaf 10274679 11 [])))))
private def rowTree81 : Cache := (row 10764211 16 [5] (row 10469367 12 [9,10,12] (row 10417391 12 [10] (row 10379329 10 [7] (leaf 10342499 9 []) (leaf 10387583 12 [12])) (row 10424983 8 [] (leaf 10423843 17 [3]) (leaf 10469233 21 [15,19]))) (row 10674353 10 [2] (row 10605311 17 [6,14] (leaf 10570627 14 []) (leaf 10607607 13 [8])) (row 10753793 9 [] (leaf 10679049 15 [5,8,12]) (leaf 10762317 12 [2,4,12])))) (row 11964289 12 [1,7] (row 11581183 4 [] (row 10826369 19 [] (leaf 10824687 12 [9,10]) (leaf 10911707 13 [6,10])) (row 11669443 17 [3] (leaf 11582653 12 [11]) (leaf 11681723 7 []))) (row 12014559 10 [8] (row 12008727 13 [1,5] (leaf 12007273 14 []) (leaf 12014523 5 [])) (row 12048961 18 [1,17] (leaf 12015207 8 []) .nil))))
private def rowTree40 : Cache := row 10280997 16 [2,12] rowTree80 rowTree81
private def rowTree82 : Cache := (row 13564273 9 [] (row 12952601 13 [] (row 12105073 13 [11] (row 12058531 16 [15] (leaf 12057083 16 [2,10]) (leaf 12058601 16 [])) (row 12259301 5 [2] (leaf 12105143 12 []) (leaf 12950653 11 []))) (row 13264007 17 [] (row 13138313 6 [] (leaf 13127089 6 [5]) (leaf 13139003 11 [8])) (row 13459841 5 [] (leaf 13445363 17 [8,10]) (leaf 13516193 5 [])))) (row 15038033 7 [] (row 13743553 14 [7] (row 13565807 17 [2,4,16] (leaf 13565767 17 []) (leaf 13637641 14 [])) (row 14768829 9 [1,3,8] (leaf 13752689 9 []) (leaf 14975001 4 []))) (row 15473641 13 [] (row 15261551 12 [2,6] (leaf 15261489 14 [1,11,13]) (leaf 15457231 12 [])) (row 15679721 10 [] (leaf 15557119 14 []) .nil))))
private def rowTree83 : Cache := (row 18266103 18 [16] (row 16646017 20 [1,9] (row 16250851 16 [] (row 16233571 14 [] (leaf 16123903 14 []) (leaf 16248703 18 [7])) (row 16252861 18 [] (leaf 16252801 17 [17]) (leaf 16252897 12 [1]))) (row 17951607 16 [10] (row 17889601 6 [] (leaf 16777183 26 []) (leaf 17889727 15 [1,9])) (row 18122417 17 [4,10] (leaf 18030521 9 []) (leaf 18139103 12 [2,6,10])))) (row 18792373 14 [3] (row 18374131 17 [3,15] (row 18280447 8 [1] (leaf 18277327 22 [1,13]) (leaf 18284527 7 [])) (row 18723483 9 [7] (leaf 18609881 20 [6]) (leaf 18792337 11 [5]))) (row 18874313 16 [2,6,10,16] (row 18872037 20 [1,12] (leaf 18854531 6 []) (leaf 18874111 22 [5])) (row 18986881 14 [3] (leaf 18874367 20 [2,10]) .nil))))
private def rowTree41 : Cache := row 16121761 8 [] rowTree82 rowTree83
private def rowTree20 : Cache := row 12050431 30 [1] rowTree40 rowTree41
private def rowTree84 : Cache := (row 21813247 5 [1,5] (row 20938681 7 [] (row 20387691 6 [1] (row 19396213 15 [] (leaf 19396177 15 [5]) (leaf 19398619 17 [13])) (row 20565423 9 [3] (leaf 20562327 6 [1]) (leaf 20833793 10 []))) (row 21359223 12 [2,8] (row 21141171 9 [] (leaf 20938751 13 []) (leaf 21352129 14 [1])) (row 21517757 13 [4,10] (leaf 21444571 4 []) (leaf 21528503 21 [])))) (row 24096451 14 [13] (row 23928823 17 [] (row 23925911 8 [] (leaf 21820787 13 []) (leaf 23928577 25 [1,13])) (row 24029127 11 [6] (leaf 24017453 8 []) (leaf 24030099 6 [3]))) (row 24117179 18 [] (row 24100861 22 [17] (leaf 24097921 21 []) (leaf 24114281 14 [])) (row 24219477 5 [] (leaf 24210423 5 []) (leaf 24219603 10 [])))))
private def rowTree85 : Cache := (row 30522969 11 [11] (row 26900177 7 [] (row 26283007 8 [] (row 26258821 13 [5,13] (leaf 26257513 6 []) (leaf 26270207 6 [])) (row 26622223 10 [] (leaf 26622151 13 [7]) (leaf 26736823 18 [11]))) (row 27131903 9 [] (row 27108329 12 [4] (leaf 26919927 19 [14]) (leaf 27131697 6 [1,4])) (row 27290903 16 [2,12] (leaf 27273811 12 [3]) (leaf 27503699 13 [8])))) (row 31114469 10 [8] (row 30926303 17 [] (row 30703781 9 [] (leaf 30522977 8 [4]) (leaf 30703873 7 [])) (row 30947121 6 [1] (leaf 30946963 7 [7]) (leaf 30947247 8 [1]))) (row 32251903 12 [] (row 32247967 7 [] (leaf 31349951 7 []) (leaf 32251777 13 [13])) (row 32505727 19 [] (leaf 32501857 14 [1]) .nil))))
private def rowTree42 : Cache := row 26052399 3 [] rowTree84 rowTree85
private def rowTree86 : Cache := (row 36555263 12 [4] (row 36060971 12 [] (row 33548287 28 [] (row 33288097 19 [] (leaf 32505793 12 []) (leaf 33292033 14 [])) (row 35779453 11 [3] (leaf 33554167 28 [5]) (leaf 36051811 8 [3,5]))) (row 36530167 25 [21] (row 36275137 9 [1,5,9] (leaf 36061153 10 []) (leaf 36529663 8 [])) (row 36555227 10 [] (leaf 36554653 22 []) (leaf 36555247 13 [])))) (row 37421311 11 [5] (row 37062967 16 [] (row 36560893 11 [7] (leaf 36560767 12 [5]) (leaf 36568809 16 [15])) (row 37224163 17 [3,15] (leaf 37219691 15 [6]) (leaf 37224377 16 [16]))) (row 37744073 17 [14] (row 37743907 18 [9] (leaf 37453697 19 [2]) (leaf 37743983 17 [8,14])) (row 37748663 13 [] (leaf 37748439 19 [16]) .nil))))
private def rowTree87 : Cache := (row 41873407 13 [] (row 41096439 8 [3] (row 38792539 18 [1,9,15] (row 38273023 18 [] (leaf 38272951 20 [5,7,15]) (leaf 38489509 14 [])) (row 40568193 9 [4] (leaf 38797201 16 [3,7]) (leaf 41095303 12 []))) (row 41695673 8 [2] (row 41124653 7 [] (leaf 41123987 9 []) (leaf 41695191 14 [1,2])) (row 41697809 7 [] (leaf 41695839 5 []) (leaf 41872321 12 [1])))) (row 42704257 14 [1,13] (row 42461973 9 [2] (row 42135543 8 [7] (leaf 42133239 14 [11,13]) (leaf 42282511 7 [])) (row 42697411 11 [] (leaf 42466751 16 []) (leaf 42704131 17 []))) (row 43040731 15 [1,9] (row 42718437 10 [10] (leaf 42718303 15 []) (leaf 43005829 20 [1,3])) (row 43051823 5 [] (leaf 43049267 5 []) .nil))))
private def rowTree43 : Cache := row 38268133 9 [] rowTree86 rowTree87
private def rowTree21 : Cache := row 32505763 17 [] rowTree42 rowTree43
private def rowTree10 : Cache := row 19134103 19 [7] rowTree20 rowTree21
private def rowTree88 : Cache := (row 52101877 3 [] (row 47857153 12 [] (row 46315249 11 [] (row 43609051 4 [] (leaf 43299071 6 [6]) (leaf 43646643 9 [4,6,7,8])) (row 46696891 9 [9] (leaf 46680041 13 [6]) (leaf 47848901 7 []))) (row 48228539 16 [] (row 48058119 6 [] (leaf 48042243 8 [6]) (leaf 48228331 19 [11])) (row 48420837 12 [4,8,10] (leaf 48420793 15 [11]) (leaf 48438639 7 [])))) (row 54216703 7 [] (row 53803287 8 [1] (row 53055901 10 [] (leaf 52515063 13 [2,10,11]) (leaf 53572297 5 [])) (row 53839237 4 [] (leaf 53836927 14 []) (leaf 53839871 9 [2]))) (row 54584681 5 [] (row 54263071 14 [7] (leaf 54256977 8 []) (leaf 54263227 16 [])) (row 55016887 16 [] (leaf 54587521 9 [7]) (leaf 55296361 8 [])))))
private def rowTree89 : Cache := (row 65003683 10 [3] (row 61894541 7 [] (row 61888031 11 [] (row 61410253 12 [] (leaf 61046199 5 []) (leaf 61410977 9 [4,6])) (row 61894219 5 [] (leaf 61893999 8 [3,4]) (leaf 61894493 9 []))) (row 64502791 15 [15] (row 62210061 5 [] (leaf 61894583 8 []) (leaf 62486703 9 [6])) (row 64946143 21 [15] (leaf 64503427 16 [1,13]) (leaf 64979203 13 [])))) (row 72493433 13 [8,12] (row 66576067 17 [5] (row 65011447 16 [5,9] (leaf 65003713 15 [7]) (leaf 66572383 17 [])) (row 67108351 22 [3,15] (leaf 66584449 18 []) (leaf 72488551 4 []))) (row 72565641 6 [] (row 72546337 12 [] (leaf 72538209 11 [1,4,7]) (leaf 72550147 13 [])) (row 73108403 6 [] (leaf 73063457 18 [2,8,14]) .nil))))
private def rowTree44 : Cache := row 61046127 16 [4,16] rowTree88 rowTree89
private def rowTree90 : Cache := (row 75487967 12 [] (row 74439737 12 [2,10] (row 73546843 12 [] (row 73137879 16 [9] (leaf 73137609 11 []) (leaf 73500487 7 [])) (row 74125879 11 [3,7] (leaf 73858247 12 []) (leaf 74125927 15 [5]))) (row 74903551 14 [] (row 74582401 9 [3,5] (leaf 74448683 17 [4,8]) (leaf 74898377 6 [2])) (row 75483647 16 [10] (leaf 74907631 16 [5,11]) (leaf 75487823 16 [12,16])))) (row 77585077 20 [] (row 75938761 12 [9] (row 75497327 15 [2] (leaf 75497251 17 []) (leaf 75497467 24 [])) (row 76545829 14 [3] (leaf 76536631 18 [9]) (leaf 77585041 13 [9]))) (row 83390381 10 [2] (row 82688049 6 [5] (leaf 81549621 7 []) (leaf 83390309 13 [4])) (row 83391457 10 [] (leaf 83390743 16 []) .nil))))
private def rowTree91 : Cache := (row 87282963 8 [] (row 85436919 16 [1,8] (row 84565683 8 [] (row 84269961 4 [2] (leaf 83754369 3 [3]) (leaf 84564869 8 [])) (row 85408513 9 [7] (leaf 85395391 11 [9]) (leaf 85436891 15 [2,14]))) (row 86113647 10 [5] (row 86011657 18 [] (leaf 85441409 18 []) (leaf 86081461 19 [9,11])) (row 86597487 5 [] (leaf 86114143 13 [7,11]) (leaf 86611841 6 [])))) (row 93814587 14 [1,5,9] (row 93359137 15 [] (row 93354073 14 [11] (leaf 92630371 10 [1,5]) (leaf 93355543 12 [])) (row 93389377 16 [] (leaf 93388081 5 [3]) (leaf 93404671 17 [1,3,13]))) (row 105022783 12 [] (row 96468233 11 [] (leaf 96006137 8 [2,8]) (leaf 103605193 6 [])) (row 105024987 4 [] (leaf 105024233 10 [2]) .nil))))
private def rowTree45 : Cache := row 83391669 6 [5] rowTree90 rowTree91
private def rowTree22 : Cache := row 73110447 10 [] rowTree44 rowTree45
private def rowTree92 : Cache := (row 108526779 7 [] (row 108432257 4 [4] (row 107678601 3 [3] (row 107606573 11 [] (leaf 106947583 22 []) (leaf 107673833 9 [4])) (row 107679721 9 [9] (leaf 107679617 11 [4]) (leaf 107679743 5 []))) (row 108513747 4 [] (row 108452417 24 [6] (leaf 108440649 7 [1]) (leaf 108453879 14 [3])) (row 108526463 14 [4,6] (leaf 108526111 14 [5]) (leaf 108526591 13 [5,11])))) (row 119793827 5 [4] (row 109169339 8 [] (row 109099657 9 [] (leaf 108527409 4 [3]) (leaf 109163611 11 [9])) (row 116573409 10 [5] (leaf 110591251 8 [7]) (leaf 119791613 6 [2,6]))) (row 122092263 8 [4] (row 122091903 4 [] (leaf 121008267 11 []) (leaf 122092111 10 [1])) (row 123657811 6 [] (leaf 122738769 9 [9]) (leaf 123787633 6 [3])))))
private def rowTree93 : Cache := (row 145133441 8 [2] (row 130022401 12 [5,7] (row 128958847 15 [5] (row 125398337 15 [] (leaf 125074693 7 []) (leaf 128958721 14 [1,5,13])) (row 129006853 23 [] (leaf 128967613 8 []) (leaf 129891361 22 [13,17]))) (row 144208313 11 [6] (row 133168771 16 [11] (leaf 133152769 17 [5,11]) (leaf 139157657 15 [])) (row 145076417 12 [4,6] (leaf 145076291 14 [6]) (leaf 145115127 9 [])))) (row 146993047 14 [1,9,13] (row 146257659 13 [7,12,13] (row 146120671 17 [11] (leaf 146102139 7 []) (leaf 146242813 10 [7])) (row 146274367 14 [5,13] (leaf 146274047 5 []) (leaf 146275749 3 []))) (row 148157473 12 [] (row 147707477 11 [] (leaf 147093559 5 []) (leaf 147734401 15 [5,13])) (row 148158463 14 [] (leaf 148158391 13 [11]) .nil))))
private def rowTree46 : Cache := row 123788461 8 [] rowTree92 rowTree93
private def rowTree94 : Cache := (row 151895047 12 [] (row 150339583 10 [] (row 149814153 13 [3,11] (row 149685121 12 [1,11] (leaf 148897663 15 []) (leaf 149788817 5 [])) (row 150338437 5 [] (leaf 149814787 16 []) (leaf 150338983 14 []))) (row 150994647 17 [2] (row 150975647 9 [2] (leaf 150862721 9 []) (leaf 150976367 11 [])) (row 151869331 11 [] (leaf 151868251 9 []) (leaf 151887871 15 [1])))) (row 163101753 2 [] (row 153976831 14 [] (row 153064063 14 [3,7,11] (leaf 153047683 6 []) (leaf 153073189 14 [5])) (row 155188027 16 [] (leaf 155170303 13 [7]) (leaf 162273127 9 [1,9]))) (row 165479857 5 [] (row 164523383 12 [6,12] (leaf 164495943 13 [2]) (leaf 165367179 14 [9])) (row 166200191 5 [] (leaf 165479947 10 []) .nil))))
private def rowTree95 : Cache := (row 172197071 10 [2,6] (row 169684831 14 [] (row 166783319 4 [] (row 166780763 12 [6,10] (leaf 166780349 13 []) (leaf 166782883 9 [])) (row 168359201 6 [] (leaf 167488929 9 [1,9]) (leaf 169130047 6 [1]))) (row 170855441 5 [] (row 169868817 7 [4] (leaf 169866999 12 []) (leaf 169869303 10 [])) (row 170874817 5 [] (leaf 170873837 9 [8]) (leaf 170881929 9 [7])))) (row 186809341 11 [7,11] (row 185260741 11 [] (row 174565917 7 [1] (leaf 172206927 6 [5]) (leaf 182991169 6 [])) (row 185322463 9 [] (leaf 185322433 12 [7]) (leaf 186697463 9 []))) (row 192805441 14 [3,5] (row 187628647 6 [] (leaf 186907913 14 [8,12]) (leaf 192169161 8 [])) (row 193756527 6 [] (leaf 193680829 12 [1,5,9]) .nil))))
private def rowTree47 : Cache := row 166678271 16 [] rowTree94 rowTree95
private def rowTree23 : Cache := row 148879403 14 [8,10] rowTree46 rowTree47
private def rowTree11 : Cache := row 105029153 22 [22] rowTree22 rowTree23
private def rowTree5 : Cache := row 43057151 22 [] rowTree10 rowTree11
private def rowTree2 : Cache := row 8125441 16 [] rowTree4 rowTree5
private def rowTree96 : Cache := (row 218338793 9 [4] (row 215966299 8 [7] (row 214279099 5 [] (row 211496891 15 [] (leaf 210060287 10 [4,10]) (leaf 212222641 10 [])) (row 215359407 13 [] (leaf 215357193 10 [10]) (leaf 215359483 7 [7]))) (row 217028529 11 [9] (row 216907749 13 [1,13] (leaf 216881297 8 []) (leaf 217027471 9 [])) (row 217054611 10 [3] (leaf 217052911 14 [1,7,11]) (leaf 217055231 16 [])))) (row 247314817 10 [1] (row 239599359 3 [1] (row 219918913 9 [] (leaf 218350519 8 [1]) (leaf 221191291 13 [])) (row 244184221 12 [] (leaf 243922153 12 []) (leaf 245618127 10 [4,5]))) (row 255311743 10 [7] (row 247576853 7 [2,4] (leaf 247575193 6 []) (leaf 248915809 5 [1])) (row 257950081 10 [] (leaf 257755009 7 []) (leaf 259752001 21 [15])))))
private def rowTree97 : Cache := (row 292551543 13 [8] (row 290157281 9 [2] (row 286235617 11 [] (row 260046847 17 [] (leaf 260045791 18 [5,9,11,17]) (leaf 266305411 13 [1])) (row 288487271 3 [] (leaf 286235623 10 [3]) (leaf 289958671 9 []))) (row 292256801 13 [2] (row 290263199 10 [] (leaf 290200969 5 [1]) (leaf 292253827 11 [1])) (row 292437503 16 [2,4,10,14] (leaf 292417231 9 [7]) (leaf 292475009 8 [4])))) (row 298325413 10 [7] (row 296746159 6 [] (row 292551867 13 [8,9,10] (leaf 292551551 8 [6]) (leaf 293986093 9 [7])) (row 297793241 12 [2] (leaf 297758947 13 [5]) (leaf 297793303 16 [3]))) (row 299593507 7 [] (row 299559347 7 [2] (leaf 298330111 7 []) (leaf 299592873 5 [2,4])) (row 300641317 10 [] (leaf 299628297 11 [8]) .nil))))
private def rowTree48 : Cache := row 259979263 16 [7] rowTree96 rowTree97
private def rowTree98 : Cache := (row 330733367 8 [] (row 306151423 11 [] (row 301989307 14 [] (row 301934583 13 [] (leaf 300677947 7 []) (leaf 301987503 18 [4,14])) (row 303775741 22 [3,7,11,17] (leaf 303720121 10 []) (leaf 303792127 12 []))) (row 324546223 7 [] (row 310339423 10 [] (leaf 306181783 25 []) (leaf 310377607 13 [])) (row 328991877 8 [5,8] (leaf 328771503 9 []) (leaf 328997223 10 [3])))) (row 339442561 11 [1] (row 335617439 4 [] (row 333337783 10 [] (leaf 330975391 9 [3]) (leaf 334977787 15 [5])) (row 338260093 9 [] (leaf 337083273 8 []) (leaf 339369983 5 [2]))) (row 341581567 8 [1] (row 339696657 9 [] (leaf 339695847 14 [10]) (leaf 339737471 11 [10])) (row 341636059 8 [] (leaf 341635969 9 [9]) .nil))))
private def rowTree99 : Cache := (row 373372133 10 [] (row 344413781 5 [] (row 341766071 15 [] (row 341763731 7 [] (leaf 341747383 8 []) (leaf 341765509 12 [])) (row 344284111 13 [3] (leaf 344046631 7 [3]) (leaf 344323517 9 [2,8]))) (row 344457207 10 [2,5] (row 344454911 10 [2,6,10] (leaf 344454751 9 [5]) (leaf 344456559 13 [5])) (row 349131833 10 [2,10] (leaf 346443173 11 [2,4]) (leaf 349174809 5 [3])))) (row 384340571 7 [2] (row 375257263 5 [] (row 373563361 7 [7] (leaf 373561921 9 [7]) (leaf 373719169 7 [])) (row 384337179 11 [] (leaf 382858391 8 [6]) (leaf 384338313 7 [4]))) (row 387361621 10 [7] (row 385875209 10 [] (leaf 385565281 16 [3,7,13]) (leaf 387052461 12 [3,11])) (row 411184217 8 [4] (leaf 387361657 13 [5]) .nil))))
private def rowTree49 : Cache := row 341729441 10 [] rowTree98 rowTree99
private def rowTree24 : Cache := row 300676837 11 [9] rowTree48 rowTree49
private def rowTree100 : Cache := (row 433815497 14 [2,10] (row 424448153 12 [4] (row 420120369 5 [] (row 416837241 5 [] (leaf 416815591 11 []) (leaf 420115621 6 [])) (row 422605013 5 [2] (leaf 420163201 6 []) (leaf 424447081 5 [1]))) (row 430713007 10 [] (row 425955511 5 [] (leaf 425954593 9 []) (leaf 427789183 10 [3])) (row 433733263 16 [7,15] (leaf 430714377 8 [1]) (leaf 433814081 13 [])))) (row 436698263 8 [] (row 434110441 7 [] (row 434104553 10 [] (leaf 434056851 7 [2,3,5]) (leaf 434105821 14 [13])) (row 436404439 11 [1,7] (leaf 434110463 12 [2,8,12]) (leaf 436654321 8 []))) (row 445865947 10 [9] (row 436701037 7 [1,5] (leaf 436700041 7 []) (leaf 445811557 12 [])) (row 488367631 14 [] (leaf 445865983 20 [15]) (leaf 488367639 7 [5])))))
private def rowTree101 : Cache := (row 520029463 7 [] (row 495152503 6 [3] (row 494628163 13 [7,11] (row 490768259 8 [] (leaf 488369043 12 []) (leaf 491287689 5 [])) (row 495151919 9 [] (leaf 494629633 16 [11]) (leaf 495151983 11 []))) (row 519568417 15 [] (row 516026527 11 [1] (leaf 499893539 8 []) (leaf 519503011 10 [7])) (row 519962623 8 [3] (leaf 519825433 9 [7]) (leaf 520022017 6 [5])))) (row 576976601 9 [] (row 536866807 15 [] (row 532610821 19 [5,13,17] (leaf 520092673 9 [3]) (leaf 532672417 13 [])) (row 576906311 4 [] (leaf 572462279 5 []) (leaf 576974471 7 []))) (row 584443241 11 [] (row 580401049 9 [] (leaf 579916417 7 [5]) (leaf 580525119 9 [1])) (row 584507653 8 [] (leaf 584482687 9 [5]) .nil))))
private def rowTree50 : Cache := row 488368511 4 [] rowTree100 rowTree101
private def rowTree102 : Cache := (row 601353637 7 [1] (row 590938111 14 [1,5,7] (row 585103023 5 [] (row 584876291 9 [] (leaf 584875007 9 []) (leaf 585097441 13 [])) (row 588366811 7 [] (leaf 588365473 8 []) (leaf 588374617 8 []))) (row 599185619 8 [] (row 599151447 4 [1] (leaf 593006959 15 []) (leaf 599184603 11 [4,8])) (row 599261183 12 [] (leaf 599260041 7 []) (leaf 601282603 5 [])))) (row 603906047 5 [2,4] (row 603454337 10 [2] (row 601355857 6 [] (leaf 601354783 16 [7]) (leaf 603319813 4 [])) (row 603902587 9 [1] (leaf 603897857 15 [8]) (leaf 603905023 17 []))) (row 607501897 7 [] (row 603975159 10 [] (leaf 603971551 16 []) (leaf 603978587 10 [])) (row 607551487 11 [] (leaf 607551103 11 [7]) .nil))))
private def rowTree103 : Cache := (row 683271811 9 [7] (row 664796359 12 [5] (row 620755771 11 [5,7] (row 615902629 9 [3] (leaf 612366631 15 []) (leaf 620677663 12 [3])) (row 657983771 10 [] (leaf 657571113 15 []) (leaf 661919899 8 []))) (row 678739967 11 [2] (row 667133343 8 [3,4] (leaf 667129277 4 []) (leaf 674131959 5 [])) (row 679477203 11 [] (leaf 679475259 4 [1]) (leaf 683163133 8 [])))) (row 698342107 13 [] (row 688831361 3 [] (row 688565597 11 [2,8] (leaf 683523017 9 [4]) (leaf 688829679 8 [4])) (row 688912461 8 [2,3] (leaf 688840703 11 []) (leaf 698258177 9 [4]))) (row 698351579 9 [] (row 698349247 16 [] (leaf 698346287 6 []) (leaf 698349581 6 [])) (row 741289729 9 [7] (leaf 741045889 8 [3,7]) .nil))))
private def rowTree51 : Cache := row 607576063 10 [3] rowTree102 rowTree103
private def rowTree25 : Cache := row 584515287 17 [2,4,6,12] rowTree50 rowTree51
private def rowTree12 : Cache := row 414421817 16 [] rowTree24 rowTree25
private def rowTree104 : Cache := (row 771129091 16 [7] (row 765202303 24 [3,11] (row 747237367 6 [] (row 747122371 11 [] (leaf 747035551 9 [9]) (leaf 747126691 11 [1])) (row 750512781 10 [2,5,9] (leaf 747631721 11 [2]) (leaf 750514517 8 []))) (row 768604009 8 [5] (row 765716759 8 [4] (leaf 765626231 7 [2]) (leaf 768558519 5 [])) (row 768676617 5 [] (leaf 768672199 10 [7]) (leaf 768972681 4 [])))) (row 840280801 10 [3] (row 771745841 13 [2] (row 771610601 13 [] (leaf 771226177 16 []) (leaf 771649537 8 [])) (row 840186657 9 [6] (leaf 774104913 6 []) (leaf 840232233 11 [2,7,11]))) (row 855476231 11 [] (row 840900539 6 [] (leaf 840282271 8 [1]) (leaf 848894161 6 [])) (row 855580601 11 [] (leaf 855578623 11 []) (leaf 857105443 6 [])))))
private def rowTree105 : Cache := (row 891623077 7 [] (row 868211711 10 [] (row 863930659 7 [5] (row 861435031 7 [] (leaf 861429697 10 []) (leaf 863863873 7 [])) (row 868106753 7 [] (leaf 867631031 12 []) (leaf 868113679 10 [7]))) (row 879681463 24 [7,19] (row 873393097 5 [] (leaf 868214097 6 [6]) (leaf 879574153 7 [7])) (row 880273663 5 [3] (leaf 880185343 13 [3]) (leaf 880279529 10 [])))) (row 990303911 5 [] (row 976738167 5 [1,2] (row 976734999 11 [1] (leaf 891731857 9 [1]) (leaf 976735273 11 [])) (row 989262451 13 [] (leaf 989134067 9 [8]) (leaf 989640257 14 []))) (row 1032052927 7 [1] (row 1031724523 7 [3] (leaf 1031669641 14 [1,3,7]) (leaf 1031931007 2 [])) (row 1032056737 13 [1] (leaf 1032053023 5 []) .nil))))
private def rowTree52 : Cache := row 861428681 8 [] rowTree104 rowTree105
private def rowTree106 : Cache := (row 1177037119 6 [] (row 1153949053 7 [3] (row 1073602561 13 [1] (row 1039786243 6 [] (leaf 1039135843 15 []) (leaf 1040179177 4 [])) (row 1104555449 8 [8] (leaf 1073733343 18 [15]) (leaf 1153948871 7 []))) (row 1169022249 6 [] (row 1161050237 8 [] (leaf 1160902591 5 []) (leaf 1168936453 12 [])) (row 1169750011 9 [1,5] (leaf 1169027203 8 []) (leaf 1176749107 6 [])))) (row 1191179993 13 [10] (row 1185050683 8 [7] (row 1181867207 8 [6] (leaf 1181723761 6 []) (leaf 1181876221 11 [11])) (row 1191172963 16 [] (leaf 1191032383 14 []) (leaf 1191178927 9 []))) (row 1198369079 8 [] (row 1193320411 5 [] (leaf 1193315749 3 [1,3]) (leaf 1197481951 8 [])) (row 1198513223 8 [] (leaf 1198374921 4 []) .nil))))
private def rowTree107 : Cache := (row 1298075617 8 [5] (row 1224579073 10 [3] (row 1207721987 7 [] (row 1202711899 9 [9] (leaf 1202568709 9 [7]) (leaf 1202713231 11 [1,9,11])) (row 1207956031 13 [] (leaf 1207805173 14 [11]) (leaf 1215159241 14 [9]))) (row 1231659589 9 [7] (row 1224734359 15 [] (leaf 1224596353 11 []) (leaf 1224734431 11 [])) (row 1231805221 5 [1] (leaf 1231764607 7 []) (leaf 1241504179 8 [])))) (row 1342469629 7 [] (row 1334244871 15 [] (row 1323828061 9 [] (leaf 1322936441 5 [2]) (leaf 1329592591 8 [])) (row 1340061881 15 [14] (leaf 1334244943 7 []) (leaf 1340080057 6 [1]))) (row 1366972307 9 [2] (row 1348245649 9 [] (leaf 1346874497 10 [4]) (leaf 1348333083 9 [])) (row 1367054797 9 [5,9] (leaf 1366990839 9 [9]) .nil))))
private def rowTree53 : Cache := row 1198518939 12 [3] rowTree106 rowTree107
private def rowTree26 : Cache := row 1039010977 11 [] rowTree52 rowTree53
private def rowTree108 : Cache := (row 1493761289 8 [] (row 1377824849 8 [] (row 1377301949 4 [4] (row 1377294031 12 [] (leaf 1377131123 7 [2]) (leaf 1377296383 14 [])) (row 1377810103 9 [3] (leaf 1377658701 11 [11]) (leaf 1377819647 8 [2]))) (row 1396524559 13 [] (row 1377828827 19 [2,6,14] (leaf 1377828791 9 [6]) (leaf 1385772691 10 [3])) (row 1462058659 7 [] (leaf 1396686847 15 []) (leaf 1493687233 7 [7])))) (row 1537344271 5 [1,5] (row 1530218047 11 [] (row 1494253381 7 [] (leaf 1493762047 9 [1]) (leaf 1495263281 9 [])) (row 1531428991 9 [1] (leaf 1530404737 13 [1,5,13]) (leaf 1531442327 7 [4]))) (row 1543204867 7 [] (row 1542443527 15 [] (leaf 1542265537 13 []) (leaf 1542450883 12 [])) (row 1543492073 7 [6] (leaf 1543221247 9 [1]) (leaf 1549275877 6 [])))))
private def rowTree109 : Cache := (row 1759148233 15 [] (row 1722875513 9 [] (row 1711159873 10 [3] (row 1680564541 8 [] (leaf 1680459511 9 []) (leaf 1682171217 7 [1,2])) (row 1722763409 8 [] (leaf 1711161131 11 []) (leaf 1722873871 7 [3,7]))) (row 1736436887 6 [2,6] (row 1736227403 5 [2] (leaf 1735248969 5 [4]) (leaf 1736423407 8 [])) (row 1746691987 5 [] (leaf 1745431231 7 [1]) (leaf 1746786121 8 [5])))) (row 1965154671 5 [] (row 1783463713 12 [] (row 1760559103 5 [] (leaf 1759362853 15 [15]) (leaf 1777393663 11 [])) (row 1953476199 4 [4] (leaf 1911685093 4 []) (leaf 1963068337 5 []))) (row 2061663517 4 [] (row 1980625289 6 [] (leaf 1978268111 9 []) (leaf 2006623357 7 [])) (row 2063858077 9 [5] (leaf 2063339281 10 [5]) .nil))))
private def rowTree54 : Cache := row 1680371843 7 [] rowTree108 rowTree109
private def rowTree110 : Cache := (row 2307906617 9 [] (row 2080358881 6 [] (row 2078020963 14 [] (row 2064113347 11 [] (leaf 2064105853 6 []) (leaf 2064113473 8 [])) (row 2079833983 7 [] (leaf 2079453283 6 []) (leaf 2080112641 3 [3]))) (row 2147074051 5 [1] (row 2130434143 10 [] (leaf 2080366303 9 [7]) (leaf 2130702241 13 [])) (row 2147477503 17 [15] (leaf 2147205121 12 [7]) (leaf 2147483647 22 [])))) (row 2353650163 6 [] (row 2339500021 11 [3] (row 2321220529 8 [] (leaf 2307909173 5 []) (leaf 2338061147 11 [10])) (row 2340412119 10 [] (leaf 2339528963 9 []) (leaf 2351887777 9 []))) (row 2372664193 11 [] (row 2363734343 5 [] (leaf 2363454887 6 [4]) (leaf 2370535423 7 [])) (row 2382346423 10 [] (leaf 2382345857 11 [4]) .nil))))
private def rowTree111 : Cache := (row 2449008643 8 [] (row 2405137381 10 [1,7] (row 2397012097 12 [] (row 2396895377 9 [] (leaf 2396748699 9 []) (leaf 2396913151 10 [])) (row 2397044191 11 [1,7] (leaf 2397037751 6 []) (leaf 2397044609 11 [4]))) (row 2430187411 7 [] (row 2405426461 10 [] (leaf 2405137387 8 []) (leaf 2415616001 10 [10])) (row 2430205951 10 [1] (leaf 2430205927 11 []) (leaf 2430318409 8 [])))) (row 2666702191 8 [7] (row 2463319051 6 [] (row 2449454191 9 [1] (leaf 2449165183 14 []) (leaf 2463314479 4 [])) (row 2483008987 9 [] (leaf 2463624613 5 []) (leaf 2666685011 6 []))) (row 2714959867 11 [] (row 2668525291 7 [7] (leaf 2668489669 9 []) (leaf 2680123903 8 [])) (row 2733639767 4 [] (leaf 2732755139 6 []) .nil))))
private def rowTree55 : Cache := row 2386626799 4 [] rowTree110 rowTree111
private def rowTree27 : Cache := row 2064105727 10 [] rowTree54 rowTree55
private def rowTree13 : Cache := row 1377128567 4 [] rowTree26 rowTree27
private def rowTree6 : Cache := row 741691711 6 [] rowTree12 rowTree13
private def rowTree112 : Cache := (row 3062881733 9 [] (row 2987501303 6 [] (row 2734129143 4 [2] (row 2733981669 10 [1,3] (leaf 2733961361 6 [6]) (leaf 2734119881 13 [10])) (row 2793406279 9 [1,9] (leaf 2754601271 9 []) (leaf 2964183073 17 [3,7]))) (row 3060249277 7 [] (row 2988506623 9 [] (leaf 2987524093 11 []) (leaf 3002066783 5 [])) (row 3060809347 10 [] (leaf 3060435967 13 [13]) (leaf 3060809473 11 [7])))) (row 3360798113 8 [8] (row 3086984191 13 [] (row 3084529603 8 [] (leaf 3084522247 10 []) (leaf 3086983363 7 [7])) (row 3315375073 6 [] (leaf 3096419687 6 []) (leaf 3360775433 5 [4]))) (row 3395576521 4 [] (row 3364342433 4 [] (leaf 3362024927 6 []) (leaf 3380840081 10 [6])) (row 3407635753 9 [] (leaf 3407621879 5 []) (leaf 3428425783 6 [])))))
private def rowTree113 : Cache := (row 4128227329 8 [] (row 3927586181 7 [2] (row 3520668163 5 [] (row 3472418821 4 [3] (leaf 3455406949 9 []) (leaf 3493421033 6 [])) (row 3902751113 8 [6] (leaf 3554136427 9 []) (leaf 3906952389 7 []))) (row 3958141793 6 [] (row 3957059137 5 [] (leaf 3927640481 10 []) (leaf 3957060571 14 [])) (row 3961215571 8 [1] (leaf 3960834047 4 []) (leaf 4012739429 9 [])))) (row 4261379209 10 [1] (row 4159168771 8 [3,7] (row 4128235711 5 [] (leaf 4128231901 6 []) (leaf 4156522561 13 [3])) (row 4260632449 6 [] (leaf 4160716831 9 []) (leaf 4260888607 11 []))) (row 4615263623 8 [] (row 4294434817 8 [] (leaf 4261412863 19 []) (leaf 4451653467 5 [])) (row 4615827553 5 [] (leaf 4615812737 8 []) .nil))))
private def rowTree56 : Cache := row 3442012927 7 [1] rowTree112 rowTree113
private def rowTree114 : Cache := (row 4793223857 5 [] (row 4726639193 10 [] (row 4675535027 5 [] (row 4642440931 4 [] (leaf 4639337761 4 []) (leaf 4644238743 8 [6,8])) (row 4680779743 9 [7] (leaf 4676115753 12 []) (leaf 4703774563 5 []))) (row 4741068439 6 [3] (row 4727468701 4 [] (leaf 4726900757 8 [2,4,8]) (leaf 4727495879 9 [])) (row 4773253561 11 [] (leaf 4764692921 13 []) (leaf 4773281761 5 [])))) (row 4830937091 6 [2] (row 4794080201 3 [2] (row 4793497389 7 [] (leaf 4793497271 10 []) (leaf 4793827327 8 [1])) (row 4810274761 7 [] (leaf 4794088381 8 []) (leaf 4826581519 13 []))) (row 4860411901 13 [] (row 4831801263 9 [6] (leaf 4831800047 7 [2]) (leaf 4859800051 5 [5])) (row 4860664777 6 [] (leaf 4860608503 8 []) .nil))))
private def rowTree115 : Cache := (row 5461740283 6 [3] (row 4927244527 6 [] (row 4898909623 7 [] (row 4898413441 9 [] (leaf 4898342047 10 []) (leaf 4898908381 7 [5])) (row 4925852023 11 [] (leaf 4898937727 7 []) (leaf 4926652453 7 []))) (row 5259989169 8 [4] (row 4966041727 8 [] (leaf 4965421303 6 []) (leaf 5192271923 4 [])) (row 5337011233 6 [] (leaf 5260568877 4 []) (leaf 5429919743 7 [])))) (row 5510634497 10 [2] (row 5468257063 8 [] (row 5467959223 8 [] (leaf 5466172837 6 []) (leaf 5467963337 7 [2])) (row 5508540467 13 [4,8] (leaf 5468258177 7 [2]) (leaf 5509213531 9 []))) (row 5586747391 10 [] (row 5511304871 6 [] (leaf 5510725631 7 []) (leaf 5511315091 7 [])) (row 5977899007 12 [5] (leaf 5586812557 14 []) .nil))))
private def rowTree57 : Cache := row 4860673921 9 [9] rowTree114 rowTree115
private def rowTree28 : Cache := row 4639331209 6 [] rowTree56 rowTree57
private def rowTree116 : Cache := (row 6940954687 11 [] (row 6724140219 8 [3] (row 6631762363 6 [] (row 6169772641 8 [3] (leaf 6125778943 11 []) (leaf 6169774111 10 [5])) (row 6721856873 9 [8] (leaf 6721838021 7 []) (leaf 6722597977 6 []))) (row 6856930021 5 [] (row 6814954639 5 [1] (leaf 6814847329 6 []) (leaf 6856837843 6 [])) (row 6891429829 5 [] (leaf 6886820417 4 []) (leaf 6940173587 4 [])))) (row 7700121607 17 [] (row 7040930563 5 [] (row 6945692671 11 [] (leaf 6945673087 8 []) (leaf 6945712569 6 [5])) (row 7041482743 6 [] (leaf 7041482729 7 []) (leaf 7133801317 8 []))) (row 7922431799 8 [] (row 7917133167 6 [] (leaf 7859779937 4 []) (leaf 7921668087 9 [])) (row 8255471551 6 [1] (leaf 8255415229 4 []) (leaf 8256453769 9 [])))))
private def rowTree117 : Cache := (row 9288510633 9 [8] (row 8522760703 10 [] (row 8320475263 7 [] (row 8318158873 7 [] (leaf 8317330051 7 []) (leaf 8318329609 6 [])) (row 8321465311 10 [1,3] (leaf 8321304577 7 []) (leaf 8522760577 9 []))) (row 8902206603 6 [2] (row 8588861443 7 [] (leaf 8588345347 6 []) (leaf 8588877823 10 [])) (row 9231592393 9 [] (leaf 9159486563 17 [8,10]) (leaf 9279298879 3 [])))) (row 9586953521 7 [] (row 9454982741 6 [] (row 9407554081 7 [] (leaf 9352222587 10 [1,5]) (leaf 9413992729 8 [])) (row 9528287233 6 [] (leaf 9528286303 7 []) (leaf 9586429427 6 []))) (row 9620522113 5 [] (row 9588160529 8 [4] (leaf 9587636369 5 []) (leaf 9588178309 5 [])) (row 9621705817 6 [] (leaf 9621694267 8 [5]) .nil))))
private def rowTree58 : Cache := row 8317329793 5 [] rowTree116 rowTree117
private def rowTree118 : Cache := (row 10720556667 10 [4,10] (row 9796817539 12 [5] (row 9663471617 10 [6] (row 9662459647 8 [] (leaf 9662441471 6 [2,6]) (leaf 9662459903 5 [4])) (row 9720805267 4 [] (leaf 9663600087 9 []) (leaf 9721320283 5 []))) (row 10590578441 6 [] (row 10385480057 5 [2] (leaf 9853304779 9 [1]) (leaf 10520428077 7 [])) (row 10666808983 5 [] (leaf 10590624361 7 []) (leaf 10719291447 11 [5,6])))) (row 11173474303 12 [7] (row 10936479451 6 [] (row 10932345547 8 [] (leaf 10923480439 5 []) (leaf 10932355001 7 [])) (row 11017091513 4 [2] (leaf 11017081039 4 [3]) (leaf 11018352211 6 []))) (row 11947859113 8 [] (row 11860450879 9 [3,5] (leaf 11855967271 4 []) (leaf 11914452549 6 [])) (row 11949496393 8 [] (leaf 11948569253 6 []) .nil))))
private def rowTree119 : Cache := (row 13880322167 5 [4] (row 13443675097 7 [] (row 12395573023 8 [] (row 12346452991 6 [5] (leaf 12008203839 7 [7]) (leaf 12347805697 7 [])) (row 13263463211 5 [2] (leaf 12395667447 8 [6]) (leaf 13337893441 5 []))) (row 13689186311 4 [] (row 13582341697 5 [] (leaf 13443714737 7 [2]) (leaf 13582343041 6 [])) (row 13773456959 7 [] (leaf 13689278983 13 []) (leaf 13773642633 6 [4,6])))) (row 15925588799 8 [] (row 14265915397 6 [1] (row 13891297793 16 [] (leaf 13882057947 4 [1]) (leaf 13891346431 13 [])) (row 15704581661 7 [2] (leaf 15611019241 7 []) (leaf 15843336169 6 []))) (row 16642867327 11 [] (row 16624183297 6 [] (leaf 16512844927 5 []) (leaf 16626188353 15 [3,7])) (row 16642930621 11 [] (leaf 16642871017 5 []) .nil))))
private def rowTree59 : Cache := row 11953980001 4 [] rowTree118 rowTree119
private def rowTree29 : Cache := row 9621733339 12 [7] rowTree58 rowTree59
private def rowTree14 : Cache := row 6121618423 15 [] rowTree28 rowTree29
private def rowTree120 : Cache := (row 18910003201 8 [] (row 18702188667 10 [10] (row 18463326137 3 [] (row 18382445567 8 [2] (leaf 17176674313 4 []) (leaf 18463251161 8 [])) (row 18574722693 6 [3] (leaf 18557325217 10 []) (leaf 18577021257 5 []))) (row 18723045377 5 [] (row 18704497697 7 [] (leaf 18704244001 5 [1]) (leaf 18715936793 6 [])) (row 18907684181 6 [] (leaf 18723118081 5 []) (leaf 18909744241 5 [])))) (row 19327297527 10 [2,6,8] (row 19175254451 7 [] (row 19172950289 6 [] (leaf 18910019551 10 [3]) (leaf 19173907287 7 [])) (row 19324657697 10 [] (leaf 19307023363 4 []) (leaf 19324915711 6 [1]))) (row 19440295003 4 [] (row 19327352823 10 [] (leaf 19327351807 13 []) (leaf 19439255827 13 [])) (row 19595507713 3 [] (leaf 19441591993 5 []) (leaf 19708879429 5 [1])))))
private def rowTree121 : Cache := (row 23907958531 8 [] (row 21871853343 5 [] (row 21347937719 6 [] (row 19864184671 16 [9] (leaf 19864071859 4 []) (leaf 21181197263 5 [4])) (row 21742903297 4 [] (leaf 21648605317 7 []) (leaf 21864710107 7 [1]))) (row 22346947387 7 [] (row 22344176417 4 [4] (leaf 22036574017 5 []) (leaf 22344220709 10 [])) (row 23737304951 6 [2] (leaf 23721271393 8 []) (leaf 23907870271 4 [1])))) (row 27547284123 5 [] (row 24695866889 7 [] (row 24486477823 9 [] (leaf 24486291007 5 []) (leaf 24679236193 10 [])) (row 26885948017 7 [1] (leaf 26677647657 9 [4]) (leaf 27375134951 10 [2]))) (row 27764193857 5 [] (row 27763817281 6 [5] (leaf 27547285257 7 []) (leaf 27764114423 5 [])) (row 28312485211 7 [] (leaf 27779310113 15 [10]) .nil))))
private def rowTree60 : Cache := row 19861779967 6 [1] rowTree120 rowTree121
private def rowTree122 : Cache := (row 37405961893 10 [] (row 33285611521 5 [5] (row 33025949569 7 [] (row 31656484793 8 [2] (leaf 30978113431 5 []) (leaf 33025815457 5 [])) (row 33273151843 4 [] (leaf 33252179497 5 []) (leaf 33281218627 8 []))) (row 34355273761 7 [] (row 33285865471 10 [] (leaf 33285860863 9 [3]) (leaf 34355150881 14 [])) (row 37139562881 9 [] (leaf 36637764721 4 []) (leaf 37404376343 4 [])))) (row 38352715767 6 [1] (row 37815016081 5 [1] (row 37432000351 15 [5,11] (leaf 37408703049 9 [5,9]) (leaf 37630201747 3 [])) (row 38117543297 8 [2] (leaf 37928565793 6 []) (leaf 38352412881 3 [1]))) (row 38878493113 6 [] (row 38654107649 9 [4] (leaf 38649241667 5 []) (leaf 38654279681 9 [2])) (row 39191276911 7 [] (leaf 38880589933 4 []) .nil))))
private def rowTree123 : Cache := (row 49392123881 7 [] (row 44073708031 8 [7] (row 43729420177 5 [] (row 42881980121 5 [] (leaf 42876747847 8 [1]) (leaf 43439233671 7 [])) (row 44068114073 6 [2] (leaf 43743707109 9 [9]) (leaf 44073016963 5 []))) (row 47474609879 4 [] (row 44090079233 3 [] (leaf 44089923223 10 [7]) (leaf 44332668207 7 [])) (row 49358179657 7 [] (leaf 47815924417 9 []) (leaf 49391982569 6 [])))) (row 56299616833 6 [] (row 54757058567 5 [2] (row 53801091063 8 [] (leaf 53771894563 4 []) (leaf 54329363513 5 [])) (row 55521531383 6 [4,6] (leaf 55094388287 6 []) (leaf 55558758473 4 []))) (row 62444076941 6 [] (row 57063824869 4 [] (leaf 56624979841 4 []) (leaf 57070410499 9 [])) (row 62817776701 6 [] (leaf 62511234039 8 [3]) .nil))))
private def rowTree61 : Cache := row 39728133691 8 [] rowTree122 rowTree123
private def rowTree30 : Cache := row 28535368549 6 [] rowTree60 rowTree61
private def rowTree124 : Cache := (row 73852078081 6 [] (row 66571722487 9 [9] (row 66538630153 5 [3] (row 66043458433 5 [] (leaf 63337069121 5 []) (leaf 66504375841 5 [])) (row 66563350561 7 [] (leaf 66562754689 10 [5]) (leaf 66571091971 8 [7]))) (row 68706353251 3 [] (row 66571993057 6 [] (leaf 66571802593 6 [3]) (leaf 68182084489 8 [])) (row 68718821377 7 [] (leaf 68710170691 9 []) (leaf 68718952447 10 [])))) (row 76225781831 7 [] (row 75630032161 7 [1] (row 74817989797 12 [] (leaf 73852739113 5 []) (leaf 75311883793 8 [])) (row 75640078207 9 [] (leaf 75639554047 7 []) (leaf 75925244833 9 []))) (row 77299900407 4 [] (row 76705415167 9 [1] (leaf 76704386977 8 []) (leaf 77298851969 7 [])) (row 77309190107 12 [] (leaf 77308141571 6 [6]) (leaf 77765978611 5 [1])))))
private def rowTree125 : Cache := (row 98705080321 4 [1] (row 85753495693 14 [3] (row 79446589477 7 [1] (row 78822934903 7 [] (leaf 78382534039 4 []) (leaf 78826063201 5 [5])) (row 79456894939 9 [3] (leaf 79456667611 9 []) (leaf 85391750803 3 []))) (row 97933394557 6 [] (row 88146817651 5 [] (leaf 87482769281 4 []) (leaf 88164900287 12 [12])) (row 98011721807 4 [4] (leaf 97945724479 7 [7]) (leaf 98012495849 6 [])))) (row 137420996737 3 [] (row 114127648267 5 [] (row 111056773957 4 [] (leaf 98716384321 8 []) (leaf 111783538561 6 [1,3])) (row 133143444991 9 [] (leaf 126625939171 11 []) (leaf 136364134561 6 []))) (row 137437872127 11 [] (row 137422045183 9 [3] (leaf 137421905953 13 []) (leaf 137437511683 4 [3])) (row 151280156407 9 [] (leaf 149727862783 10 []) .nil))))
private def rowTree62 : Cache := row 78382479361 8 [] rowTree124 rowTree125
private def rowTree126 : Cache := (row 223439091529 4 [1] (row 176270883913 3 [] (row 154597630211 5 [] (row 153410830333 10 [3] (leaf 152471338937 13 []) (leaf 154449830701 8 [5])) (row 156766306231 8 [1] (leaf 154618003457 4 []) (leaf 157672275931 8 []))) (row 195867723199 6 [1,5] (row 189769080763 13 [3,7] (leaf 176293638077 3 []) (leaf 191292768223 6 [])) (row 219028462273 4 [3] (leaf 197541998851 4 [1]) (leaf 220525050881 6 [])))) (row 274842517603 5 [] (row 272729642881 5 [] (row 256815323419 5 [] (leaf 225326803397 4 []) (leaf 266286891007 4 [])) (row 274842255427 8 [] (leaf 272730423169 6 []) (leaf 274842255487 10 []))) (row 309231018017 5 [] (row 306821656447 13 [5,9] (leaf 302560313273 7 []) (leaf 306821660671 8 [])) (row 313496582281 7 [] (leaf 313494331393 5 []) .nil))))
private def rowTree127 : Cache := (row 1568196418561 4 [] (row 549687132289 8 [1] (row 352585816969 4 [] (row 336653657037 4 [1] (leaf 315293600119 6 []) (leaf 347886968841 6 [2])) (row 532573779967 12 [5] (leaf 430175566913 5 []) (leaf 549686607871 14 [13]))) (row 1099376361463 8 [3] (row 894268308487 8 [1] (leaf 605111671441 6 []) (leaf 1065147564031 8 [])) (row 1231581867391 6 [1] (leaf 1204166437363 7 []) (leaf 1410357111641 10 [])))) (row 9895528497157 7 [] (row 3158948444737 9 [] (row 2199001759777 6 [] (leaf 1778096185889 9 []) (leaf 2199002152993 9 [])) (row 7884924451841 5 [2] (leaf 4397484213313 7 []) (leaf 8001448045061 7 []))) (row 32195064358403 5 [] (row 17025120468991 6 [] (leaf 12635768111107 3 []) (leaf 19788716572837 5 [])) (row 50542773280801 8 [] (leaf 40127122374583 8 []) .nil))))
private def rowTree63 : Cache := row 313532612461 9 [1] rowTree126 rowTree127
private def rowTree31 : Cache := row 152470902713 8 [2,8] rowTree62 rowTree63
private def rowTree15 : Cache := row 63312915301 4 [] rowTree30 rowTree31
private def rowTree7 : Cache := row 17043546271 6 [] rowTree14 rowTree15
private def rowTree3 : Cache := row 2733836543 4 [] rowTree6 rowTree7
private def rowTree1 : Cache := row 208404587 6 [6] rowTree2 rowTree3

def table : Cache := rowTree1

def cached (present : Bool) (s : Node) (lo hi d : Nat) : List Nat :=
  let ok := fun p => !(excluded present).contains p && validShape s.parts p
  let fallback := fun _ : Unit=>scan (lo-1) hi (fun p=>ok p && !excludesComposite p) 128 (2*d)
  if hi+1 < 2*d then [] else
  match lookup d table with
  | some (H,ps) => if hi≤H then ps.filter (fun p=>lo-1 < p && p ≤ hi && ok p) else fallback ()
  | none => fallback ()

def choicesRow (present : Bool) (s : Node) (lo hi : Nat) : List Nat :=
  let all := (Core243Event.products (hi+1) s.openPrimes).flatMap (fun d=>(List.range (s.parts.sum+1)).flatMap
    (fun j=>cached present s lo hi (3^j*d)))
  all.insertionSort (·≤·)

def validate : Cache → Bool
 | .nil => true
 | .node d hi ps l r =>
   (0 < d && ps==scan 0 hi (fun p => !excludesComposite p) 128 (2*d)) && validate l && validate r

theorem lookup_sound (d : Nat) (t : Cache) (yes : validate t=true) {hi ps} :
    lookup d t=some (hi,ps) → 0 < d ∧ ps=scan 0 hi (fun p=> !excludesComposite p) 128 (2*d) := by
  induction t with
  | nil => simp [lookup]
  | node v H qs l r il ir =>
    simp only [validate,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at yes
    unfold lookup
    split <;> rename_i h
    · exact il yes.1.2
    · split <;> rename_i h2
      · exact ir yes.2
      · have eq : v=d := by omega
        rintro e
        cases e
        simpa [←eq] using yes.1.1

theorem scan_filter {lo hi H : Nat} (le : hi  ≤  H) (ok : Nat → Bool) (k z : Nat)
    (pos : 2  ≤  z) :
    scan lo hi (fun p=>ok p && !excludesComposite p) k z =
     (scan 0 H (fun p=> !excludesComposite p) k z).filter (fun p=>lo < p && p  ≤  hi && ok p) := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    have pos' : 2 ≤ 2*z := by omega
    have posp : 0 < z-1 := by omega
    by_cases hz : z ≤ hi+1
    · have hzH : z ≤ H+1 := by omega
      have top : z-1 ≤ hi := by omega
      cases he : excludesComposite (z-1) <;> cases ho : ok (z-1) <;> by_cases hl : lo < z-1 <;>
        simp [scan,hz,hzH,posp,he,ho,hl,top,ih _ pos']
    · by_cases hzH : z ≤ H+1
      · have n : ¬z-1 ≤ hi := by omega
        have nz : ¬2*z ≤ hi+1 := by omega
        have stay : scan lo hi (fun p=>ok p && !excludesComposite p) k (2*z)=[] := by
          cases k <;> simp [scan,nz]
        cases he : excludesComposite (z-1) <;>
          simp [scan,hz,hzH,posp,he,n,←ih _ pos',stay]
      · simp [scan,hz,hzH]

theorem cached_eq (valid : validate table=true) (present : Bool) (s : Node) (lo hi d : Nat) :
    cached present s lo hi d=scan (lo-1) hi
      (fun p=>(!(excluded present).contains p && validShape s.parts p) && !excludesComposite p)
      128 (2*d) := by
  let ok := fun p => !(excluded present).contains p && validShape s.parts p
  by_cases outside : hi+1 < 2*d
  · unfold cached
    rw [if_pos outside]
    rw [scan,if_neg (by omega)]
  · unfold cached
    rw [if_neg outside]
    cases h : lookup d table with
    | none => rfl
    | some entry =>
      obtain ⟨H,ps⟩ := entry
      obtain ⟨pos,eq⟩ := lookup_sound d table valid h
      by_cases fit : hi ≤ H
      · simp only [fit,if_true,eq]
        exact (scan_filter (lo:=lo-1) fit ok 128 (2*d) (by omega)).symm
      · simp only [fit,if_false]

private theorem checked_row {d k : Nat} {es : List Nat} {l r : Cache}
    (ok : (0 < d && es.map (fun j => 2^j*d-1) ==
      scan 0 (2^(k+1)*d-2) (fun p => !excludesComposite p) 128 (2*d)) = true)
    (left : validate l = true) (right : validate r = true) : validate (row d k es l r) = true := by
  simp only [row, validate, ok, left, right, Bool.true_and]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid64 : validate rowTree64 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid65 : validate rowTree65 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid32 : validate rowTree32 = true :=
  checked_row (by decide +kernel) valid64 valid65
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid66 : validate rowTree66 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid67 : validate rowTree67 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid33 : validate rowTree33 = true :=
  checked_row (by decide +kernel) valid66 valid67
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid16 : validate rowTree16 = true :=
  checked_row (by decide +kernel) valid32 valid33
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid68 : validate rowTree68 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid69 : validate rowTree69 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid34 : validate rowTree34 = true :=
  checked_row (by decide +kernel) valid68 valid69
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid70 : validate rowTree70 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid71 : validate rowTree71 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid35 : validate rowTree35 = true :=
  checked_row (by decide +kernel) valid70 valid71
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid17 : validate rowTree17 = true :=
  checked_row (by decide +kernel) valid34 valid35
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid8 : validate rowTree8 = true :=
  checked_row (by decide +kernel) valid16 valid17
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid72 : validate rowTree72 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid73 : validate rowTree73 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid36 : validate rowTree36 = true :=
  checked_row (by decide +kernel) valid72 valid73
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid74 : validate rowTree74 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid75 : validate rowTree75 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid37 : validate rowTree37 = true :=
  checked_row (by decide +kernel) valid74 valid75
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid18 : validate rowTree18 = true :=
  checked_row (by decide +kernel) valid36 valid37
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid76 : validate rowTree76 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid77 : validate rowTree77 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid38 : validate rowTree38 = true :=
  checked_row (by decide +kernel) valid76 valid77
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid78 : validate rowTree78 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid79 : validate rowTree79 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid39 : validate rowTree39 = true :=
  checked_row (by decide +kernel) valid78 valid79
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid19 : validate rowTree19 = true :=
  checked_row (by decide +kernel) valid38 valid39
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid9 : validate rowTree9 = true :=
  checked_row (by decide +kernel) valid18 valid19
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid4 : validate rowTree4 = true :=
  checked_row (by decide +kernel) valid8 valid9
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid80 : validate rowTree80 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid81 : validate rowTree81 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid40 : validate rowTree40 = true :=
  checked_row (by decide +kernel) valid80 valid81
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid82 : validate rowTree82 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid83 : validate rowTree83 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid41 : validate rowTree41 = true :=
  checked_row (by decide +kernel) valid82 valid83
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid20 : validate rowTree20 = true :=
  checked_row (by decide +kernel) valid40 valid41
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid84 : validate rowTree84 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid85 : validate rowTree85 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid42 : validate rowTree42 = true :=
  checked_row (by decide +kernel) valid84 valid85
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid86 : validate rowTree86 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid87 : validate rowTree87 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid43 : validate rowTree43 = true :=
  checked_row (by decide +kernel) valid86 valid87
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid21 : validate rowTree21 = true :=
  checked_row (by decide +kernel) valid42 valid43
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid10 : validate rowTree10 = true :=
  checked_row (by decide +kernel) valid20 valid21
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid88 : validate rowTree88 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid89 : validate rowTree89 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid44 : validate rowTree44 = true :=
  checked_row (by decide +kernel) valid88 valid89
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid90 : validate rowTree90 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid91 : validate rowTree91 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid45 : validate rowTree45 = true :=
  checked_row (by decide +kernel) valid90 valid91
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid22 : validate rowTree22 = true :=
  checked_row (by decide +kernel) valid44 valid45
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid92 : validate rowTree92 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid93 : validate rowTree93 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid46 : validate rowTree46 = true :=
  checked_row (by decide +kernel) valid92 valid93
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid94 : validate rowTree94 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid95 : validate rowTree95 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid47 : validate rowTree47 = true :=
  checked_row (by decide +kernel) valid94 valid95
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid23 : validate rowTree23 = true :=
  checked_row (by decide +kernel) valid46 valid47
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid11 : validate rowTree11 = true :=
  checked_row (by decide +kernel) valid22 valid23
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid5 : validate rowTree5 = true :=
  checked_row (by decide +kernel) valid10 valid11
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid2 : validate rowTree2 = true :=
  checked_row (by decide +kernel) valid4 valid5
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid96 : validate rowTree96 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid97 : validate rowTree97 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid48 : validate rowTree48 = true :=
  checked_row (by decide +kernel) valid96 valid97
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid98 : validate rowTree98 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid99 : validate rowTree99 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid49 : validate rowTree49 = true :=
  checked_row (by decide +kernel) valid98 valid99
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid24 : validate rowTree24 = true :=
  checked_row (by decide +kernel) valid48 valid49
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid100 : validate rowTree100 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid101 : validate rowTree101 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid50 : validate rowTree50 = true :=
  checked_row (by decide +kernel) valid100 valid101
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid102 : validate rowTree102 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid103 : validate rowTree103 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid51 : validate rowTree51 = true :=
  checked_row (by decide +kernel) valid102 valid103
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid25 : validate rowTree25 = true :=
  checked_row (by decide +kernel) valid50 valid51
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid12 : validate rowTree12 = true :=
  checked_row (by decide +kernel) valid24 valid25
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid104 : validate rowTree104 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid105 : validate rowTree105 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid52 : validate rowTree52 = true :=
  checked_row (by decide +kernel) valid104 valid105
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid106 : validate rowTree106 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid107 : validate rowTree107 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid53 : validate rowTree53 = true :=
  checked_row (by decide +kernel) valid106 valid107
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid26 : validate rowTree26 = true :=
  checked_row (by decide +kernel) valid52 valid53
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid108 : validate rowTree108 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid109 : validate rowTree109 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid54 : validate rowTree54 = true :=
  checked_row (by decide +kernel) valid108 valid109
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid110 : validate rowTree110 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid111 : validate rowTree111 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid55 : validate rowTree55 = true :=
  checked_row (by decide +kernel) valid110 valid111
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid27 : validate rowTree27 = true :=
  checked_row (by decide +kernel) valid54 valid55
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid13 : validate rowTree13 = true :=
  checked_row (by decide +kernel) valid26 valid27
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid6 : validate rowTree6 = true :=
  checked_row (by decide +kernel) valid12 valid13
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid112 : validate rowTree112 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid113 : validate rowTree113 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid56 : validate rowTree56 = true :=
  checked_row (by decide +kernel) valid112 valid113
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid114 : validate rowTree114 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid115 : validate rowTree115 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid57 : validate rowTree57 = true :=
  checked_row (by decide +kernel) valid114 valid115
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid28 : validate rowTree28 = true :=
  checked_row (by decide +kernel) valid56 valid57
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid116 : validate rowTree116 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid117 : validate rowTree117 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid58 : validate rowTree58 = true :=
  checked_row (by decide +kernel) valid116 valid117
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid118 : validate rowTree118 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid119 : validate rowTree119 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid59 : validate rowTree59 = true :=
  checked_row (by decide +kernel) valid118 valid119
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid29 : validate rowTree29 = true :=
  checked_row (by decide +kernel) valid58 valid59
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid14 : validate rowTree14 = true :=
  checked_row (by decide +kernel) valid28 valid29
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid120 : validate rowTree120 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid121 : validate rowTree121 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid60 : validate rowTree60 = true :=
  checked_row (by decide +kernel) valid120 valid121
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid122 : validate rowTree122 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid123 : validate rowTree123 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid61 : validate rowTree61 = true :=
  checked_row (by decide +kernel) valid122 valid123
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid30 : validate rowTree30 = true :=
  checked_row (by decide +kernel) valid60 valid61
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid124 : validate rowTree124 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid125 : validate rowTree125 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid62 : validate rowTree62 = true :=
  checked_row (by decide +kernel) valid124 valid125
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid126 : validate rowTree126 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid127 : validate rowTree127 = true := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid63 : validate rowTree63 = true :=
  checked_row (by decide +kernel) valid126 valid127
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid31 : validate rowTree31 = true :=
  checked_row (by decide +kernel) valid62 valid63
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid15 : validate rowTree15 = true :=
  checked_row (by decide +kernel) valid30 valid31
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid7 : validate rowTree7 = true :=
  checked_row (by decide +kernel) valid14 valid15
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid3 : validate rowTree3 = true :=
  checked_row (by decide +kernel) valid6 valid7
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
private def valid1 : validate rowTree1 = true :=
  checked_row (by decide +kernel) valid2 valid3

theorem all_checked : validate table = true := valid1

namespace Fast
open Core243Event

def window (lo hi : Nat) (ps : List Nat) : List Nat :=
  ps.filter (fun p=>lo-1<p && p≤hi)

def rowShape (parts : List Nat) (d : Nat) : Bool :=
  match parts with
  | [] => d%3!=0
  | _::_ => validShape parts (2*d-1)

def row (present : Bool) (s : Node) (lo hi d : Nat) : List Nat :=
  if hi+1<2*d then [] else
  if d=0 then cached present s lo hi d else
  let shape := rowShape s.parts d
  if !shape then [] else
  let fixedOK := fun p=> !(excluded present).contains p
  let fallback := fun (_ : Unit) =>
    if 661<lo then scan (lo-1) hi (fun p=> !excludesComposite p) 128 (2*d)
    else scan (lo-1) hi (fun p=> fixedOK p && !excludesComposite p) 128 (2*d)
  match lookup d table with
  | some (H,ps) =>
    if hi≤H then
      if 661<lo then window lo hi ps
      else ps.filter (fun p=>lo-1<p && p≤hi && fixedOK p)
    else fallback ()
  | none => fallback ()

def walk (emitRow : Nat → List Nat) (H : Nat) : List Nat → Nat → List Nat
  | [],d => emitRow d
  | c::cs,d =>
    let left := walk emitRow H cs d
    let z := c*d
    if z≤H then left ++ walk emitRow H cs z else left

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

private theorem far_fixed (present : Bool) {p : Nat} (large : 661<p) :
    (excluded present).contains p = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have hm := List.contains_iff_mem.mp h
  have all : ((excluded present).all (fun r => decide (r≤661)))=true := by
    cases present <;> decide
  have hs := of_decide_eq_true (List.all_eq_true.mp all p hm)
  omega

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

private theorem filter_rows (present : Bool) (parts : List Nat) (lo hi H k z : Nat)
    (shape : validShape parts (z-1)=true) :
    let ps := scan 0 H (fun p=> !excludesComposite p) k z
    (if 661<lo then window lo hi ps else ps.filter (fun p=>lo-1<p && p≤hi && !(excluded present).contains p)) =
    ps.filter (fun p=>lo-1<p && p≤hi && ((!(excluded present).contains p) && validShape parts p)) := by
  dsimp only
  split
  · rename_i far
    unfold window
    apply List.filter_congr
    intro p hp
    rw [row_shape parts hp,shape]
    by_cases le : lo-1<p
    · rw [far_fixed present (by omega : 661<p)]
      simp
    · simp [le]
  · apply List.filter_congr
    intro p hp
    rw [row_shape parts hp,shape]
    simp

private theorem no_rows (present : Bool) (parts : List Nat) (lo hi H k z : Nat)
    (shape : validShape parts (z-1)=false) :
    (scan 0 H (fun p=> !excludesComposite p) k z).filter
      (fun p=>lo-1<p && p≤hi && ((!(excluded present).contains p) && validShape parts p))=[] := by
  apply List.filter_eq_nil_iff.mpr
  intro p hp
  simp [row_shape parts hp,shape]

private theorem fallback (present : Bool) (parts : List Nat) (lo hi d : Nat) (pos : 0<d)
    (shape : validShape parts (2*d-1)=true) :
    (if 661<lo then scan (lo-1) hi (fun p=> !excludesComposite p) 128 (2*d)
    else scan (lo-1) hi (fun p=> !(excluded present).contains p && !excludesComposite p) 128 (2*d)) =
    scan (lo-1) hi (fun p=> (!(excluded present).contains p && validShape parts p) && !excludesComposite p) 128 (2*d) := by
  rw [scan_filter (lo:=lo-1) (H:=hi) le_rfl (fun p=> !(excluded present).contains p && validShape parts p) 128 (2*d) (by omega)]
  rw [← filter_rows present parts lo hi hi 128 (2*d) shape]
  split
  · simpa only [window,Bool.and_true,Bool.true_and] using
      (scan_filter (lo:=lo-1) (H:=hi) le_rfl (fun _=>true) 128 (2*d) (by omega))
  · exact scan_filter (lo:=lo-1) (H:=hi) le_rfl (fun p=> !(excluded present).contains p) 128 (2*d) (by omega)

theorem row_eq (present : Bool) (s : Node) (lo hi d : Nat) :
    row present s lo hi d=cached present s lo hi d := by
  unfold row
  by_cases out : hi+1<2*d
  · simp only [out,if_true,cached]
  simp only [out,if_false]
  by_cases zd : d=0
  · simp [zd]
  rw [if_neg zd,shape_at d zd s.parts]
  cases hs : validShape s.parts (2*d-1) with
  | false =>
    simp only [Bool.not_false,if_true]
    rw [cached_eq all_checked,scan_filter (lo:=lo-1) (H:=hi) le_rfl _ 128 (2*d) (by omega)]
    exact (no_rows present s.parts lo hi hi 128 (2*d) hs).symm
  | true =>
    simp only [Bool.not_true,Bool.false_eq_true,if_false]
    cases h : lookup d table with
    | none => rw [cached_eq all_checked]; exact fallback present s.parts lo hi d (by omega) hs
    | some ent =>
      obtain ⟨H,ps⟩ := ent
      by_cases inside : hi≤H
      · have he := (lookup_sound d table all_checked h).2
        simp only [inside,if_true,cached,out,if_false,h]
        rw [he]
        exact filter_rows present s.parts lo hi H 128 (2*d) hs
      · simp only [inside,if_false]
        rw [cached_eq all_checked]
        exact fallback present s.parts lo hi d (by omega) hs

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

private theorem emit_eq (present : Bool) (s : Node) (lo hi d : Nat) :
    emit present s lo hi d=(List.range (s.parts.sum+1)).flatMap (fun j=>cached present s lo hi (3^j*d)) := by
  unfold emit
  cases hp : s.parts with
  | nil => simp [row_eq]
  | cons j js => simp only [row_eq]

private theorem emit_dead (present : Bool) (s : Node) (lo hi d : Nat) (large : (hi+1)/2<d) :
    emit present s lo hi d=[] := by
  have out : hi+1<2*d := by omega
  unfold emit
  split
  · simp only [row,out,if_true]
  · apply List.flatMap_eq_nil_iff.mpr
    intro x _
    have positive : 1≤3^x := Nat.one_le_pow x 3 (by decide)
    have le : d≤3^x*d := by simpa only [one_mul] using Nat.mul_le_mul_right d positive
    simp only [row,show hi+1<2*(3^x*d) by omega,if_true]

def choices (present : Bool) (s : Node) (lo hi : Nat) : List Nat :=
  if s.openPrimes.contains 0 then choicesRow present s lo hi else
  (walk (emit present s lo hi) ((hi+1)/2) s.openPrimes 1).insertionSort (·≤·)

theorem choices_eq (present : Bool) (s : Node) (lo hi : Nat) :
    choices present s lo hi=choicesRow present s lo hi := by
  unfold choices
  split
  · rfl
  · rename_i h
    have positive : ∀r∈s.openPrimes,0<r := by
      intro r hr
      by_contra! no
      have eq : r=0 := by omega
      exact h (List.contains_iff_mem.mpr (eq ▸ hr))
    rw [walk_eq _ _ (hi+1) (by omega) (by omega) (emit_dead _ _ _ _) _ positive 1 (by decide)]
    simp only [one_mul,choicesRow,emit_eq]

end Fast


end RowCache

def choices (present : Bool) (s : Node) (lo hi : Nat) : List Nat :=
  RowCache.Fast.choices present s lo hi

theorem choices_eq_reference (present : Bool) (s : Node) (lo hi : Nat) :
    choices present s lo hi=choicesReference present s lo hi := by
  rw [←baseline_eq_reference]
  simp only [choices,RowCache.Fast.choices_eq,RowCache.choicesRow,baseline,RowCache.cached_eq RowCache.all_checked]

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
  · rw [choices_eq_reference]
    apply List.pairwise_map.mpr
    apply List.pairwise_insertionSort
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    simp only [choices_eq_reference,choicesReference,List.mem_insertionSort,List.mem_filter] at hp
    have range := of_decide_eq_true (List.mem_filter.mp hp.1).2
    change 2≤p ∧ p≤hi
    omega
  · intro p hp hhi old
    have short : p+1<2^128 := by omega
    rw [←true_tag st short old]
    exact List.mem_map_of_mem (survives p hp (old_shape st nd hp old (lower _ hp) hhi limit) short)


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
  simpa only [choices_eq_reference,choicesReference,List.mem_insertionSort,List.mem_filter,Bool.and_eq_true,Bool.not_eq_true'] using
    (show p∈Core243Event.candidates 128 s.parts.sum (lo-1) hi s.openPrimes ∧
      ((excluded present).contains p=false ∧ validShape s.parts p=true) ∧ excludesComposite p=false from
      ⟨raw,⟨ef,shape_ok r hp limit⟩,composite⟩)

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
  rw [choices_eq_reference] at h
  have raw := (List.mem_filter.mp ((List.mem_insertionSort _).mp h)).1
  have limits : lo-1<p ∧ p≤hi := of_decide_eq_true (List.mem_filter.mp raw).2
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




end OMA.ElevenReplayCap

/- Put the normalized exponent-eleven balance into the exact replay start node. -/
namespace OMA.ElevenReplaySound
open Finset ElevenCensusReplay ElevenPartitionBridge










end OMA.ElevenReplaySound

namespace OMA.ElevenReplaySound
open Finset ElevenCensusReplay ElevenPartitionBridge



end OMA.ElevenReplaySound

namespace OMA.ElevenCensusReplay


def children (present : Bool) (s : Node) : Option (List Node) :=
  let N := 2^s.twos
  let D := s.denominator
  if 2*D≤N then some [] else
  if threshold*(2*D-N)≤N then none else
  let hi := ceiling s
  let lo := floor s
  if hi+1 ≥ 2^128 then none else
  if hi<lo then some [] else
  let ps := choices present s lo hi
  match ps with
  | [] => some []
  | first::_ =>
    let v := cap ps s first hi
    if N*v.numerator*(threshold+1) < D*v.denominator*(2*threshold) then some [] else
    some (ps.map (after s))



def cutRun (present : Bool) (refs : List (ℕ × Node)) : ℕ → Node → Bool
  | 0, s => refs.contains (0,s)
  | k+1, s => if refs.contains (k+1,s) then true else
      match children present s with
      | none => false
      | some xs => xs.all (cutRun present refs k)


end OMA.ElevenCensusReplay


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

def valid (s : Node) (xs : List Nat) (C : Nat) (P : Prices) (rich : Bool) : Bool :=
  P.map Prod.fst==s.openPrimes && P.all (fun (_,L)=>2 ≤ L && L ≤ C+1) &&
  xs.all (fun p=>(spent s p).isEmpty ||
    P.any (fun (r,L)=>(p+1)%r==0 && (L ≤ p || (rich && L ≤ effect s p))))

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
    · exact (Bool.and_eq_true_iff.mp eff).2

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

def decodeCodes : Nat → Nat → List Nat × Nat
  | 0,b => ([],b)
  | k+1,b =>
    let digit := b%16
    let (x,t) := if b%2==0 then (0,b/2) else if digit==15 then ((b/16)%256,b/4096)
      else (([1,7,6,13,12,18,19][digit/2]?).getD 0,b/16)
    let (xs,tail) := decodeCodes k t
    (x::xs,tail)

def decodeNodes : Nat → Nat → List Tree → List Tree
  | 0,_,stack => stack
  | k+1,b,stack =>
    let n:=b%32
    if n==31 then decodeNodes k (b/8192) (.ref ((b/32)%256)::stack) else
    let mode:=(b/32)%16
    let scale:=([0,1,2,4,8,16,32,64][mode%8]?).getD 0
    let (codes,t):=decodeCodes ((b/512)%16) (b/8192)
    decodeNodes k t (.step scale (8 ≤ mode) codes (stack.take n)::stack.drop n)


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

namespace OMA.ElevenPair2331

/-- The residual balance leaves 37, 23 and 31 available as children. -/
def root (parts : List ℕ) : ElevenCensusReplay.Node :=
  ⟨[37,23,31],parts,257*3^4*37*23*31,30,32⟩

end OMA.ElevenPair2331

namespace OMA.Eleven2331TwoTwo
open Finset ElevenPartitionBridge ElevenReplaySound ElevenPair2331

private theorem two_counts {R : Finset ℕ} (total : ∑ r ∈ R, cost r = 4)
    (small : ∀ r ∈ R, cost r ≤ 2) (two : count R 2 = 2) (j : ℕ) (hj : 0 < j) :
    ([2,2] : List ℕ).count j = count R j := by
  have value_four := (partition_value R (fun r hr => (small r hr).trans (by decide))).trans total
  change count R 1 + 2*count R 2 + 3*count R 3 + 4*count R 4 + 5*count R 5 = 4 at value_four
  by_cases j1 : j = 1
  · subst j
    have one : count R 1 = 0 := by omega
    rw [one]; decide
  by_cases j2 : j = 2
  · subst j; rw [two]; decide
  have zero : count R j = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro r hr
    obtain ⟨mem,e⟩ := Finset.mem_filter.mp hr
    have := small r mem
    omega
  simp [zero,Ne.symm j2]

/-- A successful replay excludes the registered balance when exactly two valuations equal two. -/
theorem from_guided (h22 : ∃ t, ElevenRapid.Guided.run 80 (root [2,2]) t = true) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H2_R1.H2 := by
  refine ⟨261,?_⟩
  intro a R _ ha _ pr bal blocked total small two
  exfalso
  obtain ⟨t,ok⟩ := h22
  refine ElevenRapid.Guided.run_sound ha 80 (root [2,2]) t R ?_ ok
  let O := ([37,23,31] : List ℕ).toFinset
  have den : denominator 4 O = 3^4*257*37*23*31 := by decide
  have state : State a 30 4 O R := by
    refine ⟨?_,fun r hr => ⟨(pr r hr).2.1,by have := (pr r hr).1; omega⟩,?_,
      fun r hr => (blocked r hr).2.2,total,?_⟩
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
    · simpa only [den] using bal
  refine ⟨state,(by decide),(by decide),(by decide),two_counts total small two,(by decide),
    fun r hr => (pr r hr).1,?_,(by decide)⟩
  apply disjoint_left.mpr
  intro r hr hR
  exact (pr r hR).2.2.2 ((show (ElevenCensusReplay.excluded true).toFinset ⊆
    ({3,5,7,11,17,19,37,43,67,83,257,331,661}:Finset ℕ) by decide) hr)

end OMA.Eleven2331TwoTwo

namespace OMA.ElevenGuidedChunks
private def sym (b table width fan mask escape payload : Nat) : Nat × Nat :=
  let v:=(table >>> ((b%fan)*width)) % (2^width)
  let symbol:=v%mask
  let rest:=b >>> (v/mask)
  if symbol==escape then (rest%escape, rest >>> payload) else (symbol,rest)
private def headTable : Nat := 0x635020d8193700e000639060f62530818c2153101cc6272908e000745050000631860a8083089800172980e00082889801f921824e64631818d6053104e00063505000053902000263881cd6162904e0009398dce8053081cc80531020c4563108e000728850000732058f6063d06082172984e000629018e6062881d161845818e6153104e00063d010000539018f6163501ce2174100e00063905cc44530818c2153101cb4092500e00073909000063185cb417310d800192910e00083989801f82081cd80631818d6053104e000635050000539020d20638824fa162904e00082d821162530824b20531024fc063108e00073d090000931918f6063d060e4474500e000629018e606288210619308d8e6153104e00063d010000539018f61635020d4283a04e000639064843530818c2153101cc6272908e00074505000063186118094605800172980e00084105801f83e824de0631818d6053104e000635050000539020a6263881cd6162904e00083e01ce8053081cc805310251a063108e000728850000732058f6063d060f8172984e000629018e6062881d161821018e6153104e00063d010000539018f6163501ce2174100e00063905cc44530818c2153101cb408290ce00073909000063185cb417310d80019288ce00094109801f83681cd80631818d6053104e000635050000539024e4563882114262904e000821061020530825062531020a8163108e00073d090000841818f6063d060c6374500e000629018e60628820b618390d8e6153104e00063d010000539018f61635020d8193208e000639060f62530818c2153101cc6272908e000745050000631860a8083089800172980e00082889801f9388a4b21631818d6053104e00063505000053902000263881cd6162904e00093485ce8053081cc80531020c4563108e000728850000732058f6063d06082172984e000629018e6062881d161845818e6153104e00063d010000539018f6163501ce2174100e00063905cc44530818c2153101cb4092108e00073909000063185cb417310d800192e00e00083989801f82081cd80631818d6053104e000635050000539020d2063882486162904e00082d82116253082534053102514363108e00073d090000931958f6063d060e4474500e000629018e6062882106193d0d8e6153104e00063d010000539018f61635020d4283a04e000639064fe0530818c2153101cc6272908e00074505000063186118093a09800172980e00084105801f83e824822631818d6053104e000635050000539020a6263881cd6162904e00083e01ce8053081cc80531024ca063108e000728850000732058f6063d060f8172984e000629018e6062881d161821018e6153104e00063d010000539018f6163501ce2174100e00063905cc44530818c2153101cb408290ce00073909000063185cb417310d800193c80e00093589801f83681cd80631818d6053104e00063505000053902508063882114262904e000821061020530825021531020a8163108e00073d090000841818f6063d060c6374500e000629018e60628820b618390d8e6153104e00063d010000539018f61
private def headSym (b : Nat) := sym b headTable 18 512 16384 8192 13
private def priceTable : Nat := 0x100201c400a0c100180440080d100304840101e1001804400806100201c400a13100180440080d1003860400e251001804400806100201c400a0c100180440080d100306440100f1001804400806100201c400a13100180440080d1003400400c1f1001804400806100201c400a0c100180440080d1003048400e031001804400806100201c400a13100180440080d1003814400e091001804400806100201c400a0c100180440080d1003064400e0b1001804400806100201c400a13100180440080d1003400400c1f1001804400806100201c400a0c100180440080d100304840102b1001804400806100201c400a13100180440080d1003860400e251001804400806100201c400a0c100180440080d10030644010111001804400806100201c400a13100180440080d1003400400c1f1001804400806100201c400a0c100180440080d1003048400e031001804400806100201c400a13100180440080d1003814400e091001804400806100201c400a0c100180440080d1003064400e0b1001804400806100201c400a13100180440080d1003400400c1f1001804400806
private def priceSym (b : Nat) := sym b priceTable 13 256 512 256 8
private def prices : Nat → Nat → List Nat × Nat
  | 0,b => ([],b)
  | k+1,b =>
    let (x,r):=priceSym b
    let (xs,t):=prices k r
    (x::xs,t)
private def steps : Nat → Nat → List Tree → List Tree
  | 0,_,stack => stack
  | k+1,b,stack =>
    let (hd,r):=headSym b
    let n:=hd%32
    if n==31 then steps k (r/256) (.ref (r%256)::stack) else
    let m:=(hd/32)%16
    let (xs,t):=prices (hd/512) r
    steps k t (.step (([0,1,2,4,8,16,32,64][m%8]?).getD 0) (8 ≤ m) xs (stack.take n)::stack.drop n)
def unpack2331 (n b : Nat) : Tree := (steps n b []).headD (.ref 0)
end OMA.ElevenGuidedChunks
namespace OMA.ElevenGuidedChunks
abbrev Box := Point × Tree
abbrev Ticket := {x : Box // Closed x.1}
abbrev good (x : Box) (rs : List Box) := check (rs.map Prod.fst) x.1.1 x.1.2 x.2=true
def give (x : Box) (rs : List Ticket) (ok : good x (rs.map Subtype.val)) : Ticket := by
  refine ⟨x,join x.1 (rs.map (fun r=>⟨r.val.1,r.property⟩)) x.2 ?_⟩
  simpa only [good,List.map_map,Function.comp_def] using ok
end OMA.ElevenGuidedChunks
namespace OMA.ElevenGuidedChunks
private def x0 : Box := ⟨(74,⟨[37,733,8191,15583],[2,2],72062916963463521,57,15584⟩),unpack2331 90 0xb2af567908917ceaea56c5298e79a22b96b5d44930ac54145fbaf75361f17030bd3beb6ebe2f0e83aa2c1f6061f02c34dd47df5d7d75f7267ddbadde15d08b8de36aecbf523c7a8fee97ed39cd685b3d7f235ff5d7cee3a2f1abfd8dbd2036dba40fd8b1771eedf965b18af2fd7efea5aca3d68e571f2d6e26f8ebd8a3b61e47d65f0c3e26f9f5e661f76c3e1fd7ccfc30fc3e63ca70ffed17ed5f1f2bfae7e565e16ec8a6b396ee15675958eb8f9dfaa9b23cb29eca8dbee8b8ed5fe320ceb3bd53f45ecf6dd50473abab6c59facef45c4a58b9e8ccaf0⟩
private def x1 : Box := ⟨(72,⟨[37,71,127,1471,63487,131071,2096893],[2],19807049527040287890250973487,95,2096894⟩),unpack2331 80 0xc8b188df31cd53e560707ca13facf7d5aeb4cb4987ff398265cca18cb43aaa73c5c603fe17bfd3af848641c646b2328a57dfcbcf5f92d76ebba658e537db2daf6f5f055e5bbe1fdc05fb4ffed391a6d4df391e702418a868d0c0ff4cdc9acdf3dbebb43e13c39fff3b6037d5663f2187a9e6c3e8007387c435ddf5ee1efe7b3f0675f05a6f93fe98377a81a1f34014d5ab6b807b2bb00fe187f0ffed67d61fabfe1286f587d6fd7dbc2fcc1046bf435c9afb7171a92b5bf6866a0242d52c6bbf867c55e8cb0bec3f56f0231d28f461845eb37beb9⟩
private def x2 : Box := ⟨(72,⟨[37,127,1471,63487,131071,1048447,1163263],[2],162259287620027055988012750633869,108,1163264⟩),unpack2331 55 0x74558b399e7f6845126054379cd1889d2061f5b0ae9038d0ea7381d79ed7c162a37303f4cc17e16293c0a7ea607873ffebe3e8a175f01f372a1b8b8da87e1f4f896fd04bf6801ebc5654363a370fd66517fa66807fe439fc0e7c6bb8d7e7cb4c57f275cd0f6d5dc076b77af86b74b5f5c451b3b46bcbfd0bb7d0a5e18bd7d65acbb863a0e639593e39593d8bf07d58bfab17⟩
private def x3 : Box := ⟨(73,⟨[37,71,127,1471,63487,524221],[2],37779074917232293989009,76,524222⟩),unpack2331 65 0x6e36228746e3095d17344e6c3d38809d6218cae6a9d8562ce6699be04c906cdf8d829f07ec36dedcc0fe1ec9de6137775e7b7cc01ff04b150d9b9b0dc7d14e0ebcfcbbfc75de4836d980c18fe6fb073fd07aeff9c3f7458b31d713d7c07e58bfad8f0febf670fe7fed31d77a2d7f0129e6a670be3e6755e5af279d7fed91c6bf675175793eb9facfadff587cacdeceae3be6a65ef7d7cfdabfeb9f5cafe57f678465657fd562279218c562⟩
private def x4 : Box := ⟨(74,⟨[37,71,127,1471,8191,63487,131071],[2],77371397909186113983424869,87,131072⟩),unpack2331 106 0x5ba745c952b85a0fcbfbffabfd37ff52febbebe0bf8b0fe215cbd7be93b2d3fcd35b67b1cd713ea70fff34fa5a3c3d38794e1bc8e2febd7d12a6fc9f4df969e8dc6eb92e0055afc0693ffda19af7c3f0fb6d7e82fc2320fb72329f60fef5d8c7a2d7757347437707dad7c480d57462caca39df0eb97e34df3533bedf942faf0aac4c4ffe71dac3fac85424f4efd67d53f87ff975fa27f958f54feaf5f9afce3a8bda9bf10e5643bd0bd85d5a25814f16c7d45f57c7d5c75e8aff1de347d6ff70ac56e616bec1565f60ada7cfcc46e2a0f1dac38d3162b1f73eb7fd443f0b1dc68a9bcffdf2f969e69b5ee275f7f57ebedebedf97df978bf7622e4ed8a7afd9⟩
private def x5 : Box := ⟨(74,⟨[127,1471,8191,63487,168127],[2],37779066412933200219639,76,168128⟩),unpack2331 59 0x35ed6faeedaddda1ccadfa2f1ac43db74b4df45fd77e3aabd744c311a75dd71dad8eb8f7cbe6ded044bc9311aba3232967d17eb8b8bc2ba0f9427fe4a04f26071577d7fd61b79bf964ce8adbf455fb57e2e3e86f3c0f0fc65f3157fd5feafcca8dbf57c3e7f5d1e31f418fa7fed5fe52e3b557eb3e597e89⟩
private def x6 : Box := ⟨(72,⟨[37,71,127,1471,8191,73727,131071,8126431],[],81129638966470146191668341349091,107,8126432⟩),unpack2331 83 0x7241b32301b91a69f09ff59e7850f0edc38729ff90e63d1833c1bd332a0d1c69e55b8e1b7a4df3c1a8721e71f0ea5eebd762ec4d0fb30d734b81f68eb8b6b2fdc287fa57c866ff74dc747a9abf687a728a387283dca660d2df07e0fde2ebcf4dccd43d4623cf6980c543261ef0cff5bf0920de9a9cf9c3370acedf973cc3e932d1d323bd982a235fc316f61621f8ebbdb85f63b4f27c3cdbebc2a3c3b01eb18bae97daaa55f6c7d0b6ee9cb68dfd3162f380a8cfdc3c8d797ed367e2f0e46bcb0d273fcda63fca5fab8ebf051b1a3a6cc36ce3a71160ffd670e7ff60e7ffc98307f26⟩
private def x7 : Box := ⟨(72,⟨[37,31,71,127,73727,131071,262111,12050431],[],81129652163032082061791010987971,107,12050432⟩),unpack2331 34 0xe46c6d546d8238512075315e669a4d9b452b97ee8b87c15faa7f57f847d7de5e187694908ed2ba09f53024187ba4f313e3e5dfe2c9b7d78584ffd0cfbf44bebbbfc39c17e8fbf1b8b87c3f9c369bda6369f2ba09d279bd39f9ad3d365b⟩
private def x8 : Box := ⟨(70,⟨[37,31,71,73727,131071,1048447,1048573,5978143],[],1329228109464486586231584204444976649,121,5978144⟩),unpack2331 81 0xed3e66e6483138dc5c6d812d049b77b1cf0cdfaf850e7ec0fa29f57df573fa863eadfdb0241bfafe6607a24f0da87c36e3f86d3fd75fc1b6df3410f0f993ff21223f4fbea60797f2b3e3634360d7f4fe7da11829fe595f211b0d86aff15f029f3da007830f6937fd0afae2fc381afd0587e6c1fa16b0dcd8118d7d1cf3a693fa651878d79386a9c7e14fc00fabffa88c7f4345b43241b8872879edf5ac27c9ee1ff879e6da30530fc43d6fa59bd0846da5031829da737b1cfd388e17e8afe847c327f2999f053eb3f5ddfe9b837be26faf2e1e1d7df6bef7c33f6e1a757f1af2bcd8546241a990⟩
private def x9 : Box := ⟨(70,⟨[37,31,71,127,1471,73727,1048447,1048573,4194271],[],1329228014897333474879970666523811831,121,4194272⟩),unpack2331 75 0x3f60149a54f2a1b306d1449fc093faf7fcb3fab5ff93ffc0d89ff37039fa8e0ff00a7c906da03dfcc1f49b1cfe6e00dfdb301ebe1cf3fe86bc906e021f241b6301826833e4837031fe371a963d1a0c73d6a8841ced9563f343d39f920c1f27073e1cd9c3e1e6d3819a9f8727033fac98e173f0cd86578f35ff901bcfc1c3fc9fffa4369b04e1b547f4edc43cdd62892bec47787ff0e7f8799ffc151b0370f9d86d958b3f9836fe07b1fc3e1f1eb6bdbe47c7517edc8075a2610c1db9b37261d164307e7ff37ae7d5901f37e00f7db873efaab87f0ffacc3fce7f57fab203fd80fe1cd950df09a6850f06c26c3120dc8f04ee9c8b847f80dfd3fff00d⟩
private def x10 : Box := ⟨(70,⟨[37,71,127,1471,73727,1048447,1048573,8126401],[],83076760515210803156896545114635831,117,8126402⟩),unpack2331 40 0x1d37b722893f043eb22bf85118798a8649144848361d8a867d1ce5fafcba7af8dc1f9bcbdfb7e368a6bebea5f5dfed63f9821dbf3fb5f71d7c57241a1b679270fff90fc3d8906f10ff935e6fc045127074cd7c145fefafd3d7f15eb2e37fc2607ece00d876d21fece2fc22ff600fce6d307dbc03⟩
private def x11 : Box := ⟨(70,⟨[37,31,71,127,73727,131071,1048447,1048573,12050431],[],340282424705799912253985133091826127191,129,12050432⟩),unpack2331 32 0x62a37e150d3428903d4e6cf7da709fbd33c3b79f5fb7147241b9e80078f2edfe43ffe51bf50c07e1fede063e99d9d27c0fd9a66fc3e1e766e0ce7c5655f8e1e1fea604834d067a4948c1b4d0e7e9b454e4869edf0ff0e46beac3e3287c3ca86c7460e63908df0e0d⟩
private def x12 : Box := ⟨(71,⟨[37,31,127,1471,73727,131071,524287,1048447,1163263],[],340282484939439821877880585201469285317,129,1163264⟩),unpack2331 93 0xc253db3279db0d054301be1e93649879fc351f39b0c9b34e0e7f982456f4e820e1e6e47067fcfff4c37cdea813439c3ed6ffef950df8726cb09060e60324421a4737ea67bdba45baf644aee2fd9d11fc26bff0a5013cff409a0f4f6f1ec7254373d4855a1cf37dabeebe87fa5f5e3f543dbe12248373e60c7fa7c334d8a6bad0f75f0d7f8f447fa9affe4131c3ec37cde1c9a1ce687db9fc8687d21f691f21a12a1be1c9a24edcf01ec3ed987bee99f5c62fdd083dbf323f30f3f0f366833e1ed3c0985d837de3bfcf6cb736de1cfe078f5c5c3ed1e19fc39ffe04e02736de036543120dfc09b0cf97bd950d0d8a7d2ad361a036314cc4835bf8ebbda76c0fefb0fce63fe921cc3f400906f153cd239f4d3769a866fe4d70fc9afefbc795afefe6c3ed23cc30e1cdf923370f691e7087c350a43d92068120c5398d869b04⟩
private def x13 : Box := ⟨(71,⟨[37,31,71,127,1471,73727,131071,1048447,1048573],[],41538385369140047432794074400996631,116,1048574⟩),unpack2331 85 0x31b18a66c32301a6d300aae7c00dbe0f229fea3f5c7e83e6dc00c3da6e93e6e64837d5007b0f999e453866e4ffec1e9cfeb9597fa43355b87d39986f33180c1c62c73879b3e0a7d777fb4fbd763fe50819f9d30d873b67fa619b9fdfcbf61fff6f968f3624183400ea01abea26f3373f490da6b987cd786d03e1c0e1f3f3ff4afd3664b7ed77ef9c3cc60379b460a7faa0873eae9f843fc237ebcd7f87898ffaa4c13f68277af07ed8001fc9bf30f41ef5d3f8799a6bfcc11449c33607f432867af1f5c57e150d00387a2a28ecd0d2a1be6604e87f1e892e0f95e04c3ec861fb63fce0017a66037c09a87b7a700fd33fd0dfd35fd7408ff4235f61fb4e21d226e60c02a⟩
private def x14 : Box := ⟨(72,⟨[37,31,71,127,1471,73727,131071,524287,1048447],[],20769212491672328057652931064861789,115,1048448⟩),unpack2331 91 0x2843244d1825432a66cb002a01abda2e307a1ea9814c9dcb8f1ee32f9db29029f27a6f261fd832d379f5f7e6c32a0c8236df4667073d8a86171bbe91a58a9f84512537da3f62821cfeffe8adbe502df0fed217efabf1aa6f941edbe5023853f9e1fe9b470673fb2d9537f83de26fcb5db79d334fcc9be451a07cde277c3b63a4f83f065c45e9137f7b4cdfb611639ed23a3148e04fb4171b896afdaf3d32df9e007fecbc24632a4d5dfc3fa7dff15f9c39f87b73f3b4a1c36294380a8c527d274cd8295f7d7b87c54c0e7a69387c9fe9f287cf2f68b8d0790c54c0a64ebfb15cb8f1876ed12982a14a38d2a18d460ec783300d3a1954814cfe5534d3e1b14e7fe26cff57eff4e92fb29ef260334351b69e0d56⟩
private def x15 : Box := ⟨(73,⟨[37,31,71,127,1471,73727,131071,262111],[],9903522814397276969835732611,94,262112⟩),unpack2331 102 0x8d8c9bedc8a54fe40da2cb3d441fea2aeee61cc7f4c36ab7f6fcedfefd50fe61bdfe4fb361b727d72ece1621db56d6d88ab1f8788bad7950db021fb07ebf8b983241b968d27cc4d9f099ebda3c3ca1ccde000873dbfda7d7bec16623570255b16ea19c1276b1cff1bbea89fbc59453d73c0fb36867e9f7f2befab1fdd7d16bf3b0fc9b6cc36361c3e1cd4e8236334ca5ed7d7b4ab76b4e6f4dedc7c24facfd5ff4fbf302443fedcfef4efc3f675b43f9fff819ef4f60010e923fe77d4d2f5134906e2775e5bb7cf87d7f787cfff58fa651f4d98f0fe6df5fa7497f4f7f2dc5edf009f5cedc1f6bc3d90ff45e7cc053f5ddbff1b8bc38a3d3f80057dfd74fea26f2600ab522a326f3f⟩
private def x16 : Box := ⟨(73,⟨[37,31,71,127,1471,8191,73727,131071,524287],[],162259627352921071947590253348317,108,524288⟩),unpack2331 99 0x236379a1cd0e7d0c06231a1e5bc5c6814ed211a2c935137a44253c10e5a6f3cb4de7d7e653849e9bf10d379ff59029fd41ed37a41e67e108ff09af9f0f491c0fa1a6f49cecf84d6cc7588db90e18055488e3425432a66c73241953df4301a6cb3b43a0536f8150d344987a7b2dff0e4d0e7f4c37f873fe1cf8d43ff8134285fda11c3f6cd3439cde1b45127866d80ff009fdd33eb9f87998ff094fdea57d716b879cdcfc3c69f902a18906c5927eaac8bf4cff043f863f0f3363833fc03d70f26d7cc0fcf6069920d02a1bd9c26c37c393429f4dbc06cd862a18f06fc09b14f9477be6e701b4dcea848348eb81b9c343f137986f489bdb9ebc77b4f3fa2f0c0e7c09febbfd07fa6bfe9e8653b7373e76a6fd24439f9a47a61f9cebeff5487a1ea9a6f24ee0f9c7b61c7efa3afc75f14053e7e9bcfafbfcb42f1bb4f06c7⟩
private def x17 : Box := ⟨(72,⟨[37,71,127,1471,73727,253951,524221],[],1237942560377929969225580471,91,524222⟩),unpack2331 58 0x2ced09ff137b668b34fec423348a24c9c484623419a79dbd207e1d9b0a8ddc364eb4f4e6c90691e9f2103b4a427e1e8047c8b8cfc39ff130f75f079fd21b460a7ed80d87fff587ebcfcc3f0fe7ff61993b83af21f871dd638eed10b384277b3d809061bc9c906d9a1b0c98fabfd33b0fcdcfccd16ff4ffebbfab3faec45de8be7807c3672dffcc423349af87e1fe01cd4fbd5f71fae2b0fcd8783fc7fd71f09b37920d01221f6487ddfa7f6d37d3996⟩
private def x18 : Box := ⟨(74,⟨[37,71,127,1471,8191,73727,253951],[],19342963200740955394626941,85,253952⟩),unpack2331 104 0x4f7b5ec72ce16397995aff6849ff25bb241b81c8db2779e6d429ff26410e79b0dd9823493f94f849c3c4d118dc39b0154f980f4bc75ff60ff857813e1197f6e67beb8fd07fd16cd3fe4906fb026bcf9800ff17eb12f3241b60030fffc27ff900ab676879fd9161d21050906da14f68b1c211b98733d8e75976c3feda79241bd1f83387d333f067f933f5cfc27f87fb4f3fca66f8458e4a7c12c72361ec603460a747bf6bfbf5efaf0d7f1aee1ff9e91c19fa5a23f87a4d827ed76c5bf9d4331ebbe3c06e98906cc06e48f5f6bf2a1fd869b0c9b9f9b1f9e878376c2385360e79f1d4c896be61cc3deafde1f3307113a78840cf3780f70e732dfdbd2543048faba8610703a372b7d7dfeaca1482e37cf7968a9e9993beaf83f3271d5fbfebae9e0a9e5a2eebcfe5bbaeffa8a3fe2fd17f415d0271b81a8ce86acef61fe79ec1fa79c7⟩
private def x19 : Box := ⟨(74,⟨[37,31,71,127,1471,8191,73727,131071],[],309486268690471196019718691,89,131072⟩),unpack2331 92 0x108d5e9e71679c151b0a18c543459a0055f85df3e002fbc7d0b16d3f3ebf0334fff3fbd3bf0ffe136d389c8a24f63a6450639df13add44e1fb710fd60e7fe0150c3cbfc7d43f81c8cc9c0cffa0120d56f88ad6a7c03f449f989e6e7e900036fd4eff41feafbfc4c1afe7e10fc69c0aff8969ec3fbc349f37a0f735a638f6398737802fd1f7e2586a9fb4f3171af7ddf44cc0669f9b4d79b81fd6315e4a4e6e07d7b9c0aab4e633533da38799733fbd458e86fe9b6e5e453e537a180cf839f50cd7bdbf86c37ee97a5a8ff328af9d5c9e9b8feb80f9e9a97b82408edb45d0ce0e91030baf3b514e630180171b94dd89065b01aa93da0785276e63ca86da0b8dce7bb439f9a1ca1e1b7301b99ec3c7cc1edfd⟩
private def x20 : Box := ⟨(73,⟨[31,71,127,1471,85247,131071,262111],[],309485655208981223222555783,89,262112⟩),unpack2331 89 0x5273424e2a372a193da2120df10d8d324f684769ea30f5d43db7d4ff59d261fe93cd1fdb8a32d6e97a9c10ff0a7eba6afdb7485435607c1ced382a328fabc7a2fa2fe61fe3637301946267a7d9716d27cdb01f69f91fe606e0c5f2fd5ffd07ea6007f3603fe8bf4adc5f62b5d27989f920c143d9913e87f83eb54bb4e3f4ef3ec115ecdc3cffc546cc4608b24fb115fc2822cff2b5fc9837fa6ffa2fe085c4d3f327febfd4761f9b84ff027fd0d7e9fff60e7ff023430bf41db920c60331387aec57f4fd2180d5823093da6dc5bfd3ef85cfbfb2e1ebd90831d9437faff6c0fed3e13fabfec0a3d4e48307369a4e6⟩
private def x21 : Box := ⟨(73,⟨[71,127,1471,8191,85247,131071,253951],[],79228318020938105286455349383,97,253952⟩),unpack2331 86 0x3127b409e93f34d7e9ffe1cc3dbf73f587dfd307869e7313657737f2e1990df983e6d4389bdb3e1f3b00cfd3683f0a79ea403f0f91449af7f5f635f7152b0f49f3fabfd7b5faf043fe73f3e1cff6f02addb0c9d7ef6bfbdfc363fb3099fed03fe1c131ff37601bf2d303eaf62dea741cfc1e492521bf7f02f66e1fef6baeb77b4eff17cc282913611ac9029f990f289bdef557aeff0e07289bd0ff4d1b16eb1f6dc09eb999f5cb707db37d5fac48586cd4dc4ffe05e89383a921ffe9386c8787363fe9c38d3d4e1ccdcf5fcd7fd440a8df8384a26f1fd67d597290c7a6f1ddf0ff82e376c16fe651798d8d0ff37d3d05b⟩
private def x22 : Box := ⟨(72,⟨[37,1471,131071,144271,253951,262111],[2],158456791963775397339393538851,98,262112⟩),unpack2331 100 0x18b615d57d5fced15be8bf51c7ae79715e1ed82a6aba19eababe6f1376df5786451e9796d4ace8ade045f64151dace499fa7124fee377d5f87309adeb335df6469ad7effc8269ea67b01df6aebf87879cd5db0b8739bfaf77a8fa70ff09d6fdabfab3bbe1303f846fde7867aee1f693fdcff96ef8aefeae9f5cfadf0ff83d2a1827a376dbfdb6713baefbd71a656f4d70e7cc483458e7f635df58d7ec271a7ae37d5d3f15dfd5d245f8a6bfd60453f4fff546a3cb57ed51fa57f2df1f286398ba35f9ed0a429d76cabf69e20b75eef1e9ff5e0e4a8eac10dbd1b1af457bdaa81e635fc789bff054f351dbd69fba72d1567231b65ea084e66b76c745947dd8b28cac2fa1fab9⟩
private def x23 : Box := ⟨(73,⟨[37,1471,8191,131071,144271,253951],[2],4951793640767782655466472131,93,253952⟩),unpack2331 87 0x95ba92201563c99abebdeff9476bfcf80a7ec1b3d58cafb54846e2a1a3c53ed3ce7f8669aff003fd332fc28805c685271e54290f9a6a5137ed1a39fc06ff4d7de364457e81bed90a0453fc691ef876f69ff1ff0c85fdef0f9e7e530e6529f0911fa7b4dfe73fe03782e3769f491054f9cd6fe69b9f5fed7e1d44f6488171b69f23c0a87837e7a47864a26fda6bf3848b8bd13a840cf4c906a10d08f04e0b8db4fd31f62f2ff158ec6bbdff2958d799fdc2efb5c6e2a61b4fc576a9f4b767ca0f1d764edf3da285bb116aee2e8f40f5dc41f6029e1ec053e375f7bd7d01e5f7f97ef7eafb0749fe467ca52dc54aebcfe5ba5acf81ea3cc9551efbe419d4590ead6576e9cb2a8cc576042⟩
private def x24 : Box := ⟨(69,⟨[127,1471,131071,168127,253951,524221,16777183],[2],21267649117900729048908657087203423301,125,16777184⟩),unpack2331 56 0xc899188e659f8726b1b04557af45fe7b0647f90e65241bc5c6091ede6e275debcfd95c911cb8f77d7cefea29571d2be311a29d093d63b7fe4dff3efebbfe037feabfd33fd77f0387fc06febbfe8461fc0ff644ca19d09d8ff9d3a7606fa87ac43dab21b3cbdbd6fdeb385dafec543a1f3094b47b7bcbe5effd2fdefcbef0fc9bd582afe582795667eeaffd5f⟩
private def x25 : Box := ⟨(71,⟨[127,1471,131071,168127,253951,524221],[2],1267653164294669078170552057947,101,524222⟩),unpack2331 87 0xb3322138b1c22cae8e698b6b10b3e587244eb6a41f807c1f592e4d822ed96b69910438c89ce909d4123ee9ac3fe0dfda2bd6f8fd62e9adc8847c755fed1facfc74febc1af57f2ddf5c1ff2a3b3a410c906e6669865437367e0cf8aedfd707d73fda0e1cbc2d6abf835f7c97ec2bf7fda64fe2e3001fe7f5c5fdc02ae7b4d2d0fe52df7f7d77deb8d7e9fef5635fc3c1eff807ecc09fc2dffd4acbfc1310fe07c0f9fc0f9f5f0f93313d1ae8bf7eb25ebbdf3b4a85f6be17d7ef979f90ffd7df97dd6ae8fb2f25992975dda8e4b78adca19a3af7⟩
private def x26 : Box := ⟨(71,⟨[127,1471,131071,168127,262111,507901],[2],1267653086593731056759680360827,101,507902⟩),unpack2331 69 0x18112dcaf635ad9bca03d127ed980ff8a819fe1c9abefe74dff6e98a86cd230fcd86f5ebd4bee89ae6abe5bf74bf4f1d97cbf843e4dd7db58bd595c7aac58bbb7f95ff69c913d3e1c4b76e98906cd35e98b15845c6e6d70f3c03e6f2854304d867ce1e7f2901beaafadc3f3ffeb155fd5fbafb87cc7faef5a7eb7fd62abfabf75f70f99a3fbbf55045fc1cbf87fcb717f8bf08ff4fff8b67d9e1f932fe2920c1f8a19faaaf1f55ae66fb007fe41ef841⟩
private def x27 : Box := ⟨(67,⟨[127,1471,253951,336253,1048573,2096893,4194271],[2],340282449054640311766682542063446543597,129,4194272⟩),unpack2331 99 0x746b72344df86bec258093e6049f42bd5eafc57db1af9afc5d7c975759ccb2bf9c47178f7a191e9ccb21f0fde0f829af7f5fc35eac6e353b0e7e9d35ef57d70fac3cce2bbc7d56bfb50239fa99840cebdef78d4aebe1fed3d2d777748ee4a7514d7f410e70bded7efbe07c0d7bfd62e2d7cebd5bb5e1ed9ca33e3ae9a850cf946563557983cff71acf0fc870f6f03d37878f4f80122fc0db07f429f4fcd3387e9f7e04fce143b7871c0b6289b8e8c7ae26ff9fa7134a86c5c6ab57fbd786bb8fa3694c27f89baa018728787cf327778f6afbc7c207d5fafe35e56d29c3cfc4dea9230f29cc3f9cd23bc7575f6e9f8402f8720abefb5faf75f59fabf771617cb155976cb51daca8eeb11⟩
private def x28 : Box := ⟨(72,⟨[127,1471,8191,131071,253951,336253],[2],39614270276323879796518094043,96,336254⟩),unpack2331 76 0xf9617ebec3b3311b09f448e8c46750c599dd15d76fd338b934ce9faf9c473c34e4febb07fb45f57c70dac70897d52229c327c3d8ff81e63fdf8ebf1d70fcb4c0fac87e6d4225896e66cfb22f6d658672000a85c6fcd44000b8df527d32a748057c1d7eed07f2b71d7df2fd5d7dd3afe6bfdd0d07bd0afc301efdb1d68f98af3170bf0beedd8d4fd8e8a85faf0bf83eb9647d83a647dedd47c21bf343e43cd0fc8d5947d29651fb20831f7dfadffd3fcb70c8cb2fa211232574de3a30b8dd721ae3866165e177f5e0d6c58bb7431196c315a12c55b83d79⟩
private def x29 : Box := ⟨(72,⟨[127,1471,8191,131071,168127,253951,294911],[],649039933621821607517250540045823,110,294912⟩),unpack2331 74 0x1679601f85ef7fa141fbac039144dfb01b3f065386c7d37f0ffd761fd83f5e03f53fe7d950ebe74edf0139aa07f183dcbc5f6bf5f029f891a6fe91fd408a47b2a221f417e50749b430b293b798120d6526c62348fdf40123053ea3a0c732a1bb34f23053ae6f2fe35c5fa7ff4ff3da5054fca6460a47757d4c93f60c0a7e247bea0c73fa9587b1b0de7a63957b3a3194f01efab3f850e6d521708567c235f86d7b1cfab8927ed5afab3fabffa8d7eaf7ebd7bfb57bc7e7614fd3a7f4563e847f4fbd26037fd1beafbf57bca6e6241a7ad7f35f34dc3⟩
private def x30 : Box := ⟨(69,⟨[31,127,1471,131071,336253,524221,1048573],[2],324518594377626690992205009989229,109,1048574⟩),unpack2331 87 0x63d3d193a226b7dadc0458737f6efdedd58ac09b3e9fc9068001cdb241b9ec3cdc7c14fec0b7fec0e1ae6f6aed7256ad9ce479adab9222add2cb5ebae8b2af72f2c8800717f2ff45fa2ebf4fa48d92b8dff57fabfa24c46f5567524ab2e9e832cfabffca57ea95ae5ea33fc69affb435f59f0feb09d8bb5fd7faba72d0849fa7fe10c4fb135aff5efac04be14f5fc2f9ff7d025328e7745afba3eaca184577ae616ec40fe781fe1b47f015f5f1dd13fb5df75cd42de2f43ff1de83b3115ac57afb61e603cda66db879a479da50fab7d7d7⟩
private def x31 : Box := ⟨(73,⟨[127,1471,8191,131071,168127,253951],[2],19807194043614495450001033737,95,253952⟩),unpack2331 60 0x1c2f5bad84b3efa0089ca9f298f8291dad14c93edf814f803debb7fa661fccc8157f55e53813285f96ee1ed829c05d77f80baeff29bff75fbbe69bffea117ad11757c5c6d74d1d1bc19acac8bebd7f9659c02a01ab27304ac99b2a3d923848c8b72c759af07f4040eb708c455672d2d7bcf2d022fb625b84e4efcbdfebe0fda58381176fc9cc1164102a80eae15855f70ce1a4da1ac4e5a3b135933bbad66177ad6420f08e90b2306a67b01⟩
private def x32 : Box := ⟨(72,⟨[37,71,127,1471,131071,253951,262111,294911],[],324520658914306169383622854458083,109,294912⟩),unpack2331 42 0x1882a37a798b1c5fb711cafb67eb7c3f6f06d63bec3a4cd8f75b512bf8b1463e1039f6d0cf59fe1419c6b28c7986077d5af57e1febf5af3ec53e61a0a81f9f3fa85a23920d69c151a47ed68d209366a78fe2c595fd4cd0f3f4ed387836d9c0cedf306697fd18fe0e1fd3587fc1b0fce6e7f86c3dfd3dfea217fc200e2a37a786c34e026b458ad61882a37a799e04⟩
private def x33 : Box := ⟨(74,⟨[37,71,127,1471,8191,131071,253951],[2],309489247726868852398203237,89,253952⟩),unpack2331 84 0x5b190c6ea48cb43a127f948002a812c592fc08c592ab7a155646bb1d5f98572ecc77b5bc212cc1f962cc9dbe26fb4f87e4ffa8efb78138a8d86f7da57af8f871a7a4c03c3ccdb140f0f6281f346c2fd0c2fd7d9ca9e3087a33b0657df2edb449fad1daf622d1d50f5db89e5a16ae149d4a1a6747bebd7c58b22c4e5a159c2919a942b26747bea3aea04c8ce8d5d64433d18c469b8dc99ee9e4b335518f468919160c921ea66f1c1246311ac4b761493916f28cafeaff7abfeb7fd79ff5bf8984cb5fd5ff5bffb0839b8ce8b72c621ea7c1ab634c46c8c5d850c988d119ca23988d371b9774f190c6745b96310ada9f06d2463d1b231762374c8cae7a8f464f18c46c709115c59cf60423479b222b33b1bd6fb9d48a8cbc7ebcad6af17ac5946aebeffb0c50c2d13abbafbfad9ddc4f46e67190c662840cab3ebd⟩
private def x34 : Box := ⟨(74,⟨[31,127,1471,8191,131071,168127],[2],2417879887663562494142697,82,168128⟩),unpack2331 72 0x22772312203509656ec8af96f5a7ebafa96536d4dd524047634584a6dbd85c6094a8ccb491fdebc6dda75ef5e03d24dd26c6e3180cfa29d761eb1cf8a86ed387a3180ce15a2c4afd85deb76c3119391e0055c0f6c9f7ab01fc93f849fe9ffd3e0c906f8d3f09ff6943dacee8c5e880e22d1ac8559cbbd6e5df233e52bcbe71dabf5ecece51666236133b56ceba57ae7d79ffae2e98b177fb09f7af3f1151b965c0cf42ba1ed4b1b8317e8561a488feb0ff59f59ca6dd280e9223e2b8bf68aa9f29471d59837cac8ed7d8e2381ea66f1f5c17ab23d1848750caf5901⟩
private def x35 : Box := ⟨(74,⟨[37,31,1471,8191,131071,144271],[2],604469377414545571072611,80,144272⟩),unpack2331 46 0x4dc6eacb22015188d74c20efa9813fcb089f9188d9223da704f4b7fda28c4ae5f74acb8eb3aa0aacc57af9975c4dea3d430922fe2bbf2bf197efb3a8c6bf0f5eeebbf35f9f517e5f7e5f0f7853f6cc16bf30d26ce8b66e33a5649e3218cfb1d743eb7fa93d79e4895c0f51e64f5f6027a36489cb6b6756436d8d8dc48341c3ae8b0c07c58b3d7dff6161⟩
private def x36 : Box := ⟨(75,⟨[37,31,71,127,1471,8191,131071],[2],37779597952096799872197,76,131072⟩),unpack2331 88 0x63c827392e6be5f91d168897f5dd3d761675d59afe19b6e7df628c2d13a37d7bb920c363150dc32dc54ff40ab188d9163718458988d91684cf6ecd77bf69ce5b22d084ef6fd75fbadfd73eb9899195ccebe8955848b177eb9e399da8311b275d10d5f7f8b48afacb7e3486dae9fc690c38e42dd69fb46c1f6d87496dfe3488f86a75e5fa31f87f598275fbc15ed3dbe34dedb90151b7a930d450093d4ffebc062a309c8601500d4055338caa35846599ce66901e6de8eeeeba61d4e151bfd2ce90a829e3dd927d45e0cafa9ed69a451f5c07d4f03ee37ec7a605a379bb4d61a9cda98a8df00f635df3a9151b0c7a8b3688623647467635b845562d1d675f9afbfec85df53c6ad8cc85115656e0b324567e48a9be2d26d6c39b1fecb74311a0dc613a7⟩
private def x37 : Box := ⟨(75,⟨[31,71,127,1471,8191,85247],[],73787974635813249113,67,85248⟩),unpack2331 84 0x31aa462a272d1c01500d5d155b15977655f35a7b138737c265d8a31fd59dbcc9060262e307f1f4535ef8d8dc10ffc81e1fb4dd79f4ea4906a4e24183e6615866f6e0afe1197cc367d14fc002e1cf2e6c023eaebea5fea9c36f3ff69f63face8dea81fccf6a3baefb01a9fcf3d80546920de1e0d56fa22dc1d4b8eb7fa18a829da860f44c2fd7e0eb8b675d70c7985767e358e2f96d726bb2e17b2f5957d94a07c7747e41df0fff811ebdfff003fe4afe43ffe40ff5eefbe9f7da6158f9178f207fd581bb5d9940f9fb07a79ccd3e619f5fa18fb37ad3e752bfde4906b4a8⟩
private def x38 : Box := ⟨(75,⟨[37,71,127,1471,8191,63487],[2],590301423725966186139,70,63488⟩),unpack2331 77 0xa9e8cce633c02abaeb7baab5e695727a93ea9dc1ed9727554321a48200d46237c96d6f1421bf866e40f84dcebd92df8210fe07e75b65b9953585e8b6a88091eaaf58ad5faeaceb60f98fcd482b760fcf403cd4c1475a78a617f2b0bea2fdeafeb9f1a6d96e5cbaf9ae480549e364c08be887b78b767a1641122bacfeb2bf92fac916ca8f645fcafafacfb594127c0f2e18357df07f27c546e10f9af4ed7067abaa8fabebbdfcd4acdd8a956e8a958978e13b75b3a1f5331684fc96ed6c612b72da⟩
private def x39 : Box := ⟨(75,⟨[37,31,71,127,1471,8191,73727],[],2361210860453274912221,72,73728⟩),unpack2331 62 0xac8434399f0f002ad7aaf0acbaadec64cadd8d08b8dcfa34fd9a0d638acf6fb108b4ea278c469bfebbf094c7cf4d7a1f7971cfd378dbe74d992d139d2fb08e8dc12d3aec249deb8f58a5ed2898fdf54d29d3041065311f05c6d345e87ebd1eb1f759fe5dfd945fd2fd95dff6f11778ad12ae81e6b6d001abf6f1ec93d4b5734748e1ca4dfa7635db87673fd9d16bbd782ef4ad2708c2905c6e87353c10a78d93d4fbcaf8c603768387cb40b759dcd4d36⟩
private def x40 : Box := ⟨(76,⟨[37,71,1471,7873],[2],70370174784933,47,7874⟩),unpack2331 72 0x7cc432cd3108938a9bdaf82f188a2faf5d2d57be95e5af52bc9b49d023a31754cb3af5faa7ea9800e15df53fd675bbcc2db2728a99663965a1f6a5f247eaa7b552bd4af53ea9af525d54f48ff91af553cc5440c049dd1cb4ed57e976089c9bed12c3159d136921615dde436cdf671afad7838e4e94c2c2baa0a7c92ebe3f917ba978a9c3fbb5d3fca9e3c898d8d136efeee9d5d8cbc0d48a8cdbf23acc832b4404⟩
private def x41 : Box := ⟨(76,⟨[37,31,71,127,1471,8191],[2],288237657087355707,59,8192⟩),unpack2331 71 0x5be744c4d8035005405501d46e344c4660b2f0ed7cf5ecd58a2062c51033d3d70786d889c6ab0623315c53f8d611ef7f71b83fa856fa6fa757f16beffdb6b1d85ad1361f6ff8faea35b5ab19aaf35f0399d1b833c77b707ae43f95bbbf95f7aeccfc191e8adfebc79dbbeb8c759fe2eb8dbe03351515bc178356703b5f03ff5c16c5147a8f7e6696edca8632cc7ef6e6d21d70ed64246df3352a2da37644c838cea97ea1bfab6f6d2403ea4d9ef4d6d581⟩
private def x42 : Box := ⟨(69,⟨[71,5701,131071,150343,524287,1048447],[2],10141224992573855302173836083491,104,1048448⟩),unpack2331 73 0x162ec9191eeb2d6656f257bae7a3a871397597bdf672eb7369548d2079be769543d207cdeb7f69fff22635de3ac3eb9116c85fd79867c83abef5fb35fcf975ce276b29fea62fe474867320e7d14c469f28f7f6d22fed7cfe50215c337669ebbc576c8395f7e61ffeaefd77ed798993a13f7d777f7152bf567bd5fd9e45ef57f5c77f5d2a6f9cd0cade2e19f5ff2cfd88895d591878656e4c24954873fe18b726714fa155ed77faf3af7f0cf22ebdfafbfaeef115917af7c6bdce2bc5f977⟩
private def x43 : Box := ⟨(69,⟨[71,18793,131071,182431,262111,524287],[2],10141207839176049267910538396823,104,524288⟩),unpack2331 100 0x190b96b21e7ea635cd8bcbfabb76b1ec5ebc17cb3715d57d7b07e32bbaf2bf9dd23a9f4bc4ab5707d45c1f37f0ffe984f2b1971f3079a66df53bf94dfc3f23feebeb6faa7f53b17ebfba57596bdd5da1ed10f2c38587ddb8947eed0e7361e7691cdbc3fbdd8cc19ac9c3e3f7c58be11fe5b8a1e5870b0fbb715cbdbbab36b16e8b6757ebd8d9a5604ebd8fa5604f5bfe87fb7d0ff634ed1fd309275a7f96fdebb66e0a2b7fcaf582f1d32dfd71eb0dcbdd5dc4d281b73360feff306124a50c685ccb28e46b2b03eb9f44fadf22⟩
private def x44 : Box := ⟨(71,⟨[71,5701,8191,131071,150343],[2],151116460682401041985629,78,150344⟩),unpack2331 71 0x399a522c537196e5424af7afbae7d138e553245e5e3954cb39b4e3481e6fa97d4784570d96b2635dfa93af6ac2589d2b449db053b4e3ed37efd3f45975ce228d991f56bfeb8891aa3b665c96e0c87361d40b7f0b7aa7f57cde5a54079db6530c474dfa3ebe3e48054b2eba476f558af8f2ffb4e97f8ff17eb8fd3f77361843aef15e97d5decf52bdaf3dd6f975df99e445a8fb8d7ce1765ec2ad7a4d4836e4cad36ba2ec574b⟩
private def x45 : Box := ⟨(72,⟨[71,5701,8191,18793,131071],[2],18889683228380189180979,75,131072⟩),unpack2331 70 0x2deb14c9006ab2a15073ab12dc9022cb5b8ea553ce2558b83d7812e0e9609e0dabed6d727d75eb52bdf5fbb76becc3c4a0ce09419e9e2f2a797ab5f604d142bba92b53110112df0b76da615dba1f12433982506434b0cfc9ebbc1b752fe836f949eac9fac8055ea97f6bb7445ac52fbc7d4bcd86929fb4be1d4f265f6156274ec63eb14bafc751cd7dbfdabb23e60fb4afdaa3cda7403d4f8b7ea9fda2acced4f67b056⟩
private def x46 : Box := ⟨(74,⟨[71,5701,8191,9397],[2],72062807077922121,57,9398⟩),unpack2331 104 0xb228629faf5d8aebf06914f83f7d67badf481a8597b0ac218ce9c8bb64425685f5ac84bfeadfe5e7eadff579ac9904d6b471eb9f564c2eb8e2b1b8c9913f468fca6edc3ffe4efe45ff178ac8459af1af754e17d36e0f3b5f06c1fc8f60fc9802a5bacbd1b8cc508a3914cbd7690470451440cf523f1c82395ef4f2d1ec8e47285f6b71d5adfa8bea4fa27eb34c8f5f68bd74bf1ca2490e45b43986d6472ebc72748b64716585922027d4a829da6d4381cffcabf887de2db48137f51ac3a9c9bed33ad7a3aebcef612de115e2fccadbf56d5a3c8629f575d241873698acabf21ea7937ab3bea7445b8c465e1151bbb36f98b55c22867f0b7aa61fcfff416b81bae0b⟩
private def x47 : Box := ⟨(77,⟨[37,31,71,127,1471],[2],35189556475077,46,1472⟩),unpack2331 106 0x1ba72553c01a802aee8259e990a5c1e61b5c1d24119c5ebe5f8daf96dd69ca5066a379a14c04afb439db63e77fbf8aa827a2027b617b15ebf2d7654dee2956893e6293d8403ed3e2db1f9ba8534f8295f0fab8dfd87514e022fd3efaf0804e4f7878537f53bfec5b630ae86748449e37d508fdef5cb177a9e4057fdbfd33f75b92bf90b7ae9ffd0a007cf0feb34781490ceaa7c5b58436e5870ad8a34fc6de898ed3d5e76b0eebd4fd53fc411dabbe60b81987608fe2e067aa7f0ffd4d0fa810b6649b56c535debfa10b7a257a3749bf3fdeb63824c7f590e4546241bfd5f319073ea7d37cfe5369b5eef57e076151bfeba7ecd396de1a9e6c145fe00a7da6fe4ca18bf9e692c13a617a847⟩
private def x48 : Box := ⟨(77,⟨[23,31,71,127,2663],[],4400032550311,43,2664⟩),unpack2331 90 0x39b4d96893a5ae9364c040f64b0ce0c833e3404fc05a1c0fd38c382506614c0cfcefe2f266361a1c6d14f094c70bf2dabed3f47968db42d6498d8c1e8f8a8dd97d7a4813f68b6c4ff971cf09be29f7dd057bdfea780073c3fd9e531ce76836f807efaeff54ff54febb1f8716e3d5edeba95d0dbb5f54bf97a7e76bf34cdf943d26d8350e6d39f46f0cf09be5a5937d593db99a11fd4b0775ccb0caf68f502df0b42fceda69609c22644a3a370336d51ed3bac9331a4e37305a367ba9490bdaef1e0f69fd7f62cf58fbcbcedae82768718668534121e2486736c0235eebf53dd0db31e9bd7afd577ab8c61d4f7e1d4f3ff629bf302f026c1cc48372f6dc0e69b⟩
private def x49 : Box := ⟨(77,⟨[37,23,71,127,3967],[2],70409208621357,47,3968⟩),unpack2331 80 0x2bbeb9217d6b2b323afa944919aeeb6438b819fa14c71a7f23f576faeabe9f48ebe9c34904e6d2c17dabc3fe1e57413518b4187a19550cd744ded3a26e8d1d22062acc431c8d88c38beedafbafdd17ab88d58f86fefacc5f638e8bf6afcb068af9ddad39b9fdfc0bde151e589b5f3baf6db4e6d408678ec6930bf72d1538ff551eea5afe30f7bf2971a7b6e02a314db197c3b1b39dc6cebc591bc59e9fa9d5bf75c523d6fb6e4f5170dbeff84b3bf53bd49acacc93f3291432ba11d7ab57f2c9860a40db5637a847afd7af4b⟩
private def x50 : Box := ⟨(77,⟨[37,71,127,2851],[2],2200070733327,42,2852⟩),unpack2331 62 0x11cb2218e5682386233a572a120055dfd7ad83877b36a7c8afc69fff6a0b15f99fcdb05bf2d3ff90d5be6427aa386f51c9b89671af1e2f677a7acfa496641972e8310cb4edb6bd54f94435d6f5d2d7cd0bd1bb4f66fe8dea37fa61f3775243128335cb5f5d59d4d015186c6c2e0659d15414d77aed125b6db449bdeb7d74c39926a7fe7537d67735b5d46ff3b18de3f4ea8eb07626fca26d5d310cae3104⟩
private def x51 : Box := ⟨(78,⟨[37,23,31,283],[2],17268448599,35,284⟩),unpack2331 96 0x227421127090893da3b1654324fc8449f40de91a584546f469bf06de6fdc86a732a781c7281e387e9b36867f78753326e34985d051a7615dbabe8b7084701107c490c87c9becedbe11fad3c9c191f35a78d449e89d58c1b7d308ff016c50b8a2c3f1807490413cda358e4906846f75e639d3462376f0e6dbd927adf5fa0be1c51e1cbdf57f0c65e42597f2665e765e937b330c7a8d5e1bf7f3be8bf6b90f9ffb73703ca860f3dbebb6686f61ce3f44e6db0c7db9847ea5f0e7fe9902771bf34b0ce58daec416c2ddd989bfcef71544127cfe6cd3e8ca0b9a21b611afae1b067845f5edfd357f5c6c6f0adf30e684ca3edf5b6b531547d70df454b⟩
private def x52 : Box := ⟨(75,⟨[23,7927,18541],[2,2],70370071181037,47,18542⟩),unpack2331 88 0xa186459ea4224d78b5da7b60e610503daeb12dadcaa829a6e56850a43744a180c15f04eaec75b5662ebbc1d1b326b687b37ac16bda9d189279508923994314ac6ee5dd4a8e8dec1496de8debe59cb3204d6a57b53096a18a7b1bea8df34d6de88df573a3abb7547b39220a2fe9ebd78d307af08ed53f2dd85c5bb26d7413852d66229515aa4a6a5866a36b8dc3dad451f94c4117b9dcb08f0ce3424862a18a6b86fb43648372934129152c131d4f6b9dd5deb4c3db7666195310c094ed746218bdce8612413233a11452242e605f4c0a753ffa24551481c682165c9e5ccc75814f315d12fe81bfa9⟩
private def x53 : Box := ⟨(72,⟨[73,127,16381,73727,524287,5835007],[2],79228175942773224028754741709,97,5835008⟩),unpack2331 51 0x311844c431b990d0f46c983119245d0c46590948c3ed02bf8d786c5977b47a579e02b2facd7eb38afd6b5ef87b4d862f2baed3ea4ebe4be1ff3c3509c3f87f1d77f6e037cf03d44eb176ebe08b8a617eafebaf12172311a6c4837e02743f87f5c07af0ff0fff2dcbf8141b216e5f59cdc3c0ec85939fbf57e396ffcaf598bb7⟩
private def x54 : Box := ⟨(72,⟨[73,127,991,16381,524287,3391441],[2],618970048122189652533547011,90,3391442⟩),unpack2331 37 0x2f9398d33d46b7d47d6c74f1d65915fd7e89287c747d51b8ab976757f4595365436a370a7f125f4c248b99edff21ffe3babd7db5e2897aebce0c21d87bf4d9a2eb5ae9bb5e5376b4df9fe64df53f⟩
private def x55 : Box := ⟨(72,⟨[127,991,16381,131071,294911,429823],[2],79228357801920465611218608123,97,429824⟩),unpack2331 85 0xbdc2f5c338eaf6c724cfb1176ff1c57fc1fc707f863ea3ace49ea5fee5eaaff90fcc5eb11df834f62f03e35603ffc57be2aff95ff07f843fb205dd8a19873f3678abf5f9f00fd2413bf4cc97e3bfe7744276c741cf5efe8e8b5f8c3ed0bf98eac67ef45736f00ff41d7a5fae177dd942756750cf7a0fe9f64574c468eeb8907899386fa2fe01ff8084752ebcffe007cfd81029da67d37cf5fe2b1917637a70e6356eba23d867d74ab5429c27d7d9dd1f0cb2fdf47e607f0cafd67af46e2d7ebd311a2275d2d3171d0d7bbd7b17⟩
private def x56 : Box := ⟨(72,⟨[73,127,16381,131071,294911,364687],[2],4951770304974161237632596861,93,364688⟩),unpack2331 73 0xd7ac248cf92d7244faab39227e0922893f8e7b77ebbff90836fda4d7f6e2e7ff2c98673f981c2be3b8fba3d7c75dff88b2840cf8b8cd0f512c4b3ae2baff578222ebe711c12cac0d8f6bb7aeaebe3fcffdebe1c7b56bed38b6b725730ac8b7a9957ebc771598ad5677ef41f5d7f4900ff28bba7cab0737d4f026bcf03f0f3ff87ced36f3c3f9cf9f87387e36ce484c839f61328a7c3febd7fabfd857f61580fe93600fec258afae0fd4f005b656e590af5cff507b4e35b5c25ffef8face19da89fd73d49⟩
private def x57 : Box := ⟨(73,⟨[23,127,991,16381,131071,149503],[2,2],19342842001403497272275211,85,149504⟩),unpack2331 79 0x3ae950c669f46eb85bae78280ff33c5d7c46bc5ae4ebf7f527eaea9a40ff873a0fd59fa612c4de66ef7d6571c6bf91af59a1e6dbd17dabbf7375d3e1ff0ea7174118b8ebb38f2b1dacfeaeecd76fa8ef5116e748c46584f072fd2df4a459f7bddfdb71705724bd17f42ebf486c2a373ffa116b2c33a76448f2b2985b7544dce3ca431e51371e2bb185ba8ab7a161a6fca0efeb672d877099c2daa07941ee4ace8998c7fdc7d5cfd71f59ef4bebd35a132589cb68b94c283d655d9c96f857e2c44b7a7⟩
private def x58 : Box := ⟨(73,⟨[73,127,16381,131071,364687],[2,2],151116549551449254652059,78,364688⟩),unpack2331 70 0x147ac1f557a67b2476d7c3ba6175d7ab0c879fec3f6a4ff9ff5ff03f53d3c0fb4dbf9cfd839f1fe9849171595ed6987cb6afbfc26db0f2d1f57fa612cf384dc01e6da39092fb07c9ba3ac722ed947abbf6ef495e04c757f987fadded76ebebaa66d20474dced82977adfe61b686771e3d7dfaf28a61cd12ba55a25764b4b09ae859a896a987283af67bd2b5fdecac4beeb24b76c57c2f55eeaad714fbaeb1dadb1dd4eb75884bf5259eacebe9d760b⟩
private def x59 : Box := ⟨(74,⟨[23,73,127,991,16381,73727],[2],590297137475890608693,70,73728⟩),unpack2331 93 0x74273126577e023a2de44e4b9931a48b11b8d0623298e70ad0a2ed1c3ed69d2322a866c48fe5923d774b970ec3f23f847eb9b34a828be7572fdaeba8d97da9f5bbaf680543a37c86643ca70bda6f8a2535854607a24dbd2300efe817e240fe3f7e01fd6241fc6a1cff0032fe58facfc1fa7c3f9ffe394aee5fbffdb8d39ff81e7dea7d62c5a6c724fea1fac63fb394e00f529c24fcb9bacbd37c9ff13707a01aa0536fff0337ff970aebe2adafad2daf83029e83916c4557b3590c21b8ded44193e371a9823599888613ed5ee4fb4c7b1d1bb47e5aa39ea99b07ef210b6281b66d7813d3bde5e1e63a6ffb3abd9a2fa62998af60a5e89⟩
private def x60 : Box := ⟨(74,⟨[23,73,127,991,16381,131071],[2,2],9444810245295782030301,74,131072⟩),unpack2331 71 0xc46791a0dc65ccc6807572544dc6733400a806afaa5ed33198be8c8326e7ec4ff03ff0435f86cd0980de1e8f46b2a3920cd13120dd4e926bf37604b66361ba8193d31c195fefeaf97f9c492bf35f3d7f155fe110fa9ca1dd596bfc09f5c043cf983f352120d6923dad3d3e7c241b3046c6d83e929be7d46c88675d921aff04935874991ff3efe9f7f69ef5ed3a57cb4411a749da0de93681f494d0eb75e95b3d4b4262359745e7bf96a2968af8367ba7b67b41adea87acac15f56f8155d69890ca5b15ba2998ebb17eb4f8a6156c53274e9e64f4637c56a659e1948b7cca8f7a8f838951ecc46745aba375df⟩
private def x61 : Box := ⟨(69,⟨[73,127,8191,94207,4194271,4566271,16777183],[2],5316912652124698745057793706481321553,123,16777184⟩),unpack2331 67 0x2b59a8ecd0ee9c8e14879de8925436dfa147e0cd7e7ff878aed70e843cfb25bdf09aff8e8c7fca56bf1a1feab7fe02639f5443b61b39e1fd6f67fd18f7d4af5ef8be7c130bbfdd77c41cc1e6b6bdb1d75b092785c3f57ed0fcfebec6f5be2d79d7b8775f08d73f5de2564c2a8eec859d5f15fbf5dfe5876dc3ffacfd778d77ebbfa97da15191d0451bd33d7eddd15e2587ffaf812b2b2f5eec50c6641e8c6e32abeb867d8a3825f9619b8d6188ce88a⟩
private def x62 : Box := ⟨(73,⟨[73,127,8191,17837,94207,131071],[2],38685724883676152621662077,86,131072⟩),unpack2331 102 0x99d8b09a756b64907474c723cc9427ce479e783e0a6c6c314c333f866cd776fe79813b8743f211fe9ff9b02836275d6b37137db3d0e7cc87f4f076e7abc2c6fbbf4f89fd0363aeefdb8241b87b5a7e5acfbd71dfebbbb0f8d00abd389bf6e7cdb370270e6dc9fab837ebc3afcff0e67fb433eefe86a1cf3f0e73d42d6188c99072a3b75ae8877e426f52c2d62e9faeff3687ff94bf96faeef5ed7fcc3fd7a27d7bfa35639109f0db163718c46437e83a13e28746281f60fcbc5aaa07d983672f01f2d91dadeea1eaddea1eb16311be12388c6e00d8dec1e1f22d5a176c2b1cb6779302698f6bf9fafd7ebf5fb4a48fe992752c6e0cf53453c2ebae5a631c0846f666d0c4dfc8f9c0221c22b97b4a461a4b4085e5ebbc3899175d15116c8ae85d7c9099296742917d0a5fcb7e5f9af49⟩
private def x63 : Box := ⟨(71,⟨[23,127,17837,131071,149503,262111,524287],[2],324518798259048260627506081268541,109,524288⟩),unpack2331 83 0x8c91179ccf136df3710fea5ff2521e7944df0f6879931d1b9869d4dcf3fe227df4f0e01db920c1e935f59bbe142bf1d79e1322188c91f956d6940ffc5d617f29bcf87c3ad4c8a3fcbbc8ab53227d8a0787f2116c75cb3312f908b4eb1c6233194921ffd95e5fb43a43fcedb4030f003f438e592bb3a151fabfeabd6a674f9b81f50389c9d21943350b763f59f03a9ffc0f41e5c5d896f2448393227a32ce668a9c4dc9c64ed760cb5787df7fbeae5f572bc4de68187c1b183f1379f879ecd6215e5131199571e5ad11f96c0c72eb5ef97bf1cbc3e5e1f2f0f97beb212cc4776e610f9b90c3f9c05b84cefef41f7841f7841⟩
private def x64 : Box := ⟨(73,⟨[23,127,8191,17837,131071,149503],[2],19342938383216066229571683,85,149504⟩),unpack2331 85 0x216e4ceb2c2742a47a5b988f137f1a473abbf257f17e11d7de17e761a7026d8735eed4907eaa720c3597eaf1d74f9a6cdf7a8962f6a249c4dc221d70303b6da50356ec503ff5d616b1e5124876dc0f5187d4c1ed26f5bbcc2adf03d4a0a8f175c9e5c9ae4b0c46ac6463b269d2a07e4729b617b4de3d65f89bdbf8e55b619cbc06bf66bf6797e56d94bd6ed44f8ab2ec8aeff59facfd6402aebb78faa767a2afea0a8ca913bd349a9b49af30fcc0d86f241b523813ad988edf9683de70cc1f9c3d3373f4f30cc8798b18e8750546a40ebd18dc8750546a08dc6e62d1ab311aa19c7a31bf343a9481ec5d167d26a5a0b75a175d884c78aa867bdc7da7feb3eb9⟩
private def x65 : Box := ⟨(74,⟨[23,73,127,8191,71347],[2],288232329949983333,59,71348⟩),unpack2331 98 0xf4529a23a4278c923253240fb7057f5c7cb876d8766dd54d86233a2dacaaca469514314c74d1daa9d6a48bba96eb535d4931188d431bb22aa3471b8d4cea9c337cc3b3f43e66fe03f6b27d71f0605ce05436df50fca1fe0132e3591f7e0fc5fa7f87937adbd7a75673af0ffec4aaf2489793f81b7e9e32d8cb8c466338a2f27ae2fd75ebd26bd3f2c9afca6e93305afbb2f77a82fbe99d7dd3e1e13f4c87fc000b90ed9bff9ecd16faa16b5f4b7ca3b70bdd57cb7b5eb1a971d2d3b162ef74597b4ed6e622e17c5d753ae72f7781e6d7dbaafd3c3db7c540c54651e57376ab16bd6175965ac9⟩
private def x66 : Box := ⟨(74,⟨[73,127,8191,17837,94207],[2],295150909687697145987,69,94208⟩),unpack2331 80 0xb17948b002ae1159adf595813a19491c7958cd2966758cf16f563eb825fc5f70bdf45fd5a311b1c84641c0ff03f5d70ead5a3c8bfacf3e8f4bd8eb5cbae5926f38fe0f64cc311960dc6c8f90e83b43dffabbc7577d7cebecebe63cb48a6fe8c3d9331639323cbf3eeaf5f9afc97d649778bf45597b17652ea4d2dd1d7972f0c5d4fa92279646bd7dfd76fdd47bfb177cf0feb2ef5e17584913748c8fea712398abd7e8bfa2eb472dd7f3e895f49ac22ef6281f4162dca55fcf1dd8ec2b15afcc758b7⟩
private def x67 : Box := ⟨(74,⟨[73,127,8191,17837,105983],[],36893907224906861867,66,105984⟩),unpack2331 37 0x1323541ce642d5aee5ed39b46bfae09336a6543277334d92490603c876cc4ca40746f603e1996f68708c6e602bf2cfbb45c6c3d13bec4e839d79cde92f57a7afaffe4cfe8bf6e41a7fe341bd65bf2edd22ae067369cc1f6d87496dfe5c7ac62bfc5539a17bf29bf0ea611f736e0d27328⟩
private def x68 : Box := ⟨(74,⟨[23,73,127,8191,17837,131071],[2],9444857307042486336453,74,131072⟩),unpack2331 38 0xacbd0c468015715dadc33e37afbefaf46762fa2fbed1240fb4e1ebf7c1fe07f74f83d4151a6032470ebd7d69eba19df65742bb609341b1745e35dcfb5e3c2425af0d4151b375ba295d8bb0787c5b5e8c37462ee42893a2dd1b3e562d80d7df8d8c42346d16d6119ce9b7f4b8b3ab2675f7fdadf⟩
private def x69 : Box := ⟨(73,⟨[23,73,991,18287,73727,262111],[],151116452108202711424447,78,262112⟩),unpack2331 64 0xeb61240f95b14d36dc6dd36dc8ff951ee9946befdc2ebc2b228bf4d5fd65f76e2d74ee0dbcdf3540bf2feec4bfdf707fffcb7157a346e0dbe6e178be94dcf626e9f95ccb3f09c473241be0276a784dc906f816fd4f8201f98a07559d18fdd736e2d4583af5b83db5c1fffacefcbc2bb15fcdfd57040f356f8723edf2e867d4efe528f5c9faf9ede07a4fc3e500798a5503⟩
private def x70 : Box := ⟨(69,⟨[73,18287,94207,131071,524287,2029567,2096893],[2],85070600147907782017531723942260461667,127,2096894⟩),unpack2331 104 0xfb0ae4a9de1b3f8e7e107f4f83d9c417fbb87670ffc27dfae67f45b8bf5c231d6e47850bf7b5f80fe0fa29faefeb0c7eb847f5dff4f6bf0f15b0adae31ff8ff5f5efef4e239597843118df5f7b34b3a77fdf89dac8fbb7fa733dfaeff80d2e8f4e9aee323a8a07f64efd075ef5f7f1d64b5cf8628921fc58e7fe7a1fc0dff1a87d0e4bf0ddfcaf3c368d0c5ff4aff848f9b863fec0b7ff50639fc549025c5b7e0e1c0ff9f81fb478279d4e604ef69e01fa7d5fbeffddc5f3539813bda7807e9f57efbff77175e83d95ed5f7ab3f08cd0cbde15df7ff5dafdf85b5d1bdebb5ef7fd78ac293b07fa95fd58f752fba9e3f29fec28ccd77dd8623576d2df42da⟩
private def x71 : Box := ⟨(70,⟨[73,18287,94207,131071,524287,1048447,2029567],[2],42535320358870705530961800803422565793,126,2029568⟩),unpack2331 84 0xe9e3119568e00a97dc38967cb42b99e07cff5cbe19fc920d547c14c39bcfabbd6ffda123e160de1e47e1e34c39be1fce1d89e60ec93fc3d927f5f67f7bf707b7372ccfcae4684246bb208eadc8aaff981e19e5a8e1afbfe5fbfbd3aaf166be386fd3faf0ea09f57af579e136bcfdeafaf9addab3eaf7f5ef97ba867afce9222f595f5c7dabd9f28737b7091e43e6abf0c7e76edfc3ce47e1a630f3f58c2e87a326745d493ed8075b85c37f576bf7fae1b0451c56f1ab42699d16baefca6687a6c1ca618b696e413bb1299adc2222675b9ec4f64311a01fc3c16c594b715ad132707af9f⟩
private def x72 : Box := ⟨(70,⟨[73,991,18287,94207,131071,1048447,1048573],[2],41538379640391483316425774029560131,116,1048574⟩),unpack2331 49 0xaca3ac733cf85ed705fa066c288e1e21eb6241bcbe8a6cc53ef4dd0e1b6b7f4421a1e3f86079fd09ff257f8af7c287f896f871f4c8a3ea9fd5f377d800af6b33d799463fb1fae3ee821e6d920c86d69e737d79c206d02a1bcbf06579995e618f687c8ebf8fe97d6fb6d3ce69af3c323bf52baf9988f9d890685c3ce13f687e1f5f7de19ff50f1e5ed6e394aebd0f0bb7⟩
private def x73 : Box := ⟨(71,⟨[73,991,8191,18287,94207,131071,1048573],[2],324518900463682608510342931093443,109,1048574⟩),unpack2331 63 0x32bf391a716507490de4df9ff273a2d80fc25d32623b656745e80f9c9c2fe67f3aa3d8e161d213fd33f5c6bf68d3fd35ff6956ebe1bc32837cfa06073e983afb3e350dde2bdfe703d7dfc31b9bdb003c87faafbefce070e7961e3d7337cdedc24790fb4d57e18fcf9ae1e3c45ebb5fc3a630f3f56743f533255d6af415d70d459e2a132b7835fcfc4591d3157f629fefa7ff4fed3ccc2311b8df0d672d667afcf9586232f8a⟩
private def x74 : Box := ⟨(72,⟨[73,991,8191,18287,94207,131071,524287],[2],162259604974954308157908094442817,108,524288⟩),unpack2331 81 0x11476c7244a656f334df378079a1e7d7fbdfd477fd0603fe0dfc87f24180546f8d3e61a1fb4f207c27afc3981276c3eac7dd7c62b2be724400ab0151be9c0f5d85537f23f1ebf0492901a99c6232c4906bb13ae8311b258e469d09e7434d379b9f027c7e7df381fcde7e818f0fe015f7c1e66e83a7653a0e07fc9af21fcf5fe910cff614a067f4f4ab6bd1dda48360b7af7daf7c8bf00f3537f31d0c6d8b51bff41fd07f4194866ec1fab17948716d764131dad5b3cf6bfc35e8c9b23ba8f15d76f1a6783f099301d7e7f5f3ecd3c984551988f46f3ed9e5119fd587fd73b0dc65e280aac2f596b0bd9cf4659475d2d617b7⟩
private def x75 : Box := ⟨(73,⟨[991,8191,18287,94207,149503],[2],4835726829936775004037831,83,149504⟩),unpack2331 70 0x8b2948b2bb522cf44d95d6a6e7b36b2322551cd64eb2759245daf8565d550c22fca68fd7b07f0a7d6fe5a29d7f1347e19a22675d32bbd6facfb5d6ac8c8e65245f59639e17a1f7b5efcf6c13a1e6c4ef5861f9fa6e7dbfc2ebf5f3af95fc9133ab749bf3fe175e44bf922eeb631a94a1f9feb7425447462ef629e1415b145f5cf7157add0a5ec56f4ced5f5bd6e852f75bfae7d13d02313b5c9⟩
private def x76 : Box := ⟨(71,⟨[23,991,18287,131071,149503,524221],[2],9903541438527546480088844259,94,524222⟩),unpack2331 57 0x5a1759ad07a3308c6231b8d4e8786e36b6a3ab7a1b84837b469ff3efbebfcff69cb3ebc3783c6f5c5ed2a3abb09a7e9f7be9efc235fcb3aa21d85f2fd7caf7b1d5f35f95df9f545525fc92fe43d4e64fd71f59fa40cff5837ddb4d24db708a8d96a8f55f9652f3c2d3dea15b19248d1d59d073d3ea6680df5d0fae56f0ca7bda731fc235dfc175dbe3a98ac6b969f8e5bb2bb17⟩
private def x77 : Box := ⟨(72,⟨[23,991,18287,131071,149503,262111],[2],4951780165224006164275309569,93,262112⟩),unpack2331 66 0x1218b23d1990b3c3c27b70e5029f03ebef8abb35ed399865766e2c4e96bbb402a13a2ac7234edb4e49ff201fce0794c3bc86132bf391a7aeb34dfca1f5efaf3e13a9026fcec4d376f9435f59a6f36a81f3439296188d5a6e3747796c3a27424e1a443afdf2a819b3d45770c577bda8fafd47e7ebeff2265d201fed4afb50ec51be35d0fe9f171b69ced9613b2740f5b84d55fdd15f7457bd07de83813a67fa0fe83fa0d9ae9562ee01fda722de1756ee21b8d0b967704d8bb016095d80988cb742b2d7e857⟩
private def x78 : Box := ⟨(73,⟨[23,991,8191,18287,131071,149503],[2],154743720535764750398033889,88,149504⟩),unpack2331 91 0xb0993a132160055c3176afaeabe18d7ecfed391fa40bc9bf9307a99a53cc3a4db987be1e25b6f0e71fc39f3ff86fd3efe9e94fc39d7ed6454307a6936c7027a188d75d16124c6b95c2936ffda714590babfe5ba8aac23afac79e0a2bcb40732b1ddb9f03e1f3ebefff22fd5f64dfc16f5e2fd66bd85fefcebe2f7d15df4ff5d1729ed08d5137cc74dfff5f7e352fdabfb5cf2792d63abaf29c31d37b6e9bffafefc2e5d7cd7e7d4cd88b176fd742b1f52f6756bca78465137dbfd7efc3178ebe6bf3afc12a769cfd9da96ced5ecc2e2c595d7d746f0f98f43178262c27bdbac33a579151a95038b161146311ba18b28daf443eb9⟩
private def x79 : Box := ⟨(74,⟨[73,991,8191,18287,94207],[2],2361210534807893990721,72,94208⟩),unpack2331 82 0x34ce522c5b20956234ec2b18913c0203370ad8c3c6a1caf9fefe7e1e3706730e6fef4edc59bbd82f57f7eb9bdfb43cffed69e737d79c206d0f97f0caf87cc31ed0f91d7f1f97d780fc6dd4e687fec2e3aec1715d9f5edf0bbb5d3a1593f0e4f69e6f639f0fd7e1043e21f85f897f3e19ebf7dff77fa7dfe9e94c3d96c02af616729e99b6053539bfd9a99276fef629facaec5ca76c0a7cc8a755d8cf5d82eb9919fcc8ab80d5f91afaf7fe52f386787f24ff003fe0fc2320fb1486e9904e42d88b2aaa81e62931b8d90459218d616489d2c2d9d3ece8cf06233a731635f9⟩
private def x80 : Box := ⟨(74,⟨[23,73,991,8191,18287,131071],[2],75558962690453213507799,77,131072⟩),unpack2331 57 0x1a5ba188f002af0b988d202a37a2a6f828be8ab0a4db1edda7218749b4fc6bbdfc387a6fdb81fd77fb0c45c293693f5ba7dd886c394fda43edda700f9c0f29d83cc186d8a8de8503eebad747aafa2a940f533474da4da3f846bfafd77866176fd50cdabfdea9c08a8dfe99d1bb3f3bea9f0c5916b743117ae8cc3b6e47485d8a8993b670ac5ba1ac33a1ee4c5775faff8171ad00e4546c668d73b0beabe5eec85f5ff30bfd05b0c46371a165c357df⟩
private def x81 : Box := ⟨(74,⟨[23,73,991,8191,18287,73727],[],4722407145134269104607,73,73728⟩),unpack2331 49 0xadd16245a118dcfb21ff95ccb3b7d027aebff25a561cffe61fff0906af4dadfd7c307d4f13bf042cd68fd97e18f0cf6de6e8bb7d5330b58afd7f5eeffce2e307d384fd0cacaa43de4330f43f09e8afd3f9b687fdb4e7b4de98a348a7d477ebce9fe45eb28bfaca3847f299fbf031d7c4e2e3079fc40152c766f3ac74cead443f2dbfca31ea3a7eba9f336953f⟩
private def x82 : Box := ⟨(70,⟨[23,991,18541,73727,2096893,4194271],[2],633825338835816334021979256489,100,4194272⟩),unpack2331 68 0x313a994f3ac311a475d57ceb83cdb634c9fe97af9b771e53afa75faff841151b82e067b4c1f293a4dabfbe1bdc7acc19f59d83e66eb163d781d91fac59e3865e8e8f5df7adf7e821e9f253ea2c46a5e4d685ad0ade15f5c5b14bba82feb15fd897acb1ff179f37e430fdebac3b6f84df4bc83c20bf00fd5ebd46f1d1bfa8fadde5a39b51bba8efccd17ccac76ae4fa357ea25ebe1d77⟩
private def x83 : Box := ⟨(71,⟨[23,18541,73727,131071,1048447,2029567],[2],20282415357622544972453609667747,105,2029568⟩),unpack2331 74 0x78a6134d64e86334fa2ff6ebf3b5c4def0ec3e2e066a3c5eb9d9adc9d6ace5ebe5a455c9eb8b657b7f6962ffb1ff3fb5f317eb943f2fd4da4ffeebdfd5f8134c579983e99b111327eaf7f757f52fadfd75f5d7b2bc3de9a67625b5a1797f0bd8fc2a3775e7e8ac7f54f1af5e1f3185e2fd16e988bb1f5bba2d9188c4648ebb2d8f53beabbac9e61ffd4bb1473bb6148535b9884576c2921f5ebfcea405baf73eaf5eba7dac5fabe7cc858bc2cc11162bdbecec69f⟩
private def x84 : Box := ⟨(71,⟨[23,991,73727,131071,1048447,2373247],[2],1267651050301171995477009693777,101,2373248⟩),unpack2331 53 0x6231b8ce8b0cc69ca35414ff30bd77a17b70c55988d35d165fd7fb37abbaf9ae5ebb0bebf82422d5ec57be79f007c3f4fbbdc4bf3b7fb5fa7e5f6ba7409544a231722475cb579916ff52f44eb943e66cbe5743cffdfd57d78fb52bd78fd50f0ac579b663019a563d7adf6d25801f5e71e5d7f553ef57eeb9b165db8f4b⟩
private def x85 : Box := ⟨(72,⟨[23,991,18541,73727,131071,1048447],[2],9903528003462779039914192131,94,1048448⟩),unpack2331 60 0x1b17988f00aa8c8cd312231d322ab020054cf28d6d7dd57e60fbb5c98756962bbafbaec1e7b5ed7e3ae1afd8fe5bbf4ff69cdbb58b1ac9c9cb2ba247d535d7d75f392feb96175deeb3d8bab2bdd61f5cc7da0f5e6bbebd74d7f2bf9f433b7ccd17b5dffba7c06ae2e341fbb525530ffeaef47758ba2ef29953fc4ad8ae2aeac273226d8b746d886232b27fc8b⟩
private def x86 : Box := ⟨(72,⟨[23,991,18541,73727,524221],[2],37779069259984751140023,76,524222⟩),unpack2331 100 0x1930966012133cc469ec2aabfb1f847f0fee12950cf288c469e2984d36f48098e1b7cbcbfc7d805c68ff2a8da19e0523f8145b745b08c4648d8bdd7985b730ffadd422fdbe43fdbe601f5e598d5d98e8ad7cfb0b3bd5938b044ac7b598f6c41c759647a7dd3919e623ce58aa0e2f27af35c9e172319a7f047e66acdd7a879ae82079b768eac5eba35b1d769f0b0fbb757dbae85b63eebbe38737bd68f057dbd7d84a16d8a785bb11458f251245ee97d5d6bc95fcaf257f31ae7b1476d6b3c5facfd67aa4235e4adcc516ed4bc09ca6c7c8b67977fe266d876f3d2f70b6d7a30fc2e1153119d16e5379189616f0cc7d4b159f2df922969f85c4fdaefa8e97672d57b2bd7fc8b⟩
private def x87 : Box := ⟨(73,⟨[23,991,8191,18541,73727,131071],[2],77371386323165236884589443,87,131072⟩),unpack2331 51 0x2123e624466a2a920dcaaf0a7aa2dafc75e3c3290f29209d162f60e7cc34e6db23e436ba21e58768587dbbd66f87fb454e62b0a4c6f07e6c53a44dfe0155226dbbc1e6d8afa92a987fd33b917f8ac3ffaf96645df97af94dbf61db35639f0bceddf913f244d585b322de57e897c33d3f8abe9137fd8bbb556f95aeec565ba267d6293a6a0aec9⟩
private def x88 : Box := ⟨(73,⟨[23,991,18541,73727,262111],[2],18889570663525236696093,75,262112⟩),unpack2331 49 0xe1544d3f26547ef81cd7ba6e56f30e4fd3736867d15a194c0c3e14a6ca5645202e378b429e986cdb0ed7304746f1fb30653fd5e99781b6c5208e2f8d022f27aca4f734c9209d54f752dab3baebd34bd512debbafd535fcafe7ea757f2bf9af89f6113e62440c5f3abc8e01556f262f848c68285365615fcb3aa8ce8c846e358f5d7fc89⟩
private def x89 : Box := ⟨(69,⟨[18541,262111,2029567,4194271,13565807],[2],1298074290924537491999099770289637,111,13565808⟩),unpack2331 61 0x11ae532cfac63bac75efbe5fbd7ac7de1ce66967694c923f3057a7af7f69dfb456f69dd59357e531cf6e899853eb3d5efea692f27da96958bbd75cc35b17a687b6ea1df5dc75e7ae65e399c8c1e55bafdedf9569fdcbb3a9dc2b1de14bd78c1a79b00f95d0c5fd7cb261fffb5d7d5369edb5e9abe687b0ee336be2fd75fa77d5369ebe09e8bf69dfa8b⟩
private def x90 : Box := ⟨(71,⟨[18541,94207,131071,262111,2029567],[2,2],2535302140818824796879181352733,102,2029568⟩),unpack2331 78 0x1eea259e4c594c917ed6aef4eb2874e670cebefebd7fcb9f5d7cb58d6b8774b62fde5f96b5f1a2fd75af2cb97da0152fd0ebd73ac74afdac7e76ff70e7ffb45e17457eff097f1ac7f563fe25119858c7d45f6a5e6de2b873bf61ca7e5fbe1f1a7cffef1abe1f4d5b5d63c8626afa28ebe9ebf5eba19375d1b6bb5124f54ff4f9b324832e824768d7abf151f306290cdd9643cbebd58eb5c9e5c928e5ba41e6a333115d658f28f5b2a3baed8527fd71715ee72473049bd84c758bd89e19cb4b⟩
private def x91 : Box := ⟨(67,⟨[18541,1048447,1048573,2029567,4194271,13565807],[2],5444518192638523862038369221513257932977,133,13565808⟩),unpack2331 85 0x11d76b73c23c7c95f5eff9843f984786d49ff36c483789a7f964363f267cdb120de2cf71dab5fe07e7e1e79ff94479b6241be2ab33a25077b14afcec053af2d457f6b56cec7eb3ee9d57f33fd075f835fc5c5caa61ff7ab1ef40ffa7dfa7f954e01f7d5afa2f7a9fbd67dd61fe60d229c045e10d6385ef6514d7bddd70fd2bf45b83f30ff41acba2a89e8b190735d7f36e9a839e1375cfd795d95d8f8f2effa83b2bc575d05d6ae82a39988bf1dacfdf687ff9585fcac2b1a64f8e6449eb7456362eac5d8b849f0be2a4ecb98a7d717e8bf0a7c6ba7⟩
private def x92 : Box := ⟨(68,⟨[991,18541,94207,1048573,2096893,4194271],[2,2],332307048346641565855611915058150491,119,4194272⟩),unpack2331 96 0x5ce90cb3162fd6124facd7d0ad8b637424319dc31d30b991bc30febbf15d2f24750711171e59aade81be299f5db3fd840ff5097d67d73d9141afc5afd7eebdbbaf7a138e34e98d8f6167ac768afe57eba85f5d438c78798a7d57fcbfefe18fdbd6f0cebbf365ab526cbff6bf63be9f02b7fca0ff09bea2d7f0207b7d7f14eb87ebdff2b1c09caf65092bdad38d55c26743897b1343e5870e30ed82e06707527aeebd8e21f36c79b0e63f7b28a6bbf78653c3b4fcffdb35bc3efebe8afe078bf867635675ecbc38ff2ddf96fd7bf7b61c0f323beebb8dc39c6e45e8d1c3dfebedd7e8b3c8ae9d17dc3e875fa1⟩
private def x93 : Box := ⟨(69,⟨[18541,94207,131071,1048447,1048573,2029567],[2,2],10633827914188267072854166424119862793,124,2029568⟩),unpack2331 86 0x10acdd57d612c5fcbfeb0f1d93583bcb71475f17a678a8e1ffcb617e425855827958b3cb29f96ce255fae0152e3981d8f40ff75df5fb5647ace1dbc81aa7908d87f237f4e9f585a7e87bd3e69e7a0264f286514745844ce7ead91984fdfd5c7b52ec1fd2f43da4530f91fed15873d83fd5c34fcffc32ae22d4cec78d5ff28288e9e516178e61bc4f27287514745a22671bf918b611be3e6577ed40836d9b87a7d43ef23987e13fda2bf7423873d8fea81f39ff4f70e7db1fcfd80d7e1b87e0dfda7cd3f36a1c741ad113386e3a0ff28eee913945aac732feb21655958e576c293fdb0d20715ee7dc3155ee3bd8bd89d8bdc1515ef0c8af43d1b25aef9⟩
private def x94 : Box := ⟨(67,⟨[94207,524287,2029567,2096893,2373247,4194271],[2,2],43556151165593644138560770047001747521491,136,4194272⟩),unpack2331 77 0x5651c232166beb72fc91702fdd7eebf9662b988d23abd6fe18e5d7f92d9596e51970ab7b7a2cbf7fc4b5e97af2d6bae75de5e06de6fb0fe2f578ebf0bf3891d5b1b07e40d83bfeabef8bd5c6d7dac769d61e7fc3e7f8ed63d655fcf1d53d7d9ebf4fc574ff542f4cf70ea39f751de0781af28467b557c2f9d21f3adf6b857bc3677432fdf5fbfe7087c5786fbaed7effd505ebc5d685d3fe5178b2b96741c13a34c741cfab2bed4ad770376b87dac3eea1b3c962f23392c56⟩
private def x95 : Box := ⟨(70,⟨[18541,94207,131071,524287,1048447,2029567],[2,2],5316919027712924115751113515227390467,123,2029568⟩),unpack2331 73 0x6b2e80e11d186232e661c748590974015547304c8b23e491f2e5d7bebdc472bfbbfd15e5fdfc0fab7bfdebfbed0fcc7f60a49bda0926faa5e11914565f32322c85ab8383db77b1ceb86caedd433feb5cd6da77f0f10491fd8125a3e8bf455f307cea075ec4f5f44fae8663dea19f6c1243f316a8b4cd472ccf15e871ae875ef7f5d1c47ae7e3af3ec74e5a042e04e62d3e164257af3204c8d37cc7f0ff629e60fd65e8651da9be45b0bec3eb9f5cb16c9caae182297e85985ade864f8608a5130cc8afe29558c46c87a342a385aaafccc17f43275b023a29e263229fc570b7857⟩
private def x96 : Box := ⟨(70,⟨[18541,94207,131071,524287,1048447,1141631],[2],332307311884036418232671712926537259,119,1141632⟩),unpack2331 63 0x6cae7514b6c468bf99c92efca577e52ef5d977dd77dd7f3c12542ec2c26b57ea3f53b3a8d65fc797dfdd2f2672e15afb91729bc3119a8a245b14c19fd76198f5782b97c07f21fba452d931eea2fd79fcb25fcb72408c848ce17645778ec1f8ebf2be70ffb07d3c5bd79c39f5b5a3d5db5f2bf9294e1fca70a0afe3abc3e44c13b635d63ba8bfae7f1a7f5b8e58e3e57⟩
private def x97 : Box := ⟨(71,⟨[991,18541,94207,131071,524287,589751],[2],162259451390056462226557059624867,108,589752⟩),unpack2331 85 0x2caeb11a6bb0c249af70fd7b5a19d5edac9d64ebd548b808b8ea56b6394622d985dd976173f97bb3e8d3b7b8a957d1561f1d1f80c3abbf736e287cc79be063c578fcf7bacbe187cb4c7fe6d310fe9cd4814fd5d65bb228119493af21e7a8dbafc3fadf5e542fe2873edffb50af3da4fafb7de43db96adcc513c533d2bd519f998dd4a616de9b9c7e18c3dbbdebc7d4aa8f2cbf694cd0fec5d82c6b99b515dc31cca5a7f459be3cc53d6f08a774c08bda04ad7d79975a6ffed290cdaf4bcd370fabc3ed6f1dadfe5971ebb7f9738962ed8⟩
private def x98 : Box := ⟨(71,⟨[991,18541,94207,131071,524287,1048447],[2,2],2596153148165844142474406360366691,112,1048448⟩),unpack2331 77 0x113a1590b191175220354267d6f5e17dd800abd867b457aaf75bf7a87b5e7d8655e62c5585f730bf4315df11dadf8eb32d7e56ec8c5641c5d645d6bd5ea3667c6990c76a55df75ec57edc4de6db89bd0aec6fca16671db89bc3e51599b5b3a2bff2aa1f8d7df1ec19b7bec4ac1f9ebe8fbe29967f71750cebdefd7a20f4f60cdcb2fdef84b7b3c25bedaed7c476b0d8968d8f58aaf78afafbf2fbf2fc933ab570b9785dece116702a80eac8b2e8f6ad155563118485a3862d5fa19c7f467130c5b15a322cfc5785a242dd59e94456767⟩
private def x99 : Box := ⟨(72,⟨[991,18541,94207,131071,262111],[2,2],1237941108399700711386846909,91,262112⟩),unpack2331 57 0xb57548b002ac3175a99cb4d63caa839efb800e07ae8212ee59758ac1b71379aa3b375971625a5f4264baf9c7326bcb15414ebd7fbaf62bad7a655ef8f44fcbfe77e5d727a92be93e85ac1f2f50fc6bef8f60ffbe729ea5f545d84b7b3d6e89762caac29d85aa8394de6eb97cb924c5b95830bebc398fb77b5270c5dbf2bbd49⟩
private def x100 : Box := ⟨(72,⟨[991,8191,18541,94207,131071,294911],[2],1267652232894542363959098878091,101,294912⟩),unpack2331 49 0x2ba3488984b43b15dc3afd0bfe023fd97e6e2f0271756a45f4edfd0fe9fdea198739b515fddede6c00f3b73f51dc786dc8785976fd207fb3d12afdcfd5294e19baeaf5a2c50ef2c70e1f38fd0ef57e764de70fc991bd7a387afefaf9962bf8d7941e753410c5ecad7b9f2d39a35abe8adf0cadfad566b2e2b2ebe7aefaf7⟩
private def x101 : Box := ⟨(73,⟨[991,8191,18541,94207,131071],[2,2],38685807230150388678726429,86,131072⟩),unpack2331 88 0xb0914a4680750155ca3d6fabadee19adfabaebdd57eebe5cbae4976a1dae4d7c5d7a4aee09ec32a459a8babcbd7580b5edea4eb257d263535f7ebac9eac9ae4d727a97e34d80526db5f5b2165eaa39935f816186c3ee6eb778653b26f398a6f3a0d64b165975eba2645ddb862f5806a00a84e85b20e595d5ff3157f46cbaf5c3873d4073db5bc6baf5f7e5f9afcea19edeb95fb92eb9d6c72e3ed6f59747b715556c8242e3862d5fa32f5e5985967e2b7e2bc2dc2dd33d9444cee7e4862d8e4862dec5b93bf517cb09085a98b76d⟩
private def x102 : Box := ⟨(70,⟨[991,18541,131071,423931,524287,1048447],[2],1298075043084902246192271113088567,111,1048448⟩),unpack2331 77 0x1ed588d396592046724d68899c33e8bc7d47acbfd457562e8abeaf51ebe1ea21f357dd7ee50bf760e7ff5f95fcfd50a87fbebf557b31eabfab67f90da37f213f875387fe9ffabefea87bf807cfa4e87e848370f55b98a27d83a4606bb242d6424f5557eaf87cb50e15c5e1fef52dc1f861ced9a73e6dbacdd51bafe1f69ffda7fafe177e7aef7f3b48b4f5dbf7510ebd612451f8c3ff0e931d7957cb0f694fb5e3bd43deafebd29457576171bc0cdec65fa3bc7ab7⟩
private def x103 : Box := ⟨(72,⟨[991,18541,105983,131071,262111],[2],154742821058974717017858069,88,262112⟩),unpack2331 88 0xe51a89e4725badd3756c50546c2ad5f65a483066e5741039ed5a733737cba99212f5124fba50accd5f89e5fc2b97d35b577579214916dcb4b340c8e42590d17d88f3fcff925f6124fca5f94a16ce2903e6afbfa6ffce9b357dc34918fdaabae696be21f8ebf5f597a391fa8387f24fef3fde1fa83afcc837fd63419bf4e6a34ff7ffdf3d5ec7097de6b8e3c041edbeae90ffed36fa1b42919baedd9ae96caedf9b454643d779d779d743bcda6d37f2cdeb9de7693662372862a0a2fdd7d75e1e662cac8baf8beb8be58ba2728edd749⟩
private def x104 : Box := ⟨(72,⟨[991,8191,18541,105983,131071,524287],[2],2535311217142591631347833941643,102,524288⟩),unpack2331 77 0xc465947b23ea66e4d1eba2af69cda3f709fabdc17c2a2bef1f691fd0b7e6d36fe9d18b7723930c5c8f5d1dbb4e6d7bd203f7d17f65142b8a3ae9f9da6d37e5edeb95f69c8f5f679ed26eba5e7699ab5742fd95cbcc465b243a2ed191822597d733191f6ae97e8fbf12fd77e8f1b5efb85ddeebf0b7562fe1ffab19e2bcc9e2bd6155e8f7ebecc57d7ebf385908c57e8b0beb92f69cffc72e2c5bcaeacf8ab7145ad922a7f5d7acba2aab3d2ad1214b584859faede1d4cddff9151a137fe188be48629dd18b7576fa16fc7558fab9⟩
private def x105 : Box := ⟨(72,⟨[991,8191,18541,131071,423931],[2],19342880801361640292076873,85,423932⟩),unpack2331 72 0x8b452a0e33946c46801576bd65f6c249ebdfed0e478668b78a000e17ae7eafff2b067a778d159a7ff5fefc896ec6296c906e37330a43ce6afb7855b9856d82919a0d8348c871f58bd47d651486de66cc1cff8693ffb5e6e285eaf1521ffef2ebe7b5dfb5a731ebd5537ffda149b46bdc3fcb562b2d5a8ed784a6ddef6d0b60a6bcfdaca5aecbb69b98b62bb87a2c59ec55a5ec266f8eaceb6176ea3b97e5f1672efeaefea7269bb214d61d4e5d04d909df9475afaefaa786517e89b214b⟩
private def x106 : Box := ⟨(72,⟨[23,991,18541,131071,262111,294911],[2],9903600410730359904139639779,94,294912⟩),unpack2331 92 0x623393a5fb87af94c735e165f4cb90f1f2fa25ed4d5e4d63b44906ed489bf5e2a3409a6ff03f0f10ede04fea1d0708ae0fd0e85d8fb5de8e9b9da00a62a32a435599dd7c2eb676a1d5478475ebb1fa2afe2d7e3d8f8ebf7ebe86e69f9ffb51d6efcafb4999da8ed5f95df925fcfcb26179ed20f5dea03de9d47b5870eda429ef57efa0fd6613313b6c5387eb763c7abe7bc2ba8ee5f97c59cbbfbabd9845f642ef89642a31af2fafc3c56c56bf8bbefdb5f3d7c7adff6b451eaf987ff5f9fabfbae3eb3d90aee9119cb1eb42b3862a341442259cbdff2857208ce8d5b238a⟩
private def x107 : Box := ⟨(74,⟨[991,8191,18541,105983],[2],36893985757316165259,66,105984⟩),unpack2331 99 0xb7988459e65289e0155d4f53350e6bee3f81fed87343869151903ebbbfedf6e28522a61aa730cf940c67ebf3efe9fd26ca2bed396914f0e348a6bd17f836ebd82e9bca80fe4653c23aee0b0f6a8d746887e6329c31d7f15f94dca2c8e78d35e0c2cdc69b6d448bfc43e61800e11143db70a4e6cdb00d8dcde290ed22984a635fbd373c775c5cea533a20936b0ed38c3ca34f0a408e0f961f3601500d5f913022673b5f1385b908936472a0a7e5d7f90b07ec7f09bf9347eb8fd715f9fca9adc72c7f2e39bf15a0a74a14af1a34c51243385d041295456d7b38252a8db208ce440ce1673a08b429b9166729be8beb3be62a7f311705a05c69b8476b1399e9⟩
private def x108 : Box := ⟨(74,⟨[991,8191,18541,94207],[2,2],295151537946230582499,69,94208⟩),unpack2331 96 0x11398844801509919c86395b08d53728b42977a257cbf595ace5d56ea8eb28f75e1ff9c3ffd8aabf95fcafe7dd4f8f93ac8c4b6ebca2b6b57e43cf32677c7db06da19af7d72d05e61c3eaf0fcbbf6177ec2efaf9fb57fb59b3ab8e17b8ebe6bf3e89d8b7257862abf5731184f42a2acf8b5f7facf3296b4ce5ae17544922baa249d8b148d35972a8675dd48ab92bb975c95dc9e5c9f57a91117aaeafdb672bab3166bf293da93d49890b8bd51dd142dcc18e62ebaf6ebb4f62e2f597c2ced684ec45a117aca3af6a1d029d51b7980a6a937722ca28d71d76546728fbad760b67a9db3a8b⟩
private def x109 : Box := ⟨(74,⟨[23,991,8191,18541,131071],[2,2],9444877411375576545381,74,131072⟩),unpack2331 76 0xf968d6eb476b402a8f91aae642d75347e52df54d7b0ceb7aed697aea1f29646b6f29bffd76d948731ea97ec4bd2cc77b505eb259d5ebd661505039ea66217c4ad0bced9cbb71d45d8bbd3a8eebc72eb5b1c954316ea126eba75d93c722c4a8edae90b729bc9cc5ed094151953f3118451dc7aedd408b771aeb227e1168440ca670dad9cef854f6422ff2a6a233a5a88cebe22672f54fb8c3f3a39548a8cbfa053a98f9f44dd4bdfabb2fecfe5a5a3b6277b5a12be07141ead0a78ba09cc4357ebfa6775f3286fb15d7c0f31e862db0b64e62c6bbe6322dde9⟩
private def x110 : Box := ⟨(74,⟨[23,127,991,8191,21023,73727],[],9444881503024480225897,74,73728⟩),unpack2331 59 0x1642d7fca3dbea8a3d7b85f557f5e1d5a1f2a93f6e050403caa53300f5e74afd9ae3278a879a8e0efa7c3fa6271bb70b8d1b19f052b5763b7a4863f89bfe36340a7500cd8e8d920c096e7a89b4e852719e5fbe0e7d39a80b8c1e70c5c6e43fa48a6f9e1fe066c346c6814ea48c5462f1a9a92dfda0e8df22c70906e1ce3813bc2f6503e00a6f9f5f61f69a01edd8c3a9e64f490c9869393fc4d87d477b29e9a7d7f3ef7d075dfbed0a7d1a79ea427c2939feba37f2f6bfc377d3eb0cad8ec1cd9b⟩
private def x111 : Box := ⟨(75,⟨[23,73,127,991,16381],[2,2],72058733398660131,57,16382⟩),unpack2331 105 0x1c959299e00d5d5bd2ad8605f944b0bd75e2a6e1ab488979224793cb304e4404e4ca18a75535e775535a3e4a89ae1d3c923fab245e99b7d5bba2de5c8a5a1d3c1d1426bd9e39d47753fb5cf75cff2cba725bedeb9ebc953738ff6751785f1d79b2a2becea94bea26ce1178568acfe8985a985ac92373a2551cebeff89bb28dbca6cfc7460950dc0f254580463a28a45373e3da1e66670950ce59d7b3d49ea4f932b17d72445ec2dbda966e34575907150329febccaf22f4490054cf51ad9e113f75eebed6bfd315db866ff6f0cc1aefcd7e75e2dd314cd5c3948793d506230dfa0aec0daf61dd7a9ebc5a67969699e5afb0dc6e80eee9de5c718e5e7fd2ff4b⟩
private def x112 : Box := ⟨(75,⟨[23,73,127,8191,17837],[2],72059092454032443,57,17838⟩),unpack2331 85 0x3a32845254d50470bc69da87ba0349747c699b03aab770c839e34efdd5f85dc4dec11e60e8f9d80a78d61c349cc568d5d6891c886f8d393e69b6dfbaedf308fafdddf57f9c03fae389bda4538d17d21e68ebf5d62c587fe1f1e9b9ffd6987db61e752dbc2931fe5a3d7c73a6ccc8e48448ce54224285c2218a769b55ea59d5d6f9b49be12986b707b6590989b5c925dcbea4f553f2ba1a4e30e931928ecd6bd2fcd36ec2bb5d1a7d592405500d401556ec75746464e6084546ea28faa9ac7325afcfeef190f46420b796d58e357⟩
private def x113 : Box := ⟨(75,⟨[23,73,991,8191,18287],[2],576473534881500969,60,18288⟩),unpack2331 72 0x2b188c225244d7208e26da5128335431cc29419c36a1f124135a9f923f3d332545680540552c32a639162eafa4cdb26cde8aabb5a739f9b91b183b3f8626dbcde1f87993f0cfad980fc27973a99937f0d4e6949fcea7a664d3e09336d81da6dccc0715183c27f22e36c07e154e4fedca001f3b26580f853b808be7505c600fae96f1cbae1b0ea4f30e38653ff0ba687b4a370606df3fdb7984dcfa664a9307b0e3b37d8a665e0401abe5a0d6b638d61aa6f73ecbe195f4d0fe47e709b968627abce5f43b4b746dac2476dd6852b47c8f1c88460ed548a18b08fb357⟩
private def x114 : Box := ⟨(75,⟨[23,991,8191,18541],[2,2],72059245839091611,57,18542⟩),unpack2331 74 0x4cc9c8669113394cd006a00ab85cc57f2608d8aaf9aa07ff967eaefaebfc9df921ca360e2505c63f9e130b8c7c3eaa1f93f2beca86ca29ebaa3d7e624414d36b439e02a66fd51d4abe9be99816bae956361d2433aceac6d7a9029edbcc052a83a37eb1cb55f4d6ab70b714efe54fd53ba1cd68530e57c338574121cd7c1284ecd5584e9ab6c4efaebfaa9ad0ac550cfb74bd12bf53af8baf23f565193b563997f58a2703a812a02abab25ad591d45c6f155b14cf4ac990370c46409c089d6628b⟩
private def x115 : Box := ⟨(76,⟨[23,73,127,7927],[2,2],35186933278647,46,7928⟩),unpack2331 103 0x188d62433cb108847953104ebd6bdce5e8f5e19be9ac0839bc5499662e431c5cb51850a43b5d46cbd530f6f0a563dd79625f2c4b0f64a1469b73745dd27b9826826b9df2bba6d87f162645d0a658a3e5124f81de5f775a177ad0ea731fa2fb5a73342fce8a61da3e58f1af2a8b3bf69c9bafefb1705d7c97bae3eb30b2eef8ae2d7a3b75d270cf68f3a99aba09d0dafa7ca18b17e8f0264aea3cbf2c13a13df2fc22c02af4124f63d7c186bc5ad5e6626030d8d0f05c6022a32a61cf6d36980d7c140d271f759e3565f1d5ab3cbd715ec737521e3f066bf0dd79c2cbcaea00a8de7fc2cbd7fb05a8c6c6c60db995b6761dfb1bd9330ce237faeffafd99067b47fd35d95af67a7ba3eb7b6c7e2e223304⟩
private def x116 : Box := ⟨(76,⟨[23,73,127,991,8191],[2,2],36031566160089441,56,8192⟩),unpack2331 67 0x2db129a602540750154035571ad00aa242d60d8a2bc46792cbf8aeb3f52051807fc9ad7e4e88887dab79bd48145a4749a68b7fc69ed9e4b16b732a01f51f388e749087118a3c3188d5a0dc6e4fb93672f65118a3c1c7a985722dcc516a233272586ad022e60dfaa18d8ddb85c6adf09628f74cf442ac8bb58667e59099b0cd1c6036376171b7b151b8a9bdc2e97ea0149fd2534ff5be87a48177f8fdb372d1c90252bd116ac7ce6521190d91a0fb253da12ef85b8af12d33895d18dfa32f1f2cbfeb3afec9b63e97c188deb0cc7d3d95e9⟩
private def x117 : Box := ⟨(74,⟨[23,1151,3967,18541,73727],[],36894208681233395509,66,73728⟩),unpack2331 80 0xfcb764775da2e32ae064252c3d3302491719446c14c7955fae3e8bf807da8e329a6d4feecd22e3731870546aa7f8a74d8ebf15fcf1d759f28c7a9a942749ed4c4f0db9a1fd72f920de7a07f63e41d87ffdbc57bf5460fccff84f2f6f890f0e47da1cdfa4f684c9bcd8e3e0e63e4ca29eaafc27fae95cf6814fd7be7b61968d9e5df9ed03f307ccfaf5f877eebcf5dfc3c7d77df0e21878718899c324cd920c1b21c6c6e04ff029fde5a7a66c087cc653868349ec98fe490669e99a7c3b791ff01b6c5dc76f565e85cbcfb68a43e6afc70f5bc578bb79847b07cd1f9f6fec3e5ed7bfb23b7⟩
private def x118 : Box := ⟨(67,⟨[23,127,4603,9343,1048573,8126431,1073733343],[2],2658455995869669986619510722953177953,122,1073733344⟩),unpack2331 59 0x2cc72ba2a77a56bbbaf9f3c03eba1dd61d59af1bff4f91117ac039111278d8e5ba227c8b88254fd3ff0e21f807fcbbed3945116795cbf00c4e4b17a0873fa1afe868bf5cf7fa1afd04bd6ff57ed8b697d5dd0c46f2b062faac7483442fa87f41ed95397e82e9f559105fa8d17ae7eb3dd125f59⟩
private def x119 : Box := ⟨(67,⟨[127,4603,1048573,8126431,33554167,880185343],[2],340282367401629828814301356556812291359,129,880185344⟩),unpack2331 46 0x2109e5923f6b584d615e1e461f5843cae82594b6df08c46655fe4c2faebfa120aebef2f5333e1fffb53fb46bafaf30cdf0b6d757987370ffeac9ac79d59f5477635711cfabffa7ebd8f65cc3a1c3e2decf55ad7aaf6b9faefd5efafaf567c0faf6cfb5caeb87abc3afc15a133c56⟩
private def x120 : Box := ⟨(68,⟨[23,127,4603,9343,1048573,8126431,33554167],[2],83076749948299050787620766151677257,117,33554168⟩),unpack2331 76 0x26e99164e6d9f81fcd4de4fe19ba887eaaff043f86387edc7c24f930182b7f06a1c222ff01f453f90dbfc343e1b1fe9b0f9a8df023433f0db9ff21e65fdb9ec93f00fe0fc45d6abb8a7ed0b87c26eb69246870cfc1000a806acde13563bdbe510efe58ed9e5448897eff85b4b8f2bb067c29fcb3215cd12c23264770889fa0a78d311848e4ec19f57fa87f418d2dd397e83f1cb105f57f23174feb9facc57892face04a67618d3f41dd2c5c57d5ffd3f15f5cbeb3d8bafeb9⟩
private def x121 : Box := ⟨(70,⟨[23,127,4603,9343,253951,1048573,4194271],[2],324518604090739239721322796868161,109,4194272⟩),unpack2331 56 0x29b8cc431bce669d4f1931d323a2200554dea5fbd78785a3d7df8c336ccc1b5797bd2ff84d49c26a4f04325d191c9d533d4b57fda5f77987febe3e8ad3f375df7d7b69fe2d879dbd26d7b3f6e649ffd84eaf636e2c584acc72b35fbe5fa7cacadcaf5123bb6bdb75ef5f6f5f175f61a6f99f8acb1bc9aba12769e9b716fb4920db71c3e1ffc3fd8a066e86c5219be3ca43b43f1aefc188d41⟩
private def x122 : Box := ⟨(71,⟨[23,127,4603,9343,131071,253951,1048573],[2],10141208795706639578013318716961,104,1048574⟩),unpack2331 84 0x619311bce49967a1839bf03fa99adb7499bdb494226b83bacce75f95d7517585b3bbfabfe89f5cfae7d441feaff57feaf912fab5f68fd5f7c38b75fb6bfb8ddf57facceb1ae9f52f8adfd72ab6473afdeb77527fb6d448ec790f6ff971bb17c5909f264fc265d2f7bed87fd0fbc1e7a7328db869d0f801fa739909e8d91431981002a171bc0fa4f1718a5a6d814df33f370cf74db499fec58ca399469cdaeaf5ea377e9febeb5ae5ebd1684f5d2a41e40906d6fd813dbd7bd7ddd7ec3d58e7ec8923555c5595831a6711672f7d9d55a23df96b1550cc86e315abf5f⟩
private def x123 : Box := ⟨(73,⟨[23,127,4603,9343,131071,253951],[2],9671438035984752208967157,84,253952⟩),unpack2331 94 0x462c9d754ce34708cc59a8b2c14b4950c483368a2faee342dee5faebc7c5e6c369bd26d26657b6fe4ef5a64b77098e6790e6df49ea9b4e7f54dea63f92b7560d0b6ac1be6d23f53e370a2feb85f6c349ffe8bf820015617791d09390ed239f59db0499857f58fb60535f8bb43e2887a9691486936bdf57af998e52d368fe8a1cfbdc05d77f5d15e9befdfe6e0fdbfe1cc7db0c7ae55f2fc717f811fc27907cdb30b8de2f4df832a81cf31e9b6f99f9937cc9d77577f0ed86680b43cd27f0284f4df6403e50fafd7867e2fa345f9180793a1620dcec1c3b3971a3cb28e8db78aa30bee3ed70acef8ac77385ef78985d2d9e5bfcbce485eaddfcbbfaf966359⟩
private def x124 : Box := ⟨(75,⟨[23,31,127,4603,9343],[2],9007332760774827,54,9344⟩),unpack2331 104 0x623648894d304f5712132a459cb152345f45b8587576ba9af4b51ea896562ef64dc4c04029dae8d6eaf0a829fcefa77e1ff7ceaf220661e36f267a87cad36a06c4ae1ba988272c78f89bb30f05914e108afe1940af022e8111013d85b797263b629c8ac51d74b757acbfb2bf6722225fc9177b072e4dc1fb28c8ce59589521dac35105b6a4dd05d4ed3f00a947ceb16ed2b171926137324c23ecd3dec125b59eaaf5961151b9b0c92dea9cb4e1fcb3be5ebd7d653696dd49ed49f7f089099c771c985f9320bdaf35de189099f7c74ffe9ff9492f47f00867e560cf54e3d63f817e2f55dd46cac8f7587d49beaa6b1cc96bf3dd1fea7⟩
private def x125 : Box := ⟨(72,⟨[23,73,1151,16381,62983,131071],[2],604466196393140486421741,80,131072⟩),unpack2331 99 0xcfb226334a4c33f1b1a1e6d1449da7270f93f5ec5eb722fc0fff27dc756ba484658a8dc3923ea7d33048f69e6dffdfe85aa6fd30926cf2d62ed746bf15fe21e7fc7cb98f5731f5438b3cebed319e7dc17fd75fc9758715c1f50bfc57e3f96e2eb9faefdaca5afb5bbd3aef96e2ff835f9afe2bf3c4df7abe8fdd5d7e3ae1b8b89be057c65f95d65eb2933225bc56f1e2fd67eb3ec088baeb38ebce4ec08af76bee369db8a3da776a4c2f6d3ff8d08b0394ea613e99279fc3c9ff3cc9f833e95afe3ea2ebbdf7b439410d4920dccd96f6ac7dc8a3e0f46b7⟩
private def x126 : Box := ⟨(73,⟨[73,1151,7873,16381,94207],[2],2361226519763258055309,72,94208⟩),unpack2331 53 0x1d68605bb3bb7409a5769f21e484c89c0fd62e259e16eb91a78e5732cf5b8926bdf675d0ecd75e92fdf2eb728d1ef902fdff5ba867f7db8bec2dabefdf6bfdebef7aefbf5ccbd8ebb58f30494c89cb18bf546fb24834fea7003ff005bf0b70d1fa83faaf94b4f686e8cac90233fd3ff57ff4ffd5facbd63329ccd3d83c965091dfed3faf7e2a37db8847e77fd7⟩
private def x127 : Box := ⟨(74,⟨[23,73,1151,7873,16381],[2],576477437499919701,60,16382⟩),unpack2331 66 0x7e8523cf347aebb4f2c39a81ba209361da4208353f3f0f6daa48d118954d2186e323d1950504a5a326b79c283ce1415643bae935ef3a5a04bafb37d17daf5e1c9bf30da3ac7ae01547c8d7d4bcfb053bd78af4404f6aac3f3ff6b7fb5a4df91ffa0457fc8bfe01ff09fca6c0a0846fb7337d750a180c136193b21183372074dcc7f5457f3f5c06c2a37e0603573830879b68febbfec2c634ce8de9024caeb883a9f81f745cafb117fd01f6420f5b8b⟩
private def x128 : Box := ⟨(76,⟨[23,73,127,1151,3967],[2],2251995788348793,52,3968⟩),unpack2331 75 0x450c61129a27e56c5364260fb0046a79b99b8a8db04dd5df0ffdd04d002af597ad4218a7a96e16f2c56f32a6fda6de4ffcb669bf30faefbf369d90e6b4dbc3c3b4546e4054f90b4f46a6d324efde51f6fcaafae7ae96e87cb686176be0a6d0ca6ce51c737669ca8b22722d91395fc71792990c1663b6f6475fea57345606fc73bf95308a8d8e7f5c17ec0de96e9bfdbfb209137e4943b56c73547f08629e68f47fe2ff3bf8bc546f17433d4dd4f0510ec2b6337fa9f676f5113d8734dd753db0e7f8a47⟩
private def x129 : Box := ⟨(76,⟨[23,31,73,127,1151,8191],[2],144146463971089959,58,8192⟩),unpack2331 60 0x388c4c479c9adcc4695b18dc6731b9d198f3f334fda7b56c52be2753361fe51ccd6ed521cc5c63e508c60d50fd37287fe98ffeaef6e709bc7aff4b166bdf0546fa61c7895a33fb39d7f6cffd192552483240c0c8f04ff58f7e25ff7bffaf79f37fbecf07ade8df15d89f1420f1114f46cdc6110c656a35bd3ecc00aff2db6603609060fee2436feac65f197ad311ba7bc8d597329a7241b60ffaddade1c08f475d1ecd1e27db7e6d826ee8a27ee89f45dd22429cf46311a9616ea0b988d642b1ea33e89⟩
private def x130 : Box := ⟨(76,⟨[23,73,127,1151,4463],[],281507358020353,49,4464⟩),unpack2331 55 0x70ccb429f35a1c47a3758232125a6dcad0a7cbeb39629efc37d0d943d2526e1b4a2e866d3c5b1cfa9f92bd4a6f6296d8490694daf150df4a6e7f61e5fb1f2a0e7550470a1a5061790b6f9ae0661b6f69df987f5b933c30a506730847a25a791b197433c8751a87153363a334bdfcbb07d95bfe007d83c9b87491f1aa3f01fde89e1c5a14872921811e4230bebaf3beb6fcaef5dbf9df44b⟩
private def x131 : Box := ⟨(67,⟨[73,127,1471,63463,131071,1048573,2096893,18874367],[2],10889035997893057951929847143059805711567,134,18874368⟩),unpack2331 73 0x3128c46e491a0cd3b69b171a461f3b63d3c6371b8c46a731a18f127d3ecfe29d744ad3f87ed39be4702787627cb1f7f81dbff81db0fcf07914c39ec7fe061e1cfb73fc0e37b87d0a868c1cedcd0fd7c0e82fb9bed3e79eca618db4f9eade8a483737d14edccdfeb5ddc472a90e685521cc4c7e436e87ca3eff036c6e3acd169e76c78af43cd876f41ef6cdf0069edf33d171be618fa9241a1cde91c09ea2cecd47bfb4287d43d2db3e4744b4f46770cf0d0f595e3253a410e7871bad5b041eb507d58b3dfa8632c8c468534151be43d00a4ea9fdae6f69cc6037b7899a7b0ed8f737c81e2a37e41a6bb793eb46b1d4f09b2715cea09ae4e5bbebd2baf2d7a1fb140ff4ffe9f⟩
private def x132 : Box := ⟨(67,⟨[73,1471,63463,1048447,1048573,4194271,4681727],[2],340282401428903035152596131757738218779,129,4681728⟩),unpack2331 46 0x89b8cb64a772c67158e8d56123b978ba1276290c7a9e26e3a4871ed69e66fab8924a708729e11bcf087e894c1a524834332dd7eb3c3f3cfeb288c7f08904eb58b841c87b43afeb5f21f68dc6991b5f17af8af6c82fd8cf8a6610fcffeb097137c9f03e03039e1c3e7ebdfe26fc7b60f3edeb721f8f0fe47ae35289bfee8b2476ea29ebbdecae875e1⟩
private def x133 : Box := ⟨(68,⟨[73,127,1471,63463,131071,1048573,2096893],[2,2],5192297255904662740073276326964409,113,2096894⟩),unpack2331 88 0x35d10dc6733c311b46e34278cec59da9b17180c3cec863ab91e24fa7b37865a7e5ef9c0ffd3f9a1ec2be5e9f81dbffc1b7873d8ffc0c35e7a1fd8c3be0732fb7ed7e6d3e6d3ae5eb85915bf7b73362bd77df54872c4390db9be5e3d70ea668653cc1ede87a4fdb31f69f9b1fb4fcdb1f5655acacd1fcbfb30275ce2797474ccbc2e7f7253a33d70c0ebc075c302ceb2747234d4e1fff89a6efb269f5f8a2b6717eaee9d50b58f5be1b729f90055eb87c588bbbac63f4afc23eb87f00d993517eab2fd8bc43db475bc75bf559d01f24dc6a7460d8ada8ed4e1feafb1c1edf45bc5674a770cf580fadfed3a0b5d1591977e7d63b67580e4a18cbac7504⟩
private def x134 : Box := ⟨(66,⟨[73,127,131071,524287,2096893,12050431,18277327],[2],680564745485632857452632971387883343811,130,18277328⟩),unpack2331 37 0x62dd64abfa8723ceada650cbba93e3ca3bbd2f87dbfad68570f41af7afca599ec77dae7facf1e57fd0dfba7bf0d80fd604508bebaaeeebcfe1cc7fa2fd88afd43dfa6f4faf873ebcdf0361bebc7aa05b5edbbf69f⟩
private def x135 : Box := ⟨(67,⟨[73,127,131071,524287,1142333,2096893,12050431],[2],42535298920068532939878931974267076569,126,12050432⟩),unpack2331 78 0x4f94188ce8a8bbc301ebaccf5d15a7fd3e0157fca57e48373025bed46ebdefa49068733f8a439e1fd71f628a980de6f3d26b5b84fbfd3d831f8ebbf1d083980d86d1c09deae288b448a651caf60a5eaedaf5d2d6d89f7af63fa0f585aafd763fa0e6c350b671e8fb7cfa1d18a7029fdaeff980dc7b2ed9bce6fec3fdbfc365becd0614dc6f2cea29fb73321f9c2a3ebdb2fabff0feff9379599d6cf3a5af5d622d7e3fd722f5e1ae0fe9d90f51cfbfa7c1fe9b01fe2f9c23c3c3b35e67fa7dcfa643be9f28fe2bd4715f5c1⟩
private def x136 : Box := ⟨(67,⟨[73,1471,524287,1048447,1142333,4194271,4681727],[],340282428064676573187083101473901021499,129,4681728⟩),unpack2331 47 0x10bf81ea89bf10fafd56bf612d7c77f207fcd83e8c8b1cf90d069f4fb7460e76cea1072d3dbe385a7b7c1bc69cdf6b79767ca1053e29823cf361e65d9f288e79b0f3ebdae1ce39f5387b9e939b56feb1e6bf69c9ff5297f9ffd3e5f6f1f053e8b1f95ffd511fe4247c31bd376b4ca7801a6f0ea89bf0fca7027daf575f0d7dfd78c5c171937d83⟩
private def x137 : Box := ⟨(68,⟨[73,127,1471,131071,524287,1142333,2096893],[2],5192297662334302561838817958805529,113,2096894⟩),unpack2331 86 0x71da725400a84fac4e679fa713cfabf97ba78cc3d184a6719dc13fa822323c8ad7e9f7fccd7f8fab1b28194fe07f0f1b022da879da45c6da3053f4fff50229b3ea88f9be4131f9a1b738eba6ff3828edc0a5c3c3ffba0ef84d711749807ebddfaf15d7c1f970e489ced22e36d16390fe2dfd9ca561fcdc9afdc2cd6d3efb1a67af6ff3b6037f98367087ec52473f4d8fe602e328ebd6eb744577e522f87ff0ffeadcbe58ba1275f0ded398f5d6386fd3ee7d334f5f77df4f947f15ebc1e9300fa4c03ade582bd61cdc3e0df5bea3ccc39f57fabf5d9ff683fb41d4758575df⟩
private def x138 : Box := ⟨(69,⟨[73,127,1471,131071,524287,1048447,1142333],[2],2596150069260287729537092818973491,112,1142334⟩),unpack2331 71 0x8491b84574752401aa04b3e90005426322e7567964bf8b12fe7c09c34993f37b147b1cfc80e8df5deaff0487fd7b2fd53fda677c3e6dcff80d87ec073cdec043b7c3f151a1b52470243e7fac15d770fc2eabb3a1148bc2eb959d84ca19c2f5f6d37c0eb426751fca2f5a22e5f9b94dec86c5a12b7462d099c33eaff57ad11715a2bf1512322eb14cf623b50b781f9d296c906fcdcd37b73ec1fce7f3c39f379920c11c0822d9e1be2bbf8a0e6814fb0dd42de2bab245957e9b014f986d44ec0c7a33a2138c468770462ef811a67b01c2d93e1a3dd76ceaf0231d66bb672f87a4634783632cc81b8dc7a32745a7⟩
private def x139 : Box := ⟨(70,⟨[73,127,1471,63463,131071,524287,1048447],[2,2],1298076170966951634607870642041009,111,1048448⟩),unpack2331 91 0xacace371bd1c7a32d46e309e801aa2e9e4ef40054cd6a5ea2cee4781f27162e1ebba7fded71ef70f6f2370f680b8f59fc27ff2bf0f6f234c46f4287762e57ebbcbd725aeee6233a2e8e2bc9745d8615abeea3673a76cdc6f6485741cecae675991a67d77fd6f96bb86623213a2ea18bf9d7d1debe80d7c3656c8aebb904431a1d45189232c82218dc6fcdb537e73edcf0e7f03edcf87f3d7c31f5bd11f8a6bff68263112b2ef4cee467aca3a1ebbec4f197208863742061b8d188b218ca23567724af5963af7af7ab73a79176c85fcf44d6f99a5b919e670fe0b61fe44827e9faad8b8155f6bbfb0cc3bae874759c8abd15faf55da1a4adfaf1eb787491688bd0b58f6199d9f54ee8c431b08dc6184c91531186b165c77ce90c5a277ec90cac1⟩
private def x140 : Box := ⟨(70,⟨[127,1471,8191,63463,131071,524287,672767],[2],10384603836827642736631664542062687,114,672768⟩),unpack2331 83 0x58623709ccb3d0911d74371b92bb6cadfaae1cfb21fcc90f06950c11e09879bae375df69cdf87da737e63f2188d12aaf67e2bef0ecfc10fe4322e98e900f67269c8d3fcfefa2fe01e687d89f9ed0faf0f03f8783578f55da7f0fd9f54407f3b73fda1ab5a7f837c6232da732cc3ec1eb895b43e6435efaf7d780ebc315d8122fc85ec72ef6e07fdbf40c7e1d0ebf6ffd72bbfeefd7bb2f74b03c08cfb27a150a66e04e5136dfebfbfd77dbb97fbafc30149f1b289b6e7e9bcc7e18e17dd64ced5c2ecbcd36d87d51c2b968eceba198db40a66e361733c470c5bdb4b09ccd15a677131a8d67b41⟩
private def x141 : Box := ⟨(71,⟨[73,127,1471,63463,131071,262111],[2,2],618970361979359970330665391,90,262112⟩),unpack2331 103 0x599511d430c46f990917a3623c67420777642fe78348e000e4a436c7a6f187a2d53e423e70c70f8ebf17e8bced84df53ba6d857a65e78001f9394871e9bc645b73e90fefbc4fef17ff21edb89be4f81f0203fa660e1f00a5136db5dbaec530295995dc7d782d7bba08bbb129c3faf467afc89669d2daee443db117759f9f00360fcb4ebf0b1622bf2ad72129d398147dd6fabad62ef1fab9ebcaf049ffeb82d777d7bdd3ab3f9c3faee0baf7afbd7e6b464537608b6d77242ab6b27aacdc66604aabf947203fe6019e8ce8b728c96baeffdd06cc09437dd04f465d9124682b64813e571dac728d315ff7e9bbc1f9909cb1b8d1461fc16e3f2bc5538faa75ee0b0fcd85bee09⟩
private def x142 : Box := ⟨(71,⟨[73,127,1471,8191,63463,131071,294911],[2],633825919613405506348091109609,100,294912⟩),unpack2331 61 0x7c2748ec53a71e8ce879da9a6c30b8cf829d79c3cfa34cc46af5d111276ea38efb6bd571f25488bae7ff46fa856b3e2fb60dbf81ec4f87ff04981eb0f0150de6a77b1f6f60ca5a7ce3b4f9e596b2bdbf65eb2f9a1d96f8f4bfbbd2dc6d7c95effbebf4b0f4f17810ba6098fae7fa825879b887f628183cf35f833acbe187b4f97a24f0cc5d90a307e7ff7f8e432fc15d26c17bc15bc6a713ae4ef1d5f⟩
private def x143 : Box := ⟨(71,⟨[127,1471,8191,63463,149503,524287],[2,2],158456864020440506057014182057,98,524288⟩),unpack2331 75 0x3272890c8391156eed1d5794e1ffeb3eb7662b7d56e5eb7ac4bfa35d65d8f23f4c2699b8dc98cc591e97fc26edc23d47c1ede01c698aa395faf597af7f36d78335d3e1ccdcdb8457a787a0f59f876ffac4fcf4dfff2983e988c228a35f17f57fab88bd58383f91f9d347afc03fc3ff686d7b1f5c7d5d7f657f835ebee2e5f887e3d7bf2ba88eeaf8c3fd76588c5ec8fd4b47847ec2fd3ac99df0fb5c7d6616d8ae256e6257d70e52b4341fab3e173dd731156ebd6b715613ac45eeb9⟩
private def x144 : Box := ⟨(72,⟨[73,127,1471,8191,63463,131071],[2,2],19342897608161952443729871,85,131072⟩),unpack2331 89 0x2144eb19a01d405509dac90c6762cc09574edd7f1fcecaf00e3a32a795996fd8b0b13b8bf459addfa3b03f6a0201500d4b2d9c6e355f464aba3a0e304fab39960b8c5386c4ea89bf09ebf7a383aeff5dc6bbac3fa7cbf675c79f6eff3608904ae3e1074de72d29e0069bf03e0b8c9bec7c153e5ee5217ba6f2325947cbd33f2fcdca6edfe6e537b214c89d622bebc57e29733c03f57807ec053cc2df4d80a7cc37cbc14c5de0a62ef811646ab335a3aacb594c38904676b0113ab530aaec965fdd70b7b5388b2b3bdd9b34f7feacbd935276ffaf72bb5a15d59cbd6a649b6f62c5eccaeacfdd4e6d26c337cc61da922bc3291f7a9faba42e362151ab38bf08acad52fd675675ebb1bf44446e351ae5a25b1746d⟩
private def x145 : Box := ⟨(72,⟨[127,1471,8191,63463,149503],[2,2],302233059412956083322711,79,149504⟩),unpack2331 59 0x11cb2314c917626bdaa8965735b8b979a1ec3593cad5bed17885b6216d5d4c2f66d7c4d760bad6e75ac6237539a277efa8dd07e63bb5f3de18cc185fdbf7e78fb74be52fed8fefdf9ffcafc07fbebf7cbc369b5ee47ebbffcfd17fefd64e1cdc7575c1deac7d5fbd5fc3ffb93dd32c7d67d720157960b⟩
private def x146 : Box := ⟨(67,⟨[73727,524221,4194271,4632871,5978143],[2],10384595976418623116565558882449373,114,5978144⟩),unpack2331 58 0x5b93214c9147aa459b5a736cf5298e769defcabdcbd747be0536cc833b08d5685d352c2e6fdcde92bc091b1b6048c361b1b968b819e0a8c15c0cdb495a14f368b429afc3e6d0a7d516f9699b5e2759385e9a5c4df1c3e3f57c108a3b20b6b2eb93b789ac21d685383f2b6384bfa917516b8a1d6c52bd3d7d75fd7ea9a4e0dabbcf7609336233942a866df137f8f2e7⟩
private def x147 : Box := ⟨(67,⟨[127,1471,73727,262111,524287,4194271,9265741],[2],170141230616648375355525680833698115509,128,9265742⟩),unpack2331 81 0x2ca399fa2cf2874742cfb0ae659d7b1c1cff9ebe18a4e483768e0cfe8697ee249da5b1dbdb81e1fab86b67bbd780ebdf7f80795433e7dd77f5efe19ae67f34d0eeebbfed61db289bf3f29be42fe35af601f0b5781fdacaf6b2a242c9d38aeb87ae1ebb0cfd61f587aeffd51f46d944df9f94dfcfb5f0229a81fcd22b67d18da76fa723c33fcc26c1369fe262bf10819ffa23fa6bff6a4c11822c72ddb1216f263a0e7e587f2c3f3163b2eb87ae1ea3acfd6ffadfebbf98150a78d13ac85edea3b07ebbfd77faefebdfd7bf7484cec8fbd77ec5d1d5f0bb1b6ca26e363cbded8a3b1a3cbdec72fbd⟩
private def x148 : Box := ⟨(67,⟨[73727,262111,524287,4194271,4632871,5978143],[2],2722259528295999561133010737998219304641,132,5978144⟩),unpack2331 76 0x13e50c468998eb19e757d6af78762fcac546e34ffc8c574e6704f6b7afce9927fe9bffe5ca451eab19a769cfffdaf7f70f3c6b3845b2162ff10ca6b777adf5a176bc8a2a370329c2f6e1fa0d37ff4dfff2ea92fe4b89be7c2939feaef896c721190935efaf7d7bfcb2957e6bf35f9b35ceb8d2fe6d15183033073a9a1fa95fa155ebc917ea296df1361e45995d4623239512accaeb15be4bf6f89b0e22de54791662ea25116f2b11e5ca89e5147594762513ca27⟩
private def x149 : Box := ⟨(69,⟨[73,127,1471,7933,73727,262111,524287,4194271],[2],10633830356490282213129324627347352141,124,4194272⟩),unpack2331 88 0x59d3228d904791cb304dd0f05c6d8a69a8728a89bdf453fe0afc06a9c4ddec734de7ff0f579bf81f0ebe1940f4ee537b4d5389b9fb4a0703ca6e7ffd57f1043f5dff01bd8a536f448bf7294de4ffbebf0fc4dd0fc3db3dd981ffd9a123f57bcc381cb9365ac3cf2f89b9fc39f756b61f7feeffabbff5088054035793216fa3e50cf6c4c9e50b1bf361b14f1d9af46faf7c6a1cd0d8a71baf44688e8ba325af9323579a1b14e3758e8d11d14764b4c51de2358e67bba28e6188d6bca19b3f947dc7cbbd8f2f7be4c8fb8f2f7a4630b8dcaa57a63c746d85c684906c7f2ccc8848ee17a7f9822599ee9cc4b0d1d7cf7afc35f2cc4277d7e1ad7f0d59d852ba0459d172410e7a16c8a24afe859448866bbc490232bbe24813d022cb91ad95df124095df89104ad9146c11⟩
private def x150 : Box := ⟨(70,⟨[73,127,1471,7933,73727,131071,524221],[2],1267651663930341465244282725273,101,524222⟩),unpack2331 91 0x1c2ec8623391e6913766d0cff3e9aa0662418f29b537980c3f10fdf4fbf5dbeea272fe18ff87d73f600fea57e07fe9f5aa36391a32045a445c6d8a535f8a2a26eda18bf7aa71362beaefde07ff5f7940ffdca6e5201533968d907361718a26e3f151362beb1567ef039be9fd78bc0a7febb5039be85384ceaff947b6d944d9fe5373fb5dd22a304a86f89d5b3ce839fc821fea7fa88887e61ebea3da7ccb6d3cde63c3f87fe007e9997f01baf4b608b969f302a14e1fb0a589d0b3f947c47970f4db6f9e9995136651cb33daa399c70d8a62d628ee555252b30787413965f1e565fea26e9193969d91d55838f2de1862364e89de18e9d10a5be4c74463348d8ca9d37aeb5a2313bccc22e3d44e474672e39b28b6fd667945ff55ffc842f5e7eadf⟩
private def x151 : Box := ⟨(69,⟨[73,127,1471,8191,73727,131071,294911,524287,1015423],[],43556155112144887059559946525468400840329,136,1015424⟩),unpack2331 51 0x10e629dbe93449ff8138199bf0549b0cf3ca864d1c083637d44de5be2a3693070fcc3b4d0e7879b93839fc298dbf0cd0643ea9c9b14ff7bfca04d867f512639fc0797f83fd8a4813fa6bff04c7f86d5409ed3e669c14ffc8d0c2ffca481387cdc9a14f69f33439fa6241adffe2241a3832efd06bf7be7e13419fea5053fc27013fc26853ef086b5be2a8c13d27608e0c2f0f3726833e9d26c16ff9c1a79f64d241b34d8643e7e9b4d867c39b93619f69e66853ef4f7dbe13419fea4833fe156181fe98⟩
private def x152 : Box := ⟨(71,⟨[73,127,1471,7933,8191,73727,131071,524287],[2],10384642052513045931093647804273421,114,524288⟩),unpack2331 96 0x371987a35188dd832cf05463519a120db8140d4f9a3de850350bc6e6c8e64c48324291b6cd7ec517a460e7f418e6df0c7fa44c1ff137cf66b10828bf863e483791649f69dade1e521fc3ce7f57e3fafbf57df757bf241bc8f04fb4f1fb7d1a118dcdbc906f9995162c70a6dd3696c3ca63d373f68b1cc3ca0de7e9a443dbcb61fcab5373fcf361f9cff3cc18fcd86a143e2a36da44cfc19f2efabefdc758deff7cea7adf0d8a7cf9f4f64d910e6f391e9f680b8d23b6194901e7aa48e1cfffdebf3efe1cc80a753cde7a649ede7da0b8de79faa4337329b69b9a3cbf61a6e7aa0f70e539edcf9a9b9fac3afe88fe9b9f9eda6e75f7dfb415bdd65696c9ce82463192c422dc863463f1a0b8d07f0aa71ea9e510129d34f094f039a6eb75bac4e995e431198a3a6e34aecd472cf6b6485ce81ebe8d43498b75fa18f977d63d5b0439f564660872252cceef5ac85de4d66420eb9982ae8b2448e6be99dbdaf5680d7b809b8d062379d16235f9f⟩
private def x153 : Box := ⟨(71,⟨[73,127,1471,7933,8191,73727,131071,294911],[],649039165433494523373809206621157,110,294912⟩),unpack2331 80 0x3c26ca831cf4b4fb7a689002a87629f34d127fc5409a1ccc06e5430149f14f1a59aff6c3d131db38bdf4fd32a4d8679301b0dadffd4cfe158ff2037f0282e34d0676fd34d066be1ef387992dfc31fda7c9afeffea18f1a67e1b7f7f9b42dfb7856fed3c1eaf87cf80dfd44de73f49873da2a36d2524769b791fddad7eed70fce98e7d9379a68321f31d1b69a0c361a1f23a36d3c09fa2a606a3120d3a29ff15026873d25437a6549b0c879e3dd9f3a867e9f7e28470f30f13a88c7eb08284bf7faf0f7f0282e34d0676fd34d066bbb047987cc96f6fc0c7f69f07abdc3e7c06faf5597ebbe7b60d3da4830b8d0c854e9bccd354dfe25bfa11efd3dfe9ad7f0d7714a786d236a6fe48af8effb115fa180cd484636d3019c39d4291be90c7⟩
private def x154 : Box := ⟨(72,⟨[73,127,1471,7933,8191,73727,131071],[2],19807170600287716329212144883,95,131072⟩),unpack2331 81 0x4f23d199732c5b8c464e8cb99a00d5c623616590f468244e913767d14feffe86e7c16c906dbe82e304a8690536d379a6b0fe45927fc9ef7e831fd4acbfc131fc26b9fd806feb847f873f7d3da6e7ed23f80f477b13df7d3d00a96427ac9073735447e194bc866c3a3118c11518a21f4e5516627c251b6a9d2268fd15c794da9c61cf53fe129bc866c46343314ade166644a898e598ad6c9cc8a3c57711f69face91ccb1c3045731192ccec656456e711ca1239967a5a3bdada67af56a67b7b42323bdad4cfaf6bfc350b64118a3616118b6bdc531efc38904a13cc74ef5f67dc2be9a93da7fd8a2f47c1cfd3ee7e6043d226fff1367fac1bd7efbf4cd3ed3419d116567e5a6283096efbd7d7f0845bafaf902a80eac5568550546f34c3⟩
private def x155 : Box := ⟨(69,⟨[1471,74167,131071,262111,524287,2284703],[2],10384598723740049854033538323449681,114,2284704⟩),unpack2331 84 0x109993755f7b7da4dea5f35a7a7f57323c8f07eaebf1d7c26f9cd76bdff69ffe5163348d73123ce1d47c14fd0760f48d3dd5d57b092746cb2127d66efd3ebf83bf4cd7e577d0cbf7e1fff2f9ebe975f6d42fa3d1f46bbe3d7c37e9ff3b4ffeb35fdf1ea7fac917aaffaa0bf5922c2d4c9cb6a6e73fc873e2bf3efbd05951dc8fe575f2d7911111646572cca18445a8e8775ccc488bf2ce422e8c9a3b5373870bbc3e51979d80546ffd0b33271f4304d8⟩
private def x156 : Box := ⟨(69,⟨[1471,8191,74167,131071,294911,524287,1015423],[2],42535311149327468144232870779228980911,126,1015424⟩),unpack2331 42 0x2195bef46bc391a7adc493933e3bced2879da43cdcf68189c99dd813ea1fa857f5ffd38927d6f71e4c9f22d1c22f7e6d3692e26ff9c3d207b142ddb85cc57eb3f592ac999223117b1a07d7b07fcb67cf69a9c785bc8463a826c1d278eb533b20857ed77b74980d8fda115d167575cc8c68afb1185fb7b8119f5a⟩
private def x157 : Box := ⟨(71,⟨[1471,7933,8191,74167,131071,294911],[2],633827360994858633759201947763,100,294912⟩),unpack2331 90 0x18eaba8afd2000aaab620ff8010e79ff2e30819fb51056e12be8f946e469eea0fffb5ff75f88fd43f50fea18fded6bf70d70fcf64c77518ef970ff5df7aef57f4afabf62f441d47f15eea15fd7c896c3045ab0fd4f39f7aded9d0b5765c4dfd86d8bc764b16799d331eee2bedec2fdbd4e8b1b8d0cbb8e737b400afd5e1e070fc7c3f8eab7ccf400167adf7fef9edcdcb7d618ebe239ede6c70657ed787ced9c04ed323d975df28b3d28b6291b1b05bd8a636360e1f45fd0a7ed9c0d0bdc2b457c562be2b5f85fc5540cd1b1bbfb1e5617d585565f95c3e8ca7afeaf2942ccd170cd5fea8b1f2c2bf2c17af3d79⟩
private def x158 : Box := ⟨(65,⟨[127,1471,149503,294911,524221,1015423,1048573,4194271],[2],44601501041657732185572853058509177603320177,146,4194272⟩),unpack2331 94 0x2f476412226fe369bfcc7ec44c5bd0093eb6093b7b856b17403f97be445d7e812c241bcdc1c16cc46f26419233988d3d1ba0cf3fe1050ae2ffd0849fd41922fdf2fe037fc131dfbeddaf8d7f7db8bfa6bff52609e25d1411647ea1092becebefd7e355f6645dbe123fc26c33fd488276fc26c119fb0fbebcfac8d7847fe1bf4fbfa1af5b9135dd3b222930cfaf3df897452409e9c3da3453df1b5efbaf7bef8daf7dd7bdf71f622dd8b2d7bfdfde0ac7934d7c79262329204f668471acb8aefd3de537ed8fca6fed3609d7337bc4dfdb9c3fc9ae6f380f7cf4eeb8de1f1fe7a775c6f0e359c8b7423d7710449b014fcce1b014fe69c04f5f408a5d35cc59affa1afe86bae858dc611e5f87bcbf89204⟩
private def x159 : Box := ⟨(73,⟨[1471,7933,8191,74167],[2,2],147576058745124484107,68,74168⟩),unpack2331 99 0x3d1bd2cce5d6b2392caa38bf4b63a35af66fb49b5de5bb26e6e8875a1cf4495cbe9d7d17ae65836a6e71f90e38afb1f757d45d118b9616e14b85def1cca2fc2ebd647af2f4c3629cdd63bac0a7a0ac717e8962adc5c274adcca38015796c8c5d9591d755fbb17d1571dfc7275d9c97ed029d0f0aaf8529176729e053c5b922472a3adca52c48e53d63a5eaf01afbff4558670959170ac97b242d663e5a2cb11cac771c99b406a4c8f2c1dc72ab15b930b5fbbfe5a44cb42faff2c17af2c51d5a8e3c98afcbefb3960bd7b85b921758b3ca2f85b932e846472d8ad8e4cc7e582fe517b214bb3ab5ebd7c2bb8f2abebc5771c6becad1e4c9d591d2b163b7b3be989d1f0⟩
private def x160 : Box := ⟨(73,⟨[73,127,1471,7933,8191,73727],[2],151117871995237057237773,78,73728⟩),unpack2331 86 0xf326e34247daebcd294adf6b68054b57440e67561d75480e8c83384ac97acb1dd64daa75fa9b28c3d4d5e4fe5a3d65e74d998b8eb1e61a0b179d88bdb6b1d9feb3deb227464311965e85b84c2b91a26ed171bbf54de552f7094fe5fcfcaa2e7b094cfe7a681029e076b8b50db171b83f334746087e668e8c10f5f71a67afe5b0a1664c08ae6599baa043298b8d087fd41f150f8a87eaff7abe242e4ebfe69b400ff23dccd6acaf5f621073f4c796194ed6f0ff96f5ba7e88f5876c32999c3ca5669afa687e9bcda407fcb7ae374e8414fd3e41fe79faa40746c751f580fe6d30c45de3b427b8ef5944eef5944e0ac7acecc4650e9d9185188d84319d39fbe4e5b7deacf7ced3d3c7fb45e311a8f46646f3698b78ee1⟩
private def x161 : Box := ⟨(73,⟨[73,127,1471,7933,8191,131071],[2,2],2417900299789621806975861,82,131072⟩),unpack2331 73 0x371a1655190c66330a09e8d5b3dab1218ab3374c31188cb0ce8257724418e72d1d608b1304e38244fac46150906fcc156fe9af9e6e11c19c04401547f9447bd5af29ed39e9b9f1c19fb1c2865df5dc9027f93231fa7dc045f586b0ca86f99a38116f33807fda711c0fa40fbe9fefd3d5fe7ff4fd2dc448c6dfc5e8e0b67cb4ad8bf961162ff2d26091fc9611eb04e3244317f5e8b8db120db4e46e4e5a358c58a3f3dadccd5ed7f86bcceaf568afb0448b7ae88c75e741008ceeb2bfe86b1eaf7fa1ab3aebdd6e8564af26c5ce90d6e82618b2744331aebd311ab742746083af8586756ef22f4581ad5df71584e5c911ee158f53a326e3463e3eefc91311b8a⟩
private def x162 : Box := ⟨(75,⟨[73,127,1471,3967,8191],[2,2],9224790723900190809,64,8192⟩),unpack2331 96 0x31f29167966baebfaca26b4632f1f751ec11f22131bd61ebbfdedf973fb5adf5adf15dbe11ffeebedf73054f1238a9d366e52d29e6ec11849f846ff211bfe047a1f673fe9afdfa9204e07f454dbff5821cafc301e7dc397df7ea35efac9027f5631f5b5ffd7bdd70d70fb63653ec11ee64df38d0cf9c38fb537ce479e11b29f60f3cd4ddb9c8edf811b08a8d29b6683ea66f22c73eb95979cdb4d5bd770639f58d71aac23fab5f3e6871f37a4d82dfef56bfdc657d7d840cf0f94c7e7b6adfa89b991e921e6bf86039dbd3e3e6e4846054fa0dfc03f537f05867cfd6ac7ea7f45c56f5ee6bf722a867ed5c7d95d1f3eb157f77f1e87e4fb1bfb2fdddfb2c4aba2a86734351f6a789d59de176d6ea3d6ecb⟩
private def x163 : Box := ⟨(70,⟨[127,1471,9343,16381,131071,285631,524287],[2],1298075126470851633173596772131941,111,524288⟩),unpack2331 101 0x1c256a64830bbb91a57d13b6ceb8f866f5e283f3b065369da7d37e6c9dcfd216986752c918597cebed0777cabbcbafa361f2b7d78f69cdaf7e85b4bfcea43ff753fb153fd67eb3c151b69d80fbaeff71baf7bfaeb5e8563f7da73f65760abfb3d7afe85614b93989d3e8371ab4210c46ededd2609687f361efd079f0d86d7f3efe8af3b4db347022dea8c775eeffa28bf57facf5ebe5ac745d92d59e517116311b943a06b6132724183e6c543180d56acce583c462e5b1d684c2b71c99efd743fb083adc849e22efdfa61ce356d777bd88c6cde817f0c4d94f67b1cfd3ff821fc3983e1e63ff3d80fe75f80d36525431e98968fdbaa00b8dcde4300746548b8dc81aa262993ca5364fa6f84f9f9810e7c03e9be1fb73c03e529a7faf779b6e9b8d2e9cc8556274297945408b59ec28542cced9d433b1b054171b9c482645167623e62d141ae39⟩
private def x164 : Box := ⟨(73,⟨[127,1471,8191,9343,17851],[2],590306888550831331923,70,17852⟩),unpack2331 73 0x763d6c3dbf7d6784636b6a740746f903e1790ce9b93fae7fd6fbe19bebb5d8fcc10fe1fff9848fd3e9bf3314ced7ad0bac5fa40e4f5f9d21f3e9cd23da120db72dffef7fa7fed081fd5d87f363fcdc00fbaabeb2fd5ffce18e1a4f6f3f3d89065e91c29fea6b5e6e370911920df9b48fc39cff3c26833f9863e1a4d90ebeffab0e95b23144eab85f96907c2beafdd24053e1b3bac7477a0e15957abe75f31dd43eea1fd3fe5ca5f57f657435ba8480fcb194b47acef672c3e88ce5920385efbda2a307bd38f0b58bedd2166231184b4a3bb0dbffec77⟩
private def x165 : Box := ⟨(69,⟨[1471,16381,17851,18541,131071,1048573],[2],2535302025179264390754045690639,102,1048574⟩),unpack2331 97 0x4c131641cfabada645fbfdedebdbc37bf4ffc287a97ea560cdbfd0f6b0ae166d7ec3b7fbf580bad3f5d70f011fd37d3bf538716cdb70a61b6d829faa639d492eb4fd6fedcdb433871fd5f0e2b629c755053ab0707ae4ae0fcdf2bbf8a53fb37abbeb384906ed67c14e991abf0da07efb75f7faebfae87d78fabfb2a194338fb1fb66eb4078b66feb86dfd7ec3baf3d7dfeb7f587d78fabfede79efcb7dfe06e1b14594538f59453eaabf8ada19eb7c5f9569fca5fe5b5c7b8fdbbfdebe04d62f93d4c9d6c7847ed9ea5fb69211f969ded7cedd240ff3698058af171d5bc7ab758f9587e5043f82d⟩
private def x166 : Box := ⟨(74,⟨[127,1471,4463,8191,9343],[2],147584989278043820199,68,9344⟩),unpack2331 95 0x30cd4c72ce14c71373da4712616c1e7a66b70a7f01fbd44feb7cdedc0bde43ff64dcf4ffbf6b0fea5a1780546233a09841d4d9bd39feed787e780afe163fb457d63fcc08537ac3d3bea9faaeffaaef36ed7e17e8b176be4152b73fad91957ee3baf8672cb54cc5031ca6c9b9af69b9da35f2ff68fae59e5762ce4b4eb1d9564247652d0ceabd8b571663aafea5a27f762ef35a6b73cfcf6a3d521e66e7a9bf84ff56bf41c7b5de3c26441eb2b4da4f35400d4b5745bf6a87e358656ed69a99ab5ef4824dac03e865334d94ef219e9b927f0e07f0e1fb73c03ebbefd3249ff5c37e9f073db3e1cfa6d3d073a99b3ca6d36de433c3c4fb16555ec9be67f58f7e1869a6f73fe9d83c43f4577ed6fb5fbbda483066f16d20d8c48363228⟩
private def x167 : Box := ⟨(76,⟨[73,127,1471,3967],[2,2],1126210563288999,51,3968⟩),unpack2331 95 0x12a1147170845884d6532c62f948b006a00abda35b17abd9acabd9daba476bb0c7244edc39651f8bae9fe6dc5f59c559d97bce5ccf4128fa0f5dbff903cc46ea2d7f8087f8007d4155e5e43ffeeafafd9fd73c565074cfd1bea065fe0adeb159fadffacfd5f5fc89d629b9164277b2feefa656e2b29bcff5f6f66a5d8b2dd2dd9238f58b05f310913e3b4aaf71edd7e863b4cda8d7bde48a13b68a19d1163e8aca703a812a02ab0cdd58ddac77f5ac75afbf5d77df5fcfb6c5c6c3d39c2f56b21052534d9f85f86da2a326f996d85c6094fd31f243a2e11837b4b477afcfff7c72ff4fc77ab110330ed5653304ad1c16afcefa9⟩
private def x168 : Box := ⟨(77,⟨[31,73,127,1471],[2,2],8800737953607,44,1472⟩),unpack2331 90 0x3ca84480556a2f591d34a6480357f6b44e94c923bb02efefdbe6e0270fbc8e537673eab7b56bf03feafd5033731e53b03f74dcb60a7d67e1fe9bcc7f455fc82a7e66790cca6686c7e53343669f06c6ecb3276a3b443ea723f4811f85a3fdce1ec71f2617d5828553ccd361b00f3e90a23bbd42f2df57afd85c6008fc8819d0dfa66c1d4f26d8bb85e0157baef5bd622d8b1c5619e56b1e2e154f05ac58f8af6c57c2b3a785df5aead1375ea7ea9fa275e2f1ce6d539ed7de9f6e7ffe1ff1e2d6c7d3f27f8d78f16b628ff24ba4f7e77d4f4365146419ea5aeb9daa3fa91f50cebd73bd76dd430b⟩
private def x169 : Box := ⟨(77,⟨[23,31,73,127,1151],[2],17598152114649,45,1152⟩),unpack2331 85 0x17a0dc6564404a80aa74f090aa980157e81b047e440cfceef2d6e8a11a76661977d4d9c6619e8f676f5e137c2cef0b6f747f0b6d6e847fa9e1b36ed23d981be3e9ade47eaa62573bebaeca12f4b6c4a47803563cad8e6a68eaa57e9bc0f656fc15a14eac11fbdabef5fdf5f90a4fb07fcefe6dcbf9135ea3f1c508a8daa28faa6fe84d8c0235f5d64c9a36379bb6bd8f976ea7c08fabed7a9f00fd2613fafdfb4c3d64cdfdad7ec88819d31df4c9fecb862a3d6b14dd9d83fb3857ac220661cdafa91c0eae96ebd49ea4fa26b8447⟩
private def x170 : Box := ⟨(79,⟨[37,23,61],[2,2],1080631287,31,62⟩),unpack2331 94 0x50b190e571892321190a2f190a757a00ababd09c218e474c852176f5c38c0a706ccea9af9636f5ebd7bc2bd3b1609f57afe51e02792c5f951fda3ff6ffa7990a33330cf1b663db67e9ee8b6d9e1be0c830c46c906809506408c8ea18a076e248a6a8839d665fe72f9c1cedbf3bf0dc769de0a8db60a36f8011e42b819febf4d6608646b95f98348a52062dc19ae5ed38cbab8b3ebb3b83f43da679559ef7ccea3547e1b94de1f06c6cdc8b669fd3fedfca37d5024daf9dd60bae3314d19067b1baf382939b8c8a8629e68e2a69419029490ce69ac21d87d97e8a3c2d1f46218bd4ace8bbd2b741a0675188672ea564c3204⟩
private def x171 : Box := ⟨(79,⟨[37,23,31,71],[2],4332366963,33,72⟩),unpack2331 86 0x1099412ce512a499b02b659f0261a54cc3025209da1b58d218a4394914baeeaa43ca4864a0530335f4877b2d8a6a68e6098290ec9a090d2c135d9cd3ca4826146f547f92d7ab53cea534dfe1be0d6a63a98ef9836eceeb8ea7b5d5220a8de9e046194e87533791f69c747aa0bf440cf1b5ee9f30db1f2f1469be7fba9a3c6ee049fff52ff2b629febfedbfdbfe9ff7fb9bd5d5ba12c01d585913dac1ab03b6b293df9df53ac78015401500d51672776171be9c537b4762e113c6491b1f2cb04abcb45eab47a672d75c36bc9f44b3d1e9d6a75a9⟩
private def x172 : Box := ⟨(80,⟨[37,23,31],[2,2],549173277,30,32⟩),unpack2331 77 0x394c49016a04aab8cc5045950c935910cb006a00abf2d56d88649e10893f9d69b7b50e73145de15a1ce70cc7a276c38ba0846334d8c06af026a3a9a6f97470b0f06deb5ed7aecc3a29d651f2b159222ff85c26fcc7ce0c21d812dc843d1aca295f735ef25af9f96b8df42daa8657a7cb4ffff3bfde2702df76e049ea61fe77197dd10131210c73d75ff3ba9e6949beaff9df05f7f4f5890c93c86d7e320c89c6a095e47a99027912206755205501d42471906638cc1346429cc43399024446609e547⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 4152000000 in
private theorem facts :
  (((((((good x0 [] ∧ good x1 []) ∧ (good x2 [] ∧ (good x3 [] ∧ good x4 [x2,x1]))) ∧ ((good x5 [] ∧ good x6 []) ∧ (good x7 [] ∧ (good x8 [] ∧ good x9 [])))) ∧ (((good x10 [] ∧ good x11 []) ∧ (good x12 [] ∧ (good x13 [x11,x10,x9,x8] ∧ good x14 [x13,x12]))) ∧ ((good x15 [x7] ∧ (good x16 [x14] ∧ good x17 [])) ∧ (good x18 [x17] ∧ (good x19 [x6,x16,x15] ∧ good x20 []))))) ∧ ((((good x21 [] ∧ good x22 []) ∧ (good x23 [x22] ∧ (good x24 [] ∧ good x25 [x24]))) ∧ ((good x26 [] ∧ (good x27 [] ∧ good x28 [x27])) ∧ (good x29 [] ∧ (good x30 [] ∧ good x31 [x26,x25,x29,x28])))) ∧ (((good x32 [] ∧ good x33 [x32]) ∧ (good x34 [x30,x31] ∧ (good x35 [x23] ∧ good x36 [x35,x34,x33]))) ∧ ((good x37 [x21,x20] ∧ (good x38 [x3,x5,x4] ∧ good x39 [x19,x18])) ∧ (good x40 [] ∧ (good x41 [x39,x38,x37,x36] ∧ good x42 [])))))) ∧ (((((good x43 [] ∧ good x44 [x42]) ∧ (good x45 [x43,x44] ∧ (good x46 [x45] ∧ good x47 [x41,x40]))) ∧ ((good x48 [] ∧ good x49 []) ∧ (good x50 [x46] ∧ (good x51 [] ∧ good x52 [])))) ∧ (((good x53 [] ∧ good x54 []) ∧ (good x55 [] ∧ (good x56 [] ∧ good x57 []))) ∧ ((good x58 [] ∧ (good x59 [x54,x53] ∧ good x60 [x56,x55,x58,x57])) ∧ (good x61 [] ∧ (good x62 [x61] ∧ good x63 []))))) ∧ ((((good x64 [x63] ∧ good x65 []) ∧ (good x66 [x62] ∧ (good x67 [] ∧ good x68 [x64]))) ∧ ((good x69 [] ∧ (good x70 [] ∧ good x71 [x70])) ∧ (good x72 [] ∧ (good x73 [] ∧ good x74 [x72,x71,x73])))) ∧ (((good x75 [] ∧ good x76 []) ∧ (good x77 [x76] ∧ (good x78 [x77] ∧ good x79 [x74,x75]))) ∧ ((good x80 [x78] ∧ (good x81 [x69] ∧ good x82 [])) ∧ (good x83 [] ∧ (good x84 [] ∧ good x85 [x82,x84,x83]))))))) ∧ ((((((good x86 [] ∧ good x87 [x85]) ∧ (good x88 [x86] ∧ (good x89 [] ∧ good x90 [x89]))) ∧ ((good x91 [] ∧ good x92 []) ∧ (good x93 [x91] ∧ (good x94 [] ∧ good x95 [x94])))) ∧ (((good x96 [] ∧ good x97 []) ∧ (good x98 [x92,x93,x96,x95] ∧ (good x99 [x90] ∧ good x100 []))) ∧ ((good x101 [x98,x97,x100,x99] ∧ (good x102 [] ∧ good x103 [])) ∧ (good x104 [] ∧ (good x105 [x102] ∧ good x106 []))))) ∧ ((((good x107 [x105,x104,x103] ∧ good x108 [x101]) ∧ (good x109 [x106] ∧ (good x110 [] ∧ good x111 [x60,x59]))) ∧ ((good x112 [x68,x67,x66,x65] ∧ (good x113 [x81,x80,x79] ∧ good x114 [x88,x87,x109,x108,x107])) ∧ (good x115 [x52] ∧ (good x116 [x110,x114,x113,x112,x111] ∧ good x117 [])))) ∧ (((good x118 [] ∧ good x119 []) ∧ (good x120 [x119,x118] ∧ (good x121 [x120] ∧ good x122 [x121]))) ∧ ((good x123 [x122] ∧ (good x124 [x123] ∧ good x125 [])) ∧ (good x126 [] ∧ (good x127 [x125,x126] ∧ good x128 [x117])))))) ∧ (((((good x129 [] ∧ good x130 []) ∧ (good x131 [] ∧ (good x132 [] ∧ good x133 [x131]))) ∧ ((good x134 [] ∧ (good x135 [x134] ∧ good x136 [])) ∧ (good x137 [x135] ∧ (good x138 [x136,x137] ∧ good x139 [x132,x133,x138])))) ∧ (((good x140 [] ∧ good x141 []) ∧ (good x142 [] ∧ (good x143 [] ∧ good x144 [x140,x139,x142,x141]))) ∧ ((good x145 [x143] ∧ (good x146 [] ∧ good x147 [])) ∧ (good x148 [] ∧ (good x149 [x148,x147] ∧ good x150 [x146]))))) ∧ ((((good x151 [] ∧ good x152 []) ∧ (good x153 [x151] ∧ (good x154 [x149,x150,x153,x152] ∧ good x155 []))) ∧ ((good x156 [] ∧ (good x157 [x156] ∧ good x158 [])) ∧ (good x159 [x155,x157] ∧ (good x160 [x154] ∧ good x161 [x158])))) ∧ (((good x162 [] ∧ good x163 []) ∧ (good x164 [] ∧ (good x165 [] ∧ good x166 [x163,x164]))) ∧ ((good x167 [x145,x144,x161,x160,x159,x162] ∧ (good x168 [x165,x166,x167] ∧ good x169 [x124,x127,x130,x129,x128])) ∧ (good x170 [x0] ∧ (good x171 [x50,x49,x48,x47,x51] ∧ good x172 [x116,x115,x169,x168,x171,x170])))))))) :=
  ⟨⟨⟨⟨⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩,⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩⟩,⟨⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩,⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩,⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩⟩,⟨⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩,⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩,⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩⟩,⟨⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩,⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩,⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩⟩,⟨⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩,⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩⟩⟩⟩⟩

private def c0 := give x0 [] facts.1.1.1.1.1.1.1
private def c1 := give x1 [] facts.1.1.1.1.1.1.2
private def c2 := give x2 [] facts.1.1.1.1.1.2.1
private def c3 := give x3 [] facts.1.1.1.1.1.2.2.1
private def c4 := give x4 [c2,c1] facts.1.1.1.1.1.2.2.2
private def c5 := give x5 [] facts.1.1.1.1.2.1.1
private def c6 := give x6 [] facts.1.1.1.1.2.1.2
private def c7 := give x7 [] facts.1.1.1.1.2.2.1
private def c8 := give x8 [] facts.1.1.1.1.2.2.2.1
private def c9 := give x9 [] facts.1.1.1.1.2.2.2.2
private def c10 := give x10 [] facts.1.1.1.2.1.1.1
private def c11 := give x11 [] facts.1.1.1.2.1.1.2
private def c12 := give x12 [] facts.1.1.1.2.1.2.1
private def c13 := give x13 [c11,c10,c9,c8] facts.1.1.1.2.1.2.2.1
private def c14 := give x14 [c13,c12] facts.1.1.1.2.1.2.2.2
private def c15 := give x15 [c7] facts.1.1.1.2.2.1.1
private def c16 := give x16 [c14] facts.1.1.1.2.2.1.2.1
private def c17 := give x17 [] facts.1.1.1.2.2.1.2.2
private def c18 := give x18 [c17] facts.1.1.1.2.2.2.1
private def c19 := give x19 [c6,c16,c15] facts.1.1.1.2.2.2.2.1
private def c20 := give x20 [] facts.1.1.1.2.2.2.2.2
private def c21 := give x21 [] facts.1.1.2.1.1.1.1
private def c22 := give x22 [] facts.1.1.2.1.1.1.2
private def c23 := give x23 [c22] facts.1.1.2.1.1.2.1
private def c24 := give x24 [] facts.1.1.2.1.1.2.2.1
private def c25 := give x25 [c24] facts.1.1.2.1.1.2.2.2
private def c26 := give x26 [] facts.1.1.2.1.2.1.1
private def c27 := give x27 [] facts.1.1.2.1.2.1.2.1
private def c28 := give x28 [c27] facts.1.1.2.1.2.1.2.2
private def c29 := give x29 [] facts.1.1.2.1.2.2.1
private def c30 := give x30 [] facts.1.1.2.1.2.2.2.1
private def c31 := give x31 [c26,c25,c29,c28] facts.1.1.2.1.2.2.2.2
private def c32 := give x32 [] facts.1.1.2.2.1.1.1
private def c33 := give x33 [c32] facts.1.1.2.2.1.1.2
private def c34 := give x34 [c30,c31] facts.1.1.2.2.1.2.1
private def c35 := give x35 [c23] facts.1.1.2.2.1.2.2.1
private def c36 := give x36 [c35,c34,c33] facts.1.1.2.2.1.2.2.2
private def c37 := give x37 [c21,c20] facts.1.1.2.2.2.1.1
private def c38 := give x38 [c3,c5,c4] facts.1.1.2.2.2.1.2.1
private def c39 := give x39 [c19,c18] facts.1.1.2.2.2.1.2.2
private def c40 := give x40 [] facts.1.1.2.2.2.2.1
private def c41 := give x41 [c39,c38,c37,c36] facts.1.1.2.2.2.2.2.1
private def c42 := give x42 [] facts.1.1.2.2.2.2.2.2
private def c43 := give x43 [] facts.1.2.1.1.1.1.1
private def c44 := give x44 [c42] facts.1.2.1.1.1.1.2
private def c45 := give x45 [c43,c44] facts.1.2.1.1.1.2.1
private def c46 := give x46 [c45] facts.1.2.1.1.1.2.2.1
private def c47 := give x47 [c41,c40] facts.1.2.1.1.1.2.2.2
private def c48 := give x48 [] facts.1.2.1.1.2.1.1
private def c49 := give x49 [] facts.1.2.1.1.2.1.2
private def c50 := give x50 [c46] facts.1.2.1.1.2.2.1
private def c51 := give x51 [] facts.1.2.1.1.2.2.2.1
private def c52 := give x52 [] facts.1.2.1.1.2.2.2.2
private def c53 := give x53 [] facts.1.2.1.2.1.1.1
private def c54 := give x54 [] facts.1.2.1.2.1.1.2
private def c55 := give x55 [] facts.1.2.1.2.1.2.1
private def c56 := give x56 [] facts.1.2.1.2.1.2.2.1
private def c57 := give x57 [] facts.1.2.1.2.1.2.2.2
private def c58 := give x58 [] facts.1.2.1.2.2.1.1
private def c59 := give x59 [c54,c53] facts.1.2.1.2.2.1.2.1
private def c60 := give x60 [c56,c55,c58,c57] facts.1.2.1.2.2.1.2.2
private def c61 := give x61 [] facts.1.2.1.2.2.2.1
private def c62 := give x62 [c61] facts.1.2.1.2.2.2.2.1
private def c63 := give x63 [] facts.1.2.1.2.2.2.2.2
private def c64 := give x64 [c63] facts.1.2.2.1.1.1.1
private def c65 := give x65 [] facts.1.2.2.1.1.1.2
private def c66 := give x66 [c62] facts.1.2.2.1.1.2.1
private def c67 := give x67 [] facts.1.2.2.1.1.2.2.1
private def c68 := give x68 [c64] facts.1.2.2.1.1.2.2.2
private def c69 := give x69 [] facts.1.2.2.1.2.1.1
private def c70 := give x70 [] facts.1.2.2.1.2.1.2.1
private def c71 := give x71 [c70] facts.1.2.2.1.2.1.2.2
private def c72 := give x72 [] facts.1.2.2.1.2.2.1
private def c73 := give x73 [] facts.1.2.2.1.2.2.2.1
private def c74 := give x74 [c72,c71,c73] facts.1.2.2.1.2.2.2.2
private def c75 := give x75 [] facts.1.2.2.2.1.1.1
private def c76 := give x76 [] facts.1.2.2.2.1.1.2
private def c77 := give x77 [c76] facts.1.2.2.2.1.2.1
private def c78 := give x78 [c77] facts.1.2.2.2.1.2.2.1
private def c79 := give x79 [c74,c75] facts.1.2.2.2.1.2.2.2
private def c80 := give x80 [c78] facts.1.2.2.2.2.1.1
private def c81 := give x81 [c69] facts.1.2.2.2.2.1.2.1
private def c82 := give x82 [] facts.1.2.2.2.2.1.2.2
private def c83 := give x83 [] facts.1.2.2.2.2.2.1
private def c84 := give x84 [] facts.1.2.2.2.2.2.2.1
private def c85 := give x85 [c82,c84,c83] facts.1.2.2.2.2.2.2.2
private def c86 := give x86 [] facts.2.1.1.1.1.1.1
private def c87 := give x87 [c85] facts.2.1.1.1.1.1.2
private def c88 := give x88 [c86] facts.2.1.1.1.1.2.1
private def c89 := give x89 [] facts.2.1.1.1.1.2.2.1
private def c90 := give x90 [c89] facts.2.1.1.1.1.2.2.2
private def c91 := give x91 [] facts.2.1.1.1.2.1.1
private def c92 := give x92 [] facts.2.1.1.1.2.1.2
private def c93 := give x93 [c91] facts.2.1.1.1.2.2.1
private def c94 := give x94 [] facts.2.1.1.1.2.2.2.1
private def c95 := give x95 [c94] facts.2.1.1.1.2.2.2.2
private def c96 := give x96 [] facts.2.1.1.2.1.1.1
private def c97 := give x97 [] facts.2.1.1.2.1.1.2
private def c98 := give x98 [c92,c93,c96,c95] facts.2.1.1.2.1.2.1
private def c99 := give x99 [c90] facts.2.1.1.2.1.2.2.1
private def c100 := give x100 [] facts.2.1.1.2.1.2.2.2
private def c101 := give x101 [c98,c97,c100,c99] facts.2.1.1.2.2.1.1
private def c102 := give x102 [] facts.2.1.1.2.2.1.2.1
private def c103 := give x103 [] facts.2.1.1.2.2.1.2.2
private def c104 := give x104 [] facts.2.1.1.2.2.2.1
private def c105 := give x105 [c102] facts.2.1.1.2.2.2.2.1
private def c106 := give x106 [] facts.2.1.1.2.2.2.2.2
private def c107 := give x107 [c105,c104,c103] facts.2.1.2.1.1.1.1
private def c108 := give x108 [c101] facts.2.1.2.1.1.1.2
private def c109 := give x109 [c106] facts.2.1.2.1.1.2.1
private def c110 := give x110 [] facts.2.1.2.1.1.2.2.1
private def c111 := give x111 [c60,c59] facts.2.1.2.1.1.2.2.2
private def c112 := give x112 [c68,c67,c66,c65] facts.2.1.2.1.2.1.1
private def c113 := give x113 [c81,c80,c79] facts.2.1.2.1.2.1.2.1
private def c114 := give x114 [c88,c87,c109,c108,c107] facts.2.1.2.1.2.1.2.2
private def c115 := give x115 [c52] facts.2.1.2.1.2.2.1
private def c116 := give x116 [c110,c114,c113,c112,c111] facts.2.1.2.1.2.2.2.1
private def c117 := give x117 [] facts.2.1.2.1.2.2.2.2
private def c118 := give x118 [] facts.2.1.2.2.1.1.1
private def c119 := give x119 [] facts.2.1.2.2.1.1.2
private def c120 := give x120 [c119,c118] facts.2.1.2.2.1.2.1
private def c121 := give x121 [c120] facts.2.1.2.2.1.2.2.1
private def c122 := give x122 [c121] facts.2.1.2.2.1.2.2.2
private def c123 := give x123 [c122] facts.2.1.2.2.2.1.1
private def c124 := give x124 [c123] facts.2.1.2.2.2.1.2.1
private def c125 := give x125 [] facts.2.1.2.2.2.1.2.2
private def c126 := give x126 [] facts.2.1.2.2.2.2.1
private def c127 := give x127 [c125,c126] facts.2.1.2.2.2.2.2.1
private def c128 := give x128 [c117] facts.2.1.2.2.2.2.2.2
private def c129 := give x129 [] facts.2.2.1.1.1.1.1
private def c130 := give x130 [] facts.2.2.1.1.1.1.2
private def c131 := give x131 [] facts.2.2.1.1.1.2.1
private def c132 := give x132 [] facts.2.2.1.1.1.2.2.1
private def c133 := give x133 [c131] facts.2.2.1.1.1.2.2.2
private def c134 := give x134 [] facts.2.2.1.1.2.1.1
private def c135 := give x135 [c134] facts.2.2.1.1.2.1.2.1
private def c136 := give x136 [] facts.2.2.1.1.2.1.2.2
private def c137 := give x137 [c135] facts.2.2.1.1.2.2.1
private def c138 := give x138 [c136,c137] facts.2.2.1.1.2.2.2.1
private def c139 := give x139 [c132,c133,c138] facts.2.2.1.1.2.2.2.2
private def c140 := give x140 [] facts.2.2.1.2.1.1.1
private def c141 := give x141 [] facts.2.2.1.2.1.1.2
private def c142 := give x142 [] facts.2.2.1.2.1.2.1
private def c143 := give x143 [] facts.2.2.1.2.1.2.2.1
private def c144 := give x144 [c140,c139,c142,c141] facts.2.2.1.2.1.2.2.2
private def c145 := give x145 [c143] facts.2.2.1.2.2.1.1
private def c146 := give x146 [] facts.2.2.1.2.2.1.2.1
private def c147 := give x147 [] facts.2.2.1.2.2.1.2.2
private def c148 := give x148 [] facts.2.2.1.2.2.2.1
private def c149 := give x149 [c148,c147] facts.2.2.1.2.2.2.2.1
private def c150 := give x150 [c146] facts.2.2.1.2.2.2.2.2
private def c151 := give x151 [] facts.2.2.2.1.1.1.1
private def c152 := give x152 [] facts.2.2.2.1.1.1.2
private def c153 := give x153 [c151] facts.2.2.2.1.1.2.1
private def c154 := give x154 [c149,c150,c153,c152] facts.2.2.2.1.1.2.2.1
private def c155 := give x155 [] facts.2.2.2.1.1.2.2.2
private def c156 := give x156 [] facts.2.2.2.1.2.1.1
private def c157 := give x157 [c156] facts.2.2.2.1.2.1.2.1
private def c158 := give x158 [] facts.2.2.2.1.2.1.2.2
private def c159 := give x159 [c155,c157] facts.2.2.2.1.2.2.1
private def c160 := give x160 [c154] facts.2.2.2.1.2.2.2.1
private def c161 := give x161 [c158] facts.2.2.2.1.2.2.2.2
private def c162 := give x162 [] facts.2.2.2.2.1.1.1
private def c163 := give x163 [] facts.2.2.2.2.1.1.2
private def c164 := give x164 [] facts.2.2.2.2.1.2.1
private def c165 := give x165 [] facts.2.2.2.2.1.2.2.1
private def c166 := give x166 [c163,c164] facts.2.2.2.2.1.2.2.2
private def c167 := give x167 [c145,c144,c161,c160,c159,c162] facts.2.2.2.2.2.1.1
private def c168 := give x168 [c165,c166,c167] facts.2.2.2.2.2.1.2.1
private def c169 := give x169 [c124,c127,c130,c129,c128] facts.2.2.2.2.2.1.2.2
private def c170 := give x170 [c0] facts.2.2.2.2.2.2.1
private def c171 := give x171 [c50,c49,c48,c47,c51] facts.2.2.2.2.2.2.2.1
private def c172 := give x172 [c116,c115,c169,c168,c171,c170] facts.2.2.2.2.2.2.2.2

theorem part22 : ∃t,ElevenRapid.Guided.run 80 (ElevenPair2331.root [2,2]) t=true :=
  atRoot (p:=x172.1) (fuel:=80) (s:=ElevenPair2331.root [2,2]) rfl c172.property
end OMA.ElevenGuidedChunks

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H2_R1.H2 :=
  OMA.Eleven2331TwoTwo.from_guided OMA.ElevenGuidedChunks.part22
