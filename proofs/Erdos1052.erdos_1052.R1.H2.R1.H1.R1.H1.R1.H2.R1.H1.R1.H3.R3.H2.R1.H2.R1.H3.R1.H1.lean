import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H2_R1_H3_R1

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
def fermatBases : List Nat := [2,3,5,7,11,13,17,19,23,29,31,37]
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

def witnessReject (p w : Nat) : Bool :=
  if w == 1 then fermatReject 128 p 2
  else if w == 2 then fermatReject 128 p 3
  else divisorReject p w

theorem witnessReject_sound {p w : Nat} (h : witnessReject p w = true) : ¬ p.Prime := by
  unfold witnessReject at h
  split at h
  · exact fermatReject_sound h
  · split at h
    · exact fermatReject_sound h
    · exact divisorReject_sound h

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

private theorem keepWs_complete {lo hi p : Nat} {ok : Nat → Bool} (hp : p.Prime)
    {k z : Nat} {ws : List Nat} (hz : 2 ≤ z) (hk : ws.length ≤ k)
    (hh : hi + 2 ≤ z * 2^ws.length) (hc : checkWs z ws = true)
    (hscan : p ∈ scan lo hi (fun q => ok q && !excludesComposite q) k z) :
    p ∈ (keepWs z ws).filter (fun q => lo < q && q ≤ hi && ok q) := by
  induction ws generalizing k z with
  | nil =>
    simp only [List.length_nil, pow_zero, mul_one] at hh
    cases k with
    | zero => simp [scan] at hscan
    | succ k' =>
      rw [scan] at hscan
      simp only [show ¬ z ≤ hi + 1 by omega, if_false, List.not_mem_nil] at hscan
  | cons w ws ih =>
    cases k with
    | zero => simp at hk
    | succ k' =>
      simp only [List.length_cons] at hk hh
      have hlen : ws.length ≤ k' := by omega
      have hh' : hi + 2 ≤ (2 * z) * 2^ws.length := by
        have hpow : z * 2^(ws.length + 1) = (2 * z) * 2^ws.length := by rw [pow_succ']; ring
        omega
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
              rw [List.filter_cons, if_pos (by simp [hok'.1, hhi, hok'.2.1])]
              exact List.mem_cons_self
            · have ih' := ih (by omega) hlen hh' hc.2 tl
              rw [List.filter_cons]
              split
              · exact List.mem_cons_of_mem _ ih'
              · exact ih'
          · have hokf : (lo < z - 1 && (ok (z - 1) && !excludesComposite (z - 1))) = false :=
              Bool.eq_false_iff.mpr hok
            simp only [hokf, Bool.false_eq_true, if_false] at hscan
            have ih' := ih (by omega) hlen hh' hc.2 hscan
            rw [List.filter_cons]
            split
            · exact List.mem_cons_of_mem _ ih'
            · exact ih'
        · have hw0 : (w == 0) = false := Bool.eq_false_iff.mpr hw
          have hw' : witnessReject (z - 1) w = true := by
            simpa [hw0] using hc.1
          have npr : ¬ (z - 1).Prime := witnessReject_sound hw'
          have neq : p ≠ z - 1 := fun e => npr (e ▸ hp)
          have tl : p ∈ scan lo hi (fun q => ok q && !excludesComposite q) k' (2 * z) := by
            split at hscan
            · exact (List.mem_cons.mp hscan).resolve_left neq
            · exact hscan
          simpa only [keepWs, hw0, Bool.false_eq_true, if_false] using ih (by omega) hlen hh' hc.2 tl
      · simp at hscan

inductive Cache where
  | nil
  | node (d hi : Nat) (keep ws : List Nat) (left right : Cache)

def lookup (d : Nat) : Cache → Option (Nat × List Nat)
  | .nil => none
  | .node v hi ps _ left right =>
    if d < v then lookup d left else if v < d then lookup d right else some (hi, ps)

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
  ∀ p lo hi (ok : Nat → Bool), p.Prime → hi ≤ H →
    p ∈ scan lo hi (fun q => ok q && !excludesComposite q) 128 (2 * d) →
    p ∈ ps.filter (fun q => lo < q && q ≤ hi && ok q)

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
    intro p lo hi ok hp hhi hscan
    have hpow2 : 2 ≤ 2^(ws.length + 1) := by
      have : 1 ≤ 2^ws.length := Nat.one_le_pow _ _ (by decide)
      rw [pow_succ']
      omega
    have hmul : 2 ≤ 2^(ws.length + 1) * d := by
      calc 2 ≤ 2^(ws.length + 1) * 1 := by omega
        _ ≤ 2^(ws.length + 1) * d := Nat.mul_le_mul_left _ hd
    have hpow : 2^(ws.length + 1) * d = (2 * d) * 2^ws.length := by rw [pow_succ']; ring
    have hhh : hi + 2 ≤ (2 * d) * 2^ws.length := by omega
    exact keepWs_complete hp (by omega) hlen hhh hc hscan

theorem lookup_valid {d : Nat} {t : Cache} (ht : ValidCache t) {H : Nat} {ps : List Nat}
    (h : lookup d t = some (H, ps)) : ValidEntry d H ps := by
  induction t with
  | nil => simp [lookup] at h
  | node v hi qs _ l r ihl ihr =>
    obtain ⟨hv, hl, hr⟩ := ht
    unfold lookup at h
    split at h
    · exact ihl hl h
    · split at h
      · exact ihr hr h
      · have eq : v = d := by omega
        cases h
        exact eq ▸ hv

private def wTree0 : Cache := (.node 93 6094846 [743,1487,11903,95231,3047423] [5,7,0,0,5,11,0,7,5,0,7,167,5,7,0] (.node 31 545357767376894 [61,991,3967,63487,253951,260046847,266287972351,1065151889407,4260607557631] [0,3,13,3,0,3,0,3,59,3,0,3,0,3,13,3,1567,3,23,3,19,3,0,3,79,3,13,3,227,3,263,3,0,3,0,3,0,3,13,3,23,3,14669] (.node 9 2473901162494 [17,71,1151,73727,294911,18874367] [0,5,0,11,7,5,0,7,17,5,7,191,0,5,0,13,7,5,79,7,0,5,7,11,17,5,137,13,7,5,47,7,17,5,7,786433,206911] (.node 3 52776558133246 [5,11,23,47,191,383,6143,786431,51539607551,824633720831,26388279066623] [0,0,0,0,5,0,0,13,5,37,0,11,5,23,197,421,5,0,71,13,5,11,19,7669,5,1223,47,51349,5,431,101,11,5,0,53,23,5,0,577,144899,5,11,0] (.node 1 1152921504606846974 [1,3,7,31,127,8191,131071,524287,2147483647] [0,0,0,3,0,3,0,3,7,3,23,3,0,3,7,3,0,3,0,3,7,3,47,3,31,3,7,3,233,3,0,3,7,3,31,3,223,3,7,3,13367,3,431,3,7,3,2351,3,127,3,7,3,6361,3,23,3,7,3,179951] .nil .nil) .nil) (.node 23 12947848928690174 [367,1471,94207,1618481116086271] [3,7,3,0,3,0,3,7,3,11,3,0,3,7,3,19,3,103,3,7,3,83,3,263,3,7,3,3673,3,11,3,7,3,19,3,29,3,7,3,11,3,2053,3,7,3,0,3,9739] .nil .nil)) (.node 47 25838523252734 [751,770047] [3,11,3,0,3,31,3,53,3,17,3,11,3,0,3,31,3,17,3,3659,3,11,3,1171,3,17,3,19,3,190759,3,11,3,17,3,31,3,787] (.node 37 10170482556926 [73] [0,3,5,3,7,3,5,3,19,3,5,3,47,3,5,3,7,3,5,3,61,3,5,3,29,3,5,3,7,3,5,3,1439,3,5,3,73] .nil .nil) (.node 69 74088185854 [137,1103,2207,8831,35327,141311,565247,9043967,36175871,578813951,37044092927] [0,5,19,0,0,5,0,17,0,5,0,11,0,5,1061,17,0,5,0,811,19,5,0,17,709,5,503,569,0] .nil .nil))) (.node 207 868220926 [827,105983,847871,27131903,217055231,434110463] [7,0,5,7,37,13,5,19,0,7,5,0,7,11,5,7,0,13,5,0,0] (.node 127 8522825726 [4261412863] [11,3,5,3,17,3,5,3,7,3,5,3,17,3,5,3,113,3,5,3,7,3,5,3,0] (.node 111 61022895341566 [443,887,7103,14207,232783871,465567743,931135487,7449083903,59592671231,238370684927] [13,0,0,5,53,0,0,5,17,11,59,5,13,19,61,5,17,877,197,5,0,0,0,5,13,0,7237,5,0,11,0,5,17,79,109,5,13,2362163] .nil .nil) (.node 141 18924699646 [281,563,18047,144383,288767,1155071] [0,0,7,5,13,7,0,5,7,0,0,5,0,11,7,5,13,7,641,5,7,37,1697,5,23,797] .nil .nil)) (.node 333 715112054782 [2663,85247,681983] [5,11,0,7,5,101,7,0,5,7,0,11,5,373,29,7,5,5107,7,6343,5,7,43,229,5,20983,31643,7,5,2549] (.node 279 4793183502334 [557,4463,1142783,149786984447] [0,5,23,0,79,5,13,11,211,5,37,0,19,5,773,173,29,5,13,233,2749,5,151,11119,23,5,41,11,0,5,13,47743,113] .nil .nil) (.node 381 24382 [761,1523] [0,0,11,5,73] .nil .nil))))
private def wTree1 : Cache := (.node 1147 76973867006 [2293,587263,150339583,38486933503] [0,3,5,3,17,3,5,3,0,3,5,3,17,3,5,3,0,3,5,3,17,3,5,3,0] (.node 851 1827508584446 [13942783] [3,41,3,5,3,107,3,5,3,7,3,5,3,0,3,5,3,11,3,5,3,7,3,5,3,401,3,5,3,263] (.node 751 825733232459774 [6007,6152191,1574961151,1612760219647,412866616229887] [19,3,0,3,7,3,97,3,29,3,7,3,0,3,89,3,7,3,19,3,0,3,7,3,59,3,79559,3,7,3,0,3,16061,3,7,3,19,3,0] (.node 733 50371376447486 [384303103] [5,3,11,3,5,3,17,3,5,3,1103,3,5,3,13,3,5,3,0,3,5,3,11,3,5,3,13,3,5,3,17,3,5,3,1861] (.node 713 1531155841022 [2851,45631,730111,186908671] [3,0,3,11,3,0,3,349,3,0,3,17,3,11,3,41,3,0,3,17,3,89,3,11,3,229,3,17,3,101] .nil .nil) .nil) (.node 827 28415503630334 [3307,211711,867172351,55499030527,221996122111] [3,0,3,101,3,7,3,0,3,353,3,7,3,2473,3,331,3,7,3,0,3,233,3,7,3,0,3,0,3,7,3,47,3,2293] .nil .nil)) (.node 991 1089616023126014 [7927,2029567] [7,3,0,3,19,3,7,3,67,3,0,3,7,3,37,3,227,3,7,3,23,3,19,3,7,3,43,3,1873,3,7,3,291103,3,59,3,7,3,6013153] (.node 887 29762781182 [3547,56767,908287,3633151,3720347647,14881390591] [3,0,3,23,3,0,3,13,3,0,3,0,3,1873,3,719,3,37,3,13,3,0,3,0] .nil .nil) (.node 1081 297143017406462 [2161,8647,34591,553471,35422207,141688831,145089363967,580357455871] [0,3,0,3,0,3,179,3,0,3,13,3,139,3,0,3,0,3,283,3,53,3,13,3,29,3,0,3,0,3,71,3,37,3,13,3,239] .nil .nil))) (.node 1531 26302379720702 [3061,48991,195967,3135487,3210739711,51371835391] [0,3,37,3,0,3,0,3,11,3,0,3,563,3,23,3,67,3,11,3,0,3,547,3,0,3,2099,3,11,3,2056381,3,331] (.node 1457 12222201854 [5827,23311,1491967] [3,0,3,0,3,7,3,23,3,0,3,7,3,3079,3,11,3,7,3,71,3,28619] (.node 1151 2471753678846 [4603,1178623] [3,0,3,5,3,19,3,5,3,0,3,5,3,53,3,5,3,31,3,5,3,23,3,5,3,71,3,5,3,7232383] .nil .nil) (.node 1471 6317896892414 [12050431] [17,3,7,3,103,3,11,3,7,3,13,3,0,3,7,3,11,3,109,3,7,3,13,3,17,3,7,3,613,3,33721] .nil .nil)) (.node 1739 933618515966 [27823,445183,113967103] [3,5,3,0,3,5,3,0,3,5,3,2543,3,5,3,0,3,5,3,11,3,5,3,9781,3,5,3,1361] (.node 1719 450625534 [13751,880127,3520511] [7,5,0,7,67,5,7,13,0,5,0,11,7,5,17,7,751] .nil .nil) (.node 2161 37125697306622 [69151,4531945471] [29,3,59,3,0,3,17,3,241,3,19,3,127,3,17,3,113,3,61,3,0,3,17,3,53149,3,127,3,19,3,17,3,241] .nil .nil))))
private def wTree2 : Cache := .node 423 14193524734 [108287,433151,6930431,1774190591,3548381183] [5,19,17,67,5,11,29,0,5,0,17,367,5,0,601,11,5,269,17,19,5,0,0,89] wTree0 wTree1
private def wTree3 : Cache := (.node 4923 5162139646 [39383,5041151,161316863] [5,7,0,13,5,509,463,7,5,0,7,59,5,7,0,13,5,13339,3391] (.node 3547 238035140606 [1816063,119017570303] [41,3,5,3,13,3,5,3,0,3,5,3,19,3,5,3,13,3,5,3,41,3,5,3,0] (.node 2663 22874995818494 [10651,681727,43630591] [3,0,3,137,3,131,3,0,3,11,3,3019,3,0,3,23,3,37,3,11,3,113,3,6481,3,1783,3,53,3,11,3,2903] (.node 2553 2677014526 [10211,40847,5228543] [5,0,13,0,5,109,229,79,5,11,0,19,5,419,13,4463,5,53,163] (.node 2253 9676561317886 [9011,288383,9228287,590610431,2362441727,2419140329471] [5,0,67,11,5,19,0,83,5,13,1697,0,5,11,571,37,5,0,349,0,5,13,769,11,5,353,14411,61,5,0,877] .nil .nil) .nil) (.node 3061 200605694 [6121] [0,3,47,3,7,3,13,3,661,3,7,3,83,3,887] .nil .nil)) (.node 4603 316315751415806 [] [5,3,23,3,5,3,7,3,5,3,29,3,5,3,5477,3,5,3,7,3,5,3,37,3,5,3,43,3,5,3,7,3,5,3,97] (.node 3967 4259533815806 [7933,126943,2031103,519962623] [0,3,5,3,0,3,5,3,0,3,5,3,11,3,5,3,0,3,5,3,353,3,5,3,19,3,5,3,523] .nil .nil) (.node 4699 80728205295614 [9397,37591,153976831] [0,3,0,3,7,3,13,3,11,3,7,3,211,3,0,3,7,3,11,3,26489,3,7,3,521,3,5153,3,7,3,13,3,223] .nil .nil))) (.node 6759 226794405886 [1730303,27684863] [7,5,139,7,31,5,7,0,179,5,19,0,7,5,31,7,97,5,7,31,263,5,487,4057] (.node 6143 13191992049662 [24571,1572607,25161727,100646911] [3,0,3,7,3,11,3,0,3,7,3,0,3,0,3,7,3,839,3,29,3,7,3,797,3,11,3,7,3,1457891] (.node 6121 25673334782 [12241,783487,12535807,3209166847] [0,3,23,3,13,3,0,3,379,3,0,3,233,3,16979,3,13,3,0,3,21227] .nil .nil) (.node 6483 870133530622 [25931,6638591,106217471,3398959103,27191672831] [5,0,7,13,5,7,167,11,5,0,59,7,5,0,7,13,5,7,0,83,5,0,31,7,5,2851] .nil .nil)) (.node 7659 1003880446 [245087,1960703,62742527,501940223] [17,5,7,31,0,5,41,0,7,5,13,7,0,5,7,0] (.node 7103 238337130494 [28411,113647] [3,0,3,0,3,83,3,31,3,113,3,41,3,19,3,79,3,31,3,10867,3,619,3,2797] .nil .nil) (.node 7927 8511551438846 [16624123903,265985982463] [83,3,5,3,29,3,5,3,1367,3,5,3,11,3,5,3,3343,3,5,3,0,3,5,3,0,3,5,3,2011] .nil .nil))))
private def wTree4 : Cache := (.node 11901 199665647614 [23801,24373247,99832823807] [0,181,7,5,11,7,13,5,7,463,0,5,4339,79,7,5,73,7,13,5,7,139,0] (.node 9011 75589746686 [576703,2362179583] [3,7,3,5,3,0,3,5,3,701,3,5,3,7,3,5,3,0,3,5,3,73] (.node 8647 2376869261344766 [17293,4427263,18134073343] [0,3,5,3,7,3,5,3,0,3,5,3,167,3,5,3,7,3,5,3,0,3,5,3,179,3,5,3,7,3,5,3,2378801,3,5,3,889069] (.node 8191 36024398972452862 [16381,262111,1048447,1125762467889151,18012199486226431] [0,3,7,3,0,3,0,3,7,3,1531,3,11,3,7,3,19,3,33601,3,7,3,11,3,23,3,7,3,503,3,587,3,7,3,19,3,0,3,7,3,0] .nil .nil) (.node 8919 149635989502 [17837,1141631] [0,5,7,11,23,5,0,647,7,5,109,7,211,5,7,23,2753,5,37879,61,7,5,241] .nil .nil)) (.node 9729 10201595902 [19457,155663,2490623,79699967] [0,5,13,0,433,5,907,0,2011,5,619,839,0,5,13,11,37,5,83] (.node 9397 630621995006 [18793,4811263] [0,3,5,3,13,3,5,3,0,3,5,3,31,3,5,3,13,3,5,3,283,3,5,3,4733] .nil .nil) (.node 10651 11436424167422 [21813247] [7,3,139,3,569,3,7,3,17,3,0,3,7,3,41,3,17,3,7,3,23,3,365983,3,7,3,239,3,199] .nil .nil))) (.node 15651 16411262974 [62603,125207,500831,512851967,2051407871] [113,0,0,5,0,13,43,5,1049,239,19,5,293,11,0,5,0,13,79] (.node 13809 231676575742 [27617,441887,7070207,28280831,56561663,113123327,7239892991] [0,5,61,109,0,5,19,11,0,5,0,0,0,5,157,97,23,5,0,13,10891,5,4493] (.node 12241 12835618814 [24481,97927,391711,1566847,100278271,1604452351,6417809407] [0,3,0,3,0,3,0,3,13,3,1307,3,0,3,47,3,0,3,0] .nil .nil) (.node 14207 1906831261694 [56827,909247,3636991,14897119231] [3,0,3,7,3,0,3,0,3,7,3,383,3,10223,3,7,3,23,3,0,3,7,3,44089,3,3929] .nil .nil)) (.node 17293 4642054340606 [35416063] [5,3,37,3,5,3,59,3,5,3,0,3,5,3,41,3,5,3,211,3,5,3,19,3,5,3,6217] (.node 16381 4502774993649662 [33548287] [181,3,7,3,19,3,233,3,7,3,0,3,1381,3,7,3,7247,3,11,3,7,3,19,3,18719,3,7,3,11,3,559201,3,7,3,5416303,3,8338021] .nil .nil) (.node 19449 326300073982 [311183,622367,9957887,637304831,2549219327] [97,5,19,0,0,5,37,17,0,5,373,13,881,5,0,17,0,5,29,11,19,5,405073] .nil .nil))))
private def wTree5 : Cache := .node 7933 2129498472446 [63463,1015423] [5,3,0,3,5,3,0,3,5,3,7,3,5,3,67,3,5,3,11,3,5,3,7,3,5,3,2801] wTree3 wTree4
private def wTree6 : Cache := .node 2207 1184874102782 [35311,2259967,37027315711,592437051391] [3,7,3,0,3,137,3,7,3,0,3,521,3,7,3,18503,3,71,3,7,3,991,3,0,3,7,3,0] wTree2 wTree5
private def wTree7 : Cache := (.node 31923 16736845822 [127691,255383,510767,4086143,2092105727,8368422911] [5,0,0,0,5,41,0,29,5,11,281,2551,5,7759,37,0,5,0] (.node 24571 26382910357502 [49141,786271,206116487167] [0,3,7,3,0,3,11,3,7,3,2213,3,47,3,7,3,11,3,8039,3,7,3,0,3,29,3,7,3,3491] (.node 23799 1559691262 [190391,761567,194961407] [11,5,0,13,0,5,157,577,73,5,11,17,0,5,7417] (.node 23773 398844755966 [3042943,48687103] [5,3,7,3,5,3,0,3,5,3,0,3,5,3,7,3,5,3,11,3,5,3,31039] (.node 23311 6110838782 [745951] [23,3,7,3,0,3,59,3,7,3,13,3,12107,3,7,3,14897] .nil .nil) .nil) (.node 24257 813929857022 [388111,99356671] [3,7,3,0,3,13,3,7,3,29,3,0,3,7,3,53,3,13,3,7,3,199,3,65581] .nil .nil)) (.node 26473 108433406 [54216703] [5,3,11,3,5,3,599,3,5,3,0] (.node 24573 412266528766 [196583,1610416127] [5,227,0,19,5,23,61,13,5,787,1201,6761,5,103,11,0,5,30431,1237,13,5,19,13103] .nil .nil) (.node 27121 28438429694 [216967,867871,3471487,3554803711] [11,3,0,3,0,3,0,3,23,3,11,3,193,3,19,3,0,3,4129] .nil .nil))) (.node 36667 9612034046 [1173343,4806017023] [13,3,5,3,0,3,5,3,7,3,5,3,13,3,5,3,0] (.node 35323 9042686 [4521343] [5,3,7,3,5,3,0] (.node 34591 145085169662 [17710591,1133477887,72542584831] [7,3,11,3,13,3,7,3,0,3,2963,3,7,3,0,3,13,3,7,3,0] .nil .nil) (.node 35703 1197993885694 [142811,37437308927] [5,0,13,739,5,379,11,2281,5,127,1277,401,5,9769,13,439,5,1471,62801,0,5,179,229,127] .nil .nil)) (.node 38869 652113608702 [1243807,19900927,318414847,5094637567,20378550271] [11,3,53,3,0,3,563,3,0,3,11,3,0,3,37223,3,0,3,0,3,11,3,5659] (.node 37591 39417020414 [75181,4811647,307945471] [0,3,7,3,211,3,0,3,7,3,163,3,0,3,7,3,23,3,281] .nil .nil) (.node 39997 167759577086 [20478463,83879788543] [167,3,5,3,1093,3,5,3,0,3,5,3,79,3,5,3,19,3,5,3,0] .nil .nil))))
private def wTree8 : Cache := (.node 71343 598468460542 [570743,37404278783,299234230271] [5,137,0,37,5,13,11,19,5,1601,271,61,5,1093,7853,2203,5,13,0,39181,5,0] (.node 56821 59581136894 [7273087,29092351,29790568447] [11,3,41,3,7,3,0,3,0,3,7,3,4871,3,89,3,7,3,0] (.node 49141 3297796685822 [1572511,6290047,25764036607,412224585727,1648898342911] [29,3,7,3,0,3,0,3,7,3,67,3,37,3,7,3,191,3,0,3,7,3,0,3,0] (.node 48991 53866174156374014 [25083391,102741573631,26933087078187007] [13,3,349,3,29,3,11,3,0,3,23,3,13,3,53,3,11,3,104891,3,0,3,193,3,13,3,11,3,4651,3,23929,3,23,3,71,3,11,3,0] (.node 46577 6104940542 [745231,763117567] [3,11,3,0,3,487,3,733,3,23,3,11,3,0,3,5849] .nil .nil) .nil) (.node 54097 14181203966 [108193,7090601983] [0,3,5,3,11,3,5,3,7,3,5,3,12071,3,5,3,0] .nil .nil)) (.node 63927 8379039742 [32730623,65461247,523689983] [11,37,5,181,139,19,5,2351,0,0,5,7561,0,3329,5,691] (.node 63487 4063166 [] [7,3,5,3,1051] .nil .nil) (.node 69151 290040315902 [553207,2212831,145020157951] [19,3,0,3,0,3,313,3,617,3,53,3,36451,3,23,3,37,3,19,3,0] .nil .nil))) (.node 79957 335363964926 [40937983] [13,3,5,3,103,3,5,3,0,3,5,3,13,3,5,3,23,3,5,3,499] (.node 73727 2473867608062 [18874111,1236933804031] [3,79,3,163,3,11,3,0,3,13,3,19,3,59,3,11,3,29,3,4049,3,13,3,0] (.node 73719 309199896574 [589751,603906047] [61,5,0,13,7,5,11,7,19,5,7,353,0,5,31,13,7,5,1373,7,131] .nil .nil) (.node 75181 78832992254 [2405791,9623167,39416496127] [53,3,7,3,0,3,0,3,7,3,13,3,11,3,7,3,223,3,0] .nil .nil)) (.node 93091 24988925034494 [744727,190650367] [19,3,0,3,13,3,1217,3,941,3,0,3,53,3,32141,3,13,3,19,3,41,3,73,3,210659,3,337] (.node 85247 178775916542 [1396686847,5586747391] [3,277,3,683,3,7,3,43,3,349,3,7,3,0,3,0,3,7,3,97] .nil .nil) (.node 94207 6322124750846 [] [29,3,5,3,641,3,5,3,7,3,5,3,37,3,5,3,769,3,5,3,7,3,5,3,59] .nil .nil))))
private def wTree9 : Cache := .node 42587 22863721529342 [170347,43609087,178622824447,714491297791] [3,0,3,59,3,13,3,509,3,0,3,89,3,181,3,26947,3,13,3,8263,3,0,3,0,3,491,3,173] wTree7 wTree8
private def wTree10 : Cache := (.node 147429 154590511102 [75483647] [89,5,11,13,7,5,1499,7,0,5,7,89,11,5,19,13,7,5,1019] (.node 131071 9007130535264254 [4194271,67108351,68718952447,1099503239167] [11,3,13,3,0,3,71,3,0,3,11,3,8941,3,13,3,61,3,0,3,11,3,0,3,311,3,13,3,37,3,11,3,367,3,1571] (.node 110001 1845510537214 [880007,7040063,14080127,225282047,901128191,14418051071,922755268607] [19,251,0,5,173,0,0,5,13,11,0,5,0,67,47,5,0,8669,19,5,13,104681,0] (.node 105983 868212734 [423931,6782911,108526591] [3,0,3,11,3,0,3,373,3,0,3,277] (.node 104477 876416598014 [6686527,106984447,27388018687,438208299007] [3,7,3,13,3,0,3,7,3,0,3,83,3,7,3,13,3,0,3,7,3,0] .nil .nil) .nil) (.node 126943 545216033456126 [16248703,259979263,4159668223] [5,3,211,3,5,3,0,3,5,3,0,3,5,3,0,3,5,3,822587,3,5,3,163,3,5,3,251,3,5,3,409897] .nil .nil)) (.node 144383 4731142142 [577531,36962047,147848191] [3,0,3,71,3,7,3,0,3,0,3,7,3,55313] (.node 140003 300654153170942 [2293809151,36700946431,9395442286591] [3,103,3,29,3,19,3,787,3,23,3,113,3,0,3,42499,3,0,3,43597,3,4021,3,19,3,0,3,2328857,3,11297303] .nil .nil) (.node 146779 2462542987262 [1174231,4809654271,19238617087,76954468351] [11,3,0,3,29,3,23,3,97,3,11,3,13711,3,0,3,0,3,0,3,11,3,359] .nil .nil))) (.node 209529 3432923134 [419057,6704927,26819711,53639423,429115391,1716461567] [0,5,53,47,0,5,0,0,13,5,0,2143,0] (.node 170311 11429377736702 [1395187711,1428672217087] [103,3,7,3,13,3,263,3,7,3,19,3,0,3,7,3,13,3,127,3,7,3,0,3,141871] (.node 155637 2549956606 [622547,4980383] [97,0,5,11,0,53,5,29,73,8191,5,13,3583] .nil .nil) (.node 188393 1580355026942 [790177513471] [3,7,3,17,3,769,3,7,3,467,3,17,3,7,3,61,3,29,3,7,3,0] .nil .nil)) (.node 216341 443066366 [865363] [3,0,3,5,3,41,3,5,3,131] (.node 211711 56830738825214 [] [43,3,29,3,241,3,13,3,109,3,8287,3,19,3,43,3,103,3,13,3,67,3,2011,3,3061,3,127] .nil .nil) (.node 253951 4260590780414 [507901,8126431,32505727,33285865471] [0,3,587,3,0,3,0,3,577,3,37,3,29,3,3089,3,0,3,23,3,7019,3,79] .nil .nil))))
private def wTree11 : Cache := (.node 376763 3160517115902 [1543221247] [3,7,3,59,3,67,3,7,3,2473,3,0,3,7,3,103,3,101,3,7,3,521] (.node 303067 20338482085886 [155170303] [11,3,5,3,7,3,5,3,0,3,5,3,17,3,5,3,7,3,5,3,11,3,5,3,59] (.node 288721 302745911294 [9239071] [97,3,839,3,0,3,479,3,29,3,13417,3,1193,3,181,3,59,3,263] (.node 282621 2370796781566 [565241,2260967,9043871,18087743,2315231231,9260924927,1185398390783] [0,17,0,5,0,0,19,5,83,17,787,5,0,11,0,5,41,17,71329,5,193,0] .nil .nil) (.node 293521 4924465217534 [601131007] [7,3,47,3,23,3,7,3,6827,3,0,3,7,3,61,3,11,3,7,3,29,3,151] .nil .nil)) (.node 340693 91454080811006 [2725543,11163828223,178621251583] [5,3,0,3,5,3,839,3,5,3,13,3,5,3,0,3,5,3,0,3,5,3,13,3,5,3,4339] (.node 319939 20967522302 [10238047,163808767,655235071] [7,3,29,3,0,3,7,3,0,3,0,3,7,3,1321] .nil .nil) (.node 372851 50043214102526 [1491403,6108790783] [3,0,3,5,3,43,3,5,3,109,3,5,3,0,3,5,3,62459,3,5,3,113,3,5,3,8297] .nil .nil))) (.node 393213 13194038870014 [402650111,103078428671,206156857343] [5,7,11,1873,5,233,97,7,5,0,7,1823,5,7,19,3259,5,0,0,7,5,43,7,4217] (.node 384977 3229421142014 [98554111,1576865791,25229852671] [3,167,3,1607,3,43,3,0,3,311,3,0,3,23,3,0,3,67,3,43,3,83] (.node 380829 399328149502 [48746111] [13,5,7,11,23,5,0,43,7,5,1301,7,13,5,7,23,2767,5,1237] .nil .nil) (.node 388111 26045688315902 [776221,3104887,198712831,794851327,12717621247] [0,3,0,3,907,3,311,3,0,3,0,3,41,3,0,3,23,3,37,3,1450637,3,53,3,61] .nil .nil)) (.node 441887 231676051454 [7070191,113123071,1809969151] [3,211,3,0,3,67,3,0,3,13,3,0,3,59,3,19,3,281] (.node 440337 57715851262 [880673,7045391] [0,7,5,0,7,1741,5,7,73,23,5,13,11,7,5,1013] .nil .nil) (.node 445183 29175513086 [] [5,3,379,3,5,3,7,3,5,3,7703,3,5,3,4457] .nil .nil))))
private def wTree12 : Cache := .node 262111 4397492862974 [524221,549686607871] [0,3,13,3,137,3,761,3,41,3,5197,3,71,3,13,3,131,3,28627,3,0,3,61] wTree10 wTree11
private def wTree13 : Cache := .node 103729 106218494 [207457,829831,13277311,53109247] [0,3,0,3,11,3,0,3,0] wTree9 wTree12
private def wTree14 : Cache := .node 23281 390590365694 [186247,2979967,762871807,195295182847] [101,3,0,3,13,3,0,3,1579,3,157,3,17,3,0,3,13,3,47,3,17,3,0] wTree6 wTree13
private def wTree15 : Cache := (.node 769907 1653362692980734 [3079627,197096191,3153539071,12614156287,50456625151,807306002431] [3,0,3,43,3,37,3,0,3,2521,3,0,3,0,3,0,3,43,3,0,3,11071,3,4751,3,397,3,1487,3,331] (.node 635133 83248152574 [40648511] [5,7,13,379,5,0,877,7,5,17,7,20407,5,7,13,1489] (.node 524221 2198742237182 [274842779647] [17,3,41,3,1447,3,29,3,17,3,43,3,37,3,73,3,17,3,0,3,1423] (.node 510933 16742252542 [523195391,8371126271] [5,131,17,137,5,11,229,2161,5,0,17,17293,5,0] (.node 507901 532572798974 [266286399487] [17,3,19,3,7,3,83,3,17,3,7,3,67,3,18671,3,7,3,0] .nil .nil) .nil) (.node 524287 562948879679486 [1048573,16777183,281474439839743] [0,3,5,3,0,3,5,3,7,3,5,3,59,3,5,3,20897,3,5,3,7,3,5,3,67,3,5,3,0] .nil .nil)) (.node 681983 1396701182 [] [3,97,3,797,3,7,3,13,3,223] (.node 649023 2658398206 [2596091,5192183,166149887,1329199103] [5,0,0,7,5,23,7,0,5,7,0] .nil .nil) (.node 719613 47160557566 [2878451,5756903,92110463,11790139391] [5,0,0,347,5,601,0,11,5,83,43,19,5,0,37171] .nil .nil))) (.node 829831 212436734 [1659661,6638647] [0,3,0,3,7,3,101] (.node 786271 3297859600382 [1610283007,103058112511] [89,3,13,3,2531,3,23,3,11,3,0,3,19,3,13,3,0,3,11,3,137] (.node 770047 3229811212286 [100931600383,1614905606143] [271,3,5,3,29,3,5,3,367,3,5,3,577,3,5,3,0,3,5,3,0] .nil .nil) (.node 786431 6597061378046 [] [3,7,3,5,3,1289,3,5,3,211,3,5,3,7,3,5,3,29,3,5,3,113] .nil .nil)) (.node 880563 3606786046 [7044503,14089007,56356031] [5,31,0,0,5,0,31,23,5,73,10861] (.node 847863 444524396542 [6782903,13565807,108526463,868211711,27782774783] [5,7,0,0,5,11,0,7,5,0,7,19,5,7,0,11,5,124793] .nil .nil) (.node 909127 930946046 [] [193,3,5,3,7,3,5,3,283] .nil .nil))))
private def wTree16 : Cache := (.node 1306951 1370437451774 [2613901,669158911] [0,3,109,3,7,3,11,3,0,3,7,3,17,3,97,3,7,3,61] (.node 1173343 76896206846 [9386743,150187903,38448103423] [5,3,0,3,5,3,0,3,5,3,11,3,5,3,0] (.node 1048573 17592135712766 [2147477503,8796067856383] [5,3,7,3,5,3,13,3,5,3,0,3,5,3,7,3,5,3,13,3,5,3,0] (.node 1048447 1125761394147326 [2096893,8588877823,137422045183] [0,3,5,3,29,3,5,3,7,3,5,3,0,3,5,3,0,3,5,3,7,3,5,3,149,3,5,3,308813] (.node 1015423 17035971002366 [8123383] [5,3,0,3,5,3,13,3,5,3,281,3,5,3,69383,3,5,3,11,3,5,3,103] .nil .nil) .nil) (.node 1142487 37437014014 [18279791,36559583,4679626751] [73,101,5,0,0,11,5,19,13,73,5,0,137,239] .nil .nil)) (.node 1179639 4947764576254 [] [17,5,109,73,11,5,13,463,17,5,59,373,37,5,11,229,17,5,13,19,121727] (.node 1178623 19774012653566 [617937895423,9887006326783] [5,3,353,3,5,3,19,3,5,3,11,3,5,3,293,3,5,3,0,3,5,3,0] .nil .nil) (.node 1258043 10553229574142 [80514751,20611776511,5276614787071] [3,487,3,43,3,0,3,29,3,31,3,23,3,0,3,859,3,43,3,31,3,0] .nil .nil))) (.node 1572861 6597057183742 [3145721,805304831,3221219327,824632147967] [0,23,47,5,19,17,29,5,0,13,0,5,23,17,211,5,113,11,0,5,59] (.node 1572511 26382356709374 [50320351,201281407] [11,3,13,3,0,3,0,3,1493,3,11,3,109,3,13,3,5347,3,71,3,11,3,251] (.node 1335549 87526539262 [10684391,683801087,5470408703] [11,5,0,293,823,5,151,23,0,5,11,0,13,5,149] .nil .nil) (.node 1572607 1688573908615166 [12882796543] [761,3,5,3,4099,3,5,3,7,3,5,3,0,3,5,3,31,3,5,3,7,3,5,3,19,3,5,3,191] .nil .nil)) (.node 2029567 532038811646 [64946143] [13,3,5,3,0,3,5,3,7,3,5,3,13,3,5,3,10859] (.node 1695721 444523085822 [3391441,13565767,54263071,13891346431] [0,3,0,3,0,3,73,3,89,3,53,3,0,3,79,3,61] .nil .nil) (.node 2031103 133110366206 [16248823] [5,3,0,3,5,3,7,3,5,3,79,3,5,3,317] .nil .nil))))
private def wTree17 : Cache := .node 979501 1027081240574 [7836007,31344031,125376127] [11,3,0,3,0,3,0,3,29,3,11,3,19,3,47,3,245131,3,83] wTree15 wTree16
private def wTree18 : Cache := (.node 3145719 13194101784574 [6291437,6442432511,25769730047] [0,5,13,53,19,5,967,47,349,5,0,84067,0,5,13,11,23,5,251,509,8971] (.node 2358999 19324919806 [4717997,37743983,75487967,9662459903] [0,5,131,0,0,5,13,29,23,5,61,0] (.node 2310141 19378867273726 [4620281,73924511,9689433636863] [0,1709,7,5,0,7,131,5,7,8243,13,5,79,11,7,5,181763,7,257,5,7,0] (.node 2187137 1119814142 [34994191] [3,683,3,0,3,7,3,2777] (.node 2096893 8588873726 [] [5,3,7,3,5,3,13,3,5,3,21407] .nil .nil) .nil) (.node 2348131 38471778302 [4696261,18785047] [0,3,0,3,7,3,13,3,71,3,7,3,61363] .nil .nil)) (.node 3014633 101154298003454 [12058531,3086984191] [3,0,3,6451,3,347,3,19,3,0,3,29,3,37,3,79,3,193,3,61,3,863,3,4621] (.node 2596089 2658395134 [20768711,41537423,83074847,664598783,1329197567] [59,5,0,0,0,5,17,0,0] .nil .nil) (.node 3145341 3220829182 [6290681,402603647] [0,19,113,5,5821,1319,0,5,3929] .nil .nil))) (.node 4194271 1125891048472574 [33554167,137437872127] [7,3,0,3,229,3,7,3,31,3,43,3,7,3,0,3,19,3,7,3,20333,3,31013,3,7,3,3229] (.node 3485659 3654978371582 [6971317,114218074111] [0,3,257,3,7,3,223,3,13,3,7,3,191,3,0,3,7,3,257] (.node 3373999 56606310006782 [6909949951] [17,3,13,3,179,3,197,3,11,3,0,3,23539,3,13,3,17,3,11,3,239,3,3089] .nil .nil) (.node 4063201 4160717822 [8126401] [0,3,29,3,7,3,173,3,67] .nil .nil)) (.node 4717989 77299531774 [9435977,75487823,150975647,9662441471] [0,5,137,0,0,5,5563,13,109,5,0,5407,22409] (.node 4696891 19700188708862 [150300511,38476931071,153907724287] [157,3,137,3,0,3,19,3,619,3,386051,3,0,3,0,3,67,3,53,3,433] .nil .nil) (.node 4718583 309237055486 [37748663,75497327] [5,7,0,0,5,13,47,7,5,11,7,37,5,7,61] .nil .nil))))
private def wTree19 : Cache := (.node 8123383 2079586046 [] [5,3,53,3,5,3,79] (.node 6160337 51676652240894 [1577046271] [3,17,3,487,3,7,3,0,3,17,3,7,3,109,3,816691,3,7,3,19,3,64793] (.node 6028553 790174498814 [] [3,11,3,1013,3,103,3,2017,3,17,3,11,3,809,3,1021] (.node 4849627 1271300620286 [635650310143] [19,3,5,3,157,3,5,3,11,3,5,3,107,3,5,3,0] .nil .nil) (.node 6152191 1612759957502 [49217527,196870111,12599687167,806379978751] [19,3,0,3,0,3,13,3,1123,3,0,3,337,3,23,3,0] .nil .nil)) (.node 6750983 884864843774 [27003931,108015727] [3,0,3,0,3,7,3,19,3,193,3,7,3,73,3,953] (.node 6290047 402563006 [12580093] [0,3,5,3,971] .nil .nil) (.node 7833307 128340901886 [15666613] [0,3,5,3,8707,3,5,3,71,3,5,3,66697] .nil .nil))) (.node 9437157 1236947042302 [18874313,618473521151] [0,7,5,59,7,37,5,7,23,19,5,47,71,7,5,0] (.node 9130883 306381592723454 [584376511,149600387071,598401548287,9574424772607] [3,11,3,461,3,0,3,179,3,17,3,11,3,0,3,0,3,17,3,0,3,11,3,151] (.node 8126431 33285861374 [16252861,65011447,260045791] [0,3,0,3,0,3,2063,3,151,3,337] .nil .nil) (.node 9386743 2403006206 [75093943] [5,3,0,3,5,3,83] .nil .nil)) (.node 9698107 9930861566 [19396213,310339423] [0,3,5,3,0,3,5,3,2683] (.node 9623161 40362462674942 [76985287,1231764607,78832934911] [1571,3,0,3,7,3,0,3,113,3,7,3,0,3,829,3,7,3,313,3,10993] .nil .nil) (.node 10911707 22347175934 [698349247,11173587967] [3,7,3,73,3,0,3,7,3,0] .nil .nil))))
private def wTree20 : Cache := .node 4811581 78832943102 [9623161,153970591] [0,3,61,3,0,3,29,3,13,3,173,3,59] wTree18 wTree19
private def wTree21 : Cache := .node 2080387 34085060606 [66572383,17042530303] [113,3,5,3,0,3,5,3,7,3,5,3,0] wTree17 wTree20
private def wTree22 : Cache := (.node 18874313 40532278534733822 [75497251,1207956031,19327296511,1236946976767,316658426052607] [3,0,3,1319,3,0,3,13,3,0,3,5927,3,37,3,0,3,41,3,13,3,197,3,0,3,19,3,7151,3,805523] (.node 16252897 65011586 [32505793] [0] (.node 14548881 953475465214 [116391047,465564191,238368866303] [7,41,0,5,0,19,7,5,17,7,11,5,7,0,787] (.node 14244149 116688068606 [227906383,3646502143] [3,5,3,0,3,5,3,0,3,5,3,1613] (.node 12582813 103078404094 [1610600063,3221200127] [5,2707,41,13,5,3037,0,0,5,11,4241,73061] .nil .nil) .nil) (.node 16248703 1064874999806 [2079833983] [5,3,2239,3,5,3,0,3,5,3,7,3,5,3,3697] .nil .nil)) (.node 18872037 2473595633662 [37744073,77299863551] [0,7,5,1063,7,89,5,7,29,1667,5,0,40847,7,5,71] (.node 16777183 68719341566 [] [5,3,19,3,5,3,17,3,5,3,33773] .nil .nil) (.node 18874111 1236933738494 [603971551] [7,3,359,3,0,3,7,3,3467,3,397,3,7,3,1291] .nil .nil))) (.node 21338011 341408174 [42676021] [0,3,521] (.node 19396177 1241355326 [620677663] [151,3,5,3,0] (.node 18874367 10133098624712702 [75497467,19327351807] [3,0,3,127,3,7,3,661,3,0,3,7,3,359,3,29,3,7,3,479,3,137,3,7,3,6395639,3,17940841] .nil .nil) (.node 19398619 81363705266174 [158913486847] [73,3,67,3,7,3,13,3,19,3,7,3,0,3,257,3,7,3,13,3,13127] .nil .nil)) (.node 25161727 412249735166 [] [197,3,5,3,5059,3,5,3,229,3,5,3,223211] (.node 21813247 5718211821566 [43626493,698023903] [0,3,5,3,0,3,5,3,7,3,5,3,29,3,5,3,67] .nil .nil) (.node 28280761 1853407952894 [56561521,226246087,904984351,3619937407] [0,3,0,3,0,3,0,3,44963,3,13,3,227,3,163] .nil .nil))))
private def wTree23 : Cache := (.node 43609051 11431851065342 [5715925532671] [797,3,13,3,62207,3,23,3,11,3,47,3,5113,3,13,3,0] (.node 37570651 153889386494 [1202260831] [1013,3,1951,3,0,3,11,3,4421,3,22051] (.node 33554167 140736376864766 [1073733343] [17,3,5,3,0,3,5,3,17,3,5,3,79,3,5,3,17,3,5,3,73523] (.node 33548287 2251387429715966 [] [397,3,5,3,1483,3,5,3,23,3,5,3,677,3,5,3,401,3,5,3,269,3,5,3,14879] .nil .nil) (.node 35422207 36272339966 [70844413] [0,3,5,3,7,3,5,3,607] .nil .nil)) (.node 38792539 2542307835902 [77585077,19861779967,1271153917951] [0,3,23,3,7,3,13,3,0,3,7,3,15131,3,0] (.node 37748439 618470424574 [] [139,5,7,17839,2803,5,271,59,7,5,69019,7,113] .nil .nil) (.node 38797201 162727255343102 [310377607,4966041727] [29,3,0,3,7,3,0,3,19,3,7,3,245899,3,971,3,7,3,73,3,109] .nil .nil))) (.node 50331549 6597056790526 [100663097,3298528395263] [0,5,2551,113,7,5,59,7,13,5,7,53,37,5,32839,0] (.node 49217527 196870106 [98435053] [0] (.node 43646643 89388324862 [698346287,2793385151,5586770303,11173540607] [5,829,11,0,5,0,0,0,5,4969] .nil .nil) (.node 50320351 13191178092542 [1610251231,25764019711,103056078847] [7,3,31,3,0,3,7,3,0,3,0,3,7,3,59,3,197] .nil .nil)) (.node 67108351 4398012891134 [536866807,2199006445567] [31,3,0,3,7,3,761,3,11,3,7,3,18583,3,0] (.node 58195857 30511389474814 [116391713,1862267423,7627847368703,15255694737407] [0,3529,5,29,0,11,5,137,2903,587,5,4889,151,19,5,11,0,0] .nil .nil) (.node 70844413 4642859450366 [566755303,9068084863] [5,3,0,3,5,3,0,3,5,3,419,3,5,3,61] .nil .nil))))
private def wTree24 : Cache := .node 28491739 116702162942 [56983477,3646942591,58351081471] [0,3,1667,3,16937,3,0,3,11633,3,0] wTree22 wTree23
private def wTree25 : Cache := (.node 155170303 39723597566 [19861798783] [5,3,7,3,5,3,0] (.node 100662501 6597017665534 [201325001,805300007,3298508832767] [0,7,0,5,7,11,97,5,41,13,7,5,37,7,0] (.node 98554111 6458842218494 [197108221,3153731551,50459704831] [0,3,11,3,0,3,13,3,0,3,1033,3,11,3,587] (.node 96468233 12644284235774 [1580535529471,6322142117887] [3,233,3,17,3,7,3,11,3,13,3,7,3,0,3,0] (.node 77585041 5084613246974 [39723540991] [11,3,79,3,7,3,31,3,0,3,7,3,56671,3,2539] .nil .nil) .nil) (.node 100646911 1688574965579774 [12882804607] [17,3,7,3,79,3,0,3,7,3,167,3,292661,3,7,3,17,3,11,3,7,3,103] .nil .nil)) (.node 141688831 580357451774 [1133510647,72544681471] [7,3,0,3,13,3,7,3,0,3,139] (.node 108526591 1778099666942 [3472850911,222262458367] [761,3,271,3,0,3,11,3,527203,3,0,3,608089] .nil .nil) (.node 150994647 1236948148222 [603978587] [101,0,5,31,13,239,5,17,31,11,5,128173] .nil .nil))) (.node 259979263 4361728250871806 [33277345663,136304007839743] [5,3,4021,3,5,3,0,3,5,3,55381,3,5,3,797,3,5,3,0,3,5,3,31859] (.node 201325053 6597019336702 [805300211,824627417087] [5,0,71,73,5,47,37,119653,5,103,11,0,5,631] (.node 200277443 410168203262 [3204439087] [3,7,3,0,3,43,3,7,3,56957] .nil .nil) (.node 227631067 14568388286 [455262133] [0,3,5,3,167] .nil .nil)) (.node 519958657 33277354046 [1039917313] [0,3,5,3,233] (.node 300565171 1231114940414 [2404521367,9618085471] [7,3,0,3,0,3,7,3,71,3,2437] .nil .nil) (.node 519962623 545220327374846 [4159700983,1064883451903] [5,3,0,3,5,3,67,3,5,3,0,3,5,3,23,3,5,3,61] .nil .nil))))
private def wTree26 : Cache := (.node 1577046271 6459581526014 [3154092541,50465480671,201861922687] [0,3,139,3,0,3,0,3,13,3,227] (.node 787478323 201594450686 [6299826583] [5,3,0,3,5,3,1607] (.node 620755771 40681850208254 [19864184671,79456738687] [67,3,677,3,0,3,0,3,47,3,61,3,263,3,168533] (.node 584376511 38297699024894 [74800193407,299200773631,19148849512447] [4157,3,17,3,457,3,0,3,0,3,17,3,47,3,0] .nil .nil) (.node 771745841 1580535482366 [3086983363] [3,0,3,5,3,107,3,5,3,357611] .nil .nil)) (.node 1073602561 17589904359422 [2147205121] [0,3,13,3,53,3,619,3,19,3,3833,3,13553] (.node 788527601 25838472429566 [3154110403] [3,0,3,5,3,7,3,5,3,13,3,5,3,211] .nil .nil) (.node 1241504179 5085201117182 [] [159157,3,1759,3,47,3,13,3,16451,3,1021] .nil .nil))) (.node 4294434817 274843828286 [] [1447,3,5,3,7817] (.node 2147483647 8589934586 [] [9241] (.node 2147074051 35177661251582 [4294148101] [0,3,13,3,139,3,23,3,19427,3,419,3,181] .nil .nil) (.node 2413293061 9884848377854 [19306344487,4942424188927] [7,3,0,3,7523,3,7,3,185893,3,0] .nil .nil)) (.node 19238617051 78801375440894 [38477234101,153908936407] [0,3,0,3,19,3,59,3,1319,3,70991] (.node 6442450941 105553116217342 [206158430111,3298534881791] [109,11,1667,5,0,1627,179,5,0,13,29,5,2715617] .nil .nil) (.node 79456894939 81363860417534 [635655159511] [198571,3,0,3,7,3,13,3,599] .nil .nil))))
private def wTree27 : Cache := .node 536866807 140736412254206 [70368206127103] [29,3,5,3,59,3,5,3,7,3,5,3,2297,3,5,3,0] wTree25 wTree26
private def wTree28 : Cache := .node 75401743 308845539326 [603213943] [5,3,0,3,5,3,7,3,5,3,281] wTree24 wTree27
private def wTree29 : Cache := .node 12057083 25285535727614 [48228331,12346452991] [3,0,3,19,3,11,3,3461,3,0,3,607,3,2099,3,11,3,13,3,3923] wTree21 wTree28
private def wTree30 : Cache := .node 507811 532478427134 [16249951,266239213567] [683,3,11,3,0,3,4027,3,71,3,29,3,11,3,13,3,53,3,0] wTree14 wTree29
private def wTreeRoot : Cache := wTree30
set_option maxHeartbeats 24000000 in
private theorem validW0 : validateW wTree0 = true := by decide +kernel
set_option maxHeartbeats 24000000 in
private theorem validW1 : validateW wTree1 = true := by decide +kernel
private theorem validW2 : validateW wTree2 = true :=
  checked_wrow (by decide +kernel) validW0 validW1
set_option maxHeartbeats 24000000 in
private theorem validW3 : validateW wTree3 = true := by decide +kernel
set_option maxHeartbeats 24000000 in
private theorem validW4 : validateW wTree4 = true := by decide +kernel
private theorem validW5 : validateW wTree5 = true :=
  checked_wrow (by decide +kernel) validW3 validW4
private theorem validW6 : validateW wTree6 = true :=
  checked_wrow (by decide +kernel) validW2 validW5
set_option maxHeartbeats 24000000 in
private theorem validW7 : validateW wTree7 = true := by decide +kernel
set_option maxHeartbeats 24000000 in
private theorem validW8 : validateW wTree8 = true := by decide +kernel
private theorem validW9 : validateW wTree9 = true :=
  checked_wrow (by decide +kernel) validW7 validW8
set_option maxHeartbeats 24000000 in
private theorem validW10 : validateW wTree10 = true := by decide +kernel
set_option maxHeartbeats 24000000 in
private theorem validW11 : validateW wTree11 = true := by decide +kernel
private theorem validW12 : validateW wTree12 = true :=
  checked_wrow (by decide +kernel) validW10 validW11
private theorem validW13 : validateW wTree13 = true :=
  checked_wrow (by decide +kernel) validW9 validW12
private theorem validW14 : validateW wTree14 = true :=
  checked_wrow (by decide +kernel) validW6 validW13
set_option maxHeartbeats 24000000 in
private theorem validW15 : validateW wTree15 = true := by decide +kernel
set_option maxHeartbeats 24000000 in
private theorem validW16 : validateW wTree16 = true := by decide +kernel
private theorem validW17 : validateW wTree17 = true :=
  checked_wrow (by decide +kernel) validW15 validW16
set_option maxHeartbeats 24000000 in
private theorem validW18 : validateW wTree18 = true := by decide +kernel
set_option maxHeartbeats 24000000 in
private theorem validW19 : validateW wTree19 = true := by decide +kernel
private theorem validW20 : validateW wTree20 = true :=
  checked_wrow (by decide +kernel) validW18 validW19
private theorem validW21 : validateW wTree21 = true :=
  checked_wrow (by decide +kernel) validW17 validW20
set_option maxHeartbeats 24000000 in
private theorem validW22 : validateW wTree22 = true := by decide +kernel
set_option maxHeartbeats 24000000 in
private theorem validW23 : validateW wTree23 = true := by decide +kernel
private theorem validW24 : validateW wTree24 = true :=
  checked_wrow (by decide +kernel) validW22 validW23
set_option maxHeartbeats 24000000 in
private theorem validW25 : validateW wTree25 = true := by decide +kernel
set_option maxHeartbeats 24000000 in
private theorem validW26 : validateW wTree26 = true := by decide +kernel
private theorem validW27 : validateW wTree27 = true :=
  checked_wrow (by decide +kernel) validW25 validW26
private theorem validW28 : validateW wTree28 = true :=
  checked_wrow (by decide +kernel) validW24 validW27
private theorem validW29 : validateW wTree29 = true :=
  checked_wrow (by decide +kernel) validW21 validW28
private theorem validW30 : validateW wTree30 = true :=
  checked_wrow (by decide +kernel) validW14 validW29
private theorem validRoot : validateW wTreeRoot = true := validW30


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

def row (present : Bool) (s : Node) (lo hi d : Nat) : List Nat :=
  if hi+1<2*d then [] else
  if !rowShape s.parts d then [] else
  let fixedOK := fun p=> !(excluded present).contains p
  match lookup d table with
  | some (H,ps) =>
    if hi≤H then ps.filter (fun p=>lo-1<p && p≤hi && fixedOK p)
    else scan (lo-1) hi (fun p=> fixedOK p && !excludesComposite p) 128 (2*d)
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
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      exact hb.1
    · exact scan_bounds h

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
      unfold row
      rw [if_neg (by omega), hshape_row]
      simp only [Bool.not_true, Bool.false_eq_true, if_false]
      cases hk : lookup d table with
      | none =>
        dsimp only
        exact hscan_row
      | some ent =>
        obtain ⟨H, ps⟩ := ent
        dsimp only
        by_cases hfit : hi ≤ H
        · rw [if_pos hfit]
          exact lookup_valid table_valid hk p (lo-1) hi (fun q => !(excluded present).contains q) hp hfit hscan_row
        · rw [if_neg hfit]
          exact hscan_row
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

theorem one_layer (present : Bool) (k : ℕ) (s : Node) :
    run present (k+1) s = ((children present s).map (fun xs => xs.all (run present k))).getD false := by
  by_cases o : 2*s.denominator ≤ 2^s.twos
  · simp only [run,children,if_pos o]; rfl
  by_cases g : threshold*(2*s.denominator-2^s.twos) ≤ 2^s.twos
  · simp only [run,children,if_neg o,if_pos g]; rfl
  by_cases b : 2^128 ≤ ceiling s+1
  · simp only [run,children,if_neg o,if_neg g,if_pos b]; rfl
  by_cases u : ceiling s < floor s
  · simp only [run,children,if_neg o,if_neg g,if_neg b,if_pos u]; rfl
  cases h : choices present s (floor s) (ceiling s) with
  | nil => simp only [run,children,if_neg o,if_neg g,if_neg b,if_neg u,h]; rfl
  | cons p tail =>
    simp only [run,children,if_neg o,if_neg g,if_neg b,if_neg u,h]
    split <;> simp_all [List.all_map,Function.comp_def]

theorem link {present : Bool} {k : ℕ} {s : Node} {xs : List Node}
    (layer : children present s = some xs) (rest : xs.all (run present k) = true) :
    run present (k+1) s = true := by
  rw [one_layer,layer]
  exact rest

def cutRun (present : Bool) (refs : List (ℕ × Node)) : ℕ → Node → Bool
  | 0, s => refs.contains (0,s)
  | k+1, s => if refs.contains (k+1,s) then true else
      match children present s with
      | none => false
      | some xs => xs.all (cutRun present refs k)

theorem cut_sound {present : Bool} {refs : List (ℕ × Node)}
    (known : ∀ z∈refs,run present z.1 z.2 = true) :
    ∀ k s, cutRun present refs k s = true → run present k s = true := by
  intro k
  induction k with
  | zero =>
    intro s h
    exact known (0,s) (by simpa [cutRun] using h)
  | succ k ih =>
    intro s h
    by_cases seen : (k+1,s)∈refs
    · exact known (k+1,s) seen
    · have skip : refs.contains (k+1,s) = false := by simpa using seen
      cases next : children present s with
      | none => simp only [cutRun,skip,Bool.false_eq_true,if_false,next] at h
      | some xs =>
        apply link next
        have all : xs.all (cutRun present refs k) = true := by
          simpa only [cutRun,skip,Bool.false_eq_true,if_false,next] using h
        exact List.all_eq_true.mpr (fun q hq => ih q (List.all_eq_true.mp all q hq))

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

def unpack (n b : Nat) : Tree := (decodeNodes n b []).headD (.ref 0)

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
private def p_x0 : Point := (71,⟨[37,23,47,8191,23773,131071,16777183,18874367],[],83076751757893074725819331121056457,117,18874368⟩)
private def t_x0 : Tree := unpackWide 73 0x18488b458d02f1b1efa2c28bc70a45d3458b25165c233d0506846168b060085c8d180c0165cf60c0165cf40432162e69020a2e119ec284402d140c0502e8a060041a72060059e81800271020582e79020b02e7a0e00b34810016890200130830059ac082e16467a0a02c17448102c173c83016226a0217822769a0a02c325d121c0012e8b0a002d12140013881002cf40c00b3d0100418580d80402c3d011702c6a02058322e990e02cb88d14045c16463d010160f204230b9ac28020c004610206855022e0b42d16240103883016089020069c82801679060091c5d1a042c03c83059182e8a0200b1e81802c790a00830830160f404232e0b228082d183601055e119b80811bb167b020d724085fc5a2c3828232e7b0e0106944091ca62e2d16141702cf40c01022e1182d141400b3c812f46058f8040a0b9b40802d19ec0808175e7b021602e7a02
private def p_x1 : Point := (72,⟨[37,23,47,8191,23773,131071,16777183],[2],39614084319809913229533683439,96,16777184⟩)
private def t_x1 : Tree := unpackWide 127 0x30ff01cff8d01327336010694429e99250253160083004086808820c0b1281802042e0b2c830165cb20c0592809ea50d02520a00882040d02410200882043202290506864a414190d2901034290100a2040010085014a0d29070c804a21402c8100b204028810012881034c812903188d3204a60401abcf414a41e8b3d050b02aecf41401060081230123d83008a33d050004ba2c18002710616035810068139010b2206d02760167a0a1702cd6042cb81a8080a0d40c14069062e162f36030d032620a0b0348302c173d810582e69060582e7a020d0114c2808685106010694838c802530a010694c2816164180b0d404002620632004c6042e0b4046201290500a404034a404028810102883008690808004c21c349405898c28643408c41c0d012a050d02885068290302c2c830165c6a020d052020085206014409283408c40c4a1a046402190d023181314a3404c998383408520e32021482834148182e168083414408021481805102014408640928d31051e81191a6306008100408640928d310300408692b10231030d0295899188180434c948180234c94c086a53d02c4c405240abfdb46409c868d4028cd6041a0098818680830830b46222d01614be40d51a398d01323528aa040166902311af408c40c6235e8118c08946bd6204c404010a20432358811880808144086801308101034610201a3481014326a02024ff02aff030ff023648e81c040a2047b54681188086801308101028810011a6202
private def p_x2 : Point := (72,⟨[47,8191,23773,131071,524287,13942783],[2],20282410925982119577703839104043,105,13942784⟩)
private def t_x2 : Tree := unpackWide 45 0x13d1a318f188087fde81320900a2048c009a808118d350101902620200831101a808b8145a060a5c16808034d414040610a001310500098c3808148080027202001308300408004c414010601030810004e4040a0b40c029030b05cb8048c069b808680294c414940834c984285888348302c2d0700a6041a0a414050b61401020085102028590601435012352162e0106810a20c1a0528a4045ce8026b024a0099310506a50264aa045c009a808021a5202
private def p_x3 : Point := (73,⟨[37,23,47,8191,23773,131071,524287],[2],1237940208781186923774541071,91,524288⟩)
private def t_x3 : Tree := unpackWide 119 0x9408646ed39a13d009992631601068c63c3401290700828830059a4080414418160d2041a0098c08022183010818020c01020b0b96c082c2e5b020b05a020d008c6148c059a8080094c09180b35010b094b9a83802140102002308100129810584c024a041a520601069500800944080094408da0648d318d2506204e41c9518166a0200b3481178310a8c02020510200b3487050546a0a020510a0b85af3581092e8c4b0202103059712818b82c940402cb4042c0b2046402c4620e5ed48a2cd60c16442d030142d830172d81011a0a404020d2881001288300b2c814700519a8082214350302f166a0200080143408520e16035050501a808080c204110a2d810d010a40c646808a4048c1281a68b166a5c1436830501a4180a0d214028b40c0106058350100a0f4042e059a82888583503170a06902462e0b3601052e08cf414742c173d05232202cf4145c582f3d832316760f80c2e8d783d810b850ecf80c04061060b0b87a024644059e8185c288c7b06462e0d6040b05cf40cbd18b05cf80534581a768a0abf345834ed1a0c4474586a0222160d2042e0ca3a28188858348106810a414110a2d0119aa340a52a81044292c73d01044286902251a06a9541822145a021a640928c6143a442979a8092811a32f4c60c32021a62066294c811a3181088531337cf6041a250354e41c004c98408050d3481016ffed026528d1d4186804510200230810041a6102
private def p_x4 : Point := (74,⟨[37,23,47,8191,23773,131071],[2],2361188068331251630833,72,131072⟩)
private def t_x4 : Tree := unpackWide 114 0xc81316d311708850ba0c01060148080023234290300441062e0516c08164635071192851a82858b8ecd804010a20411015e6b0e0145a06058590209464498040506906220516c0822165a06008100b2e6a0a04a2cd20c05429b4182816818040c2040166906090590292049fe04646312020d14408c7680810ff98c1869e409932090082905170906b020485a025e54059e808241734810a81669020288cd604f52c9011882894c86948086468510211160d404027ff32058816ff990780a44960c009040918297174282ce911680804144180205558404621e0e8b16c0896480e1310b30868102aff328b00418020c01024af46408c42c0106008100829030172e0300b2c8100990d290502c2d0102c2c810d020a20402061020083010d252a8300d29030d02901011166d020081022166a06008103464a6040d3229812f0e868b3d0100b1a4182f025cd61c02cb20474484d020222cd20c14b82d811962f404621a32021a52120d0121850b02d01004410600811709069020485902190234520276842c5cdc0c090b2041a9404a40c09069a40834c9294c0834ca51480806459e40b0b1aa04530202e2cd404632404a40411171cb804008d18819880231030059a4080a0d205240d02620a002510202e2cd204222c490211161640844585902
private def p_x5 : Point := (74,⟨[37,23,47,23773,262111],[2],576464129520991983,60,262112⟩)
private def t_x5 : Tree := unpackWide 101 0xaac404522a118b5336070162d0102d25d9ac0a382d85d9f40908585a0e0909204120b20c02cb20c0b8b2d030165cb20c010209035050b81669060b82cd60c0166a0a00810059a808046234c40c2c06912008510200a590600810584a02222c1680802144280214408585cecd6044a340910280220830164a02623204520a1705968086802510e016294c94818020401020025102008821401104180516828020401060a094042c2e2d0179635408a625864814aaa62220d4a64540e620234861494c80918085816408b859d16c081a04510600a34811785989a809e99021a310b02c2c811281c264640a05c2cd2041902c4a80417059a408c46814a5302251a0452022f0b0d404c4c8340988780b25810162d010162d010c810d18818004c20400261020086944080b8b3481002410202c59020045102008820c05928082e2c5a023d1a02520602c5902021ff929408698c583204520a0b8596808c808694828340452020081058b86a06016348300b1a8095528d02318502c5dd9b00a48c813d310300b2c810581a40bcbd332408c80c0090408022083002410202c59023132045202
private def p_x6 : Point := (75,⟨[23,8191,11887,27823],[2],144117464608341009,58,27824⟩)
private def t_x6 : Tree := unpackWide 131 0x994a441a002510a46e40535030905cb2042c152d0119011a43160234208300408020c2c0b4040410438cbd0234520a01251483816164081616408161640804144082c2481008d4a4206008820c013241020234148382c168082c1681858168180204043429030042883004c8a2040102320d2207004380204021040816164086804841402104181625810b2e8c2d0302cb8b20c2e162c83002288300a20400904185816818581681802040d3204a42c646808a42c05089a4083409914828051681802041a04c8a404020a21c04c21a621632964bdda04c834bd08b0b9b01919712168182c1642858164080204c408d32f4a41432046a529831723121a808120d204422c2e6a020d62964813107004c8d29030121a408120b9e40802144080468c94418680830810080d38811180a69020125148083404520201034c204010a204010d288106810610e014348300a1b408050d20c0c809881848683501491a04c9e98c080214408340231050b110690a46bcd40a7c060b85e7d060009c4082c4474d40c02889a818014d20c24069062e2416c0858881e81858441e4182c443a7d02004510e0234ca50c61c165ce949ac082cb9d0d40c2c2e746a0600a3505016446a020023081019234ca518c19e808d3354c60c6202364988184a0234c20cf524c8162620201051020d320252021a640231070581a4085c0135010b8046a0200810646908382c1681805a060105106162e0d40406908192990d2201064690c080a645a02
private def p_x7 : Point := (75,⟨[37,8191,11887,34591],[2],288236956093384707,59,34592⟩)
private def t_x7 : Tree := unpackWide 64 0x99104580a645d0a1a94c804c40c0a84886a0a292a1484d4042c112c8315048b21401024654125c0201a530a020510a0b059022e2c3a35010012883000984181a0430830b044b20405324a0a1a00948285911d16808591290d60c2e14746a0608828d40c050690616035010b04b062e0980c021041816164083528132521200991a52120b52193583170e86b06010d0c20c0b110f20c01488f40c00a3c830004e204640234a4141a6404a4140434ca518828b8b034810581a4080814408080c21416069020103081496204c8d2a030d2501188286810308100818408c81a04c40c0206102014c8d6040d0264a40c652834098828040c2041a01184098c9026528d318300818408099629484142e0a2d0100994a42020285902
private def p_x8 : Point := (76,⟨[37,743,8191,8647],[2],4503690686357091,53,8648⟩)
private def t_x8 : Tree := unpackWide 132 0x640a5210f0c8d0a8143404288305a1172d030122c8300b2c8301a04a20c05c09a808021442816164080b0d2040d1083828b85a02321a04840c058b2142e2c2d0302cb8b404160b40c01020b8960c010602c590262f468c94c5864340948580234511611910b35030162c8301028830582e0102c5cb40c242e2d030164b02629408d150181a0451027a352808c41c1646446a021ac401310b2502664e1190592810d6231090c802610e5e064d214160690a0205102020520600830b05cb6041603c8702c1a808080c204040d18818020c2c171ac0802cd2048c059a80918a978b35012315178b3d0106811929010a8166a0604bb1536810a81669060485cd40c010a0081004083404310700434a414048b2045c121a4082a0b34810540b3c81068cb129030042881490264c4620a02c88d804620264620a00b3481002cf2040b0b9a8080b17350100996218818026529480894340bd31051e990234630200434c204190234a2044a34c811881859791461ec18ec8c2971e82802879060163503010184182c5d78da045e2ed458f60c845c0b3d050a85918f404422e0b3f010c8d0229030b23221a818588c88d40c0586a0612119735810d7a6528118c282c0d2042e3a026a02008131329648d2989045186b06008d0c20c2c228c3f010342983004185844350103429031791462f810699012903010d32c462060b0348101a188081a148080d148081a64841c06908382c16c082c2501064690c080d1480808204358814a440a01052020248100a20404102
private def p_x9 : Point := (77,⟨[37,23,47,743,8191],[2],563026440609693,50,8192⟩)
private def t_x9 : Tree := unpackWide 114 0x36b13234a43c0011901144c8020c02188149320468a48422122d070164a06460b2581028c8b2041a024102165c5e5b060165a02010820c0b124180b248100143408840c0b0b2142e0b2c830052e0302c8cb60c0090408059641802970081a2c921417164c022e46045b060b1716418582e5a060165b060105202004864586a0a068114818585c35030b05c6a0601635011723020f414162e1a818582e350300b1a818058d604162e0f20c5c2c8d1cf604322c2c8506811041858a85906462c545c0246b468b0d60c2e8408ba043234298112811a43061a3204520a0b059021723025a02191a210119923768118c4834c811482816164082e8c0968085c2c348111868b1a8083528119318305d1811a8089408d2181004288103408a20400d0088c8d10c181a04820c08812d810e8d5e1ac181a04c8c40c0881463d810e8d0b40c0d022883022046a021902144383a345c020e8d25810640a5c263021d1a1680864685202191a2101128d6202620600451022502061ff24a644091241809168080221090162d050092d030d0188186810308100b1a80801210300d290300a6048c2a4c02005e94c09e86c9218502a2d8102a4a02168b25010b42c6a021685968084a07c94c08c86852020208124bd1a4202128d21010024102
private def p_x10 : Point := (73,⟨[37,751,3967,94207,131071,524287,18874367],[1],10384593742944732204633796550150367,114,18874368⟩)
private def t_x10 : Tree := unpackWide 132 0x340a4a5aa64e67c2c232a3d03017166a0a1609c04004a20402061021701679021901069c8a80b0d405e4027ff1a92050644021ffaa1bb409cc781702d140400838810ec0b3f81032026106004308125005898818020401324a630200810059a80bcbd033ffc2c40e7fc0f3fc0a0c98010c204058b8f20434c80bd92390b0058ba24083d026529c848002710200130810d00138810004e2040102008100408580d204298585d360401622808c40f932043fe049fe350c2c0d02c4c8e404f46408d9354e6040d029588e4040102008100168902191a4a04720200810058f205258805e99390300588902020308100585d32040b23173d05002cf2148c0b2e6a020b8167a0600130810059a818010c2040b462e6a0205918b9e808b918b179f0185cbcec59ec1802c790200b1e4180b0b9e80835540cffc04e81c170b0f404170b0f40494043262020b81679020b82c7902165c0d40c0b03c810c801390505c04a24180b171e818c80b1ec085c049e418160d20c02c69060d008c2040013c870681061022f46009ec182e2d18a5140cecbcb8b463f010ec17028a021901a730a00830810040e20c05822408046434c43c946434098858011440834041c448058b9e8182e059e40800271020161e40800871021603481010686102008100418010c204250d01390b0b00f20400861020041c40808341c40802040406102008100408080c2055408c4c8d398903418c087a251a05041c5c5e00a28086894014101000282021a00271020009c408034c404023d33246a0c48680050204001388100028102000502040013881000984080027102
private def p_x11 : Point := (74,⟨[37,751,3967,94207,131071,524287],[2,1],4951760431833427306023252009,93,524288⟩)
private def t_x11 : Tree := unpackWide 94 0xb7ff081021ff027ff1a63261881f324c624004a2040102004c94818020400904080020680984481a0c80c01060161e40800a5310500b2d0100b1a808058d204340128811881da94c98c680264c4c43c1406a0200c4142cb81ac08040c204641a05298c680681318b0040825009c82800871020059e40858173501170b5e766e0200264c40c010217036012f2e06c02170358106829010680529939030d010388103408c98848004c20c00139010062020148080d0232740200d310100698808031012502926469908805202014818020c010200a5b020053501001188080296408004c405246bd3102620600c204014b204014b204004a2040026102027ff6205bff576813187019384358988780520a1605a020083004085c151968085c0a5a027a04cb121010b81519a8085c0a3481611ac648132630612bd0234c404004a204008a20584093fc09ffeaf9026212029465e8d310b05844b204026468a204026434a204023441020b03481011a0a204320234a80585ef963540988181a0451027b25b4087fc09881804144080814408011a5202
private def p_x12 : Point := (75,⟨[37,751,3967,94207,131071],[2,1],9444751504106390786007,74,131072⟩)
private def t_x12 : Tree := unpackWide 140 0x4c86b1291300043404c9483808144398a5011a54060dc324094c78251a04c834010200452060165b021e810d3185010288300834a40402c69020081001288300128810021a61022e162501004082c425a06161725030164902021a210300869080802040110408c928d02530a0b0940c04a020d320453020b09204011040868083081256234c81298b03204a42402cba045c0b40402cb404004a404050b20434c808a424043494a61c020a2148c2c44b6042c112d0117020ba0c165c2d030082901191a042903011a2529030582c81008288100828810082881194ac408d29030082881004081a4a04c43401061020d329408c4340528d3d6262164a043234c42c023d1a630e00850b02c810004e204010a0d12813181004080c409c8180204c4011a630e00d31810049a4080510202034c204010200810581a418580d60c029010d192502621223160d4042e2c2d01008d194a620605834810059a4082c0d204020a20400862020681148388c0b35810b02d030b02d0100a2d0117163a1ac08046990c4145c0a0f20434021840868041c4092b10232f4c824646a57a6264120d020c4041a04cbd2a03230d126a6c020d021440834483481008184086528694c080414408ca56204310700408051020081004080694409ec91a04861401060589404c4052908192996204840c01104081a04841c009042801208119009140801210301a410632349484058434090c080468c94828c804510a170516c0989901148080a1640aa81323453060045106621a045202010d325202
private def p_x13 : Point := (68,⟨[37,751,1048573,108526591,519962623,1073733343],[1],1361129468963582528386916787147253382979,131,1073733344⟩)
private def t_x13 : Tree := unpackWide 116 0x36b08131318d014a321a611a0f404c42c160b9a408162e5a021a0510a02051020d3295e954082c5c350118808620600230810c928098c58162e3483110b231b408010c2040106102008d0c204010d0e204320494a614010200810b02e6902008100098408c49404c42585886928e44c1a04c862120059e80802cd404f43409918c08020402c690202c5c79023d1bb407c9c8680d021c40802cd204f46588098c280167a06179197167d0225011a31053d19011a660200810059722808004c2043d1bb40f93a0100b173c810170b3c810009840aab1923464c604004698408118b35010d190099028020401020c8d01320300408251a027122046167a020384684a731a00a48d310f0d250264a414162e1a40804144080b8b35010059a418020402e2cf20c0086102001308119008a40c0102001308100b768cf804010200810d00b3c8100b11a18c081a044a721e016348100434620e001308100b1a40802c7a02068c81310700408008c20400238810b05c3d01004080204010200130810340461020c868130830040808069c40802040b0b9b01802cd804c5e8c8098858643404c22c0102008d144080235294418020404061020081004080204329404a40404061021299013109004080204191a04a4040406102
private def p_x14 : Point := (69,⟨[37,751,1048573,33554167,108526591,519962623],[1],42535295944726348202615932446686061051,126,519962624⟩)
private def t_x14 : Tree := unpackWide 81 0x68119021ff9264220013081017166a1200130810004e20c1746166a06001308100b2e6a0a008100408462e2cdc042e2c466b0e008102c2e6b0600b3501002cf41400b3d01002cf20400100264c4241a4a02620e008c869c83824809c8582c079021a0308701018408046b14a64c41400861020081004080b462e7a023d12809c83800871020011c408020400438810680992538890010e204004388100b2e22408008d1c408020494340263060d01253103004081a6404c404043fe94f40469d0381a013271120d01129c848026468c41c010201634810058f2042c170f404010200810680861020201a710200810652868139850023461020201c4080204620132620625321a04c4140102020308100132620201034c41c01627a34e8140583d030004e20494188139030ce112813b0105c586a0200834c40403b437cbd398505c588cf404004c4e40caa01c2c4e8042e2c466902
private def p_x15 : Point := (73,⟨[37,751,3967,105983,131071,1048573],[1],1237940387433943446807927651,91,1048574⟩)
private def t_x15 : Tree := unpackWide 116 0x10c23c049fe032708d318902c466d0600b34850059a818020400b3d0119aaf4052988a80530a0081004180204170b2d850b05cb8040b0bc0c010a0081004092808cbd32930d3201290719250d1883802cd204016690219251a530200810d0219288301041021708cd61c0b0b9a83978588cd40401061020b8bc59ec08160d21417161a818462d787a020b8b07a0205834830160f4040012e8c5e5b0a0b2e465b0a02c5a0a0081004080b1735830041805964082cb8590605970d4042cb832690e05834d41c002620e0049e418004c20400261060081000984185816808002720a02f167b060081002cf40c2c06a0205a38d368105970c9a818165c327f020b2e0c9e8088c5894d60c170c9ac180b0d348300b0d3d81178b859ac18462c36830161a428058d40c01020161e80836480a5310700528698828010d31030c64810d39810029434e4040d013262060049469c81800869c8081b240529cc0b699012532010b814b4045c0a8c6a0a0b2e25010585cb40c8c0b2d030b82d0302c2c830161a809e814a6484042e05466a02196202530600994a520602c590200a348100bd4ac4698818020c204048b204040a2040106102021a64093fe498c18b81508d20c8cb82ad766b02011a0c204010698428068130832305911ac08050d204010a2040106102
private def p_x16 : Point := (71,⟨[37,23,751,126943,786431,1048573,4194271],[2],649037320951225159341955826791407,110,4194272⟩)
private def t_x16 : Tree := unpackWide 128 0x193d4a3408e634041a32c4e444020d62641a00834c41cc409e8d19428649408c8140b5e5c6c024a1902330102c5c6a0200850d320620e058b8d6041a06206068318106990630200810161a808020c2145c161a808580d4042c5c1a428ba302cd40c2e8c166d021605cd40c0166a02162e119e829182d78b9f408580b9e8180b859e80988680a5318500218418580d404052834c98c182c17350100418808640235e9cc58580790a5e2e997229f818a62c8dd9f43802c79120009c808170b35050059a418020d308300b466e020b02e7a0208c2cb9e8180584503002cf2041782cca280802c790e00b350500818408040710200b467a06002d140400b4a8a020bc5cd80c01669061788c59ec08b8b01ec0858b8112140582e8a0a2f8591c946870ec0b2e8a1205c167a0e0101c4182d185dd9f4082c07a020b0114041782cba30280584503004080582681802041782cca28180582682802042c0228083b02cba70082f0b9f02811859e8285e23167b060041020c058228085e230b45810230b3d030bc46168b02005a3448502f0b468a0602f0b469b020760b469a0223761617458302d1af6b2a8b060059e8280167a02002d14045c5bb2316a3008020c9c8180b07906168c0b9ec081a4a0589c8280c90c8d4a730a0b01e4082c0d20400834e204342502c4e60c0203881068903d01231a24a43d81231a2452a68b020d120e9e8080b7fc086b133b4e80c01064e4040203881069299026312068c8131850121a408090790200830810d01061021a020710219311a0769d02868081c40812044810080e204020388100808102
private def p_x17 : Point := (73,⟨[37,751,126943,131071,524287,565247],[2],316912974475272762737383669827,99,565248⟩)
private def t_x17 : Tree := unpackWide 67 0x190d023087004692988692b1921a04c60c32c404a40401669060bcb8b368100a1a828228c35890581a4180b0d204028b40c008610202970d41402c6a0a0009c408580d20402970fa0402971a818230a5c7b02293b16358111d905763d8500a5c3c8b0b97c71684fc1402c3d0100218418004c20c010211829737850021840817059ec080297467a0a08c2971ec180b859140c0162a8a0608c0945030175e028e0208c165d140c8d4cbc2cba3408052e1e818029711404014baf468a021752762c7a0a0165cd414118b3b3f810b0b86a06008102ce9d9ac085822bcd40cbc05466a061702cd4142c2ea4b40c2e052c870052e0500408020417052d030161a818582e358105c0a6b02059752350300d29030052d0300418582e350100a2e6a0211852e368149191a046302
private def p_x18 : Point := (74,⟨[37,23,751,126943,131071,524287],[2,1],38685734269786165391199729,86,524288⟩)
private def t_x18 : Tree := unpackWide 118 0xca5021ff7a04641a000810ffd50324699320700234390124d532026416027ff191b84099468008c20400461020905a0200434c41c351895e2e81190c40988280204040610200810482c812501621a620a008100408c92b11a04c6242e0a8c6a06168c2e350305c2c69060b6222358501a18818040c20c0b0690600b35010051ac180b8d60c2c0b404020d4a62060b814d40c2c06a06058b8d40c0b86d0a004308500b1ac080587b0200230830058f604f468c812a030c8d012903010d0a40c160b204021a652988180211348102cb86a0201634810165c6a0202888d2047a0588d25390b05c2c3c850900f2141203d8104845dc53e810d059d0f40c02068e40c0d008e40c5c028f604676810ff817ac4731a01434831d82975e6c020699025212004694828b80a59022e014d404004a204340228810d0046102002a53daa6468e42c324a34620e068c8c40c340218408020c204010610219256234c41c0d194a620600434c204010610200830810c98c91a39030040e20402038810080e20433240b118c08664d502c4c6040283c8100a2269020c811a52027ac40a51a31050c868118838c8681313107251a0266a990283448e8d60c1a041842918585cd40c165d886a060085004080027102162e0d6041a04188181a2434810161a408058d204943588118818008c204008610202888d204940ed3234630e0d3d0231033d0d620463024a34025106251ac4094808340992101008d92646202
private def p_x19 : Point := (76,⟨[37,751,3967,105983],[1],9007296277956897,54,105984⟩)
private def t_x19 : Tree := unpackWide 140 0x3d3210c48021c0468420a62046ed230100441027ac408d02aff2a850127fb1f354095048582e5a065e2e2c5a06008105c49280868088204c23588129870040801208100241020b85164081a04510232940b114c48cbd0234530e0234c98948483d02520e0232348404f589281290900828810084102008100408020404646bd29070b828b60c01021902f4694838086992105010690c28682083034420202082043402420602c9204047a34a814c46804a4142e2c2d0112804a404160b2052434099298119021a42020b0b964082c164092811a148386404694428340882041a04288100408009440988d7a0453027a029468c6342c442c8311852a2d030122d030b02c81000404144680a545902020d14828049641808144080834510632043529500816164185816428051022e2c16c08680994a54060d0094828009482805102324a025302020c94818c8118948080234520602c8968081616408699008c42c2e161a828a85835051723091ac1802cda04125cbc6f021a160d20c029434620600a34830b0b86a0601634830b8166a0600b35030009842800944080167902320468310902cb86906322a163603068486c0605834830059a808c8d0125310506810c988281a06a9932030d00ed4a65061a009931050d4a0098c3aa8d004c41c0166a062d1d8b37810b01a408020c204010698408080c2040046102321a06ab132810c8d0296a98c086408d2531830845971a808165c34810051a408046830830c811a9462020d3202310102a3111a809ea50234c8127f99428028d204f5899023464021d762d48d4040210408b918940c162e4906162e8c5b020d0840c340429030582e6902
private def p_x20 : Point := (76,⟨[37,751,3967,94207],[2,1],72058285235531817,57,94208⟩)
private def t_x20 : Tree := unpackWide 73 0x497ac409087aa811a2107191a044212023528881c0234420a011921050042802040102024810b04a06008820c0102010d2083016490600810d021080816248102c49020d0221013d024a2909194a3588a42c1a162d81069902440e068121050b0b8b60c0b462d010106904182c248100442022e0216808342c59020d32945302010510200851022532348414191a430200810042881128110c0800202104392bd0264540e0b0590602052060b0590246052e5e026265e8114c0802208100234a204358a502440a0b1716818680130831746059ac080528d14c282cb8e96c08320452064932045302f2c46bd1582928c81623109058ba91ac082c2ea47a020b059024a1a04c8c40c320234a204010a20435e814a2907008d32290302c2c8100991a288302c1a4080434c8c40419024102
private def p_x21 : Point := (76,⟨[23,751,3967,85247],[1],4503637802585067,53,85248⟩)
private def t_x21 : Tree := unpackWide 67 0x68208d194a0649083804688214011040802208100841020108204049fe064991a53163d021a5222002522201659020045102090960424812989004080814408089469483978b172501004080820810040824168082424810482c81312a81298125024ff620469545804445b06059196c0804445a060585906160b968180b168080420870681104280b24810d0110418023484040110c080221010ca5021ff02550a009116c0802345202010d144085c585a020b059021716168092811a220100841023d021a52021a052503091a1240a4994a0709484805250112811a288500428810042881004080204029240802c46948080a2481010d104185971d1680868132148282c164082c0d2040102
private def p_x22 : Point := (76,⟨[37,23,751,126943],[2,1],562956894408177,50,126944⟩)
private def t_x22 : Tree := unpackWide 65 0x3102348434c43408a63c190242061a0220851902946904183409921010164902016264520e08af0a5f025502970950380234c94c6802240106008100d29010024102008100234a61c010600850042883017166a061182cd40401061020165a02004510a00810024102090b96808b8908cd404120b2043d0234a40c004a20401624302188121810144902aac23408c41c0522473d810681324202db26a8d0232010004340452060086944080414418021a308112808698818021a3081034090828011440801144282c225a02004520203306020c4185970920464340908285c170086990114c182cb8590200452061a064c40c0206102324a34520a0d190252020d05102
private def p_x23 : Point := (76,⟨[23,31,6007,14207],[2],140742472105881,48,14208⟩)
private def t_x23 : Tree := unpackWide 137 0x2208f0c811905004410e1d5e2c5a06460a5cbcdc0c2e522d19b018484a5cdc0405924182216590a23052e5e020297168180596818081441804964080a51a6453060681144181a04520206884041af40908780214058868a41c3202c4a4145c0b1ac080596408b816348100128810040804964282c1642848250117165e2d810b02a6a0600830082881190690c38021c021040804208106810a20c04c894a41c010d28830b05cb40494c434a41c160b204250d29030d004a204004a204010a20401061603501010c08582505052e0b40464b84c0a00850024102162e16418a8165a02008302c2c8131128d298906804a424010610a02834812f0d0a0f404010a00851060145cd40c0102163244350106804a40c010610a014348301a02610232020c40404c8d062060b034810e82a6b02021010152d01010c908282c1680804210100b2044a04c908582e425b02068841c046928a414358864a41c6234c812a0b02c8cba042c5c1a8180b0d60402cb40c0102004694438c46a50252060045102021a144080204190234a4040d0128810d004a2040234290102e2e0102e4a02164625031d058b414004a2048c29706a06170b0d40c542c466a0600b358106434a4140b86a0203452020144089404520a068520a02c34830b3a8a5ef8fa0c4614b43d010b118ba0534bc05c9b00894688414190294a4140588c8a61416231a8082c465a0203431010d250242060164086804820c2e012d012499aa34a40c34c40a52903006902
private def p_x24 : Point := (76,⟨[37,23,6007,11903],[2],140740554707523,48,11904⟩)
private def t_x24 : Tree := unpackWide 130 0x528823c0aa12d05058a171a838b8505a0a0b0920401024d16ec94d4141606a0a01635010040812164080094418542c590a048920c041020905906170596818b8168182c16418160d4040492418b8256968080d21031d090b80cbc28ecb9b019d9716463601188090c38ca51a02521602e2cd20c02cb40422122c81008d32420692c408d2201550234ca4988482c17348119010d62621e021a6452161a8c145a0a170516c180204020a20c5c0518b6048c5910b4048c58886a0200851020b1116409e816232310b0c9281926216162e2f35850059a4280b0d60c016690a0081002cf4042cb9186a0600852060585e020105cd414004620200231030b05c6a060b05d02092e16c08b91858d40c165c1ac18046830830161ac180d0c60c01060148cb9f408b9182c7a065e2cb8467b06170167a060161e818230b9f018008710600110205546bd320465060086a5310101a04610231251a5406320d0251021a008c20401024a046588c4341a1902610215118b3501069299290300434a204020a2041a00984080414408004c20401669020105102008112808d29051899012903002288506804a204004a204f58991a04a40c008a2047a046989880834045102168596c08084042c2e4a06002510e0a849642802208117053b466b06074b8b348311888b1a8182e145b0602c5a060b85b020d01208323052e2d830582c8306804a20c0b0b20c5c162d810b52422a6a02c35464094c380840421059ac080d148080c40805902
private def p_x25 : Point := (74,⟨[23,31,751,7103,131071,1048447],[2],1208926808941302143530209,81,1048448⟩)
private def t_x25 : Tree := unpackWide 129 0x1564811a622200b34850173a6a02160a968098ed4a0434c4543401290b00a60c01060023081250210c082c248117160b404160b204040d290d00b1a4082c16818582e5a02165c1701808148085c2a3170080420813d020d29810042883058b930083202f4c64414172d01170171cf40c016bcf41402d19ac185e465cd60c01060340871022f1d911e849d80b370500098428020c20400b3c8100418020402d19ac18179735830009841801679020585ec9f01802cd404170b1ac180596c1805306008300818408241680824173581231217a66c020905cd404061fe02073ff5469903805bb35010102881001288100b1a408086993d310f0680992a0b00698808161640816164180510205859060165a0202311a55060b05a020111168080435e94c38b9182cd60c2c0b9a8280510200b350100464a40401172d812f023a2e3d01008e8b9a408043430810081a4081616808646817a53120b092041a0494a61c040610200810102881010184080204010225320452061a004c204002388106204a40c641a04a41402104086810308104a04a41c641a04a41c043428871702461a8182c5c34830b0b86a0602c350302c1a408344a316808046996252021a04c9294838b84834810242c810242c8100818408069442988d2502520a008820c3402290119010d1840808204313234a40c06908080a445b02927a6404c414c528cc91a620600851020081000984186bd310253020025102
private def p_x26 : Point := (75,⟨[23,31,751,7103,262111],[2],2305855890602028927,62,262112⟩)
private def t_x26 : Tree := unpackWide 91 0xf43408a444034690e01519735830162c810b00f21402c69021a02c7a060105e99f40800944086408842c0102020822400904080c4180831023204210100408caa81024ff2a8700b2d81490232460605898042e0a2d01310234430e16092040102190233020048204010a00482042c112e810042802042c0b60554340e12987557a340bc994580a5191a511233246b10252122e64485b060b1abc5d06004510a011914c08041441802041ac52812905230d121a80b0d51a94095408344834810c8d6204a6042a2c2c8100b13234a40c010610201030810051a428161640858b85a061a0b168185816808c81aac434c43403409840836ab10254060081009299288700d288731324a04a41c2c342c81190d012881190d009840808d0510200810c4c8d29050102881004080204028b205246988098818020401020d008c2041a011880864048404004a2046202646212068094818cb1021a520600810585cc9a80b0b1013354c60c0046102008100241020025102
private def p_x27 : Point := (75,⟨[23,751,7103,8191,253951],[2],590299035629646867327,70,253952⟩)
private def t_x27 : Tree := unpackWide 73 0x434521e026434510a0682974080214408008c21c02c6902162e231e8280167a062304bb370115016bcfc042c64446b021901210b01a41061a082040419288531023384ac0c646810a21c1a04290500429030b0b86a0616035830062021a020c4041a0428832315021a808020d204f40864a60c02aa64aa040d0a49024a3404840c46044b0206812085058692c081a04840403546a52a07001184485c053501069eb102620e0093481011a3262641a2216465d0200434c42c2c03c8100408080c204010200810100e2040102020308100409e809299310300228810d1eb102620a0093481310225326206008100408011440802225c0200230890599111a8082cc844d40c2c32226a0603414da040464352988281a02308502c686a02251a0264c40416069021900a5310100408021a5202
private def p_x28 : Point := (72,⟨[37,751,35323,253951,524287,1048447],[2],316913232392696353782570401007,99,1048448⟩)
private def t_x28 : Tree := unpackWide 117 0x18a50264620e3202c4308b0025e6b0600a8cda04c494699c2641a00451020d010c4344a011a620a32049234c42402e6b0600130830068138810161a808340989931033c8d026588ea0432049234e804321a070994080819310b12864098c58020d310d194ac40464022562026649cc08004c204028b404008d290100a2c813d0d0324630a2500b11cc28004c20434940588e40c021a18808058d2040d4a02f4e6240168cf40c0166a020145cd404008698808110b3501017166902008694408b89118d4041217463e010b2a119a8186802310305c117766f020908cd40434042907011a0a2042c06902020510202c348100b0f20402c690232340494c42c34083262160d004c42c8c069a81803105170b0b204010600810230d3d051782c3d83170b0690200c4040b171b008160d20c016690600494c40c340a614240b4140102008100418020c2040406988182c16408b8903483232e24626b022e25181e819197121d9f0085408ecd6042a041a8083408510e1a02144086808308100428810685869020d05879020d058d20494c808d18c38340264c41c04061020201c408020402061021a0407102629434c9501802040106102010c94429280b132540632344a530a010510a00859021a020c404646810a204940464a40c014a64a8043202c46206621a02310325320262620619014a3181493202c462020b7694b8d805b5299023463060c8d025202
private def p_x29 : Point := (74,⟨[37,751,8191,35323,253951],[2],4722388671750470425233,73,253952⟩)
private def t_x29 : Tree := unpackWide 137 0x1e990234531e6235e811584802465e0602c590a0208204010606884046204c90c280221830d059241808204191a410632340482141a024206008590232340851022502c4520a0085206004510616341680800944198a50d14818943452020d05168089458e8d40c011298c280523350309074b9a808c814bcd40c240b9a428034d40c0d0c98828b82c590202c5902462417358106808a42c349404620e0b034830059a408043252064a029255020d00d5320102ce8b404008a20c01060165906160b9681802040b112c830052d03004080264520a0b171680a4809915008c46808c42c2516746a060283503152f0b466a062e8c1635070e82cbc04822c8c6c0e01659020e85cd814016690a0081002cf40401060021c4080597348500b1a41802c7a0200b2e7a02762cb85c0a12059120905a0e0081002288100218408242e5a0a002510605859061605906016590200b350302c1a418b82c35030059a40824168180d0130830901a8082417350106990a614010a004510602c348100218408020c008610206808c2140b089a42868168cd614016690a05835010b01a81802045c0bb0be045416466a0602ce9736810029a428682c8cd40c046828830b2e0b4042c171a808322c44d21417021ac280b2e35030901a808c82cb8d40c54081a8282c0d20c01840824b83583025186c0200835050162e69061203503048b8b604340218418a81035030581a418160d2040017a9408c8c40c19161a80802144086408d1480894681325202
private def p_x30 : Point := (74,⟨[37,31,751,35323,262111],[2],18446833010413311633,65,262112⟩)
private def t_x30 : Tree := unpackWide 105 0x12529902290f05c586a0200882140b12c09182d79740aa9902148592997a0524c63c329405e98c888c5e38b360700128812317972d87058490a0081004085c16590a0b8596c180b0d40417059ac085c1659060b82cd4040b0b40402c830042816248102c2c8100b2c8100b466a060b064dc14010a0081004080225310700409182c5b0202c5a062a05d060905906048360101034a204010200b34810012881171623626d0201192105034c90c28b82c980495886910080220810b8586a060165b020d0294520e00a521830164902008510632011440802208106814a290303408aa041a058929882a4868125318100428810c811a420602c92040b0b404170b2c81004c8a20585e9902024ff318b0c816234a41c190234a62c340264a614040a20c16172d0300428810040800944080834521216059061605a0600810b2e0690616035030040804c854020105202008101018408059640832046958080b0d40c028b9a818020c010205c58d20c05911b0180204f4c8d02da631202ce8d40432340908080b0d204623408a4040166902004820c00904080d0251020025102
private def p_x31 : Point := (75,⟨[37,31,751,8191,35323],[2],576465730886133873,60,35324⟩)
private def t_x31 : Tree := unpackWide 132 0x2a8d6264094ca8c404c8c444644a06a988b85a381a7a0e1181679121182cd20402dd9ac08460b1e81802042c2e2d01009706d0a008510211160d20c0b0b6040026a0600b34850b05cb4042c224a0202dd8d40c0b2f4c6d020025106232e260100b2e0300428830161a408059935091702d031716128081a0c4140b0c9a80801144185c16350100a20c0102001310503429810bc026d0201659060b0c964182cb8920c0420600810144a0200bd4a53061a02148180420813d0237c9919048c40d51a5302002510200810c811af4a604008d288100128810b3a171a8081a20850d0110c1824164081a2101008188380a16408080c2040106106160b96c082502521202083004180120812506b1290519020d29030689069020108204940464aa040102250214c18c86851060d0c94c0aaa501c2c4c60c0c869842988c928d318100428810680a5027ff32833100462024a3408862494c810a4158408cb1298700842061609204010d28870165cb404004a20c5c009a8086801308100428810119252907004080694c280204340128810040802208100418582501004410616172581000400a0d3b166a0616462e1e8282c5c74d60c230b226a06058348301019c08b88c587a060b17461ec18162e5b02231a270101624a34621601321a520e05859020b813a5b021a19025206623464094c082c0d2042e04bd19a8085c048cd40494c4c8118818652810c40c010698408046992183004080094408041a5102
private def p_x32 : Point := (74,⟨[37,8191,9011,63487,94207],[2],37779417020289822037929,76,94208⟩)
private def t_x32 : Tree := unpackWide 108 0x46992909194a1a04621a021a4a31050142e6902c2046928c60402034e21411004f6040505cf40c00b3d030900f20c01020d00871164af408d0720e059107b020680989c85832352bd02751a0141e80858221e82801c41801c818016790202340c614020660616034810d010610617020d40c1606906162e0d604c4023528e61c2c02282801c40858044810020e40c04063060203083211606b0219008d31051925011a64060234c928c41416069020b034810d320098818040c2048c1100a30080d009c8080d009c80868644a721615058c9e80805886a531070542c6a0200990d3103170483c810240f2042a160f20402c64f2041a311939010020e20400a518818010c20401038811902f46e16d3a071902632494e62412034f2041a1918828120d20434041840804071023204069c40802041a052b1190082c88467c020b2207a061646441f40924699011c829e808d251c82aab101191c828050b9ec09ec9323404730a0101c4089588119310100a173c816d9234c808e8041a6404390106990118828020d30810041841858443581008184083401310100234a41c02c690a01635030b0173d030004e40c00138830061022e02d19ec09ea5011a550602321a310500a51a18818160d40416069021a9588c813183008d06206058348102e646b024a310234c40d252b1011a6402
private def p_x33 : Point := (75,⟨[37,8191,9011,45631],[2],288235360631106711,59,45632⟩)
private def t_x33 : Tree := unpackWide 138 0x1a652908583404520a162e0d414002620a00b348300129010059a4182c16418020c2c0b4042d1ad2e1ac080214418585c5a02058d2505004410600811723012d83058b8b40c2c172d0300408c52811a52126294c8d02521208a316bcd814052e1ac08b8161e4182c0b9e41854059e8181207a06008103408a21cf528d02626212010c8d308d03408641a00991a94c62c162e1a4081a940948180b16408020c008a20c004a204004a20c00262020c46813272061a004c9c80800272024a010c42c2e250a6b02010510601a5406002520602c34810b46089a80802042c069020083004080114448581641908b05b06014c08020c2c0b404040a20c2cb82d8101029030d160b20404061020c8d02310d230146c0200a44d404941a04630a0009c428020c0101a81020069c818580d20c1603d0101321a29850d19012905008288302c2d01008d0a214342c2c83068b0ba040234290100829811700a3c830d1606a0601035030081841858b83501011026a02321a045206626434094c08b85a91935010581a408191a04c20c0013c8100d0138811182971b00928d0132310700a5c6a0200431013d32043462063d320468c804008d184081a045106014b968080214408323408c21cc46468118828460a5cd40494c810d18c28028d204f4c8d0162620601634810588a31a80894c8d02310100228830022881016346a062e3a011e8182c45187a061608a31e8180297327a06470e8b1a7f060059e8086b14a6408c41c1a94c8118828160d204173a026a0201030810b8026902314a04694c081a64841416462d01496234c9100805902
private def p_x34 : Point := (75,⟨[37,23,31,8191,9011,73727],[],36894434273257137559,66,73728⟩)
private def t_x34 : Tree := unpackWide 88 0x128d0218c282e948cd41c0599173d072522008f41c0a03c83014845cf80c0503c831700b3d010c850224288c6cd390b458505ce8488b0e00597450300165d34040b2208b0a160467b02160112040283c83171603d03058233e83005cfc04e42c89088a0a2d0b46547b062a1207a0e2f12119f4082407a062e12ee3979f4082407a06465c481e8085ad172147460106c12d05a2c19c809091d180c422e243c83150903d051d892e5e3e810480f40c8cb8903d010c8503c8306429c973e8300a853c870004e6240184085807a02008300610200830581a408173a24d40c54051ac18020c0b0690a058350305c462cf20ca405bb3e01044583d012114848d3d0301a0139030050f20c0406a06021a0c20c165c1a418160d40c018818020c0102110167a0e0501e408588a8a3a346010040d3883022126a0246a40d0b46030b9d0097a2c1816441e818588c8969ec1808849e808588d28d60c4a171ac28058d21402c6a0616168b9ec08b80b467b020163483172551168cf8042c465e6b021181395e7b0616234a1e8185a091b91ec186a2eb47b061aad2ebe7e02
private def p_x35 : Point := (75,⟨[37,23,8191,9011,63487],[2],9223588390105468881,64,63488⟩)
private def t_x35 : Tree := unpackWide 82 0x194af58950782e65c8d61474028f41cbc5970468b0a2a0a119e8188c2eec7b06118bbb368115023168b120902e7c020901ec080165d141c2c2f172280802048c470b2e8e020901745030040815185e7b0606804c2042ce9511cf60c5c15086a060b3a543501168ba39bc180b4235030b0223d831784a9a33d81034c8a41c0106008129058d1b82802cd20c2406b021674089f0288c281ec0858881e82801679061201ec08b91850d40c0b221a818050d20c02971b808588c5d020008b234a2d05016346a0e11461635870059a40814b8350123052e2f3d8106804620a162207a0a0b03279064216129f00858441e8180d009c408220294dc045ce8023d030591460f40c2c220f20c0297193d0300b0d3d030908434f4045c5978bc04011a94c988480d32520602e5a060e8b97808013234c41c16d48c3e012480991a63061a7a6204720a0d25011c81816079020b0227902321e8d0272060d62940472060081c40817321e80989540991a72063192026469cc083204840404658a52903006902
private def p_x36 : Point := (72,⟨[31,751,14207,16381,94207,4194271],[2],4951761467870471464410070347,93,4194272⟩)
private def t_x36 : Tree := unpackWide 85 0x25aa6409898c9808c8d3d32110d16119a82802cd40c01a620600b348300b8b3d010059a8180308300b9b0083404520e0585a021a0114428b9085a0a0b2a1642812164280204010208459736050121a808b80b360300418582e358100468a20c04974669020d4a064958080214008a20c2c0b21409172c81058a919a808020402069843816173601170166a061702cda042c0b9a808580790e0582e7a060059ec18016790600b8b450102c173d030bbb238b3f832f02eecfc0c46058f4042c05cf40c00b3c83002cf804020a414010a2145c162d010b02d0100428830b02d0100832620a00834c2148c162e6c021605cd404010698418581735010086989901aa8c8125320318928098838643404c4240b0b6045c2cec6c02251a0231010042881004288105c166a02251a04c4c60c06a8d12990182c0d2042a162c81108b179ac097a1160d4041a6408a41c010a20409069020085102150b0d2042a160f2041a0228810a8586902
private def p_x37 : Point := (72,⟨[751,14207,16381,94207,253951,524287],[2],5070613999591520593195128670539,103,524288⟩)
private def t_x37 : Tree := unpackWide 103 0x6404698438946813d310706816264631e326294681318d0581a418160d40c05869020b1707a060b8b07a060161e408346408c6240b06a0209409931851701a828170dc0c004610600b1ec08041a308302c2e3c8101a02630a00231030059a808058d204009918438171635013d25026463060203087004082c0d20c00138810580f20402c6902058348100818428160d4042c06a0201068c21406814a620a1281193105230586b0600d318300418002710205c58d40402c690200868c204191a04620a0b03481064681188080b2e3501010c8d188786890350505e2d19a828230b35850059a40802cd2140b069020581e409e88c2cd40c320b9b828020c21432021900864041d008020c20c00839010481a41919782cd40c3a0b9b038021c0102014348100a0f204016690a0081002cf40401060041c4081a0431090b232e1b8080204009918418058d20401022e240d40c1655186a0602c3481171203d030595230f40c02c3c81232a059a8085416350100834620202cb8d2040b171a4080b171e4080b173481034092988092528d0354c404f4c8d3102620a0682cd4044a340d57a6206aa4a340c93181034026102
private def p_x38 : Point := (73,⟨[31,751,14207,16381,94207,131071],[2],154742582764740419803987947,88,131072⟩)
private def t_x38 : Tree := unpackWide 121 0x6d021ff023528c6441a9408a42c0106162e16808b8e8b168082216590208858d20402cb2046324c8118878cc90125310d1962012a0306990a4041628953e0100b13d1a6212621a02310d00d02610e00130810093ffc8087fc08d3a83004180204016690232004c42c040a21402191a6306002308300b1b0082c16408040c41401020081a7202014808031010059a808051024602cd80cbc582e0100128810c8086988098895e8132070b858b40446049a8188c585cd4140b0b40c2e8c58b8040b06a060043085004080087202190d02318500434a4040d01326402008510205854d2047a0232620e624af404c42401269060b82cdc0c340a40c020a20c0b06a02da94cb101318702c2c8108c126a02008d144080414408024d204160a9a808087fde808c9900aa99920494c60c0b0a9a408040d30810442cb40411161a818020c2c172d8112990229890b02d030172d031702f0106810a41c0102008d325206016590200811702c6c022e05968091948b0d4040d3204a40c02869020161e408002c5e928daa621619522c3503004290502c2d8100228830b02d010cb11a04a4240d162c830b810b40c0b0b20c5c162e8106a50229070342cb4048c342c6b020685968081a16590206858d20432059a408652b11a520600851020d008c204008a204025c1b0084a646948382c1640832340944280114408010c204008a2040106102
private def p_x39 : Point := (74,⟨[31,751,14207,16381,105983],[],147575326801587262637,68,105984⟩)
private def t_x39 : Tree := unpackWide 67 0x5919796c38e85c2cd20c0b069a8383a2cb968181616409685970d40c95082c6a060b0348700098838010c20c0b8b0f4040d0a40c0b8b2d010049a818b816c08580d35070021841817161e80968b461701802040126a0a03431850b02c8300418080c20c0206102004510601634811702d81046166a0600131070161a4180b17360100b4040126c024a118135030c816690616322e5b0202c921405928085918b96818011440801144380b164280b2259020c85913505170166a0205970d20c2406a0600b34870009842802cd20400b3c8100b1a818118b1ec0802cb9e8080b16418059134850b85a31a818c8585cd20c1a059ac18160d20c00862020b814d40c05971a81868422cd4045de82c6a02
private def p_x40 : Point := (74,⟨[31,751,14207,16381,94207],[2],1180601221969317543957,71,94208⟩)
private def t_x40 : Tree := unpackWide 62 0x264694868002009042988d03552948183405294828021440802144080220813d620234a61c32762c89b0089768d02540a4a9264681310f0d0086216008100834c9882802cd40c01022e02cd20401020081010184086813132318f0581ac08b8103505068b06a0a00c4040184082cb83503170b06d020d02cd60c010610a00c20c0102160358131023234640e162e07a0a02c1e8180b0b9e4085807a06008100418818010c20c2c06b0225021a3281231a058f6041a059a808340928c804162e1a8082c5c34810581a408626468131030d00438810010e2040d0129030040800a05869062e05a31ec0817258101aa6264698c187a1a04c40c3d0d026202
private def p_x41 : Point := (76,⟨[37,31,751,8191,8831],[2],144120512681693181,58,8832⟩)
private def t_x41 : Tree := unpackWide 137 0x92640abfc0ed298b000434c9294858163434870b0ec72f3e8700a1a828051701802040023883111185c73e8100a1a428052e5a0600130830501a818009441817165a06170b168181616408028b9e80800991a720a00a5cd40c00138831147760b3e01002a32e8a0202c35050011842800869c8480204014b9ac1801679020052e7b06002d120400a2e8a022e120d4042c088f40c8c12173e030b8762cf80cbc2c233d0123058d523d8105cc8b61404069842919102cd6040a089a818014d40c54029a4180b1d35010162c850162d030b0226a0616034830164669022e059d35810046b132620e7ac404c8d31870745d4bb3e830442c3d030b088748a06230288914044a32340988280928c8d1c828058990d1d01816223a7a020b01e408321a04c40435eb1253204ea0c0294c868e40c0b03c81148b990f6049649e816234e60c320d4a04e40c010388101196294a60c16461a808034811d990d1ac182e94467a0e05cc8d40c1d171b018221635030b0883d030050f20c1608cf414010601031012300b3d0305c2cecfa1408c2cf4042c0690a01634810058f2042c46943d83189d170f61402c3c850442c3d030b088748a061708429140c8578b0a88a06461604505472e0168b060b5e08d161c01020041c4282c171e80805844810b00f21401060059e81802cd404161708a02160174503002289060035041401021601e808b8742d49160402c3c8317313a16a48b021623535e7b023b321a5a060c813d318501a64a40c2ca48cb8042c46946a0616118d60c1d171ac18058d20c5c3a163d0112bd0d92620e0ca562520602194a520600d204046529898828681257ac4c60c0b03c81003c810d25017a6206007902
private def p_x42 : Point := (76,⟨[23,31,751,8191,14207],[2],144126687756529503,58,14208⟩)
private def t_x42 : Tree := unpackWide 130 0x1e9281290d1ed51a04a64c014b24a4142c0b20c34162d03008298300428830040801144081a04520e4a0d0324c41c32044a62220085112016408041a510605c5968082c1680802148080b0d4045c2c1a808b82c1e8080b164080b0d204058690202c34811182c6a020d3d0294c404059d2d01002290105c8c49a829285ce89350353462d786d06128c5f24d80c0b232d030d020a21c0210c18020c2c1240834585c020d160d4045c168cb4f60c16173a6a060053481000400a1962940988689434094c283a163503230053c8505874b8f40c016690602e2cde0484585c3d03232a059a8185c48358302c1a80808c868c4142e52166c0200430830021840a4b10d3204c61c02c3c8507698b523e010948859d22428bc340a8d140ce45c05788a06620b044830b62b45c8c8b020c85a622a51a0c06a376148b065a00a31140c9508165c89065a64a81646030080820a008102145c16468e8d021605c458100408106165c5e19458112808d18828321a04720e0b1d17527b061182889e818088b1e80b0b10dda0649cc192d501c235e9cc180287a020680991c818110b1e408058d20404946468e4142ef54858f404043fe05899024ff1b84e80482465e54f604068a404068a40436480a532390506b1013262021705879020c8d210301a290101256264a60c16461a808034810b1912c180224850044306004510a010694428041440858883501173a011a809a88811700b6c933848a0c0d10c180114418008c4044a1a2909034290701a18c18008c40c94008e605841b24aa04641a29810c49459b0084a1a5302624a1a5202614a0253060642cd4043125166a02
private def p_x43 : Point := (76,⟨[37,23,31,8191,9011],[2],4503776207621553,53,9012⟩)
private def t_x43 : Tree := unpackWide 71 0x491a05b4a44c0410408002005004928d02290506408a614a42e646b0a01634d41c1a0418408340131050b1103e030b8283d8100418418050d40c00861021601e4282cc9107c06118d0a1ec18165c1e418a82ce9d9f8180287a022e2d29d07b0201634850882c6a061622179ec08b8e82dd9ec08588d29681858465b0602e5b0601659062e02cd60423025a6a062f34bc08da044a070b129850352c932620e490d3294c61cf4c434c98c382ca48c7b060745c7b0600b1e418b83a16bd1604004698828008d31030d924ac4c81398300834c8e40c0b03c810d128c8139030692990139010011a62061a25190272060d0c809c8082c46947a0249aa34ca5320101abb4cbd4a65060b11979e80801e4086e14ac5e954186812562520600d2046588d0229030baf02766a064734bbb02370118c90d7a620e128d0252021a4ac64bd31830d024af589881801e408c98ed02f4c40c00f2040d024102
private def p_x44 : Point := (77,⟨[23,31,751,7103],[2],8797249602657,44,7104⟩)
private def t_x44 : Tree := unpackWide 123 0xf40529103809eb11a542a00d54a540a0bc4968080d210119014a055ffb4c63c220b1a4086c92532520a029464694c586814c1804208302cb8b604120b9a4185c0b3503068b06a0600851060b81170080d02520e0485902048b96808023453020905902090b96408c81621a53060d120d2040a111ac28020c01021605a0a128c2e5b02020d14418582e5a02000af0a111a808440235010082881008421a321a0486242e164b02008100408081440802040106021a330200890082881004081a02510a0340948480204010202051020203081493235e81290106804a204010200884040050048689449a828022e5a0a0163485058ed19b008058d204058b20c058b6045c048d28f80c16069062ee45874da0402646908482c68e8185824850084102160920c01020340948482c164180b164185c145b02004520e032588d033ff2b0700228890b0b8b4040102013294510e0d012105010690408081a51024a6434520600810040804208105844b404160b204008a40c004a204004a204340229053d1a02298302c2c81008288101a04a60416124081a04840c3404410601082041a3243020d08604340929918c385c09348106811929010b8106902020c4185970e8086234841c0640c066042502420a004840c02cb4040c81290101a4302
private def p_x45 : Point := (77,⟨[37,23,31,751,6143],[2],281505794655429,49,6144⟩)
private def t_x45 : Tree := unpackWide 99 0x253d1a04a42c055fe4a04093fca634441282814250311120b204041060685202021070104383414818ed12abda8da040410606852022592f4c94c08321480808404010d288d1e9881290b00610a03431030b4342a33d050120f21c0173e070b8166a020013083179702cf40400b3c8305c05a24097892207a0a765c581e8382c07b022a2c07b06090358300418408ba30167a0e004308300b0f8040b03d03003903004180b05d12040b03d050681882802040b06a020d1907206059707906016154583001689024624881f00824883483054286a06725e9852336812d2101173d8302a0b3c830b4a84543d03064a891a8181a243583002184291973b1636010b2e06a0203432720210a9174180d14818048d20c8c06853d051516740f40c0163d01212e008f40c0b03c830b4a84b83d8109464a40c0cb11a620601a1c808b9685d02189299310300a2040c86b0600231030721a3d8101a298300129030069a808019252062a810ff819263020645a02004087fc698809270817a540e17858d60402cb604094a404128b1a80825165a020248106809081805102250d0254060023101006902
private def p_x46 : Point := (77,⟨[37,23,31,751,8191],[2,1],1126069004080719,51,8192⟩)
private def t_x46 : Tree := unpackWide 90 0x3c80b14a523200080140a50d2087008d108283204520608c08d6043102290319008a4048e9464b804029434a6046203b4a61c623408a62c092249020a82cd205b40abfd2811a3209002288506a532290719011a29075532f468ac0c0d162c8106808a2041a01184080529914c08021440802144082c54e8d604162a746a0206814931050121a408011a5102008820c00904080214408321635010642cb40463e46914284a6486240d01288302e7449a8180d0b350300264620601659020048214008a20c05c29a4182c0d20c34059a818040c60c0b06906008101a04a20c4a1a04a4042c8d493009892991a54061d17523581128090c1832165b02004810ffe11a040e7fca64c3589910c1864688404955409102864165b021908404343384a61c1a7ac4aa141706b020b85b0217128d4042e252d0103243060c48a046264090c1832345202557a04520a18a502320161314a04a604640242060d05202557a04c8c60d54f588118c0925e813252061eb1025202020820406908092c9311a520625621a520200484044a1a4202
private def p_x47 : Point := (77,⟨[37,23,31,6007],[2,1],1099627958313,41,6008⟩)
private def t_x47 : Tree := unpackWide 87 0x3d1a044236021a311a621a2185004621c01190301901004660c04104182c16408b82c92044a04420646222c5902008501041020a0e8086810cc4804b892040106058e4080214041a42121a190252060b0b8d40c010202c96040210c0808208101881004280420833d014a420600a52181008d104082c24830b05cb40c165e2f010b87a04041a4206010d218100040c459281323216004820402188700408020c2c1240802141612808046882040640c010616096041a02420e00830b1106a020d0860434c810a40c160b2040410202085010818882c59020148081a3206004840c0290117078040d4a420200281321901004640c0090808c9281210506a5108281a32520206884041a322901064640c064043204640c0d10808f4681220309408a4040d1901188d022981188d024202
private def p_x48 : Point := (73,⟨[37,47,827,8191,126943,131071,524287],[1],79228394485143933866465528763,97,524288⟩)
private def t_x48 : Tree := unpackWide 108 0x194ac4040abff09d8686a502646272160b85844831505c74d468f06090525d18040d0119388b18816ffa51a02740e059d762e7b06022167a020086989c82868058e132740e005350106805298c0928101a7206008100098409881b7f8d32040abff09d818008c20402c3c83090173c8308c0b3d0347a68c6a2cfa049524681193a05108b8b2f3d01108b8b2f3d0105c2c3c8105c2c3c8101ab246864e61495240834e4142a160f2042a160f204008388108c2970f4040503c810440b228284614b979140c17522c8c8b02029711914046408d4a7a390d0d0354c92b13a0d0222c8cf4040c814a630e01578d350100aecc9a808051734830059ac18597230d40c01192903001288500b2c810059a40805879020a0b8d2140b0b9a828581643805964082c168082c0d4040b859a8180204540b1a418b89034830582e6a064602cd60c165d186a06002510a0165a0200b350101491a3294e61464620234e81c2a05a93d03024173d030041841858bb10d40c0586b0600d3203004180027102210b171e808640204ffef4ea04058b8f204c40868ca539830021a3881172f0a8c3d0305a3170f40cb42d1979a3f010d029464620e02321a310700118418abb05993581190681188281716348102e2c690206808c204028690262340a5323201058883d011d16221a8086a50264c5e9c8180a079021a04c89472122e0a8c1e80868119253103311a04c9298c080a0790202834810d0103881190235286202
private def p_x49 : Point := (74,⟨[37,47,827,8191,126943,131071],[1],151116458132938512430149,78,131072⟩)
private def t_x49 : Tree := unpackWide 106 0x310c8118c8834093fc0589886808d3214838b8505a0a2e2c168286821030284a060085102160a968182c2a5d022e2c25031716128182c248119023588a60c04c8691418680882141a044206068122050024402020810680908080834820c940991a4202308099318d004180094428009441802040026102abb4ce102530a0295eb11a5312004841c06908280214021a4102010d14408323486040090808012101058b8b404160b20432c528129810040802cd4145c21166a0e0a0696c2804144085c0135810162d83004082c5c5a021605902028b9680a48013105004080a5aa1a540200810442cb404032434a40c050b2040a0d1a4080a1a3481008d253262120e8b17358100991a94a614115e2cb80c004a20c2cb82d0302c4a060085004080204190234a20c340241020e8b1735010502c830165cb20c8ca9d8b2e030582c83001288305970b40c01020103083014b979ac08c8d4a02530e320434310500218418aa30b0d60464680862060b8b0d204010610600230831502c6b021a02144280516418052e5e0232340a514808002646804620a0081c41858441e8080991a0c40c16221a40874045c7b024ac64810c60c6408d06102
private def p_x50 : Point := (72,⟨[37,47,3967,131071,211711,262111,524287],[1],20282455580294111672908740520191,105,524288⟩)
private def t_x50 : Tree := unpackWide 124 0x83432721e190d014a721aaa06409c87858069e838020406404e614016528a062e058790201a027106001308319058b9a8080bc05160c046168b060009c41928162e7a022e8c0b767a0a0d0c8c814011a2981004180047102762cb9ad79f4085c0535010014f205552804699408008d32010028f2041a3202620a1a011931870029a8086810310500818408020401020013081016234ca57be4e824ec58525cf60c34009841814b834830161a4191970b0d8040464c46bd390b002cf204940868c98828640434c414043418838080c42402061060103087004082c0d20c01669020581e409197028dc042e0a1b0086810320100a1a408050d20494640bd1a630232940234c40c946990098818010c2040d2502c4e41c940264c4e41c340818838681031870081840802040102008100408c8d00929c8380167902191a023101004080167902320d013103191a02188180204f434940b139813106a502390525320d0263064a646808c40c01027ac7c8d4a0649d009281190d31010ba31a853d8100a51a32620200a227a020689409c4282e029e408010c2041a004e2043201311a820e00ad45d140c03a2cf20c00d3a050d0326506008302c0f20400139030002830205874b9e808b9180544832d162e3b468b06528458b87b0200a34830059a408081a327212160227a064200a7a02017a3588c60c0462346206462417368119021b5494e60c94680464e40c17014f20524083464e4048dd8442a93d83059706a0602c34830481a418120da04024a3463024a041a327202
private def p_x51 : Point := (73,⟨[37,47,3967,131071,211711,262111],[1],38685787708438530180814593,86,262112⟩)
private def t_x51 : Tree := unpackWide 128 0x557a946811987805113503170a429a808c834094c38640469441808c8520e1a19148380434520a020510200868c6041a0a4041a0a4040d0a40c0290100a20494c80469882805283109190d4a18848340994a318702c1a808160d40c020388100434c8e40c0583c8106818808340c4041a062020d320c4140188080310100610200c20400a690200a35030b0226a02068125310d01259237cd53a092302b5173d830587549a818004c20c00139010027a94e42c04311a620e015008140d40c018409298808d31070d32940461120d3202510200a34810040800944080094408008c204040abfcf26469d068014d40400b3d030014f20c01900b681a6409cc8808d094c63c002610a11c24d60400139010d01882802042206e020083103235e161bc08cb1022531890d320a41c465c2e012f465c2d831197162d0305c586c060081008d6229031e811ac463020d03101118586a0223160d4046404290500a2040b0b404018408160d20446057644fa0401489a40808859e808c81034c604004610200810010d388100098418008c20400b3c8100408240d4048c482e3d813d00264e4141a009840800271020b0348131024a35e9940808cc91a31870c808d2a010d4a02c4620a02321a310700098408c810d148186408d1500804c86b131810b87429a809283408c40c00261020141e428088b3481230157913e010022881230885526b061702974080114408002964bd3204660a03a2d49ec08009440805879020045102
private def p_x52 : Point := (74,⟨[37,827,3967,8191,131071,144383],[],4835731261552425072887303,83,144384⟩)
private def t_x52 : Tree := unpackWide 88 0x10b9a448bc8829d360502c8869062246145a060508968185816c18b81680802144083a2c350711910b1a8180a4435030012883068290500834a20c0b0b9a408b91898042322163d070170a3d8717d7809b80805cd61c2c06a020025102008300409180b1e81919705e7c02058ea9360100a745cf40c0166906168c2f36830582c810059a418034c614004a2042c0690a179d859ec08b8b05b0216522e1e8283a161e83858441e8480d011c4180a9fc5bb3b993f07178e8b8b3d050581a8185c588cd40417059ac185c0b35810161a42802cd20c040a2040742cf20c0406102462f009ec282c5c427b06162ebce8d6140b851a4080b2e35010585c428b0a162ebc747b0a05c147a0202cb87b020baf161f018170a1e408160790612bc17467a060b8ea9167b0a02c1e4281ac7167518240222cf414016690600810028f6040462cf4040442cf40400262022e058d4040586b0200430831502c6c022e230a1e8182c5ce87a02088287b0a0011c4184a305d79e808050d8054d79d0b5f3f012f166a5c3d81176a05186e02
private def p_x53 : Point := (74,⟨[37,47,3967,8191,131071,211711],[1],1208935478174590157265633,81,211712⟩)
private def t_x53 : Tree := unpackWide 54 0x3d1a04c8c43400114812e35030b148bb53d8317761d0aa4f61401444f4145c0e853d0100d0139010029a418020c20c5416646e020c811a520a02c49434c814161d113d03172f0e853d830028f4142c044f4040023881011ac464620a32352808c414946813218828ca502343103251a6405898818010c2044a340991880928d3202c4c4043205286988192b1026434c4040c811a62020355e8c8d021ff3b093d0355886f93a8702ca45c8a06460a459140c2e0e85528c060009c818020c2403e0105c7409ac086b1324a06a9cc29881321af649cc2894c8d01310325191ac4098c09ea532340589c8192bd32340589c8080528d1931810b9a814622c085c023501194a620439053d324a0554e60c23058f20446058f204f4c46811881825023472020042e7902
private def p_x54 : Point := (75,⟨[37,47,827,8191,126943],[1],1152935875463973819,61,126944⟩)
private def t_x54 : Tree := unpackWide 109 0x32f408a24c001028c685d0e06809440802045c021ac18580d4142c8cb86a0600b3485058446a0600a59020b1152358301644b60c058b20c02c6a0200830830101a61060b149735810340904280b248500408585d496c091834596809d82c5b06170b16828165c9a04bc2d1889a808f4c81625412004521a034094408020c004a2041a640810ff95838011ac4c62c043234a40c5c282d0101902620e93858809500802cd40401020f4c81310b490c812a07001290300418004c204029d2d0100408230b3501170166902004510200b348100264a4040026102021a64540203404c204040611219068130850170a690202e14d204320d013881010c86984180b8535010b01a408081441802040102004520616035030b01a4180b85348101a4306020520a0b035030b01a418004c204046a50a40c640a57ac4a804358bd0264670a4a358bd02330305cbc09d3e010b8043d010c408a4240298300418585c358101a420a194a348a0c34652812a850585c6b020205106002510202941a53060b0348109468a614c43204630e323402310502c0f4046469281190082c171e80989e9902328119068a604044a34620a4a041a310302c0f204160b8f2040d0a404c465291008c86bd4a31833d321a946302
private def p_x55 : Point := (75,⟨[37,47,827,3967,8191,131071],[1],4722426517518627090981,73,131072⟩)
private def t_x55 : Tree := unpackWide 95 0x94cd502311100041a16590a04459642822145a0600830052d01022146a0a0b034830029a808051135030110a6d0600a34d4048cd46a9166b028f3518b8d614058690e0591174185816409785910e9e8384615a8b9ec28bc0a64d40404459a418248d33050049a408004c40c0013a0105874b9a808ba300a790a0b2e528c7c063a0b2235030881469025a2cb8ed19e818845970d404173a146a0602c896c088d4911700800ac235e9919058525c36030161a4197874587b060141e81858221e8084a646948283234094828692990231070110a3d030050f40c2c088f40434021842808853581251a3204620202214d204068118408c89468131050587488f4049588c8d0263025502c468c61cf52408d0e62c9468c810e42c0b292e22c081622350125321a0439050c8d0118818014d20403408e404320434610600130810028f204166a5c8c8a020b05cd204f4c52810e61402c3c811892811880805879027a6204c8c60c02c3c8100b8b3c8149551a9408e624f5298811a390702ca4b88a0205834813d624a046d53a010585c8c89020b05cd20555246a503e4ea0524f46a5190081a8c350103464a20c34f40a532620617008790233e46819294730ac266a8d02c473060b8088d12042e0208902
private def p_x56 : Point := (76,⟨[37,47,827,7933],[1],8796237034479,44,7934⟩)
private def t_x56 : Tree := unpackWide 138 0x338408844419024306058e8080431062e0a2581551ac4c8a64c22142d8300828811491164a0646220a5b0e0b11170085970e96418a80a5a0a090697008540a5f02028896c080b164280220810442c6a0a0b05cd20c0166a0a002510201a04c20405171a80864052948780a225a02008821c340a4a020145a0202342083190235291408086864c43c0286902256201310700a226b0263852bd01318305c0a69020d004c204460a113d0305c7429b018162236830502d030b02c810d4a6408630e00a53131071709459b40819da04c425243204a41405298992a070585cb404026444020b0590200810059a818b80b350300b2d0300408052e5a027a248131010d008a204171d0a6a0e008100118808162235030052c830282d810b828e9a808086234c41c00a690a120350100a1a41828b85c020232148286a50162530e090590a0b05a020a092042a052d8100868a40c340442020b0896409e81aa6234c6045c0a1a408680451060145902088b168086808510a00430830b02269062a014d20c120b9a41828164180814418b816c280204160b20464680a52901074286a02321a04520200851062e3a1435010046904380b14a1a530e0b05902171d0a3501251a3204a40c008a20c004a2040102004510203549468c4242e0b1a4098814a1a310505ce850f4044a34c81188192b1323408c4042e0a463c8118bd320462067b258990231810022881314a34c8a60434e84b0600882145c0a2d830b46112e8502c2d03010410200a5a022e0a25010346204011081816a49a040234410e06884040d1a01251902298306808a20404102
private def p_x57 : Point := (75,⟨[37,31,47,827,6143,16381],[],1152977505589699333,61,16382⟩)
private def t_x57 : Tree := unpackWide 96 0x1785c735870b02c8504614b60c014b2045c59186a0246170b348b3517230b3d85017043d0900b2c83017166a0202e35830b05c6a060b3abc5b02160e9680804579e81801519e418bc530a8d1404170b1a8181617350300128810b8586b0e00813b0bdf1674f80c0baf7614f40402cb214004a20405972c81312e0b1a838345af17008058d41c05a4973d050d6048fe1579f018029ff0a8e557a3049780b467a06172d0b350302c2d8102f163d0102f0b3d03015166a0200b34810059a408020402c6a021902c7a0e0d02621c8088c68b3b1f008340b1e818014d20c2c174a6a021705c025e8c2e167b021780978386804820c160b21402cb404020d2883010288303429010161a4380b8b3485017166b0e0b351736010059a81816825cd80cbc11166b0617168b3685001288300408880935030059a818580d40c01022e02cd40c016690676110b350300408588cb96c086810c8c40c029464620642162e3483151206a0a03a14d4041206a062e014d20c64581a818b9903503058d06906058d231ec08ba90587b0205c5a06002510a016590602e2cd60c016690600c2042cc82e6c02
private def p_x58 : Point := (77,⟨[37,31,47,827,6143],[],70385050093993,47,6144⟩)
private def t_x58 : Tree := unpackWide 110 0x34128cb40d2417166a0e0008c868a40c0d162d052116342d07008288500128810104106165c250104844b40c01172d010b2a0e9a8282ca83503172f121ac18010d310302c2e6a0246121135030b99029ac18160d40c5d0858b8045e8c086a060c8d4a31030b17a31ac08f57858d414191634b424b4042e890d02104282c685a0e008100408041441918905b022e122481191a0218848041736850059a8197aa82cda0411059a4180a173503004185817008c851a0d61416441a408c814a0c40c542c1a418a84835050029b40824a835030241a408444835810b3a540f40c5c74483d030591320f80c0283d0304888bcf404321a298505404b41c020a20c240b404090b2142c06b02160d1681802042d28a86c06191a02310702c1a418480d40417021a808340831031723021ac0802144281216418580d20c16119a81802cd8042c2a1ac085ad191741894a85d0a048590a0485a02024350300408121641978c890d80c0b069021181168281732350500b1a6a0a02834810b1103d05058883d8305c143d0302c0f20c01022e2c741f008742e368300b1a41858881e8185c141e8080d325206161196c0801208304604b604251a02630606408c40c5c2f026b023146131cd60c0d161a4180d16467a02
private def p_x59 : Point := (77,⟨[37,47,827,3967],[1],4398672925221,43,3968⟩)
private def t_x59 : Tree := unpackWide 63 0x19017a4222110b25830040800325e40bd29110699108480820810502c830b02c8300d2903010288305af0e9ac080234840c2c112e030b2e0b40c2c5c2c810444e06008820c5c0a2e01001401234ca50a4140234c8a414012e2d850162c85005226a0a02c34831105a92d810582c8101674b60c004a2042c171a818bc1674d61400a690217014d2045c02466906465c0578d6041a8c2d83008d0a40c5c05186c020123258102cb8b4047ac408a814251a2a0705918b6040c9081895e99230106408a40c340264620a7a3402310302c2e3c81058173c81034c8a404551a94a41c0264290100929080896a8d14c082c25030447404168c74042cb84a02010820444164a02
private def p_x60 : Point := (71,⟨[23,31,47,16381,131071,1048573,1816063],[2],316912686351377654013060573207,99,1816064⟩)
private def t_x60 : Tree := unpackWide 81 0x11a06dfe043fec4e84401022a8099318700d7a640e1605a060081006306008300408008c40c4a008e60402cb2040166902001310d0146175e6a0a012e170180b164185816c180204170b1a41918b85af35811daf975e2cfe04010600b34850161a8180487a0202c1e8080214040d2901010c8a4040102621e81318117053b8e74f41416555e44f6140b06a02768e230a7e060b01ec082c1735050059a42858b835850581a4088c583583004184180b079020b0350300630200b34830581a818054d40c8c091ac08b814ee39d450505b5a4af228c0a0023272025e01645050585e39da3808c970bc59f0082c0b9e828016790a160b989ec282c5c1e40805929e818020710a02c1e41858b8350101608906162e07b020b0b87a0600730600830040801679060b1707a061785909ec1918091ec0811161e8080102affaa64e60c040698818004c20c6468026202020699310325020d326402
private def p_x61 : Point := (72,⟨[23,31,3547,16381,131071,524287,770047],[2],5070604024629666434400991906977,103,770048⟩)
private def t_x61 : Tree := unpackWide 110 0x34cc94a027ff027422001308d0c80262120b83501034290100a204046418808004c20401024a004c41416089a8085978e25370100408080c204088b233d070009840802d29e81808c59e838020404459ac18024d20c148c2a6a0a160b96408004c20400b2282802040102004310300418028d40c0102008f469c8a8004c4142c089ac08581640928da0469cc5802d49ec08b80b350100408040c20400b3c810b017928b020902e7b0a0081002cf204120bbd3d850040802c7a02001310718802620616059024af40131050089a4085816408020406204e41d54791a04e8242d182ea4f6140b06a06008102c113d03005cf61401060081010184182c079022e8c0b35010081840802040163c81002cf20406204e41c0163c810008e20400b3c810008e204002388103409898858023494c42c008698848580c9e808058d6040586b0231004c4045c0b0f40402c690202c348100232620200464c41c5c0b0f40402c690202c348100b0f20402c690202c3481008d3292630e008d148280114818580d2040406102008d25318300b0f20405c2cf2041a6588098c281a9404c60c34010e20434010e204055fe35899790274060161120405c2c8902
private def p_x62 : Point := (72,⟨[23,31,47,3547,16381,131071,1048573],[2],618970431360771371248864083,90,1048574⟩)
private def t_x62 : Tree := unpackWide 110 0x25f264027ff02732e088b0d40c0506a060588cd60400100b348500098408585c5a0200a38e3683150586a0600831685a32d8502449021505c060085106024350100b16d326416004c94c3858465a0202c8cd4040106160b96808010c20c02cb204043d1a630e160348300b466a0617058d41c0106008102c4a6c020585b060218300408580b9e41802d19e8185c8c2c7a0e0085004080407102016467b0600b9f0180167906002d14040b2e1b4180530a00810041802041206a0201a530a002520a020510202030810102881004298100d54a32660e03404c42c5c2f026b0a0b044d2148c2c226b0601a520a002510602e2cd404004a20c01669020585a062e16174082c11348302c2d03010288305975e2e011705e04f61416044f2148c2c113d8305e8c59b0180d023085017166a0202e2c7a020583503170b3b466e020b0227906058350301018418162e350300b1a8180d0c60c004610600b1e4085416350100098818004c604068098c080b2e3501004c8a8040146313d832105894f6049464c234e42c42058f204321a2905034420600482040d022881191a02288112810c9900834083271020099072020d0114818086a52181011ac44a6202
private def p_x63 : Point := (73,⟨[23,31,47,3547,16381,131071,524287],[2],309485510829331615364836977,89,524288⟩)
private def t_x63 : Tree := unpackWide 83 0x154083648e47404cb11a1905812813103021226c060a05906050350103102621200534830014f4040290100128830012901025026302762474b8d80c0286a0a01a3105004180204024690a2e048d40c02e2cf40c0163d010048f40417161a418020c00138816d02946bc990197849d2e1e808242e1e4080025e1519acfa140b3a1a8081674b8d40400576bc282e7a0a0b292e327b0a058b8d60c02c6a020745869ec1805089e42802889e818280d80c2c06a0222028d404465c166906422e2c35811d910b5e6a06058590600810c817a62620a00c94a64ca14052469962641200230890b00f2141603e01004182c069ec08120d40c0486e02001308300098408008d3101232a058f4042a059a80804f46a5328100264a804230a1a8088828348302a33b2e6a065a2e2d18d20c8ca82c6e060b034d6047a358815539870bc2919a8083204c4c60cc402326202c24a6409e9cc08220b348100418408c46814932830640b1290112810d188080a07902
private def p_x64 : Point := (73,⟨[31,47,16381,131071,326323],[2],2361184331710341333393,72,326324⟩)
private def t_x64 : Tree := unpackWide 66 0x10a22c3404c4a43402104289434881c021083802042c544d020081016490602d296c081a21010024102160ba33603170166a060b05a060148180214808011a521a3d0114c38c808840c00904186804840c0102008103408631200810b02c810b01a4080204162e4b023231025312034520602c59060a858d6041612428020c004a2040b13408046469483864088c0c0106004510255021a5502058920402108180221010592972d01058b92408011a5302010694818009441834025102028920524681dac4a8040234410a008117028b20434c810a41c2a168cb60c02104080468840c090b2042a161a4080114418582481014a644402
private def p_x65 : Point := (74,⟨[23,47,3547,16381,253951],[2],36893754440306303121,66,253952⟩)
private def t_x65 : Tree := unpackWide 91 0xf24a04694c88942c5a0a02c590602c8974081a1634850165c6a0601644d80c002620200a32535030162c811e918b1a8381a165a062202bc5b0602c940c01060083004080b2e34850162d0100418004c204250b2e3d070165c6a0601635030040834052872060165ce9f01800271020c82c7a06004c929cc18058d2043588090c38042081008690828c928df2540a0b0b968081a04510601634810041869908204029434a4141a022883194a0428833d1a658a52905008d4a64a214011a64a40c028690200834c2046234ca5298125190129033132364812903128d0243021917170180114418058d40c0586a020cbd02521202c5a06016348502c5c6b0a00810502d0300408046494c20c011929810026462121931025306020510a0d00950180214010200810012881494aaa05e98c282e0b35010d62014a620a0025102014a1930810585d19ac0aa8046ed318300128810024102921902540202c590646621724d80407686a518c38052d51a540201621a318302cc8b9a8082c2e34810024102
private def p_x66 : Point := (74,⟨[23,31,47,3547,16381,131071],[2],590297891859480809871,70,131072⟩)
private def t_x66 : Tree := unpackWide 90 0x1b40b7fc08d019ff994b874594c69ec4800944180094418024d40402d29a8180814808162335010141a41888145b020008882cb40c050b40c01021d0b0d4043a2e2e49ac284972316408645970d614004610e02e2cd6140d02288300a4b0200b1e41805233581164ba31b428b89459683805968180b164080b1a35830021a61060165cd40c01269020b0920402c690600b1e808118b348b20a30b1b828020c2041d1a0f4045c2c2d050582d8100218418004c20c2c0b9ac08582e5a0a0b1117008058d40c00861061608a335010059a4180167a0208c167a0200a316c18165c5a060a0940c01020028c80b129050142c830582c830902d0500128830059a808020401192901494a0234a61494c8162290506814a64a4140681290b00b1a4180310100418041440801144280520600810b02d030040800948186802540200452060025102024348105428b4040d0129017963540b6998283a16ecd604110b1a808d45d18b35010165c6902
private def p_x67 : Point := (74,⟨[3547,8191,23311,94207],[2],147576710468502756477,68,94208⟩)
private def t_x67 : Tree := unpackWide 71 0x2946908581a648414340129050b2206e06170a0de04020a20c2c442d8102e4a0602c920c5c0b2d010340a5290d01634b21402cb214010a20c008a2042c221b018028d20c0206106162e0d40c018818020c010246521634d604620234a42c1d0b2e6a0a0882cd2140285cf4040286a0600a34810b0e85cfa0c2e050f40c1a008e4041d172e8303404a20c8c22166b06004308100b2c8500b2c830b2f221b0182c5ce8d6045c3a166a0231011a52063d4ac468131051ea51a64098829286808c41c1a0098838c80b14af4c81c02061021a040c2043408184080204010200a34813d4a1a04620218990234c40462652811a6206128d3204c40405eb1191a620606404c20c2532c40988080b1a348323350b1abcf604068b4040b992d0119008d4a620617058d20423024b021b85281220505918b404049020685102
private def p_x68 : Point := (75,⟨[23,3547,8191,23311],[2],36029852779258053,56,23312⟩)
private def t_x68 : Tree := unpackWide 84 0x197a36a908788d2829683816351968280596808581734850582e6b06162e0d40c058a9a40918b3917360102c68690e02cb8d21c14442d0100b2a690a5e39059e4282c0d204b4b858ecf40c2a091a818120d40c040610208824d40c02a3aa6b060025102165217427b063b11049e828110c9e838160d204010610616465c35830161ac18004c20464040e60c34c808388305970690605970d80c0586c021782a3aa7c0602c34811d058d2d030b220690a02910d214014690a05854d20c54049a818240d40c02c69023a0b0d20cb4e82ca9b008ec2914237810b113a1a4180a44350300a546a0622048d20c54281a818240d40c2c0690601636030042802040102460b1abc7a022e5e145b020009701128182d1a516818588d796c180b164280b1641858745cd60c01469060083083150586b022e29168cd404320442066a46045c02024ff1ac40c92a0708c08b40434940b129870b97829a80988d01218100b204194a02620200882049468192420600a5902
private def p_x69 : Point := (76,⟨[23,31,47,3547,8191],[2],2251962399698811,52,8192⟩)
private def t_x69 : Tree := unpackWide 139 0x6294699148d9840b11a523a0234148680b2481068420a00810104102311a210702c490202c9204340441020085102010510200851020597164282c2e590600482042e164a02058590a016c4d4041612418020c01020b8496c28171635070162d0301074b8041646bc6b06008102c8d31b40802040010b8980c04104180434820c2c2e4a0200282c54b20cbc162a6b0202c54d214058b20c2ce8bcb9ac180a0d20c002610622058d604bc8e2c54f604011a410a0250101627a34a40c026434a6040b928080a968082e425a021a93b4c813107008c8d2901068c8129010698990263020d76049814011a410a02c92042c172c832316172e01034c8a4142c32bcb60c4a745cb614004a214110b2c81022166a0601435030052e6b0200251060c910b3503034286b0602c8a334810b094b4040093a342583008410600bb465b02191a0482247a04c90848015e5b0600234c214016690a05422235030141a428580d40c018818020c010202030830b2e119b008b82ad1d1e818050790e0009c4085807a060072060083004080807106165c119f008ba900519ec0801210329004ba04253204a41c004a60436492812a0300832620200c20400904081a02520603404d604191a4502491a0452063292052948180094408646b1210703494a6040d108081a21010c8d01288d0654c59b0081a04510e034530203452020340a53101190d0a4040d19290103494a404191a0462022502320606884044a19166a022532f4694828321a52020c86948092990694808643529480864345202
private def p_x70 : Point := (73,⟨[47,3967,16381,56767,94207],[2],37779414144436054023093,76,94208⟩)
private def t_x70 : Tree := unpackWide 124 0x4a6204a62c0b112c832f4616226b060b0348500b1a408582e8cd40c17059b8089468094c380b17350302c5d19a80801144186808308305918b9ac1802cd40c058690a0083004080587c020c810d310500218429286810c21406a502622200230830b816690a0b8e8b360105c3a2cfa045c059a4182c0d40c2e048c6b0203204c4245c059a808b8059e80802cd404016690200b34810059a408016790200b34810059a408010c2040046102311a01310324b11a02620200869930890e80a5cf4140517463d810440b3d03170283d030b8146d0202c44d20c0503c850580f20c842c2ea4fa042cb80f20cb42c2e8cf60c4205973d030540b3e030120fa0c00e2044ac40234e41c4a04683907196202f648e41c64358928e424342502390d048113e030014f2048ca8163d01232a058f4048ca80b22808540b1e408540b1e40800471020011c40800471020132f6aa56273123218811a731a150167a0a0481f02846161e80800871020481e81809171f4097a102cb9e8188ca8167a060b8907a0602c1e81868026472020d12809cc4979082cb9ec097908165d16042105973d010344a04e8044205973c812f4202cba2808840b2e79020b01e4082c0790206b1194a72060011a71020d01071060021c408f52811a1c818cc97a9406a9c81a481629469e9c82816171e408020d1c4092c96204687202194a009c82aabd1a670809d02929880869c82865ea50131033d0d6264098818010c20554cbd4a3648139030040e204250234620262f408d0c9c818958811a31010652804e40cf5246990139010ca5021a620201659062e230b35010292e6a02
private def p_x71 : Point := (74,⟨[23,47,3967,16381,56767],[2],9223587687985279677,64,56768⟩)
private def t_x71 : Tree := unpackWide 130 0xd7a52220d4b8d4140b17426a0e2f08c59f0281a194a720616054d20c16054f404018418080c2045e24ba32e030165cba0c040a20446241a818059735070162c810059ac08010c20c16089a819785844da04a4052e84f4242e69546bc628b0e029462d142400aa46a28280167a06010d065040401a64e40c2c044f40c354702a300801444830d0053f81230222d2a2c1868b01e81918101f0183407206162e07a060b17045810014f20416551af0f80416a4ba30f404011a646106420b2e35030a82c6a060483503034026102111207a0a08416790a2a050d40c12089b408a816467b0a00130812312088f60c00a3c81231682cf214b43a2cb9b018541435050061020083170466c025a092e8e09f828540b358500408120d40c01021502d19ec28b8484a7b0a0b03279020101a71020482e7b060059e81800a7b060069c818080c20c1603c8114a12e1584fc0400116119682a9bb462e5d060b85964180b173505068099184082e0b35030161a40802cd2146a5c7459a819d948b11467b0a170507a0a058e971e80858b9aa35e7a0600810440b3d0500a5c3d05005173d03002cf40c040d0e40400461022e05461e8182c1734830901ac18008c2045e091948b3d0100a214170b404a45c746b023d0162520e93b528157f81326512110b16808d48c2c7a0616522e4645851182970f40c1729168cf40408af16228180b2e8d79140c54230b22c280204120b98a2c1801644810e8b86b0202c43494c9c83804ca51a318100990d0e40c0b3a2e3d010585c3c81034420212868c4047a92058988385e2e350103464a40425311a390100b20404102
private def p_x72 : Point := (74,⟨[887,3967,16381,34591],[2],4611741762732645267,63,34592⟩)
private def t_x72 : Tree := unpackWide 103 0x3494c908589404841c02cb2041901290700b2c830b8b0b20c058b204008a20c190d298d02e2cb40405972d0109434a8146401290517460b2d011746059a808059640928340948380596408059640802cd204004a204004a2052528dc204a60c010a2040592408680482140090418b8b3a164085a30896c098bd0d02530e113a0b350317053a1a8182c2234830901a828030810041803105004180204010600810ca500988488c882cd4142c5c1a43805173503005466d0202ce9735030bc59d2e6e025a2c5d18d6042e141a818160d20c002610225023431050d31029462120d0225318701ac4640a0013105000984180b1321a530601051020011c41808c86b1318100098818c4029473020b5e2135830049a4281709350300b2e3d03010b86a0202e127a0200a5193203016426a0232068c6241206a0600234c2042a0b1a40928d008c414150b1a4082a0b1e4085416348100118408008c20464940649881a48d1902f4c40c010d184098811a0c41c658808620e17053a350106a501184280d0230870c808698408010c20462f46814a6202008308106a50218418020c20405069023102343101317a34c8098818010c2048da888b2d0114bb2e4f0202e5a02
private def p_x73 : Point := (76,⟨[23,47,887,3967,8191],[2],72064947231461367,57,8192⟩)
private def t_x73 : Tree := unpackWide 99 0x9234c8114898017a5232000802421a04459681802cd21415161a819182224d40c165c2d032305a92d0305844b2140b112c830029a81802040b089a80803483059742b4ba0406908089434861c3205e8d29851e8d024306008820c5c1649027a34c40948186808510201659062e02cd404042027b2464694c3874165b0200b348317350e8b3e010112d0101a420206469480800ae4462d8500b21421172e01054166906470454a459e8080d144185a2e350105a8c6b0a00d21408cb9a818e817167a0a0b8167b0229162a8c7a020528cb9e808034830212e3d0107a34a42d1c528cbe0c034a40ca63bb0b9b4083d1a520a016419aa305cd60c01669062e52059ec0818813103011973d01010288300894c988081e8d3103006902014408b8168180414418165e8cd4040b5a2e011b40bd290515178b804308d62620601440805a023ced02f4c60c01a610200810c8b128181a218300241060025202310234841caa94090c1819165b020248106408a4046234090818320452023d1a04520e12970b35010c4681298100b20402c810059a408f46990252020085102
private def p_x74 : Point := (77,⟨[23,47,887,4463],[],1099788879377,41,4464⟩)
private def t_x74 : Tree := unpackWide 105 0x24124284216590e25028c98140d0b2c8700b2c8508a34a2cb404bc451b1166b06028b8d20c00862068e5c14bcda045d4bb028cb41cec59d5e2e6c0e0b0348500818428bc5c3583118586a060b82c7a06017167c060081170b06c0200a3503004184182c8c36830161ac085d0858d4140b2a746a022a1684350110858b9a828124434811521059a4096914616590a0905a0a021a144080114408542c5b0e0d0a1640812445b0a120d17c080d0a5a022a1216c18243459020b059060591465a06014b9681811165b061205a0246d638d0b35810b1192818282485028b92418b91bb165a06421716590a092e168180b16408542c5b060485b06004510246142e5a023d16465b0a465a5c5a0a02cb96838b8bc58d60c16172d010162d030164e0201659029a2c5518d8145da82d18f4241674ecb9b4182e1435010745c58f2245c2d4a3a66d0211855e1f8180b3a5c7c0600b358108c28c4f40c0b8b1a818004c20c5c2c1a8182d185b0602c590208bb167a7b06014358300b1a8082ce85cd60c465c286a020b3a171e81805079062f1d17127d060083081148b172d810344206004820c32012981188b232d030344206004820c0c812901048720c091c83232f1e03058720c2cb84906058920c0102
private def p_x75 : Point := (77,⟨[31,887,2161],[2],137440812321,38,2162⟩)
private def t_x75 : Tree := unpackWide 86 0x34ca5190f0d02220e00810040804310a0081008620407414021881004620c2c2e4a027a0234842c1a0241121900944581902570e06409483808a04f23204ac0c02cb20c0166a0201a5202020810b02d010142d8125196204a414021040808d051020081010288100991082816449404542c4902010d20833192046918083408820452165cb40cbc14466a0a0b11168085c0b3505150166b0600b34810b170b4040b124197888b16808c4340948382c16418011441805465d024932f4094c181a0452060145902251a0452060680944081624810088438044214041887191a04681c0418870188100862045c2872040218850b049060208100464040592408b8b0e40804320201108102c720c05924080868c8180432027a34c8d43817258301649062e05970082e3a06008c418b82c96040234640c34024206170b2481034c90808343102
private def p_x76 : Point := (77,⟨[23,31,47,3547],[2],274931314821,39,3548⟩)
private def t_x76 : Tree := unpackWide 80 0xc81208d311af4643c0512c18e82ca968086408cc580d0092b1023486240a1280844165b02010820c5c142d010ca5012905175e742cb60c2e142d830042881311a6404a40c4a0468a8040d19010190101a4202039063a17258300241060885968180a16c080c41808404320529084805250101080802968081a3202008c4080c4080021a946414946b1190d008d1989004080b248100418582581002410a02c920c0106058940419024202068840c00904280b24810682cb40c02542d01004680c3410c18681082041a94c9084a4b11a6488243234430600830b088b6044a745cb60c004a20c2c3a2e6c02008d21050344302024ac46948182c2e5902021010108080d14808084040528d19050086204049020310231023206021010046204062040102
private def p_x77 : Point := (73,⟨[37,991,2161,8191,131071,524287,18874367],[1],649037136538515612939296118420513,110,18874368⟩)
private def t_x77 : Tree := unpackWide 130 0x87feaa56102731e008131f29408c98c6984681aa64c6440680988780204010201a5206016590200b3481004080204040a204016690602c1e40802cd20c2e0b463d010059a4180b0790600810502d0300118418020400861060021c4080d14c08aa049469cc18016790200894c44401669060059e80805cd80402983010288300818408680c60401a620200d31010d029010062020081004080204010202323588c61c02c528daa6416004510601635010d1906202129902318500620200c40401840803081551a04646412014808008c404018408008c204010262921902721e1a04093fd2c962631662340464c46400261021603481008d257a62121603581004086b102325302008100818448580d358100408081a510200810009841801679020013083002cf204040a40c020630200c604840b9ac0805cd40402901188d01193a810b8b0b404320434a4140d7a04a40c946204a604c6a817a34aa042e2c1a4085c58348106a5aa0139130041939031701b808160d2040132f4620a02c5902058348102c1a408160d20401061020581e408020c20402038810b80b3d01008184083401308100818408040c204f524c80988380a562aa34cc2c0b0b2040b0b204011a29050162c8102c2c8100418408020c204020a204020a204c6a991281390d0004e404010200810ca5021a62020081004080167902
private def p_x78 : Point := (73,⟨[37,991,2161,8191,131071,16777183],[2,1],9903520694580665441355269559,94,16777184⟩)
private def t_x78 : Tree := unpackWide 122 0x10ffc90354c4c84c068a414068a4040290119020d2a0f01194a34a43c0294c90808b82c940c0090408043206008c40824164082424810484902010d2081191a10c080221810c810a604010a404340442020085202323404521600452062e05a020234210501240834208100442020d0114c081a04520232c52810d319531024a34a63c94084412011a208525323429050c8d0a40c008a204008a2040110408042085314a064ed2b010084102020821c0b124089408d1483802040b0b204010a204011040834218119008aa1c0290700428830021840858164182c7435810442e8100a4142c0b20c163a1ac0822170086814808011483801150280520a2e2f17c080d14c0868148080115018059021a05102251902530e621902540a1a644a52060d052024a6405894c2868210100a404943404a8040d02290501040805102621902520e32940253060d051027ac4640950180510201440928d0094818051022519025206014408681251482805206008300418408162481008d32aa630a058590200452060045302013234c4c6140b0b204008a40c008a604c4cb6812a010699022901008d322881008d0a20402646a5290100991a9462024af40b1325212010d3252060088404026469080834c81210100990d2881190d012903004080294c4c4044a026262021902945202
private def p_x79 : Point := (72,⟨[37,2161,131071,2029567,2096893],[2,1],309485035184417320704420123,89,2096894⟩)
private def t_x79 : Tree := unpackWide 123 0x8d6252167a011a520e0083004080120830052d011e804698c087a6404c62c05299622a87011a0a20c002610201480805102619206a9931890011a61260bc2cd60c0b859a4080597358300128810943409887802cd4140b859a828020402cb9b018020402d19b408059735850059a408020416172c8103405e98c3a483409581802cd4040165cf404016690203409482802cd20402cb2040165cf20402cb9a4080d62521202c590602c5d020b1716c082c2e5902035894c08643451120589204008a2043401288100228810012881001184080204002610200c20402881004086edaa670813187190d01188880205840816ff988d4a75220202e7c020059e8086b1032731e0021c4082c07a020b02e7b020b034811280d390503418818020401020d320c40c010200810103462120081034290300408020404061021602e79020059e808f40ed19328300408020494052e6e0200b3481251a02f7098838699014a5206021a14408080c20401024a1a02520602051020081000984082c0d4041606902024a0d31090061020081004080204010233558811a530e1a052992105008691028020c028810040868119220300841020d4a02520a4a021a53060105102008100834a20c01021a0121033d1a024402008d625402
private def p_x80 : Point := (74,⟨[37,991,2161,131071,1048447],[2,1],75557943179904943753641,77,1048448⟩)
private def t_x80 : Tree := unpackWide 103 0x1c23464ac4c0d012887004181d2e5b020165a0616059020165902021a208b00841061a026484040234410632c408d22810d4a04c910181a640948386804510e0d7a05894c18069481817165a02023462530a01a5206016590205859020105102008d144286805294c2805102008100408c808d1441802046408690808c810d4a5202020870681104380820402104280a53221850041802041612c0802043404410601082041a04420e02051060b232e3501004180821810144a02323421010d3d0324a634001014a64880c0b224a021a9465894858086884140912808c811a210100990d2985024b8b604bc2518b9a8080469914818125c3481008d0a20c090b2041af464a804340929081802044ac408a6040288101926434a83c0434410a014920401104080468860434ca50a43c340842060489204023429030241a4080468841409124081216408c8d009501802144083494c950181a218106991080928d3221010d0210408051021901210100990d2901002420a1a6404860c0210408020402108186808860524093fc08695028c8d02210100428810084102
private def p_x81 : Point := (74,⟨[37,991,2161,8191,131071,524287],[2,1],309485040152426861067905751,89,524288⟩)
private def t_x81 : Tree := unpackWide 56 0xd024ff9204c4c84c010e00a5a0a2e1625810161a818011a30810c808d29030c808d29810b02c810005b58d50252160208155019264a82402c81010408042083010408020495258812a0706a481298900a40494044406021050044106008106843020b2e16c09e81311a540a0585a023125025302010d1481802210100869040868c80948385c165a020108204021a4202004c9480800a1a022a050052d0317028ba043404c8a40c01060264688204043fe340989581bcd50232570261016264c61434012883191a0129016100991a620600251024a05886948198a502345302024ff02c46b098c1802325202
private def p_x82 : Point := (74,⟨[37,991,2161,524221],[2,1],288231503716406853,59,524222⟩)
private def t_x82 : Tree := unpackWide 100 0xf29408862c35e81312a17011a0a42401020088204160b204011040928d0114c280094828646809481858164080814408059640834045112008820c2c12c08058929483816248102c2c8102c2c8100441020085102aa6408d0c62494c81621a62160b059060081175e16466e02170b0d4043235280988182e059e4080167902008510200851020085102008d208149320434a844041a290501034a204004a2043465291068c811a94840c051240988d012181010d32420a00484141a0243060083010408012181001290503404a60c0434290300229010d19012a8100869081928162348a04340841021a042081251a044206194a048814011040804208500408082081011a25290d0084306058920434084206008112b102298301034a204320528a40c040a204020a204020a20464086914080421010084102011a144092810d14c180220810d626409081804699210100441060048204f40a51a2a03068110808043484049404430e1209204048b40c1412808020400904284824810092d010d0090408c4c811482802040102
private def p_x83 : Point := (75,⟨[37,991,2161,8191,131071],[2,1],590296994112817714473,70,131072⟩)
private def t_x83 : Tree := unpackWide 104 0x1931012919000494680950398409294c38020c2cba312808f4c81210502c4b020048204040d288701323443061a0220813102f46910080204010a20401104086a500948386894094c4808208100b2c810484902090590200810102881002290506404a42400904380841c010202101010808082040d1085802208900408020404104081a0452020210101080808404042022532c4094c2858164180296418014da04040a214020a4040210408b8285a023295ec90253021a9404520601051024a01148385c28980c2c1281802140102008101a28871280b1290702c5cb4048cbc2dd9a8182cb88cd4145e162e0300b2d010162d0302cb8b404320129030044102008100408c8d0510a0108204020a20400862124a658808c224035898c38582235052f46052d8305970b20446028f60c0d008e20c2e059ac0803203004182c0d204034a60416222c8100868610200b1e4080a2e5c020285b024b24043103008288131021a430200299021a290301449023204348804021041802210131021a29030044102
private def p_x84 : Point := (75,⟨[37,991,2161,262111],[2,1],144116026772317623,58,262112⟩)
private def t_x84 : Tree := unpackWide 103 0x2a80a521113d011b54a6341a3204a4240592409e8025212026421830108085502530a00a5b0202081004080094408020401021a05299010ff99068020526a80263160294c9895038481640805202014808c4f204ca242c236a6a060b0e9740802cd40c0106008100d288100a204010200130810059a408059735010582e690201051020105102120590200abcda0401020048204017a4412004820c3402410600482046401290519008d29850585cb8049468c812903191a0442020025102120920402a32d8100058bd023452224a3406a94c5848164182c2e5a0201235050059a8080b164180814418020c068a6040b12c080990694828086884140a124081424810d012529030012881191a0442020d1902520e1205906010510200935030059a4080834510632041a52021a32045206620469915c1812248124a53204630e92043fe6588099038004c20404c988d2903008288112808d18818020401020045102011a648605258811a2a0506808a4041a04c9040834045202011a2081004420a0208204028b204191a43060208204340241023d01625202
private def p_x85 : Point := (76,⟨[37,991,2161,8191],[2,1],4503643018767063,53,8192⟩)
private def t_x85 : Tree := unpackWide 126 0x1280c9211500040434843c02324112058e4080420810046204011a410201051060165b02008302c490200251160d021440802144080214428020402cb404629408a4143404c4a424010d290d004c8a2141a02420a0083004081a025302016408581641802042c0b9a818020402cb40402cb40400908080b2481002410200451020c81144181a048204c52808a40401020088404011080802c4822c2e122d03050490217122483110b1e01494a6408a62c465c48b61402cb4040b12418082083004181a21830024606008105c24b40c02cb204f46810a6240b0b204041a41060681210300441060081002288501649020c81148080220810042881004410202892041a02410200286a502298725aa1a0463160b0348317422c1ac082c111e8191978147b061702579f018280d4042e022e010d335588118c38c819294c4c41c94681192883191a4a04a20c010a20417092c81313205ea5190098811a4a52021704964092d50d03b4c804010a204010d188083408841c041a29890582c8317422c2d01058446a0646028d40c2e091ac18281641802144085c049604652808a80c946808a60c94c811080802208100468a404646bd022a0b06a5022985004288102c22690292340991503908b81168082e04e8d604170249020d0232520a0b81168082e0484d40494681192901016ff8d0324c8cc0401624202250221810cb1024302
private def p_x86 : Point := (73,⟨[37,991,131071,207457,262111],[2],604464729529216220194707,80,262112⟩)
private def t_x86 : Tree := unpackWide 110 0xc5ea5022a8b4902c42a07014a6468aa1c5c05466a0a0148082c173503230166a061702cd40c0b0bc0464340910183408840c34044106010820416222c8100408c86852060105102323408541200251020208b00841121a192103010c08082103010c1808208300228810104302008100241060b0920434c80904382cb892140b130080b2483008410602c980c010217052481232e052c810106904080204023429051962f408a614020a2043408288100408052481250234188680469955318b23016690600b348500408020408859b00918442cd20c2e8c28b8048c110b3c830baf46146d020681148082c525cd4041a04288f00828870d064a40c02901010290300a40c040a20c160690200810e8b852e8102c44b40c160b204352996204a42c2e052c8302c2d8300a40c02a813d0234c8a61c2c171ac28b80b35850581ac082c0d60402c6a0600c204174614b404250234a40c4ac408d2a01232e029a408346409440834640944081616408021a51061a0c8130810d00261020d4a0431070d7a94098988585578b23350110858b9a4080b17348106b1029462060a81679020059e408020c2040106984080296409e996204310300418408111259020045102
private def p_x87 : Point := (73,⟨[37,47,991,2207,131071,524221],[2],604466490140362447385769,80,524222⟩)
private def t_x87 : Tree := unpackWide 139 0x87fea811be46312024fff325881da398b0594a32a3d872504459a818040c20c0b069020222c7a0a0009c4180167a0600830b01a80817051e8180587906122e07a0602c1f809182224d4141606a06120348300a9ac18024d20c0093d0105c146a0602c3483004098928d023103314a6408d1881894c8d023101557ac4c810d398925190234390b011163d810132c468620e00996294c41c349404c98848681064c8241606b02465c483581232e240f6042e241a808b89034810d02061020901e409283589931050101840802040406102621a940bd31050141a4080264308300418408040c20432c46808e4140d4a04390331491a940813ff9dc09ee132c46811cc086588d021c818014d20400461020222c790232629408d310306929902620218a51a0472024a626408c4241a6408611604888da043528132290519017ac4a41c046a519290b01188d2a8b0b02c810069021205906092317808c8d009483804144280596828020402a030041802040b0b204020a214010e0905a0200830241a8080204045c2d010040864025306002520600810b173a2e8300a2c851d178b2e8300828850145cb20405171a808041441823165a0a05c5b0a2e0b168282c164082c0d20402cb20c0166a02461716c1805964182e0b350104970b204125c1a408241640988d3d4a520a021a325102008510202051026204c8694818943409481801144180114408646810c4144a340862064a320430830d020610200a5902251a6408c4040d0128810484469020d00944183529902520212990231016192640988d39890222c3c8100234c98418658a50234c40402c6902188d0294720220bb5a64d404008a2043d4a046202
private def p_x88 : Point := (73,⟨[37,47,991,2207,131071,262111,294911],[],9903564284916033220636371541,94,294912⟩)
private def t_x88 : Tree := unpackWide 63 0x1363a9323e0703a5c49a428004c20c0166a0600810b00f20c00b3d0300408528c287a12460508914148c58a45c8b06462c116a7b020b0e85d140464222c6a02044587a0a0a034830901a418580d40c2c089a40800872060009c4182e059e81816089e818040c2048c22246a0a222c16818a8505a06090590200431030d02191840829461445093104458f40c1a1d0b3d0111844588a0e00b8b448300168a0a7616638b4501002cf204145c0f40c54e8583d030b00f40c2c044f204170291a28180b05d120c170168a0e002d140c0820b4d01004081605d140c02038812304448f41c1605cf40c5402cf404445a306a0642145c3683049106a0601434810b8148cf40cbd18b1a973d0103a5c49da2c18880a3a7a06050447a06122207c02
private def p_x89 : Point := (74,⟨[37,991,8191,131071,207457],[2],18889594864671112847667,75,207458⟩)
private def t_x89 : Tree := unpackWide 94 0xf408d148680022902446c0a08848d614028b9a40828445b025e1d051f0285c0a1e828b8167579e818058b9e848030810004e4042c05cf404010202216790605c2919ec19780a5cdc040283d0317059d3b3d011e811a2a073d310119448050d20c0b06906125c23350302e166a0600464c4044622126b0a05888d8040086102190d01320b010184481a640bd31071701519ac182c173503230166a060b0348302c8cb8045c02a33d83058173d032f00b3d030b80b3d0300132620600d3183000984180167902069902f4c604046469898c28b8143481170148cf4040102320425310105c146a060583481010d0a414043464a21c3465281290925021a29870061020585a062e0b17408ca51a0252060d32025202465c0535010b814b2042e052c8100a53234a40c00a69021a004c20464022883313202290103404620600830830d32c52862060d329588c6041a02188180296408c86804c81c0286a02023414418c80851064a640852020d010c404028b2041d0254b604064bd0d18c382ca488d404160a9a4191859495358125c325e8118c1a48d629408c6140b111a4092bd0264694c080114408011a5102
private def p_x90 : Point := (75,⟨[37,47,991,2207,8191,131071],[2],9444842958866029416099,74,131072⟩)
private def t_x90 : Tree := unpackWide 106 0x31daf468131110005b6aa502310f001419023085046146906074b891e828010d1c82868320271060b8e0b9f418010c20401061202e7a02228c0a35030297069062a0b0d40c5c481a81802042c6abc88f4040c8128853d253204a60c94c808d1884868103089253d32c4698848043494c42c5c2c1b8182c2336830042802cd2040d004e2045c2d18ecfe0c5e16233d83004281a009c41808c051614010200b112040d002810200464c41c0b06a0205835015562f40a5326502058348102c1a408040d3081011a1918408020402c4ca518828086468c61c010602c3501171206a022e2407a020203081251a064b119418040c204010223088b36010c8d00988281a04308325491a05e98c0988c8d0131010c8d01188084a64681310506468118828088b3481188c8d02630201a04c204294654b60c0681288303a5c49a818111635030051a818059d348100240e1aaf46810ff8e8242e6a0508f8140b0b9a40816528ca9e808052991a3101125ea50239030c528d0239050058f204c43234098808ca4bd02310300b14a34620a048348131013234a4043d62940988084b4da991e828010d20c2c11953c832316355e54f4045c02ece88a0e1729028c7a02174102ece91804b4ba0813a3e010343a6a0200b13252061a7a0589931830581a4081a94c948098810ffa5daf408ee145ea6d4c8f404764b4e2993d010014a6102
private def p_x91 : Point := (75,⟨[37,47,991,2207,8191,73727],[],590299182061898386507,70,73728⟩)
private def t_x91 : Tree := unpackWide 102 0x6813a1b068091681888b09204230a1ac38c808694418041a530a00850b85928080596408020c01020a8b233683230166a061702cd40c010600130810b02c85170c8b2d830585cb40404972c830582c810051952d03017126a0a1721163685170246a060b034810122e6a0600b3503010184082a163583170486a02162f221e8482c2e35030b05c6a0606810c214010a00b34810b02e6a020045cd60c0166906232f0b36010230a3d050b05c3d0702a2cbcf8148c09173d810122e8cf604140690a02ca8d40c5c091a8182c0d20c2c06b02050ba1370102e163d0300234388308c125cf40c0b82cf20c5c0b0f40c160690202e247a0622210b3601150146a0a2e8c12350702c1a438581734830059a8188d782cd80402469060b05cd40404869060248cda04442c2c852305952d0317160b214160b40c028810582d030082881028ba12d0301654b40c2c0b20c2c0b2041606a0600468c20c2e2c1a42802045c2c1b01803103068166b02090a8d40c442c2c830122c8317160b20c160b40c020a2048c5e143d030bb946243d831102c6a0605044d20c11091a8185817358100468a404015e446a02
private def p_x92 : Point := (76,⟨[37,47,991,2207,8191],[2],72058982985298269,57,8192⟩)
private def t_x92 : Tree := unpackWide 139 0x62f205e948a80519525032f462e24b6142e2c2d010582d01000464254964383a245b0e0249604092e2d030041802048c125c6a0a0bc2cd40c02c830042802040102222c168180204011a4106160a96818b8125a060b05b0602051022e027435850b808b60416111a819180a35030b8246a06221616c0895eb102520e0095258500408b8125a021dad325b0a0b8916438082083004080b17018582e5a020208214010202082040b891a848681051060081008184285817350102c1ac08581642802045c2c2d010161a818014d2045c057a11a8385c051968085c057a13581212e02b4b4041ac4c8a414a446146a0a2e160790e046167b020281e41805919f01805cd80c004a20c01669022a2c231e41824171e81802cb9e8180167906462c0d40c2e0ba0c0b0b6042ceaf2e1b028e82971702802144185816818581640814445c060285a061605b025e228c58d80c4614b86d0605910d6042f222d830052c83046146a06119712350311058b20c0a0b60c050b4041a32420a52028ca96818742e24d414050690e0583483092e06a0600231010581a4184817358300218408020c20c54161ac084416368300418497035010b2f424b0200286b132420e923234861c163a2e83002288500a2c830091a828004c204160b20c040a20c028810b0446a02068120850340908180bd0d14c182c2a5902027a3452060b059020681208301068a40c020d28810599292d0106b13247021e991a5216171ecd3501008c8a404023242020248136bd3234a6047a01926202
private def p_x93 : Point := (74,⟨[23,47,991,8191,10651,524287],[1],37778971144902859733847,76,524288⟩)
private def t_x93 : Tree := unpackWide 98 0x3daa009888b68157f805298c88020424172d011e810ffb681318b00128810b02c831716128080220830040800944083b4a14d605552ed610262123204345206008510200d348100bd311a641206852021a011481804144080204004a204040a204010200251060081011a0a40401023c81fff814a642200810902d010104102da25c204c43c340a532290302c490200d34831d058b40c0a0b214050b40c058690202835811b49409889802210102c2c8100b20c3a164a06110960c01104180114809e928094c2828248106468a624010200810106908280421030041801144080094418320252023d0d6253020205106010d21010012881001288100408020404684202020510200810d632404a804004a4041281290300408081a52020013081058d06c06014808940253129296a8094c282c16c0865ec9025306008102c4b020165b02010694838020c041040816248102c2c816d1a9402620e3b1aaa2cd404011a184082cc85cd20402344106008820404642c810c8166902
private def p_x94 : Point := (75,⟨[23,47,991,8191,10651],[1],72057806401651881,57,10652⟩)
private def t_x94 : Tree := unpackWide 94 0xd0324a454024a42020008042928d0222030040808208106848b414010a2042c124180204010a0d021440804c8d2105068091448020c041040802140090408020c046841060b2e1640804348a0c2c128182c24810d1902430602084142e2c4a0201084041a0441022a04465b0a008510600a5906322c2583170b1280824692968280220811781192d010d7a012987034166a02032528695058c9280948482c1a5a020105106162e170080114c0808d19148182c164089408c948580897028020c0102160920c0102008840c011042928d0c94818009440802043402440200454020085202004820c0090c18020c010206859640804348404640a50d2901008a9d9b018320b358700b2d8125008c98808021931030092d030b02e0125004a4245c5a5232d0305868b20c1a02290101321a420e32023482143408c9082804c8d218500241020081004086408d220131021a46061a163a021a0431024a05e8c95009e80252020245902
private def p_x95 : Point := (76,⟨[23,47,991,2663,8191],[1],18016142939404653,55,8192⟩)
private def t_x95 : Tree := unpackWide 61 0x249eb102521a000a5abb40992911190d4a44160083014b924180b24830b04a02058920c2c152d0303a24b40c058b204046864a624320434a41c542c2d0102c2a6a021a009481804964082c164082c1534810582c81068c90c18020401020bb9425d060d00944185c289204640828890086996262161a11ad3581017466a0201a64c40406b132620292da023529c81894021a71021a19144080d14408051020d6204841c0132c4a41c3419290100b204028810d041020208106bd93840988580d19308119128098808190d308100a2040c80988080204004a2040102463639296c2802164182e0578d40446344b02020810c869080805902
private def p_x96 : Point := (72,⟨[37,6143,7927,8191,17293,131071],[2],77371427674992205108482993,87,131072⟩)
private def t_x96 : Tree := unpackWide 140 0x8d030912562670868ea2402624a64ea345c059a80988340472160044810680464e41c4a041a63061a0308125010698808020c205552809eb13987008946b1398f0b8166a061a02cda0c02232e6e0600811182cb9b0181616408f40232731211859735030b0b8ba0419012981010d0620201634810230d3d050581a40800919fc180596808f40834c60c31004e40c0b82cf60c0585cf404021ff0640a542050340139830b0b83d012f0461a8a0219020d3181188d0232620a1a021931050161a4080b0d204943408a404c528d011939053d4a6408698c08646810c40525280988e40cc529901553a83034086102250d0131810b05e8cba283802e2d160c005a2828016790a008100168a020071027608cb8b46050580890a230b0b9e809d8bc5c7b0600b1e4180b08916040162e8a0a0b82c7d062a016790a09034810a805a2c082e02d140c00864e40402e2d1a281802c5d140c005a281801c40802321a730e7a06809cc39299aa0292730a162e231e8281a0130831746162d830582d011901a63060d004c20c02c44fe041a041840802cb9e8182e0b36012f02e2cf404c402343983005973d0100b8b3c810191a04e41c06808e41405c5a33d01017168cf20408cb8b3c8100b8b3c81004c868e60c05c58f2041674ecbc73d810582e6902da94cc90d1d408142e350347222cbdd9ac28b80b35070588c6a0602e2cd60c118b9ac18020c01020b059020b0348302c2d81118166a0a05918d60c2d185cb404bc8c166d02050b8d4040a171a818b42e2cd60c2c548c6a0602c59062f17168cd6040a0690602c34810281a4180b0d2040234c4c99028004c21c3464098988281116590204458790232aa9404ca0c02061020081000984292bd623204c40c1a0118408008c2040234326202
private def p_x97 : Point := (72,⟨[37,7927,8191,8647,49141],[2],2361198996060372116559,72,49142⟩)
private def t_x97 : Tree := unpackWide 138 0x2c468521e4a04caa948586810c94c486a5052161a6408520e162e0d40c0026106470ba3368505c2cb20c014b2040166a060231a7a060083081010288106810a604020a2045d082cb4041a94440201082040b0b204020d29030d004a40c020a204010a2049648106988586a5020c43c34c811898c88ca5020d318b1d05c6b021a02253105008290500429010242c81008184080b0d4048c242e6a060b05a02011a1440858b85e7a060059e41805d19ec1808c59e81904059745810d010a22c05cba04048b4046408d0a414020a40c165e44b80c01020905906002510a3a059680802cd2045c122c810242c8101018408120d20409069020d0219318300408020c2042a2c5a6b06014408540b35030245e6a0601480804c8d14c28023453062e090d204340418408161640834083103002cf20400b3c810161a408358804c41417021a8080e11a9431830582c8111810b9a808340464c4040d162c850168cb40c16152c830585cb40c0b124185c2503004410602c590242022e5a061501465d020497168085816408551810d60c092e0f4142e02cf2140b03c83002cf4045c8c0b3e81002cf214010600b2e79022e0167a02150216818120d4141a02188182c0d4040106202023528310b1d1655786a062e769895e360301a04620e01635033b5a059a8182c17350302c2c831185af2d8305c8cb60c058b20c02cb9a8080d163603150166b0600934812d068b766c020b2a8c35010595461a818b82518d40c16325c6a0601634830a82c6c02465d7810d8043405286206011a6524c40c011a626202004590201051020045902
private def p_x98 : Point := (74,⟨[37,6143,7927,8191,8647],[2],295167893058726234957,69,8648⟩)
private def t_x98 : Tree := unpackWide 113 0x189901148589434094c48058d20c0b858f40c2f16463d01002288300b1a818008c204046434620e3a2cbcb8d40416462e6a020b034810d008a204321a04a444240b404001004511a016348508c2c6c020201a710602e167a0602e167f02190114848020c234020d184180b46350705822690a0585c025a2e05360300818418120b9e408b81674d40c160b2042e059a8182e0535030069881858164182c0d40402061062102cd4042e5e166c020b230d804946813d3262061902c434ce0c0102068119308111058b204058b20402cb20400461163a2c2eecd80416171a8082c1735010581a40834c80a531010d008a204008a204004a20476348c6e02321a0231090b80869020b034810b810690217010d204011a2881002288100868a204f40a532c4a434005237604368302c343d0508b9168d1cfa142224213d03004082202d141c0102028bc5514040282a8a060311a720608c2c7a0e00b3481017166b0202ebc59ec1800471065e74059f408b9d17811160c16448c2281858448c450300ab4b88b06074a82d1414004a24080285d140446022d83291776646e0602c34850885a31b4180a171e80858888c7b062305171f008c4646a531871ea59234c98c382c8c1e8082c8c350106404698818c8340272060161e4081a321c808034810d7a052b12b0300690200c2040d062020685202
private def p_x99 : Point := (76,⟨[37,23,47,991,6143,8191],[2],4613113569102767163,63,8192⟩)
private def t_x99 : Tree := unpackWide 128 0xb0991a6312008c94838321a520e7a1b840950380510a05c5c0201a310100a224640928d288b01191a184185955e8c358104854b20c2c069060b232e358302e2c6c060083081550384346212292a051e8191828d045090442c5e8b0647051d97468308c17168a060059e809a8b29232e7b0a0069c41801679060203081170283d050580f41400d39810100e20c02e3d810580f40c04038830039030bc325cfe0416022418aad118b1140c150b08a0a0542e9c747833b1091c5a2c1908b02eed160c2a2c0f6040902e8a063b0923af46813b2e82057a322c190858bcb9120c2abc462c8b0a05817450700168b0600351804bc0168b060b046bd16140173d83002cf40c005a2c0858119ec18016790a0059e818001408100168a0202c19468102e16228280585d16148c0168a0200050404ec160ba2c18640050405b6499aa0239890a4a828f40c1d122a3d831d028d1a818140d20c556b523166c06048a8d40c05a31a818880da0c0206106028b87a020b5254427b025e2da8447a02aac40bdda34740a08890790206813230830c808d188082a0534810041a610219068c404646894098818040d3081006106068647202231697008c4c9ea5310100620202052065e2c174180510a09059020d031010c434a60c250129030062020c869482858164180d1482801148280116428121680858a83503170486a060b0d0d40c010219068c40c2d4a16a1b0086404520611808d404250d290306404a40c06862022e4a045b0261551a04c41cbc048cb9b00802148086954099318300864a40401232e6a020085102
private def p_x100 : Point := (77,⟨[37,23,47,991,6143],[2],563192964119493,50,6144⟩)
private def t_x100 : Tree := unpackWide 93 0xd00992909008c8d290702502611a0008c528d02621a01441805a061a0520622240d20c2c03c8515118b0f40c00839050040808071020b3abcb87a0608a3161e8180a5c327b060009c4080c3fc04ffe6408157f98c6825148498865294848340c4140906a020481e4187424154503088c8128a0602b9045140c1a008e20c556a1058f604320d2905319237080990280907906088484503014348c8b062a0164481014af46839051d16a4543d010580f2040d062021605906522d08358112834c988181a072021782cdc0431252a010d0290104a290700a21c0184181a072022105d023d4a32c4c60419062020148080b7fc043fe040abfd899458059680802c7a0200b350109266a988280310100a404340c988080094808004c9c808004c4040c812903000988080d02520600c204004a20400f2043202298107a94098838621a520618d51a5302128694819852c91a530261251a04c414004a20400f204034a204034a20401324206034820c069081801210300a404011040800a1a05290818042083004410201191a5102
private def p_x101 : Point := (77,⟨[23,47,991,2663],[1],2199504692883,42,2664⟩)
private def t_x101 : Tree := unpackWide 89 0xda05290c69add459701a9af39025a0e2f16e4a97c18582a35090091a4480814c18020c0288102c1a808160d20401060b084da04160b40c1a2c2c81058a4a9b418021a30810590951b408bdc9526011d970b1a4285918b96828b8e8b0d61c16221ac38020c20c24089a818014d40417051b0082e0a3581059106a0a0b850d404230a546b020b110d40c17051a8083a5c596818222c5a0601459025e468a25d9e8285d48b21350302ce8a9a818088935030051ac085da8b421e8282e7458d6040b3a2a3d0301674adf3f010c4090849782c9604062040620404902000804286408c438086882240d164a0a1a0420830b111240802248106458b40c84342cb40c0102051a25030b1112418082081190294690c08020c2c124086809921050084102010694408c868c8085824830124180496428742a04d4251cb85321b0080a164080a0d214016690200868c20c857858d1ac08452848d40c2c442d03004282c445a02125c16808d5ead125c025592048a0c04902
private def p_x102 : Point := (77,⟨[37,47,991,2207],[2],8797336465059,44,2208⟩)
private def t_x102 : Tree := unpackWide 79 0x326204842c664b102442a058590a010510216092040b1282802043402288108c692818585c5c0a0b05902165c24810128081a3202624a34094c7804208925320244060234210500408b89119700928106948198991a02550600851020a222581004410229231a35050442cb20c0286a02163a2e1e8288c442c7b06014d4b9ec1802042578886c0600430810e8b8b6043204690c180e1321a5606221d165a06014590a00830902d810102883092e0b6043a2e4b021a9405ec931871d160690a1d16a4b8d60454e8b522d0111b52f1a6e0201321a310101a2c81008d18870584c02011a32061a0121830d02104086804820c0210408620452020208106864040011609214161d03010621c341901068640c2c1c830b04a02010860464584a061a322183008d1081a08097174080648d80832348414021881310d0242060d05102
private def p_x103 : Point := (77,⟨[23,47,991,7103],[2],17600167292769,45,7104⟩)
private def t_x103 : Tree := unpackWide 76 0xc810d208706809082b6816ff817a34a81cf5286908383528841c0288501a29010d01880802648414034a414018808052020144080264520600c204f40a51083802148280d14828080c20c2c89086b02014c18020c2c06a0203431030b3a06c02314a648414253234a614c528c8d2a85059d06b0203409481868c808c40c340818408068c4040494c9081805902314a645206024a64520600d2044a34420a19022085002290300118c0aa8c816254020345202013ffbd6204ac140091408251a520a021031e9890c08f294695408012101004620c01190106804a41c0110438022105034420a02c94145ce84b020218301041805202310860c4a1081805202020d20830b2e128080221030106904185972525010d00908083524094c180216408021a51020d0231060d023202
private def p_x104 : Point := (73,⟨[37,1151,1471,131071,524287,745951],[1],2475882904399074199620676209,92,745952⟩)
private def t_x104 : Tree := unpackWide 115 0x3d0162310b00a5311a6316465c28bcd814165c8cb40c250b2d030092c85008410201235810582c8101256234a43402cb204011a94a43c6404420e00810104102465c2783004180b16408323409487817165b06010510a0081004080121090040808d0840c010a20c0102021030041801144080b250105c58b414004a214010600810059a8081616c180094428020c010200b3481250099290900b2d830582c81069281288700a80c0106008103404a40c068098c081a4a04c40405a32d0100129010591972d810340b1290302e2cb40402c81002410201659020045102011a648804010a204041a410a02c4648614010a0081004082c5c9604041040988640948280596408171659020048204004a204008a204c40469e98c48230a5cd40c0106174617818020c05971a408320494c61c028b9a8180204340294a40c940834a40c020a20434022981022166a024a6434094808110b348106814a188481a013107319235e8098c4988d029453120148180204160b4040288102c2c81002288100098408160d2040026102020510202c896c080b1640808692bd318325920266a9881864046bd31830051a4080a44350100a34b20526abd02c46202
private def p_x105 : Point := (76,⟨[37,1151,1471,23311],[1],1125913438761537,51,23312⟩)
private def t_x105 : Tree := unpackWide 82 0x6928862494680c9290b02910b4042c884a06028940404ca57a346516000814443c870a4148cf60c00b3c8105c023d03150583d830480f604bcec2911b80928099c2318900234621a1a01148281a02510e06469484800944285816408020402b0300418004c20402a03004180204034a604008a204010200451060294cb114809286408c62c2a011b00854025b02010510215008d4041a012901001184080094408020400461024a05e8d625406626405294c1805164080214408352819231050021840801144095408d4a318519250234a40c460a34b404010d184098811a65e948086528114c18229458d4043a0b226a02010cc38020c34024102020c438022089004080468841c0106162e268100243021a0121030084102329408d21030024102004820402188302c692c0804208101191082804210302c34b404160b2040d108085c3a02
private def p_x106 : Point := (76,⟨[37,1151,2161,3967],[1],281480551398399,49,3968⟩)
private def t_x106 : Tree := unpackWide 140 0x2089310264431232340a514c7804c8d14c68020d30810044102008d148381a02510e0205106010820c010a404160b4040d0129010040802040d024106008103408a4140d02290303408a4040102324a04520601051023b424458d814150a5e6c0a00810029a8080916418011441802040b2e2d830142d0500408020415164906048920c01062e0b250125020d29070681324206008820c010600810c814a2a03190d01290306808a404f52811a29810681108181a048604323408aa058408d11428165c5a02058e408165c59020b8b24810652908292868114828099251a31090140f2142916173d0105d48b233d030050f21408d4893d830173a3e0300b2269062302c89f00802cd404340b13294640e188d0231870b08a32d8301068a204340232620a150b2335010a82c690200430810142c81004288112813234620a01459020283481004288100b1a4080c42808310a0294c8d2205008d32420e058940405928080234840464340904180220810084102021921030582c816132f588a80c0d104286808821494c810d290b0581a408043451161a01148283202511204429682802040046102044296828051700802a33601094c81290303234098c18004c204313294098c08020494340992a0300428810d009929070482c810482c810082881004080204346404a21c340990a21c0b0b20c24ba30b60464086a529851085972d0106808a40c058b204011a28810b828b404c46a53204ac04004a214050b204c46994a04a404010a2042e0a2c8101251ac4a40c163a446a0202943302
private def p_x107 : Point := (76,⟨[37,31,1151,2161,8191],[1],18017096821687137,55,8192⟩)
private def t_x107 : Tree := unpackWide 61 0xaa64064950589428c96c1801144185908b8d4042d2911281808214245c490602c920c0d0241060b09404034a4047a442cb414324a04a42c02cb4040b172d03170586a0205971642a3952f16ecd61c2e2c766c022302cd41432009841858b85a020b82cd2040b859a8280b1935010162e6a0602c590202c59060165a0602d1968081a3294c41452165cb40c110b1a4382c2e3483058426a0632034c40c22049a8180a0b9e8080a5c35830222c6902170546350302c2e69027ad45c8cd80c058b9a418594918b9ec1811059e818011a1c81978263a32e7a0a1716079023b5e0b3581092312808c4292968183216397c0a4816234560e1632945d06034540600252064a008c80464144a02250232530202c5902
private def p_x108 : Point := (76,⟨[37,31,47,1151,2207,8191],[],288276328276536331,59,8192⟩)
private def t_x108 : Tree := unpackWide 87 0x611a5e8c59ac28058d21c034a40c357804b6141a32290702c5c690616d57af973a7d060e970b1e818222c1e81835165d79e818058b9e828058b9e8280b859e40805c59e418031830041802040585cf40c05c2cf20c018c28020401060081058b8b21c1612418020c010600812305912d85010c8698418020c029010582d0302e2cb2045c2c8c6b020b8940c0b124185a32e1681816164182e2d19700804c988c40c14a518b40c5c462d03058b8b20c8d78b6a5c6b020165a061a0094438044a520a01659061702cd40c160690605834830059a8081a1931031752119b0081902520a19068c41452178e6d0a1a0a0d20c024a32620642161734831512461a8280b0d414018808582536010a89231bc0859d05cd40c1644bc6d0216d5788cd604140b40c2c232d030d004a21402cb20c8c5cbc59b018162e36010b46942e6a020d188131013105a5326a0a2505993583010c46988280414818020c60404a04e40c4401463d810d1976946e060d1914c0802325202
private def p_x109 : Point := (73,⟨[23,47,1151,2293,6143,8191,131071,524287],[],2535311573974923432679972172531,102,524288⟩)
private def t_x109 : Tree := unpackWide 80 0x2d4918b88a120e8b859ec285844327a0e02e027a062a0587a0600b3485006906460b8d60c1a01184182e0b1e408240d20c162e1a819182e35050ba10b1a4280922350500408008c20404888f41401020011c40834c808c20c1742163c8102e1518f60c00e20411850d3d830160f20c2c089a818014d20c010617118d604110b193d8300a2e3d010745c2c8a0e0442c7a0e05c2a31e828020c19034e40c0093c8308cb8128a0202d4971e80805171e818020c01039031d8b2f0fe040b850f40c02c88f4045d1ce8b252302805069141c014b91a2c080585d1414000a0408b80b1f00817460245831502c468a060905c7a0a00b1e80804071061611889e819d82e0a7b06230587b062e460dc0c162e1a418162e1f0082cbc8bb1180c05c588a062a02c45810442c648a060442c470105a9232fb4fa0c5c3a2c3d050588a30f81407458f8040143d81059791463d830170a3d8123292e16228185ce8b311140c0b22232281802865140c02c1a8a02
private def p_x110 : Point := (74,⟨[23,47,1151,2293,6143,8191,131071],[],4835732287802145452166413,83,131072⟩)
private def t_x110 : Tree := unpackWide 97 0x1abc8c2cf4343a5c2c3d8b0597064f41c0b118f6248c170b3d0300438020423029a8080204002610202e2cd40c01840802cd40c010609059020585cd40c088b2c8300a2d8301040859a97193583058b8b8045c2d19ad2a30380b119161c8c0b85a281803449e848041a31010680138830b0d06a020011cc0894068946810004e20400b3d0300418040c20c09170f404163a173d050b0446d06090348102c1ac0858a4b8c9f0282c2e360300b1a40914745869f818052e3a790a00a227b0600c204140b9a8191857617370109468098818a82c350300b2c850482f810482c83008290317420b80c16542d010141a3d0500a5c8cf6040585cf41400138811702c6c02088b0da0c0e8b1b008058d224010a20434008e40c84b80294fa0405069a428010c20c2c112d0100a1b4085888c8d40c0286a06004308102e2c690a173a161e838bc591761ec282e16467c021711859e8297844587b0a0b01e4088c0a5cdc04540b233e030170b3e050068e4048c0b0f8041644bc3d83016173d01178b220f40c170b0f40c2403d01235ed4b8b1b008002520518b9ac08a40a3171e8180b8b3483231497166b02
private def p_x111 : Point := (73,⟨[37,47,1151,5701,16381,131071],[1],18889799483388692580369,75,131072⟩)
private def t_x111 : Tree := unpackWide 127 0x2481188586a50c8c614020b4142c442c8502c2e6a0600b350300a9a8180114418028d2040d0228810b01a418050d2140046106008500098428004c404001390100098428004c40400139010581a418a8163503049706a0602c3481009d171ac1858745c7a0623110b1ec280507a02170507a0261491a531232621a5316004510600a34810d029464a42c16228cb604c52990234632232251a04c61c004620600536810324459a8180d0a360300418580d4049468c811901b099021a94cc0c64340262060d004c4041646a4b8f4041a0589918c68ec4458da04011a92620e2376145cdc040b22766a0647be2c88dc04920237698c09280991a550a2e0117418b8b05906008896818640536810052c810d0c81188482518697c08548c58d6042a0b1a40854168cd204010200234c2042cb81a828161734830581a418582135030049a4180127a0205834830a86459a418121a350300098818b86a04dc0408859a8182e14350300228830902c830022881194a3402620e0d3204510a00a5a02008d144180094408011a64c4041a6408610600451022532340948180296408050d204640a51a298502c4519ac08164459020b1d17348119021a288100b2c830b0446a0617014d404946988098c3928d0232310502c223d01191a9404620600230810580f204c408c869881868023081251a322901029d0b805247a04a414004a20c5cbda8c9a8080bdc26234c414f4099621a62060581e4082d181a7a0201a52027b84093fd88d19838068c404178b1a80a4a56232540201a3101062046202
private def p_x112 : Point := (74,⟨[47,1151,5701,8191,14207],[],9223519118251749973,64,14208⟩)
private def t_x112 : Tree := unpackWide 106 0x1781537a5b0e011a2087004410a0108204010205892140b124080b1641800944091858d168085cc894d21c525c2c6a1246222c1e82816444a7b060059e8380167a0a01a31030091a8080127a0600d4045c02cf40c04634f40c1a1919018020c058690216035010581a408c4e970b368500a1a808050d4140d0218408020c240d1ac08221635030021a62060013083093b2e1b808b948b0d60c088b1a828020c004a40c0106165c16818b8165b02014350300098418058d60c8c059a8182c0d60c018c1802049a5cbcc9ac28a4b858d4248c44583e0104458690a004308100a1a818008c204110b1ac180516818011440858e971641811165a060145c0600a590214970b1e84811161e83816079020141f01802879020b8287b0602c447a0223110b1ec280507a020b828d40c0b111ac083a2c1e829184458d60c010600894c404088b0f60c0146a02161d2e350308c4459a818020c21400a69060081150586c022f363812f327c0a176abc0919e81816742e7a06460b522e7b020b52231a7a06462917027a061702c7906462e522cd6044695d972d0305c2cb21417462cb40c2c465c6c0a230b8b358500418408058d40402c6a060081230baf166b02
private def p_x113 : Point := (76,⟨[37,47,1151,5701],[1],8797926403419,44,5702⟩)
private def t_x113 : Tree := unpackWide 119 0x8842c460d2d87172f322d05058b928180814409785c0a3368700b2e6a0a0b82cd204016690202c5cd4140026102162e168080b1735030b02c8300828810c8690828e8b8596c185a9170d404059241817165a0602c5a0600251020b8940404906172f25850591928280c8181239026b1cbcc970184518b168180b16418a8245906004510600830b460b4040b1c830164a0292f405894c48002358408a4340b12818e82e5b060d0114408c81622185008c8a41c046828890092c83010288317009380928d0162310906811298c28250131070041801148180b17c09292404c40c94ca4ed02630a0d31aa04c614010d18808024a5202058348101614a1a63060b059020285902230a5e54d604050a9a809ea51a0588c604010a204010698408343253021ac648c8c60c16069024a34228301080800a642c2d03053212c1802208517011301859705a0601051060345968182c16808b8045b020119210701a420e0289404f588690c1817250101a4202050920402324202aa0648d14c18051020d16164288c68b8e3583110b4a2d0502864b6142c3a2d8500d2a050b044b204004a20c00a69022e1d16c180434510605888d20c12852e6b0603428d40c0546c0601234830048f404034a40c004a20c5d1a4a9026e024645a8b174094a31a2c94043234430200810104102
private def p_x114 : Point := (76,⟨[37,47,1151,2851,6143],[],9009190321351489,54,6144⟩)
private def t_x114 : Tree := unpackWide 107 0x82e5a0a620b8b350703b1a6b0a0b8596c18165c358300b1a8083214c08941664d61cbcc42c6a120b0d16828009441817165a022e00a136030582a6a0616054d40c0340984085c6578b1e848140d2043a2c5c3d890041880814079060081c4080a04485074bdd85a30082c74174501044163d0300b1c5cf804522c3519b41858e82e7b0a2311059f0282e0abc7c020141ec0858441e82801072060041c4181607b062e036030581a4181607a020b8287a060581e418a82c467c022ea4028c4585059d05c8a0a059d0bc746830b0442282802a39745810170a468b060680241050020e4042c2e08a06002d1214005a2818052169a0200169a022e1d059140c162208a060021040c014bcba34082ce85c4503170e8588a060b110450302c4639da34088c94b978282e16590e2e16174182c16c082e165d060203081170586b060b0350302c1a4085c64596818ba3008d614165c1a8280b0d214058690200810b0b86a0602c35830059a8082cb835030b0b86a0602c358300118408bbb4716368100494a40c06a532620616d45e8cdc041a3102620a008520600528c604013d1a39031100c75e6b0225059935850c813129051502cb6140102163416c28020c170b4040102824604ecd8041a3102620a391a8e5d020680a31ec091812f2e5b02
private def p_x115 : Point := (71,⟨[37,4603,7933,8191,94207,524287,770047],[1],324519616253104546799794375465089,109,770048⟩)
private def t_x115 : Tree := unpackWide 56 0xc8d023d62721205817450517005a242800b448324831028202002d12042c460ba281800b4481311a04c928e41c052ed7a34c8e82c021ff31026649d0680b0b9f01802040b05cf40c01020582e7a0600810d09409882802040340988280204010202c2e7a023ca50235e9d01800271021a1902c4721a058b87a020b8167a020b816790262340c93294c60c05869020581e40834640b11c808021a1c4082e059e4082e059e4080a50d19aa730a0081c4082e059e408040710232340a53d62740e020d2532731232da340529d058020400b3c81002cf204946802620200810040800271020009c409e81aa3494c9c8280204001388100408c8d023d627402
private def p_x116 : Point := (72,⟨[37,47,4603,7933,94207,262111],[1],1208929041610144580441487,81,262112⟩)
private def t_x116 : Tree := unpackWide 110 0x434c4c464040b9ac18020c010602051061605a0202c468c94c28020401020d3204093fc087fcca34640294a41c94358bd290b00b2c830059a80808604046b14a420e01191a52122e1616408c46812383004080204010a20434084102011a320201a520262643486040102008100408059640805964092804694808020464087fc0aaa51a73224a021a64c434946808612600252120165f02008100b2c8100b2c812f02e6d02014808118b360100d2901006988086468094818c4c8d7a04c604034a4044a34058c939010009885802cd404010200b34810059a408004c2040026102011a1484802040102008100408020401020b02e79021702cd40400139010059a40988d926408c80402061020101a710200830b05cb404002610a00b34850172d01170166c021905978080813ff8d2532640e0059e808f404c8d310b0059a428020400261021a4ac409482802040d3204a414010200810582e6b0225021b54c614016690200b34810059a408020400a5cf4140166a022e0167a02aa02325306250132520e0165a02008820c3204410219011a5206002510262320554c6142d182e690201030810101a61024a02645202
private def p_x117 : Point := (72,⟨[37,47,4603,7933,8191,94207,524287],[1],19807131206141850691698475089,95,524288⟩)
private def t_x117 : Tree := unpackWide 102 0x6264c206a9c8882c111e8481607a0a1617079020041c41801679060009c408160d4142c0690216170d6045c2c0f40c2cb9183d811723028f60c1603d030b01a8085c04467c0a0582e7a0616230b9e8180167a06471c059f008161735030b02e6a060342cdc040010b022450702c173d05002cf2141617233f8300418340c2041603d0300408580b9e8180167a02461605d140c2d180ba28182e02d14045c0151a28182c05d140c5c02cf20c2e02cfc05b408d1899029286810c41404cc96234621206408c434008698c2802cd2042c0b9a408004c20417059ac082e0b358119004a20c3201290103205898c0928d92c408c6140b069020b82cd204010610206804c20404cbd1a18818020c2046768d0262630a1a06a992531052549021a620a0081000984080204c40468c98818020524c810d0e41c9648d62043989191af52810e8242c46173d0302e0b3d830040988c811a1cc48010710205c2cd2040b859a4082e059e408010710203404c2045c580f20555e8d4a0405bfe75060081c40802071024b240868087fce60c04640d38810100e2040528daa6407ffe770e62940c91a039ff3b07170b03c81311a0494c9842a4a50234c8c40c01061020081553294076b13903004082c079027a646816231035562340a518809e993081aa7502
private def p_x118 : Point := (72,⟨[37,47,7933,8191,94207,441887],[],1208930918051813569414721,81,441888⟩)
private def t_x118 : Tree := unpackWide 77 0xc434286a0e010510e008308302c1a408680851060245902161a168085a504519f8381a059e438090b9e818020c2c06a02084167a020a8167a0206816790a0b2e07a0a059742358300b1ac18020c2d181ac08085c467d0602c2e7a061a0167c061646179e8280b05d161408e486a28080d009c418580d40417059b418020c204020390502c1a6a06001308300428011441816168280204010216ed1854de040406a53903000993883010173d85170922cf81c64059a818020c010200b2e7b0a04a04c9cc1802042c0b20400b2e8b0e0250265060c010216034810004e40c01669021605cd20c5c58466b0216320b9e82802069cc18020c010602031030b01a8091978d0b3503059706a0a002510600251022e0b0da0432021a6306321a0130831186859a4185c048cd60c0b0b20c040a40c01060205302
private def p_x119 : Point := (68,⟨[37,23,47,262111,441887,524287,1015423,4194271],[],2658456674819891462140311469749792163,122,4194272⟩)
private def t_x119 : Tree := unpackWide 86 0x722f447a2d1614120351a2c581207b020203a5d161c2c2f8ba38282c07a0600811180b3d85003985004197a302c7b0200830b82c8cf40c0b05cf41400b3d050170b3d030581a408462e167a0602c3503004080167a0608c167c02165c07a0a058350500408020c2e059a8082cb811404bc2f852e8d0a2317c2d180c0465c8c1200830040802c4507230ec2cf604010200597769c02017167a060059745830040802cd20c00b3d010580f20400b3c852300b3d83004180404081002cf40c00b3d03004080222d12240b118f4040b069028e76088b4581052305cf60446004f80c0053c830b8586a02048350104908357a2c48122a1e81805919e818032010121d2e8912012227b0201235010121d2e8a062f04919f0197816467d0a0059e4085c059e8282e059ec1800b450300168a020b80b458105054bcf40405404f60c02444f20c0126a061603483011a0620a17160d20c0b06b060081008d03981024546a02
private def p_x120 : Point := (69,⟨[37,23,47,7933,131071,262111,441887,1048573],[],1298074898153922582942893502255067,111,1048574⟩)
private def t_x120 : Tree := unpackWide 103 0x11724a346833903d168a0602a7f5a05afe188b47050240f40c0583c810d02916891a0009c818b88cec29f408040c404340818828585cbcd40c5e16466b06235e1737030059a8181746167c02462c0d40c0102160525d18157c5eb0091fc5d1c1c230b9bc3802cd60417059b828004c204001388102e166a0602e167e021182e7b0e0059e8380b859e8080167b060170b450100168b020581e4280b07a06008101608a0208c2e7f02025e5c1f0580b0d41401061020081c8080b0d40c01039010462c6b0e068330700218808020401060021c8080b0d21c0106001308100b1a81800871020161e808585c350500b1a828020c001388100b1b0080587a060161f4080b07a0a02c1ec18580b9ec280204005a2808b8119f0182c07a060581140423160f40c5c8c2f3e83058b83d0302c5c22c082c0b9e80834148b4583002cf214162e0f424020610a058358102c0f60402061060581ec080b07b0a0081002cf214010600410204000a0808058d40c1706b06004308300b0f4042f02cf40c17460b3d8500b1b81802140102008100630600830040828d0467b02
private def p_x121 : Point := (70,⟨[37,23,47,7933,131071,262111,441887,524287],[],649038068049077755428931324396873,110,524288⟩)
private def t_x121 : Tree := unpackWide 77 0x3414112242f7504168c0aa602ac9745850581a81803103004180207102170287c02084167a06054167b0216bc0bbb4505000408ba098a3460702cd494ba2c380b0b9ec18080b9e4380167a060059e828010d3081003c830059a4180167a0201031810b0173d01016223d030d00a3c850080e40c2c03c83058233d03002cf40c0102160447a02020e86bb468706814224481a0a3a7c0a160647a061a040c40c018818580d20c1603d0100219028580d404040620206814d40c2c06906170a0d41401020b8507b02160894a34583052e08cf41400b3c850b0233d830541ac0858119e818340c40c09069020582e79062e2d181e8282c119f028160d2042305cf804162e1ac185e2c35830161a428080c20402c3d011119028f4043211013d830b04474f40c45180a6c0605035030101840804113581008b88cfa04022e3a3d8100151c71a0a767f02
private def p_x122 : Point := (69,⟨[37,23,47,4603,7933,131071,524221,1048573],[1],81129709970454113382087571629759,107,1048574⟩)
private def t_x122 : Tree := unpackWide 51 0x67fe0468247f9903cff421129805a2c180525d181400138850024f404004a2808002408300224c815518811bb4e64417051bc0918442da9ec08088b1e808110b1e42802cd2040146b020021c418016790602c1e8382e8e167e0216170d41402c6d020161f4080d0c60c004610600b1e408191a0649d048c80234c4140166a02001308101064698c38020c2cb88c6a0200535010d320098818040c20404458f404004388112805898808cb10681310300098408053b467b0222050d405b44b540f3fc0819ffa105801679020101c4080622d1204046819388100c45a24080047102008100048102
private def p_x123 : Point := (70,⟨[37,23,4603,7933,131071,262111,524287,770047],[1],332307811318043221439013723900155511,119,770048⟩)
private def t_x123 : Tree := unpackWide 86 0xdda0262652a084802826428173505a6c28044169a0a00a45a7808001408100168a06002d140402c174d8119490681aa82122aa5c2c408157fa106868c648133b508441202e8b020901e8085402d160c2e240fa04421245a30182c5c2f45870bc742cf40c0b0b9a81828b835030161a41802040b171b409d816467b062f02e7b060b8167a0605c0b450101a940bd92821a002d140c2c460ba2828020710e0011c4080b079060009020405822408020710a0021c4080b044810101a64e6245c120f80434c80139090040802040102008100408020464011a94e6240483d01251ada0264e81c0102008100408020401020481745013d00994ac64a0c2800b448100168902002d12042a0168a024a0432c469cc1812079027a044a6469cc18120790201617450300b0ba380816111e8082c2e23458102c2e468b0218817a34c9041c005a240825023472020009c4085c0a112055469880997a820a05811204010d0e2040203481021a09409941856d02055fe05bfe32946a1028001408100408002408100208102
private def p_x124 : Point := (71,⟨[37,23,47,4603,7933,131071,524221],[1],77371542058067596039653483,87,524222⟩)
private def t_x124 : Tree := unpackWide 123 0xc5840c9aa7226021ff0d626415ffc0825ffa18d8087ff08c808d3a110b01a808022790233b64804ffe04e83416074fa041606a020b0227a020b03a7a020b044d4041603c810004e204010200810004e204001388100a0ba28188c189145811180b224196c92e188b4601791ada4ac40a08980b1797458119aa091fe7a340810ffa1888240b9141c0102002d140c00b3e0300408b84835810a8583e011742162f3f010a8230a8a0a0481e81802040905d1a2818b82435010a858468a026235292409cc192990d3d02720a0241e40a4a53234f409cc08542c1e40a49e894099410749623528098c08120b91204043ff2588ca50204ffe8402230b1d97450102c0f2041702cf2042302c89020081020492343204e404f5881250d390117828928d3604f588087fc0529cc4802c79062aec230a7b06092e0d404946810cd5398b0a858690202c34810160f204f4c8d0218808340430810041840802cd2042d18886a0202f404fff5434831e0b5e171e819085cbc59ec1824171e828020c2c06b0200b1e81802c89e4082c0b9140c840945a281886f84a2d1c0474baf051b00aa929e80904245a2d185cf404422cb83d011c8b463d2e8a0249326205bfe04093fd060c058224082c171e4082c079020b02e44810004bbb050bd140466a8093fc6811cc285c145e7a02aa35e809902aff3b030046861020041c4080a04481004646984386814350100a0f40434c80462066234c808c8041d0a0f6140283d0100a1a4083a161e80868098994a720a0141120c02c8cba38180e859746012502024ff323474061906811c81802069c4083a141140c0283c830b05d7a33e030902e3d0300408020d30831992023462022e3a145a029232043472062e0507902
private def p_x125 : Point := (71,⟨[37,23,47,7933,131071,262111,441887],[],1237944232927914969146538679,91,441888⟩)
private def t_x125 : Tree := unpackWide 89 0x3129222d4cf8241a0218818058d41404061060013081054146b020d0a0790e0d48c59e82a38142e7b0e0b05b06014818020c0b06902001308500a40c0106016348105c166c0600d310500418020402e6c0217050d80401669021605c790a4209459e828240d5e7b0e04835810103a5cf6242c044f614160a9ac1802c79060b82d19f0098a302cda1c5cc8b0b60c01061020d032050040802042cb81a82816168282c1735030059a81802042e162c81059703e012300a44f6142e014f40c02e3d850008e20c0092280802cd40c00139010581a408004c2148c059ac28020c162e463d010b2e0b20c0b06a0200131030029b40802cd40c5c059b808121680824b435d9e828122a35010242c81190163d030521a2cf41c010602034c20c2c0b9a808008c20c34051a41858223501011486c73e8300844b6048c3429d9ac080021a0218418b8088cd40c84582e6a061502cd21415059b01808173701012a06a060d1216418b8485b02
private def p_x126 : Point := (71,⟨[37,23,47,4603,7933,131071,262111,524287],[1],20282485526140652983043431145511,105,524288⟩)
private def t_x126 : Tree := unpackWide 86 0x3262c2064d5419555021a4a64e624945c148cf404170511a28086b132aa0529cc285c0a467a027a0528d32c473060581e408c40d02720a7a4a011a720a0009c4080204001388102205228482e0a23450105c148cf4045c8c145e8a0600a765d160402822418580b9e418a8059ec1800271020b1104505005089060c9a82d160c0085cf40c17011b808028790612858b9e81848345e7c0a00810059a42802cd21c0166a0200b3503002cf40400b3d0100418004c2040010b1d089da70280284485046162e8a0a2a00b468500408001408317005a301802040b9485a2c18058b9f4080168d120cb40168c0200a099060b0175e9a0672060fe2c1e974f8100868ca5390519c324046d539050c40294e424641a4a04e42c2a161a808b4582e7c020d017a66a9cc382a059e80988680bd32013d0d013265020059e40988d00bd310102c1a4082c171e4086296a811cc08028790233b4043529d0082c0d20cbcb8b1d1b80a481194a1a049fe830e32c4021bb504245c8c14768a0200a1e4081a0230810127f996384086908045c05089020021c409e8c80813ff8d92830a2e05044813132029468e404340208102
private def p_x127 : Point := (72,⟨[37,23,47,4603,7933,131071,262111],[1],38685844825716931724500953,86,262112⟩)
private def t_x127 : Tree := unpackWide 102 0x5532043fe07681b7f9d4a822141e82802c790600b527a0a120d16c097829f4e9f4180520a014818581681802045c0b6048c16472e8b060059d4505090686b0600b34812f310168a0a0048cda0c018818580d40c1605cf8045c580f204001621a04ca5318b12810d32620e320b173581016173d010064991a63121a009931090482e69060103181019026212048358123090b9b808121734813d064098c08040c20412069020b05cd4041e8d02620a00810059a4080204f52808699398b0d161d0f40c020620600830b01a8085c16114041a3d3204e43402c3d030050f20434310264e42c2a160f40c02039810191a04e42c0903d810240f404349204ca539890120f40464008d3909004080204010200810040802040903c81310340a5390300408542c1e808542c1e80988112991a73060481e4082d182e7a02013d6234c9c83816079020b8587a0200928d31010040e2041702cf2041b564810ffa502760e1a31013272120901e40824079020101c40804071020059e40801679020141e408110a360100218408110a1e80800a00906814a310500218408110a1e8086a742c7a020161e408c86817a9472060442845010a488588a02
private def p_x128 : Point := (72,⟨[37,23,47,7933,8191,131071,441887],[],38685904872029603916963799,86,441888⟩)
private def t_x128 : Tree := unpackWide 64 0x94e8b0f41406851a818580790a5e2c64887a0623761a147a0a0422c7a0a0201c4180b0790a059d0b9e808163a1745010150a3d810baf01463d83210b2e0f40c05085c3e030542c3d830d0903d85004085807b022e2c94e87f0246f5a8d0a116141603c8502cc910f40c2d786488f40c17010f41403408e20454160f40c04a8233d83024173d03010bd33b3f8300418021401060b82c7a020081170b4a743d010ba53a0422c1816648845030b5e192222818461a14ed140c1701465e8c06420b05d140c04a811a2c281205d14140483d010d005a2828581497450500168a0e02c1e80800b4485016223d83050113d010240f2047200b4d050161122c18280451404090224082c0790a0581e818004408102c08a02002d12141603c810b460a4ba280804a9787f02
private def p_x129 : Point := (72,⟨[37,23,47,4603,8191,131071,190391],[],9671447306953114319788537,84,190392⟩)
private def t_x129 : Tree := unpackWide 53 0xa4c8587b1200b4679065a0f459f018240d204010610a0440a7c0604a307a0216112935810b110228485c14467b0201411214044168b0a00830014f40c465c5e3d831723161a41808859ec180287b022e0167a0a0b03501171608cf404088168b0e008302c466a0600b34850059a81801279020059e808020c17014f60c00f4142c0690a0b170da04162e0fa040d010e20c0b85889022e0167a0a0b462e35011700b3d0505af2e1b018040c204168c173d0302c1ac08050790a0b9aa9167d0602c5cd8041a948b3d030059a40858442f4503002c8906420622d160c1203d01044086c02
private def p_x130 : Point := (72,⟨[37,23,47,4603,7933,131071,196583],[],9671448906982043980346203,84,196584⟩)
private def t_x130 : Tree := unpackWide 53 0x8f3548587b0a173a1435831705884f6042e740a228585c141e81816079062a0b119f008ec5910bd1414175b05945a3c280882d141c058451a2c18058d6040143d010050f40c0106162e0d6040013903002cf40c010202c725d16040b222f3d0508c2dc973d07002a33d011502c3e050040804919f418580b9ec1805c7a0a0251a740600810059a4180167a020b9aad167b0602c5cd6040163c8500a3a5cf40c2d1af0b8048416853d830481a809185910ed140c1605dda2828290c8b450502201468c0e118167a06001308100418585d187a0200a35010004e204b40c45a2818b5ac622d1c04164408a06461644767c02
private def p_x131 : Point := (73,⟨[37,23,47,4603,7933,8191,131071],[1],1208937263096349972932793,81,131072⟩)
private def t_x131 : Tree := unpackWide 106 0x185299010e47c22028f4340106102465c287bad1a040503c8502ce85cf6040e82cf404050690a161d1735030059ac1802cd404002610605c2cd40c8c162e6c020281e4182c17467a064202cb9e81824bc2e7a0a0083004280204010204835810b1103d031702919a8182c173483090b86b060148084408c579f0397b10a08d16040a08cf4040503c830bb10a2f3e83004c8398700b8b3d07002288100b2e6b060081002cba2818002710202c3581016446c020008014746850d4140506902162207a0a462c441ec185d18287a060b2e3a1e818482e1e8180587902161107a060b1107d020048c8d020e40c5c740822c182c441140c5d78b1d23a2c0801a32340862121b25281317a7312171d021f01816221e8185a30447a060b8147a06058447b02171d021ec085c7408458302c4422818baf0b1d11804c408c92bd3903017a36a996324e40c646b1014a3883551a95e8132c4e604191a04620200430810646810e40436a81010ff99dbe506441a9408390705ce810f404235234288f0262026494720602f434cb11c8192817a1ac472022f826488591a0c2352342a3a3c08bc642c4501311a94087a820a11a91a148e9c0292940993d31410301aa9469992c482067a06a991b252906045f04c910b136041a9408c4e40cf4352816239811186851a80805e83555040c3495eed02aa8206c237cb1da064906044a646bd18c18010c204253a163d010642c3c81314a646d57a3a0106488588a02
private def p_x132 : Point := (73,⟨[37,47,4603,7933,8191,94207],[1],37779176684033460092847,76,94208⟩)
private def t_x132 : Tree := unpackWide 91 0x9408346236001308500b2d010059a808b80a8cd81c0166a020165a022e02cd40c00261020008041a620a0009c4382c0e9e8180ec59f41858232e7d0a0b036030040e2048a05c5a341802e2d140c0013881058173d0300218408f4059f808004c20c2d182e6a02002868119290b0d620432631a010308100428040c60c1606a0201031810580fa140b03e0102c0f404358a532026212008699310d010184082cb8358102cb86b0200234c41c0586a0202c348119002620600810161a4080b0d204011a3265120b0350102c1a808010d31050040802040102011a0c204020610202c52990d310900468c98c4802040102008100408ca51a04f4c41c0106102008100418408020c20401020294c834c40c0102008530602051060b059060081002290100218818020c2cb81a80802144186a57a04c94819e996204694c080124a742c6d020c858d404646810620a0342919ec09e991a0588c604192216ecf604323408a60554c8192346302
private def p_x133 : Point := (73,⟨[37,23,47,4603,8191,63463],[1],73787075030462447013,67,63464⟩)
private def t_x133 : Tree := unpackWide 67 0x1a6204c4444a055fe0234c664041060220100129011701579a808029640802cd40407459b008358c902550e008100408020402cb204010200b34810040802cd2040340bb3d8b00408108535830d02901004080204140b9a8092810ff81e7f9902561a004820402cb604640842060081068090c18020402cb2040218810b04c021e809931910504a02008c948580296c0802964182c8c98040102935408c9504802964180d218300241060165902010c40834c8121050044106160940c04a02320468820c0b124080414408020402cb204010204a2cd40409459a8080204016690200132030059a4180204004a4040102
private def p_x134 : Point := (74,⟨[37,23,47,3967,4603,16381],[1],9224129293007445447,64,16382⟩)
private def t_x134 : Tree := unpackWide 87 0x2480a5323115171786c0a0b0350502c466c061701679060b17079062d165d18de0494068e40c0163c830b2905c8a02010310302c0f40414461ac3808974080520a010510202030830b22a40f604034630600d20c46058f40464162d0105c2d79ac283464520a0585906160b8d4145c0b2d05010288102c2d813b1617326e023a16223503230bc14f40c84585c3d03171206a0a0b044de04160690600130830581a818680c40c2e119bc080510a0685206220b0d404190d1880834c809484858168280520a0203083170b03c832d2e2c463e0100418020c165c1a8185c2c360100698818340130832311014f60c004388302c0f4140013883005cf60c00b3c8300168a020029e4180ead2e7d0e0081011422cf814014a8f60c01469020052a45830028f2040442cf40c022845a30080234510a25011a51060c804c40c018408940468c4040d3204a40c008d4a610600c2040d32026202194a045302460b0d404008a4040b8b2d0118bd02646202
private def p_x135 : Point := (75,⟨[37,23,47,4603,7933],[1],1126056612579513,51,7934⟩)
private def t_x135 : Tree := unpackWide 137 0x64087fd281158bb0992502309d00043408520a0285d022e020d80c1606a06165c0d40c0b06a020028024f5a858d80c1d0b1a43805164280516818580d4042c06a060203083004083a163503170297c73f05058233e8300b173d030170b3d01058466b06162e46d4da04bc3a163d8101323418828048835050141a428b814c519f01834009c408b8283581170283d03171603d03171603d030580f204bc099220f8047a161a818588d1cda0c0298300418580d40482161a80864685206163a16c08649408c62c16741a8085e08b0d6040d012905004290519491ac5e990285c0a3481008184080114409280431030b8146902010d0c41cc49409ffc6810ff8ec25b5280c919408bc742c7902230587902626436abd1cc0802148083202308149010d013ff9cc289404310103a163c810c8d062023d6a2c3501188d01288331250218818643408c205564810d0e4146294086202314a64047102008821c1a108492808d62521a2e05968086a53204861c010202894046408d1081802041a940908380a248101449020088204020a20402104080414408ba3098049434c90c086809e948182c0d2044a34290500a404068a204041025f345c5c06230b7a5b063a05a535870282f0123820b813d830b8168cf20c425c166b0609034850582c810081841802cd41c0102074167d02020308300228830b02c83150b0b20c120b20c004a20c040a20c2c12809d85034d8041612c080b2503010c180820c029010b2ea68cb80c5e2c4c060e8980c042020b0590202481118b5e2e810086908181624810084202
private def p_x136 : Point := (75,⟨[37,23,47,3967,4603,8191],[1],4612346196143335917,63,8192⟩)
private def t_x136 : Tree := unpackWide 117 0x1b409ffdea50231973d026524a4144ac408a41cf4652d519038699250c4044a1a188392868c8c60c0106164a463a31ec089435e8c60c0496a8d7a398505889188a020b01e40869880c91cc182c0448100d1880805102024a14818041480895e8131310500d188080e14a043fec46406010c8c404940834620e460b0d61c160b9ac082c170082c0d4142c0b9a80802045e042e6a0611bd0b1e818bcd2f0b1f408bc085c7a02190b16808945c5974085b1231735851d85c6a0e0b82cd414010a2045c161a8182c164180510217858d60c058b8f42c168cb86b0602c350302e2c69022f46161e808058d204465c163d01178b858f40c0b2e1a40b28123faf41163e835f6a8c588b6a38582c0790a044587a06014227a060029e80908597149f408ec88584503232f3b02a2828088b1141c00138810010d20818020c2c11c8a340800869040c00a228f02420b2e116145c48233e030580f4042a0b08b060009020476442c3d0504458e8f6048cbc053c850b918b5e3e83004082c5c1e4197a1059735030541669060b890d40c05869060203083006206008300408bc88164505074581a8b06118b291f00919785763d45830b918b0f60c00b3c810e8b2e24a2c280a8c1e8097828114505118053d0502c443d0300408a8581e818b8903503004088c1578c51e04190b2d830042905002290300d1881859d036010021880800202c690252f42d18da04008a2047abc5c59b008c43409481805902
private def p_x137 : Point := (68,⟨[23,47,1151,16381,131071,1048573,100646911,601131007],[],43556143011403110924280268967659168701057,136,601131008⟩)
private def t_x137 : Tree := unpackWide 36 0x1145474291834213b0a3e030170b3e812915028f80c2c05cf4148c0b8b3d0100098418004c204150b1ac282c0d20c00a6b020b01e41805c29f0085a251cb9181c08c2cb9361c440588a02760597d32e9b060b01120c0092240805844830008e2040a97893d830091ac08b825187a0216b582a126c3815178945850b0173f810090f6045c125e468a061605c7b060011c4182e029e8081505af4503234a093b3e010b40a84f40c8c2a0a6c02
private def p_x138 : Point := (69,⟨[37,23,47,1151,7933,16381,131071,1048573,100646911],[],21267647990166064618932007324746578671,125,100646912⟩)
private def t_x138 : Tree := unpackWide 117 0x5ffe5d7806cfe2c18dffba7c9854091e85802cd20c2c172d0100408c81644d60c2c0690a0b059062e2c1680859708cd60409231ac0812bc8cd80c02cb2045a238b3d09178322cf814160b4041606a06008300b2c81012312e8a0e00810058f804230b0d3d8117090c9b00978a824d40c160b20c040a204042ff448414bd182c7654bc2cf814163b173d830540b3d8100428812976840b3d830580f20c1214a33d03004085a121142423170b534d8302b1c168a062e04a336010eca848f60c0486a022e5e25187a0202434810b4210b4d090eca8248b0a0241e808090b9ec08b9789231140c0483c810120f20404822418645c2c7b06460a859e8282c0b9e8085a30ac75e7c06058350500408020c2042d108b3d03232f2a166d02000a35a09226a0e0905cd21434242d811709462d810ba1091a81809462e7a0602e167d021742029ec18165435030092c830042903004080e85974507052d11233d85028a83d830442422808a484145d160c5c120890a2e2c07a065e2c17467a060b02e7b0600810b8243e810b4462cba28182d1646270088a1d0b2e9a02160a45d121c445b90eaf3d85088b420f60c02422428111232450117024648b02052d08a347030a50814ba3018b824112145c580f40c8c5bb05cfe0416034f40c0013c830004e20417142f2e8a0605c50bcba6c082ee8531cba68088c5074bd18140a0b9a4280a845cd40c0542cf40c5c090f40c010202ad0b9e8081405d120c05422f174d012e8b48c73d830210a3c8308a42148a02
private def p_x139 : Point := (70,⟨[37,23,47,1151,7933,16381,131071,524287,1572607],[],166153554375959668251839201165621413,118,1572608⟩)
private def t_x139 : Tree := unpackWide 136 0x23174c552e9c0e010bf82fac5a34280547a0a05834830a8762cf60c02c5cf404010610a00b1e409182cb9740802cd4040060fe04efe042fe04ba747802e2d14040048ffae9b5169b1e0bc167a1209170450305c2c3d030100e2045d082c6a02150b0d4040b824f40c0b8b1b4086b178b469c120162e7a028e6b465c2d1a0c016174c8553210b0ba2c18bc02d1a0c0b08cba300a991978b5f47810230b2281817a30b27008580d21402c69020b05c7a02009dfc02a7f2e2efa70781709467d0600810760a468b0e2f058b9e8094c462a169c0e178462d1614a518a82cf60c222c233d03004088c540b450505c248cf8040b02e89060059e808b9780b46830160ba2c0a991858bd1804118a8b3d052302cb9a8080b0d20c058b20423a991168c1200b465d140c00b3d810170b3d8100b1a4180414408179d8b278280165d141c1603c810040800b44830040e2045c0588b0216034870059a818004c204058b9a8082c2e467a02017164505046165e8a060160ba681800b450300168a0205e2e2c9a0200297a6448591c2f4d140c0edb45c74d8300b3d174d0500168b02002d140c005a2c083b05467a060462a2d14148c05973d012f47170b3f8102e233e810d6770a5eaa022e5311df45810762f1c5a30180c869c80805c599460300d0e41401a6306161197368300b8b3d811708c3e810118b2e8a0a0009c808004c9c81802040023881048173d830004e2048c48173d030580f2041205cf40c010608cbc59e82809119140c02c3c83002cf604058b8f40c02c6d0207717169b0a05f35169a0e0b042bd14151c2cbc8cfc040b2f213e810080810601a1c828068c9cc18582e467d0600b1745811708cbcfc045e0168b020a0465d160c010200123ff72e2d360c1638768cba2c181a009c4081674b87a02
private def p_x140 : Point := (70,⟨[37,23,47,6143,7933,16381,131071,524287,1178623],[],664614076232933476182253286297163301,120,1178624⟩)
private def t_x140 : Tree := unpackWide 109 0x745f7c0c74d930178b468a060b035030040802d197450300168a020142e8d1614062046a081801a73020058d4583008cba2c080a0247f2f1daa34e0f0008e20400b3c810017ffd32e15da74480167a060011020401d031d362c0055e8a0a0029e81918585cd404002af4d810044ed382411c248c02008100588a281802f0a9a062e00b448300408580bb545830016a5360c0015341c2c0b91a2c2802c7a0a00b34810058f2040165cf40c05e2cf60c00b3d010040800141030b0233d81003483061602e7a060b01745810d018818580d20c1603d010068ca08080167b0200b8b45011700b3d050b2a0a4f414018c18580d2040113d81058193d03168b06d020369d169b0e046165d14048c062bd34240190d49091c817168a061680b8e9a061da102d1a04a205c2d341c091d91a3008120d4045102e16aa0200b9140434c818818580d20c16540f4041608cf6041602a8b060069c81800271060b80b4501191611cba3c0807a157a682800271020005040400b2e8a0a16017448517005a242805c59e418008c20c120b2042e0462d3604017168b06005a345030340e4042c02e8906ba2c39465d1a04028b8f604088b233d83005173d810222c3d01022476a2d341c8c05173d03058193d0100514974d830002810a1601746010b00ba2c08880a2345813b088b463d0100a2e6a8d340c4405235e8b02
private def p_x141 : Point := (71,⟨[37,23,47,1151,6143,7933,16381,131071,524287],[],649037734495344508876692150524837,110,524288⟩)
private def t_x141 : Tree := unpackWide 97 0x8e14118ba68585f033ff5fe5ebb4d1100048c08042fe5cfc0c0b2d3a6b062205b060505906028350117aea486a304806813105015026b060091e818280d604004398102d283e851d02a6c0600934830457848f6042c069a8282c0d36030042800471020a0b8d60416068f8040b2d233d050168c6e02460b0d6040b25233d830161ac088d445bd1a7d021a8d145b1116240c868e6240246a0a190d021c40828345a0212950da140102012350100118828021c02c3c81002184082817008004720216210d1f018010ca541830091722818280b9f408024a647206461672947c02012e94a67e0602c84d40c5c109ac182c15348302c153d0106a339163f0100b1a4094cda5dc8b460503d1654f614034a60409449b008020c2040167fbb027ff47545a2c0800a2fc5da353168a1204616450b00345a280802cd40402c2e8b0e0009c808020400138812f02cf4ba2c482c0c9e808040710200d20402068e2040163c8102d4a32e6b060445a335050059a818580d2040146a06008105e55e5d1d0a34281716467a0602e167a0a0059f0080587a0600b35010525c58f40c0e8b2e3d830050f40c010205a32e5e7a020049d8547772e8b02
private def p_x142 : Point := (68,⟨[37,1151,7933,8191,49141,131071,1048573,141688831],[],680564735953197482910135482328079302961,130,141688832⟩)
private def t_x142 : Tree := unpackWide 47 0x2e0b08a0e310c8b9f03806859e848885835030121ac180597348105c5af0f40c02c3d030100e20c00834e20c0597973e0105c2d788a0608e2c5d160c8c0b08a0a0b0327b020b05e5d180c017168a02170b07906058467a0a048b87a020241e4181716467b0200b348500118408190d167a02008300088102310c889f03806829e848680232010020e20c2c170f40402c224185817114040b810f60400a690a002308305c0518f60c0013881006853d0100418004408123167a08c060b04519e42816341e8180b1a114040b2511468a02
private def p_x143 : Point := (67,⟨[37,23,47,1151,7933,8191,1572511,4194271,16777183],[],85070594272657111027004339678007283351,127,16777184⟩)
private def t_x143 : Tree := unpackWide 84 0x5d0085fc0b3fda8b4f0f079368b4d050d6c40c1fc9518040c4083fd28b4605000a322c5802040462cf42402c690200810059a41802cd2042c0a9ac0810859e80802048c008fc0401020035040400ca2419d80ba345830b80b3c8305c05a280a88178a951a6c780167a0e1a165e35011117804f6042f0168a020d010614010a01634830581a418160d2040a013204010602c1e40824119f4181a0c60c01060d02071020901141c2305cf6141702cf204001388308af3205a28081a0730a0081c408020c021a081022e023458300806a08181602e9a020905e5d1414016690a0b82cd40c2216463d8108d782cf4045e0b8f60c0163c8302e0b22808240d2042a058f40c010a404021168a160a01e41814035140400e4040093d010034e20c02c3c816b021168e020245d19e828004c40c2c2e326a024602cb9e8182c07a0a0d03103004184180b0790223160dc042c2a5e8dda2c38048d40c018418580d2041611973e01058546e02
private def p_x144 : Point := (69,⟨[37,23,47,1151,7933,8191,131071,524287,1572511],[],83076776978359995465540545295924439,117,1572512⟩)
private def t_x144 : Tree := unpackWide 123 0x41fe8c580a2fe055febcba7c28241299ee9b2a0482e45032500139050054f40c010600812f3a054f40c2e141a8181607a061601e4185c25187b020008245eecf6142d78423d8503418c18160d20c17160f20c001388108c2a6d060b824d80c0583d810121a8081207a064704482e7b025e12069f0185c481e828a82d127d0ea6bc15627e120d02144180b0d2048e8c1294fa1c048cb86b0a004308305c586d0202c35030040888581ec18145c35830021840876bc0b47010049a828020c2040d020e20c8c345af1ac185c04350302c1a418580d40c0102009327a06002d120c8c44583d030b46221a8182e0a358302c1a818580d204120ba0c010a0205102004308100aaf3d850049a428e8d024d60c1a040e4040093d01004993d030024ca28088c583505118b1c9b419181535050049a4285c58350105c093d010049a4182e049e8082e2434830742a6a06179d1536810240f40c0903c831516168f40c1206b0601735830041804341c40812069ec18120790a17160790216150d404d20045d342c0b0bcba28382e241ec09c9782e2d1a045dd8908d7a28282d182e7a020b02e79068f7c5a30b9f408bd0802458505c02a2828542c36010160f20c0173d85002cf41444058f4040585c89060162e7a020059e4180462d1404142a1a808054fe3b81d65d3614005a2818596a30b9ec082817467a025f4600af4601110b03c81110911d7a2c1814541e818020c2ca80f6042d0340a2c1800241030501a4081607902
private def p_x145 : Point := (69,⟨[37,23,47,1151,7933,8191,49141,131071,1048573],[],5192296911288699100254814413682711,113,1048574⟩)
private def t_x145 : Tree := unpackWide 96 0x42fe77173a04efec5365c0b467a228780b5a350305e2d09a81800944080b0d2040b8b0f40c05ad0f40c00838810161a8080b0d20c05952d030040817161e81805a13503004081716327b020051e4586802308300af2e8cb81402cb41402cb40c008a20c02cb60446165cb60405972d030b235e5cbc0c008a2043402184185912f16c180234520a02c5a0202c5a0206428d6040c82cf404d6769414ca3c0819088b4509004380094408008c20400238810028f214008388100d0522c080d02d140c058d18af4e81019088b4d810b8b7a2f3f070b01a83808144080b0d40402c3d01006206192f1a3701110c86c060503483014343d8100075a36d0097460706864630a0a2e325a0a02c696408742c34d40401060043471022f1662467c0a16ecb978d804140690a050c8d40c00468e20c1180973e0500b0f21402d18f4040165cf40c02a2cf4040b82cf20c05c2cf60c02c3d030049a808145c647a02460a4b9ec285d185b06058590602cb8d4042e02cf20c170168a023b2f0c9e8182e1635850162d811d76162f810069022302dd9e8181616408530b23ad160c0bc29ac08ec5e147a02
private def p_x146 : Point := (69,⟨[37,23,47,1151,49141,131071,1015423,1048447],[],81129714074933599328537303889889,107,1048448⟩)
private def t_x146 : Tree := unpackWide 108 0x23011797450900a292e891206802710a02c6a3350102e621289020029e408028d4044405233e01002c890e0902e8d1a2c0906a0246120d8054e2829168b1602c8c7a02010327206161707a0e0220b46010161a818010c204162e1b8082c05d121c058b9a41816521f81802044a1a0e6240583c830345b52322c1801462e7b0a0059ec18080710202e167a062e0587c0601030810160f21c02e2cf20c2c06a020b8091df478302e0b228180024087002cf20400b3c810b00f40446165e3e81001184288c0888d40c2e051a4185a32e0d40c745c586a06111623350123992e163e010020e20c02c2240979516ec5b021712119ec280b8d80c02c6a0203431830161a4180027102171207a061a034831902063060d03103172306c02108167a0e02518d80434004e2048c2c2f3d830581b40812089f008041a3083024446c024559128b47830540b3d010ba31245a2c2968188b4587005c5a2c480204010200e8b45070058f20402094e40400b3c830063060081050173d030061020903481032812e8c120009c408120d6040906a0200b8b45030500f40c0106102165918974507058446a06002310109a25168b0a0059e4180bc59f4081d0b8b45090052f3e0100118808028d20474110b3e01058173d01512302552e8d02
private def p_x147 : Point := (70,⟨[37,23,47,1151,7933,8191,49141,131071,524287],[],2596150931531536845956643824041309,112,524288⟩)
private def t_x147 : Tree := unpackWide 110 0x11c28d0a68d362c02e74085fd8a6c788c4a247b0a22008d40c0a231a808160d1140c12868139030058f20c00b3d0300b173c811189424ba2828020c20c12868139030008e20c2c05cf404170c82d340c058688a060b0b87906058447b0600830502e3e010c80d390502c1a41802cd20c05c59b008280d20c0a2e323d010c80d20838f4b8947c06058647a020049e428023234720a2e0127a064614171e8182c2e1e4180167a02161776bcda0c02d19b41802040b8644a2808baf5f7b4d091a0404204f40cec8c046f0200c20400239010004822a8b0247f4e0700051a3008050351804001174d0d0008e2042c044f21412054f6140c424f6142c06b02032167a0a325c0135010c81a0282062e16768c7b060b17231e808680c40c1606906171607a020b035030481a80800271060029e81801a72062e035810505e2e8c062e00b45816b001be5d360c14b8233d010500f204462c532e8b1200b8b4587004080204005a282802e7a060059e4180342d14041603c830b01a6a020d45e2d1434002610204416bd181c010200830581a8185c0d40c010600810050f60400b3d010220b5e8b0e00830b0426b022e028d8040143d010050f20c002390105223128e0600a350102c886a06014348300a1b0085e688e2d160c0b05cf404005
private def p_x148 : Point := (71,⟨[37,23,47,1151,7933,8191,49141,131071],[],4951774374591658473234399907,93,131072⟩)
private def t_x148 : Tree := unpackWide 135 0x29420b22be8d1a0082e7a062a02119f40800222242f3e070440b3d010440b3c810040e20c0285cf404222417a2838b8118b4505452e17c5a2c18b4238b45070241a80802e2d141c010600c40c01060059e408b824368100168a0a0101a71020059e81803183004180204420ec5a2c181207b02462c0bd345030b8b06a0211812f9746051343b168b0a0081002cf404e414c5a28185b90a65d180c09069060081014685e8d062a29358b4607002cf40c02c5cf414011a184081d059e818020402068e40c00f404bc48446b027644482f450500148c28d23bb45035d0b3c97228196c515458123fa2c284601beed1a2c018409182d2e2d16341424973f0905846963a3018b8588cd6042cb81ac082c0d2042e059a80801a75060009d018020c2c03d81004a33e830068e80c0106010647302020467c060069c818580b9e8182c05d140416064f40c018818020c00838815f2e108b768d0600b348502c1a8082e059e8080907a0a00c404018418080c20c165c0f405442291168e0a01064c2042d082eecf80444161a80824a8327b022e7448f2ed1614051a495e8a0e1605c790a2a0167a0a02e027906017014581048173d03006102160e8b9e82808859e828004c2040145cf20c0184082c173501002c89065b14188b468100217228180622d120c5a0c45a2c182406af45870240f6040906a0204835012f051a233d055d460ad65cf60c426a5e24f4240288323222f2e8108c8858fa1c048b20c160b40c2e0b60c0106010308102a146c0602030812d0285cf80c01020a82cd80409111a8088c04bcb9e8182e059e4191c5175f167c02
private def p_x149 : Point := (71,⟨[23,47,7933,8191,49141,170347],[],151116427158172109212877,78,170348⟩)
private def t_x149 : Tree := unpackWide 71 0x168d0a1ac58121936030b02d01171206a12008318301018408b8088cd41424191a6c0a090920444482d810582e6a06161897358309434098c280b2581050b8b404010698848020454009a808004c20c0026206001310100098418580d35012316342d030582c830482c830902d810b21088f82446121ac080907a0e162e079062e2c8c527e020b8087b020041cc0918241e8285d180929e829082c1a7d061500a7a061201e4082cb8327b0602c1a7b0a0009c8080027306008300620616034830580f4042e02233d03210622cf40c2a014f41c54048f204090b40c2c2e2d010b15461ac08b8241e82801069c838580d40454004f20400138830b00d3d812316bc346b060b170d20415022e030122c830b804b214542c2d010582c83170b0b60415021ac18090d20c5d78246c02
private def p_x150 : Point := (70,⟨[37,23,47,1151,24571,63463,131071,262111],[],633827612520460068913353163927,100,262112⟩)
private def t_x150 : Tree := unpackWide 64 0xe859712a2c58220b467c0602c2e7b0211059d994785005c5a282968238b45050481a80854059f4080b0b9e828008c20c2c069028e0b3b2e7f0200b8b450545049168d060029e818030810160d3d035fee160d3f81490104a3524247602e2d3415145c77be2d3a141203d03004088402d1a0c005a2c18594823450300a173d03001689060051140c02e944a28082e16234505016223d030101939013b0b1d2f2e8b060059e408bc05c5a682a88b855169e0a0015140c01a64e4042a160f804170b0ca2c1a98594835180c0106059707a020093fc0c8149835d00b8b4d0315422385a2c08ec05c0a681ae97817029e020882cc9ec1831009cc18016790609034830b01a408220b19450300a06a281805a9974583002cf21400d39050101842802041603d0101d173f01006202
private def p_x151 : Point := (71,⟨[37,23,47,1151,8191,24571,63463,131071],[],19807188458916598023239298487,95,131072⟩)
private def t_x151 : Tree := unpackWide 79 0x2091a5762d25162402034e21c1d02cf40c2403d01002cf20c92614a04ea140102774cca6409f41829703581014173d030a40b3e010004a42c6a31ec1858e82e45050220b22828597888458500b0ba2c08170b2f450100a08906016234501170e82c8a060b1108d140c0142e8b0600a112045d480518c5341c1674174a8a0a044166514142c5e44328b0a04a01418501d05a2c0800b44830480f20c2c03d0100d4a02830a016745d14040162e890612840b9f00801035040c000a081868005020c24a80f4045c3a0b4a8a060b11065140c0141a8b0603201420315005a24182407a020b3a0b92a682816742e4a9b0616088329a0a00a06a682802d1cba6c1800b44850168c5a8b0e052442a34483008853d010d00238870b80b3d010b8163c8300340a0428118b85458105e46442a30085c059120402e22c1800440830004c8d49010026439010232f814e03390298b4d030480ba24191802d140c5c580ea28081d8506a6818179700a6c1805c16990612840baf4581230b5217a6c53a0416742e254d03230b522e024ff629c02
private def p_x152 : Point := (71,⟨[37,47,1151,7933,8191,24571,94207,131071],[],10141332639821117372158711671653,104,131072⟩)
private def t_x152 : Tree := unpackWide 106 0x2f7ad698b22c29045d29d167b0e1485911f8380a0790a0141ec08580d20c2406906008100a0890e00a116040082080859701e418a8581f018020408814fa0c0143e01235201113d892f2e7402a2c585c141140c0b0224085c141140c0b0224182c04483290b2e0f80c0013881235e2c887a8e02231644116142c5c743d030041816221ec085c141160c8c2c88230082c881160c2c03c830041805079020b220790e059107a0a160887a060079020083091703e01230b220f40c2e050f6140143c8102c443d810b173a0f4042e74053d0502c883c830b8143d850010e2040b110f4042c5ce83d032305911ac185c0a36030051a4097973a011f40919a8342918142e3a01230281622114145c028890a0b0b8e9140c240228180204160888a06120114042c0888a06005118048c2c44228185a3044450305c0a22818161111804163a08a282816221140c2d1822228182e051140c0b0888b022e0e815140c2e1d02a3c08173abc59121c02c8a33c850a42c8a33d030b0e82e8b0a230882d16142c5c08a06422c5c11a04014228091af0882d160c2e0508a022e2902a34503058742e8a065e161d17468102e7578b228191a085915ea69d06172902a3769d06058e85d7a74180142e990a17005a6818a85811a6c1824045010b88c0b4d03210b0b8bd340c2a02c8a060481140c002204097a68b9d762c9b02
private def p_x153 : Point := (72,⟨[37,23,47,1151,8191,24571,63463],[],151118008246802099802697,78,63464⟩)
private def t_x153 : Tree := unpackWide 95 0x1dbda62c3d0b0025c64f42c00139010059a838580790200b368300690216035030040858171946070c800a0848b8b11d1f7458105c05a28180b0b9e80800b45030004e204170168a06121707b0219001410705c05a28180b07a060201c40804a2d140c00138830100e20c2cb81a8082e02d140c242e193d810b006a2828001410301785a300846005140c170168b0602c1ec0802c69e42802c69e81858069f8180167a022e02cc9ec0805869e418b816327b02058d1935050161a6b0a0462cd6140290100128810118b3d0900620200b34810040802c7a0a008100408b802ecc9ec182c069e81858069e8180c409c8180bc49e81802cd20400117b12e36850462c6a0e2e0b0d424160b9b0080167906765c059f0082c168082c0d204118b1b018580b9e8285c059e8082c069e408b8161e8282c0d40c01061020b01e818020710276469458d60c5d18043d07059706a0a02c34850021840802042c2e1a8180b0d40c01020b2e07a0a059707b0605c587a060041c41858079022e168c5e7c020b2e079062e168c1ec08ba3d316aa7c02
private def p_x154 : Point := (72,⟨[37,23,47,1151,7933,8191,49141],[],37779328566896250682717,76,49142⟩)
private def t_x154 : Tree := unpackWide 84 0x2eb1531cb8085fcfe2c12109a828585e5cd61408c59b0180597370117160b8040bc49a818118b35050b02c8100b2e6a060208204001002a29d5e2c3d070842971a8282a1635050d00864e4048c121a8185c023503150166a020542c7a0a460487a0a1700919ec085d18047a061201e81801a720600830080e2040a858fe04724518b0f614210b228e8b12230907a0e0059e41800271020059e4081607906008101211a2838b9780b450317165e53468b061716463601002532e8b02118085d140c5402d1a28382407a022d0762d1a1400139032f0173d030581a4180b089e409c8059d4501231206a025e0908d14144602492e8a0a059028d16140053c810040ae858625d1a0c2a161b0088dd84a4af46810540a5e8b060247a8d160c2c05cf20c2c11973d0300b8b3d030058f20c02c690210852e360117390a8c228282c845c7b065e762a2c7b062304979ec18016790a0009c4080167c020b21171140cec151622818bc1223450305c02468b06120a65d160c1182cf60c0222cf6040d0a1a41919c8d0abc7b02
private def p_x155 : Point := (73,⟨[37,23,47,1151,6143,7933,16381],[],9444832165188672002981,74,16382⟩)
private def t_x155 : Tree := unpackWide 96 0xd6fc7161ec480b15350302e16690a0b8b164185c2c59020b8b46350302e2cb804d4462c8b5a305814461e80800222bc2cecf8141d170b3d0500a0f414001388100418580d404088b0f60c0166a062e02cd8040b858f204220b11a2828b94dd918b45034516768d7cba2c18842e2cd20c150b466a06024350300418068c60c0046206005227c02028bc8d140c148b53468b0e017167a0200830b2f05cfa0401469060b03483170b06b0276742c5cbd140c46445af798e8c06059d8b914140145cf20c01022a058cbb450701da9168b0e002af4585002cf60400b3d81230165c8a0e1747059fc082c351a7b0600d31031d8226e021a2c179e8080167b0646a6ec167d06016114140b8128a0600b1745010020e20c02cb8f6042a058f4042a059a8083aec58d61c014b60c058b2045c168c6b0e06808c20c02c690605e14da045c0b1a8281181358300098418020c2c0b40416bcb989b0188c2cb968082c164182c1641808144085846447c0e172f0b35810058f4142c5c0f20406808e2048c0b2e3d030b8163d0300b0d3d0300b853d0104518b1a428052e59061605cd40c5c059a818040c20c010246115e2c7b02
private def p_x156 : Point := (74,⟨[37,23,47,1151,6143,7933,8191],[],4722704368784592660791,73,8192⟩)
private def t_x156 : Tree := unpackWide 116 0x620b8b4a7a16000d31b640a30f63402c6a1200b2e7a06008308100818408080c214ec5e166b06170350300428830161a4080a0d4042c881a8180a1735010014012760608b8f41c174a746a0a220087a0e164408d1e1c164408a0a0141e808050790246bc02d140c8459705e8f0a0901e81802048ca8583e0111805a28280a05d1804b48c05a300804069c42978282e79060041a710e0043081170146b020059e818080710602c36810b1108cf60402034e20c2dd9108cf4040b9d5e6c0602c88d20c5c028f40c1605cf40c8c02cf20c1605cf814008610202030810034297bd6a8cd40c2c5ed519ac18173a2cd214762e7459a818b978147a0a0b1707a0a0161e428585c1ec08020402c3c830b82c3e010591844f60c8c2c5c3f012f8e173a2cf604320528620606a5321c8185b523521ec091c0cd171140c14ee4c1463d030b1dc1463d0353595ed4b8f60c11a9163c833b53b28d48b22c0835a88cd614012eec6b0a0357a33505110163d050282e3d05004188cb82d79e828b8588cd40c16232e6a020b8b17a346030052e3d010058f2040a03d030040e20408cb9bc180b8b34830058f4140023883004085c059f4081916bc7b0616d45e8c7b0600130850059a418050790a0041c4082c07902161d0b9e8080264c4c40c009d8eecf60432d4346c0606808d60c00b14a3903050646a061608cd40c02e6a060d004c20c2c8d485cf4044a322dd8f80c19238d3d8301ac46302
private def p_x157 : Point := (69,⟨[37,1151,8191,8647,49141,126943,131071,524287],[],332308159939175371049638703670561793,119,524288⟩)
private def t_x157 : Tree := unpackWide 108 0x5a921762e4583171d095e228282c8c74a8c458506abc68b22c3848222345050021939030058f2057dcb5828ba3419c802d160c2a8cbc168a0a04972f767d0600b2e790a0161e40805c29140c02e151a340824b91845030ec58baf3e030034e6140013885002cf20c0282241802c5d140c2c02e89060170b4581001689020009c41800b448103a5c168a0e00a15450105e14888c020222cb5181402c3c830100e20400a2a8b06161786514242c03c871788c2cfc041605cf4041602e8a024602e7d06170167a060b80b46015f02f4c0a3c3834009c4180024081298171d1a342802071020009c43846059e408016790208c0b4481002cf40416118f60405c16890a1502c44830540b468d060118b45031708efc7028c0a8e05e5d1c1c2e02cf4047608c5a3028118baa5d18040bf5a1da2d360c02e25ea34d050b0b8228280167a0202c2e450302d3a2c8f02005974501005c5a28185e05c5a700808cb9e818016790600b8b4501175a1185a2c08055e5c4503023165e8a0642722e0b4603017162303802c89f0280107102004102042c0b8f804f401322082918b02f450517162f233d030585c6a0601634830021841802041603c810b8163c8305c0b22c082c449519140c1d855e5c8a060bc8c59140cb4e48cb85a2818245429450500908a060161140c545a30a68e020123a45033b02c448b062a2c045032f4602e8b0a0b80b448100028106292e0169a02
private def p_x158 : Point := (67,⟨[3967,8647,49141,131071,340693,524287,1048447],[],10633841107127092327934022493803364271,124,1048448⟩)
private def t_x158 : Tree := unpackWide 134 0x16452a31e8481d1a2c7b161201e4284975ed54c7c0e3b0b22467a0e11a92e2c7b060b85a31e8280b1735011105918f20c1185973e850010e20400b3c830160f40423292e2c8b061182d7914140596973d011d0b85af22818004408900028102002d1214004a24080094481002cf204005a24180094481178145cf40c23178b3d0323058b8f81402c6a0a008100098408058b9e8280204001388102e7579ac28011a64c2140591466a02350591467a0200468c20c02c88f2040b9d1ac28011a3085016446a02016447a0200468c20c02c88f2045cbc053d03230b03d070585ceaf3d870110b3c8300b0f4040222c890a1a0587b023a05971160c0203881002973d050290b3d050058f4042c088f40400b3d032300b3e01058b9d5e3d0503a163d050b8b03c810b0443d810358e2d7a28282e015a450100885a281801445030041802071060162a79021711a9358302c1a4180b173a7a02160887a060081c40801071060009c418b8bc0a7a020087092e03d010050f2042c110f60454010f60c020388300418b88ddc10a7d021182971e838b88c167a0e048e979f4082a16747b062f12111ec0908b5a2e1e81809079020b82c7a0a0a8b3a1ec08a82c1e418090e9e818b8290a7c0600b2e790205c2c7a06425a2e2c7c025e02992e7a0a1746011e838165ce87a0e125c07d02170147a02016447a0a170147a0206804720205970790a210b2e1f01802042d68ba30fc040b2e0f20c2c2e8ca4f604465e1a2cf60cb45c8c08f80c058b8f20c1502cf614092e0f4040483d030058f40402992e3d0308c3458f60c842e043d8300b0f20c15058f40c0903d030014f40c00e40c2c03c8305808a02
private def p_x159 : Point := (71,⟨[37,1151,3967,8191,8647,49141,131071],[],19807303640096373610863730591,95,131072⟩)
private def t_x159 : Tree := unpackWide 95 0x1886994a390503404c984380911348701a2c6b121203485093a06b0e17118b3503230b171ac180b2e350502e1669020163483008184080214428021a510605175e35810021a61022322170180214418141734830059a81802045c029a81868c831070059a4288c2cb8d40c17462cb6045c059ac080a2e350308c2c6b02010d14418162234810b0886a0600c204010e120350100a1a40858443581150086b06010308300418b8a414d804114a8c29a818052e3503170166a060b03483048a86a060243583006206008300409d8452a30a7b0a01a2c7b0e1208879021601e438094b9ec1800271060068b448100408014790a00b9ec180027106002d12040106161707b022a0087a060101c41812079060009c4088c0a5c7a062e46059e8182c5c1e41824541e8280907b060072060083004080487a061601e8097b52a0274d40c46a44bb113d0500042c8a5461e82968591461f418b80b1e829d8b2a3a1f008a8b01e41809079025e05325c7a0623068b1ec1908b8087b0602c1e4182a161ec18125c1e808b8840549e8085cd7246bc7b02
private def p_x160 : Point := (73,⟨[37,1151,3967,6143,8191,17293],[],37779843471466910586977,76,17294⟩)
private def t_x160 : Tree := unpackWide 118 0x118a531070058a518c29a8357a31ec2802cd2148c14b83d030b948b463d81171d059a8080b8b1e428742e2c7a06460a5c1141c178b85a28480f518b45072da64716451a302855d978b116042aec5e0b4d85025185c4d012309765e2a8a022e4631167d02118c4b85450300c8b3d011785c2cfc0c02c3c870059a828020401020161e418001408300b85a300802c5d140408c2cf60c2c8cec44f6140588cf41400b3c8505cbc2cfa04231d85a3408580d2141606a0602c1e8082cb81e8082c4636812f028468a0a1705919e819c82c8c7b060901e8088c16765d140c5c2d788cf4040e8b8b828a0a0222d79141400b228a0a165e1191450100418080710a0101c41802e2d1404020204080145d160c000a0408110b5ed5140c01578ba2c1800a75140c0173a8b060081c4085c161120c240b91a282a980bd25d1a0c005a28182cb81e808238b17478302f05a2828170b2345031d82c174d0308c53023ff169d02173b0b1f8083a17164503044162281805044830052ebd1a340828657974180b968286802510a1705968085c0b3503058b86a060165cd40423765cbc04018ebdd8f60c06994a620a02e74d41402c89a4285ce814d414088b46a4f81407a14f60401444f804173abc29bc085c740a7a0a0b1107a0a00a5c7b061602279060b8167a0a02c22790a1182c458100098418170b3603002184080b045120c001388302e462cfa0c01060101c408b80abd19e81a38b14a32e7e02058887a06465e2c45d9f808008d30830b148b9d3d8100234c98418bbb00a3527a022202ec5b02
private def p_x161 : Point := (75,⟨[37,23,47,1151,3967,6143,8191],[],2361649846334108040509,72,8192⟩)
private def t_x161 : Tree := unpackWide 112 0x1840c73b465cf8144a0232620e189902318503234620a02e2c790616a4768cb91604034a40c340128830b81669060b0b8d20c0b46bcb9b408251a64720602e74d40c02c89a4188d49d8b227a06173b1d7bb0a7e0605915e8c7d062e08c59e829d8b473a5c7e02422c171e418020400177dccd31a3705004c52988389434c8c41c21012e3d050884a30f40c178d16ecf614543b7c2cfa140184180d02308300d0261021702909ec1928009c8185518167a0a02c358505c166a0200d3183004180027102092e07a0602c35830d018c18020c010388102e0b3c851082c5cf20c15178b3d850028f20c5c1d813d85002cf2141603c810b805a280805cd60c01669060059f008090b9e818032030041802045dc88c2cf40400510af1a5c0a004510e0b811702802144080b164180094408092e5a020125cd40c0b811ac18058d20c0166a0600b34812315012d030b848690a058c97350702e046c0a1a010c20402c690600130810059a42884b858d40c090b9a418480d20c94c81a630600130830e97014f4040b8b1a4182a1635030121a4181712350117918d166a06119702358302e2c6906178b8b3683000984082c64b8d40cb42d1971b008596918d40400902946452062e1569a96c08943404c40d34bef8d023e810ecbcb8b3d03092f232ef4f4140b859a8180b0d60c4a313263061688cdc04122e4a6b02
private def p_x162 : Point := (73,⟨[23,47,1151,7933,8191,28411],[],590330254262329181911,70,28412⟩)
private def t_x162 : Tree := unpackWide 134 0x4a17166b0e008510e0c8d4a520a3a0117350702c886a06422a143583000984084518167a0e0281e4382cb969d1e828a8121e83802d09e8082407a0a1601ec08020c2c5e2e3e030d0c8390500868388500b0f40c2c1d173d03179702cfc04011708a02010687106008344101171203d030580f20c5c282d3d010167488f40c04428f60c0143d010bb516743f83150483d0508c5c58f6045c480f40c1603c83170a460f4042e8e08b523d832d05a1223d850080e414090b8fa042c03c830100e20c00e60c010600810a8243d050240f40c04068e2045c240f60c44580f4042c45183d05016443d03210a850f60c001388105c2ce8f214028b8f604b4168488f40c2a028f60c0903d030b00f8040a03c83016443c832d05910f80401669062e3abc2cd40408a32d0300a5cb20c5c05466a02414605d978180b1a8cd41422059a838010c20c240690616034830b01a40858221e418080720a008300b0f40c01a64e40c0465cfc042c03c830b00f204050690600534830901a80859d02e7a0a0b3a0b9e818b979d35167b060b111d1e81800a79061201e80918b520b9ec0832052bd31010ccdd62c6c0a00bd323107002ed19b02800944280094408b84604d80403518b3d050e8bcb8b3d850285c3c83074163e0123050b88a0a088244581058e8548a0600a114045d48ec0a322c182ce8174503170e8bc5a28182c444645030050ba28180e82d140c544604a38080114c18c89468c60c010a0103083230165cf40c84582a3c83048173d03002cf40c5c02cfa042c44463d010031d18f604014a32620a004c94819a91c09d370100295e9939010642c6b061d8da6bcd80c0c812903023026b02
private def p_x163 : Point := (76,⟨[23,47,1151,3967,7103],[],9010277280146567,54,7104⟩)
private def t_x163 : Tree := unpackWide 108 0x1b4cec097828041642a49776054febc59b429345df7637890145cb40c0166a0a1603481008184081781350911c8cb9bc0805206160920c2c0b20c01061705970082f2e3583002cf20c05e04f61400b3d05230053d010501b80808c59e818020c2cb8bc6b028217971ec1858465cd40c5cd4462cf60c16a48cb8fa0c8e8c8978b3e830bc28b8f8040184380d148280296418580d40c046818408028d20c5ce80a3d810329469881808a3167a0616d40b9d4585059d1d8ba3818b81411214163a1722818a80591804162e11a2819081617450304808a0600812f1d02cba28182202d120c170a08a0605c287e020649469c8080094428051063a088d6040e809a8080020490a0589414111241918b115e5902064860c0410601a5202162e25010b1b4ced19ac180234510e059716c18b8a51968188858c8d8044a2cbd32e0317192f2d072300972e05232e059ac382e2c35010b8b231ac082c5c348100b2d030b02d030165cb40404459a43844051e8482c079060011c8280047106165c0d40400238830b01a8085c291989f008145c4a7b02170a07a060442c7c021d088b35830b1106a0a014b8d6045c0a1a8182c0d20c02c6b0602034c2048d49d91166d021729465b060b0b96418583a5cd40c04459a818028d40c0046102164a5c5a02
private def p_x164 : Point := (76,⟨[37,23,47,1151,3967,6143],[],288322530378965699,59,6144⟩)
private def t_x164 : Tree := unpackWide 80 0x101a439781aa5dd8dc140010b0c9682874045b0a0b8b16418171664d40c05869a818253204c40c02d19a8180590206a53231031488a32d8300a5cb20c2e74166a0a2e8c14350502c2e69060222cd40c01020b2e0d20c8416bcb9a418242e8cd414118b2e6e0a01635810161a418040c40c422c1b80802cd40c8c2e166f020b22bc8cd60c0681184080696c280510e19161a5a0a016590e0165a021209a042c172d830040988025306002510600882045a228c6a060a82964280214838041440808144282416c08241641802040106161116c08222518d4145d194811b02908b2e0d4141206a0600810a8586a0a00810481a8180204165c1a8180b1135050029a808014d20c00a6c020e8d16378301018428240d2042ca81a808287494043202298303464620605c5a0602c5906160348302c8869060591233681001458d46625b02
private def p_x165 : Point := (76,⟨[37,23,31,47,4603,6143],[],9010392827570671,54,6144⟩)
private def t_x165 : Tree := unpackWide 92 0xd048690af23412bd19f028058d21c02c6a065e008d60c2e02cf2149488b230f4140a170f20c1d2e0b3d030090f21c1d091ac080487a020092345010c850b88a0a175f05d82d161c2411af2a8b0a01746251404004a2808088b1161c171685a2c1812869cc1800271060170b4481002cf20c0b108f40c0c869901802040145c8a0601797458500398300418001408100340a0818017169a024216a4b84505048443d0705c0b3d0102519c973e010257888fa04088b10a2818052315450300128a020d9a8e2c45830016890a2d05233b4603090232e8a062e2302d141400238850058f4041102c8a020b0b87c022eb4460b460123525c05a2808941635032f01119a838010c614040388100418010c204d519285cf61432043439070c91160f41c0503c81068503d01230d0a1da281800b45010e8b0d0f40c2c4408a0a0b110458305c15188a060222c45030050ba281800140830b0bc2e8e022e2c74ec4701174a7402228185d29dbe04478105c0b3d050e9702cf40c5c7458768c060141e428020c2cb82f3d8100a2e3f0123292e05a2c085a3250d40c5c5af06b0212622e358102f2e2cf41401171ac0968765c59f00858d05a02
private def p_x166 : Point := (77,⟨[37,47,1151,2851],[1],4399734814269,43,2852⟩)
private def t_x166 : Tree := unpackWide 138 0x190d02441a92340888448c162c8505849020b05cd41c2e8c166a020165906058b9680802cd20c00461061605902064860c0410601a52021ac404521a4a0232520e0081004080204bcc8bbb2d871108c59b4184416ecd404058b21c0b124280204040a2042e168cb60c5c059a818058d20c016690600a5a02162e2335030162e6a0600b3781068110418b91811680834208b06808a40c946808a404041041859705b0202107004280420810d020a404010a321a0452060081004080929914c182c0d404643444021a021481834043101008b8b80d04945c6d0a016348700428811482c6b0602e9429e80858e845d9ec285c14467a0217052335010022883171d011b00834218100a51918818c80831010188301983019810b049060b0940c0c908180920c02cb20c8d48166a0246022781010d108285c2c9804021901016490200080146810840cc4085cb6142e0b2d0500d2887010808232e5b020465cd404bc768cb61411972d810104182e168085b1462e5a060c8596c28940bd32520e02c590e2e2c0d2042e0b2e830242c810b02c8302c2c830242c81034c908286802520a0503487059106b020b0348300408020c0102010510616221680817250302e4f0211a5765cd40c6a46bcb9ac1817462cd20c8cd45d78b3f0100464a4140090c18c928694c180214021a28810b11231ac0801768cd605b4680e12987004420600830b04a021a023252060105106162e465a02da06a8d154192808c94c08043102
private def p_x167 : Point := (77,⟨[37,31,47,1151,2207],[],35194277655541,46,2208⟩)
private def t_x167 : Tree := unpackWide 133 0x3209164480236494c48141683858c8b9680801208100228810104280820c008a20c2ce85c6a0206852021e81148287ac408c4146a5e64b614010e004820c24124180b2581014490200451062f052e5c024ac464094818582e348505ce859a418164518d40c014b9a818088b350109173a2c83118b222d0300a5cb40c16222c830b814b40c010a20c0b172d83004280214010200810042802040406102162316c08282483170a1d8109205e98818083252062e14a4960419162d07233b1380876349a1417164a02020831d05cb8043402288700868a414bc2e2e030084106162e168086a16350323820b1b0081a04520a02c8cd4140b859a44928e858d41c1a0a2d010141a418009442805202014818020c01020d050790a05a32235850161ac18580d6045c162e030b02c830582e010280f2140585cf41402e2cf40c0586b024605c59e8182cb835810b2f3a3b3d012f6a161a8382c885a028e5ce82c7c0e1741059e828a80b467b0a017167f061602e7a0a0059e4280204005a2808b82336030582e6b06088e859ec18016790605c167a020905cd60c0102162e2335811182d35e6b06014ba9358300d290301041060b05a02028467a0a2f014d40c028810440b3d030b02e6a020b221642805168180114408052483004082216c097a08b859ec08ba3858d604145cbcb40c5c162d032f0b8b6142e644b06008820c058b20c010202c5906465e1635810680519a80804648404001
private def p_x168 : Point := (77,⟨[23,47,1151,2293],[1],2199679717593,42,2294⟩)
private def t_x168 : Tree := unpackWide 129 0x2948435846b102431a0b8940c140b20c1612808b8bc980c16124180520600830b1106a021a0c8080b2503018830344202190232021a19210100b2c873d2985766a160b858d4242c0b40c01025e0b191ec382c5c767a0a00812102c6b060083150b06a0202c32790a0081017026a0a0085010288101032610e02e14d20c01020170a7a0600430810069ac18080c20412069060485a0600452021705929e808170b36030b11869b418020c040a2045c2c946a06170b0da041a8c2cb61c010200810b0b86a0a0165a0a058590200251022e8c2c3583058b919bc080028e765d79a838232e5d0a0048214059241858168085c165a060b05906008102e2cb20c2c171ac188c0b358300099008465c5a06068114418597a32e350100b4669065e8e762d19f00894ec2970080820c190d290115178b2d011e9881290b0c8110818680484240090408041a51121a9409914c280596408043529481805902010d3253060165902008510a00810d010a404004a20402cb40c004a20c17012e0101324a4206011a20830d01108086402520a02cb96838ba302cd40c2c5c2d050164a062e094040b0b40c02cb204646808a40c16124080094408343a5b06008820c008a40462462cb40c532e2cb80c041063a0b96c0864340948480596808082040110808059020025102023433060b0e8080820810024102
private def p_x169 : Point := (77,⟨[37,23,47,1151,3967],[1],140805403082679,48,3968⟩)
private def t_x169 : Tree := unpackWide 123 0x3125c204a83c37099022a170bc5c59b0182e1635070c928a61c543ad4b8040d0a2140b8b404a42e3a6b020144180d0c4045e162d8319068a414020a20c2c541a808541634830b6a86c8b8fc040b06a065d0b46042fe6e02016590e014348b170163c81004185817408028d40c01020145a0600811702a31ac080d210700a4a020108204451814ba045cbc2cb404001002808d108385824831194934280120830b044b604041065217170080220850504a0200884040410408b81659020081004080596408020402cb204009006c90162290d0157fbd0d02049fe641e310232520e76322ef970181aa6397018014a5306523b1a8cda0c016690a11118b35812f11118b3e030142e3d8125190d29030d004a20c1a65e8118c09ea5321a53064ac468094818652810c40c3465281298300828810b7a5c8d89a8294c5a52e368508d4bb2e0302e8cb40c041a188081281310704a04620e01a52029a765e2f09f41874bc2cd40c5c0b0f414160690a00810051ac082c079061502c7a060482e7a0600810508cb6040e8b80405e04f4041694b8b404165c2d010597232d012316bd1cb9ac0894c40f9310702c1a40802144092468094c08020c204046842060b0920402cb2040102008100128810680bd188680bd1ac4560a465c5af17008024a520600851060a059020b05cd204160b204160b2041606902033ff1a02f40abfcc80434c809140868025102
private def p_x170 : Point := (77,⟨[37,23,31,47,4603],[1],4400322071091,43,4604⟩)
private def t_x170 : Tree := unpackWide 108 0x5532f204a45434099104680834520632058d40c6408188285cc8a4d61444014f4140a05cf60c2c069062e2d18ecdc040a05cf4142c069061203483004182e0b348302e8e2cfa0432004e40c8402cf8040b089a428161135030b0113e03002cf20c2c069022e0b0e9ec0834c84a720616d5191d49f00808208300b214004a41c0290500418083430810101841859101ec08052061a064c604640098c0864165b060d05406008520603431030b3a06b02aa340991504808148186414819d83a5d020b094045c588cb405240868a60c008a204041040802040102000990a812e830b32155e6b06008b968282e165a0a002520e191a154080520a02030830b220bcf6042c0b604a4009b8080596c180094828052060a0b8d2040026202312e165a068e4a165d06068094828940454061a008c4140a2e1a40859101e81858881e4180a2e1e8180a2ebc7e027b243404ca047a058e118c981a045216171616809197162501232e2cbcb4040d0229831e811a2983004081a0452020b059020b0aa3348105854b204160b20416069020b059020b0a8d204085fe6528d02320700408008c204011a29011962f4090c1804208100408011a5102004820401020025102
private def p_x171 : Point := (77,⟨[37,31,1151,2161],[1],2199621147807,42,2162⟩)
private def t_x171 : Tree := unpackWide 107 0x10d10888002c4044316008841c0592c08172583004280204020b20405cb40c010a0d0094418b82835030082883150b0b4042d29d0b9a80808310a160e42824390600810b2a128182c6894046408430200884240210418b8585b0202c921c01021516164382c164080420810a8b472f01058490600810172d050044106088b168180a168085a94617808483a020d0840c64044106190114c098991a2183012808442c5906d6442d89701aa8c8d15428e4345e061a0510a172d46350302c54b4142c8864b414845910b80c01061712168182ca85a060105102028696818009481808144185952316808150934850680262061a020c20c2d08b86b0208891935032108891b4082a309404941a04a40c3262046206225e025b0202745c960c34462d0b05c2cb404a40c9a828004d414010a20454059ac08145e8cd614050b2042c745cb40405928185825810085cb21c1a0b2e010085cb80c5c059ac282c0d204004610216641735031719059a8182c68350300218808011a510a02d296418064d414016690600810059a42802042c5c2d810b05d89a80800a010200810104102
private def p_x172 : Point := (71,⟨[1471,2663,3967,6143,8191,131071,524287,770047],[],10633825752158158883511320472595219289,124,770048⟩)
private def t_x172 : Tree := unpackWide 49 0x35171d168a0a074bc15141c016448a0e0bcc87e020ec591d1c0c2c1797468b0e0051e4080445a32680802c7a061604519ec08b8029140c840b85a2818015188a680805173a450700b8b2281918bc2c47011700b3d830b00f40c01a39030160f60c02c69021a0ec59d46831705f1c2a341858237646050b0089060b05c27008004c9020c00b464c81005112282808071062e2c07c020200d410317002a2c18b8b05e47030d00ca08282c05d140c0011240c005174d01058089060580ba6808521622458303abda853e03005223d8500620600830118b3d010014f60c00e60c0102
private def p_x173 : Point := (72,⟨[47,1471,2663,3967,6143,8191,131071,524287],[],649038059172275805924874796229289,110,524288⟩)
private def t_x173 : Tree := unpackWide 126 0xa644bc291c545890004ef2972d16468700b117a8b061602e458501a0e60c008388300b08902320d07206008502c2e3d0100a2e3d01016a4448a0e2e24a3127b0632034720a0d03101114206b02022a9146f51c151419a6ca8e0a0462c5d160c02c224185c161f008580a9121c1654293d81059503d03170903d8105a1054d5360404a04e40c5de86214f604ec16a4448e025a2e8c2445070235214f81400239012302c88f6042a163a3d030245244f61400238830162e3d030118b2300807429ec18014790216842e5245053b16842f04f80c048b8f41417059d3d010040d38810542c748b060497b522458300148a0600110204ca2e5a2f6a2c280588c9458508c0b2a8a0e02c327c0a1a064ca14010a0085cd6040105cf60401060081a72020069d01800271060005040464160f60c02118f804170128a0602c327b0600c60c01060081049053d05150093d031712230fa0423310b3d0300098838008c61401060081004180204004630600830040800473025a23092f25141c08d4853e0501a0239012302c88f6042a0e8b3d030245244f60c03a14f60c00a3c810b4217297a8b06762d085e09f008ec282eb5140c5c8e084af928a0e1204465162c0106161787d022e2407c02008814505230055a8c021a00945030d00e21402c5cf4041a190e40c0a170f40c05232e230080220514148c0156a281805879061608c7e021a00945031d02178fc0c01a39010028f40c01060101c8182c461ec1806873060021c4185c02d1404059d113f03011053e8123162ed4a5ea2c19da3162ea47e02
private def p_x174 : Point := (73,⟨[47,1471,2663,6143,8191,126943],[],302232399625711908238153,79,126944⟩)
private def t_x174 : Tree := unpackWide 87 0x97231ac3a9c70b17727b0a232ebc487b0e01634830d02c6a0600c214320d188085b92f23368102c446a0a01a04c41c0102016348100118418092864c60c0184180d3231030165c69061185971ec080b223681170b8e8d48fe14160b9a8288c0b358305c166b022f118b358308c5c59b4082c2e747d0602e147a0a0161e80802042e5e251bd3d8700b1a418682c350300218428058d40405a31a818842e358300b1a418150b1e808163a5cd60c0680988280204008610602623528c60c004610608c58d40c058690a01635030160f404170b0f4042c173a94f414160b9a8188c0b358305c166b0201644c9e81811851a7a060009c81808652869c818008d3085004380204010200811482cb9a818440d614050690a01435030010e2040283d010141a4180507a0202cb8d414172f026a020165cd21401062e024d4040b2e1a4380d148080b168180094408582e350300b1a818058d20c0b06a0202c34830b235ed469ac180b0d20c5c0b3a6b02
private def p_x175 : Point := (67,⟨[47,10651,16381,126943,1048573,4194271,12050431],[1],42535302656495001304559005167945837033,126,12050432⟩)
private def t_x175 : Tree := unpackWide 105 0x641a01390d06801390b3101034e4241a94c81553a0501a04c988180d0264ca040b069020d00271060081c409299002720e232e059e808046b13d31810d02038811e81632434e804001398700408002710600434c20435576b08139830581a408020c21400862061b24099253207002184080b17358505c1b0380204008610a016350100b0f40400861060161e808031850042802040102008300408160d2043402188081a009cc18680432720600811901034e40c01020d008c9c848f4021a730e0011c438c8340d51cc28b82d187a060b05c7a0600b1e8181a073060083001081020daa029473060b82cd2040c808d39010b00f20434f46404e4144a7a0434ea140d250263062e02cd4045c0b0f4042c46173d0100d0138830b0173c810340239050d31023294e41402069939050b1703d010058f20404038813c8d629408ee0496a8d01193a030c81250d39030b0173c810680464e40406804e61c004620a19004c60c04941a6206170b0d20c11859ac2802140102008100218428058d20402c3c810d62920465020021c82868940c91d418004c20401023201069c8180204c4c810d190181a0131030d008c98418080c204320d013983190d010e40c0102626434027302
private def p_x176 : Point := (69,⟨[1471,10651,16381,126943,131071,524287,770047],[1],1329228176725979446711561685758364307,121,770048⟩)
private def t_x176 : Tree := unpackWide 139 0xc86810721602191a1c86801256272120049e8180d011c408068c9c838020c0102040800869c82801279060d0104083250b2e1d3d030c82c44f60c0d014fc0c0085cf80c1403c81064021a83020069c8082c07a020049589c8081a05e8c9cc1801311a72060071020646811c84801c8080c906bd32730e0171ec084a1902720e0c834720a0681cc0801c80801c80801c80800b11a720200b1e80802c79022e0287b023204c46872060161e40800871020d4a041cc38640494720ef20d027a730e00a1e808028790200a112048c2a533f050581a428160d6040b03d010b82484f40c170923a340801679020021c4383494c409c82802072020b8167a020235892872061601ec08040710200991a1cc1808071060101c4086814a641c848c83408721a1b24aa02731206864c21404459a808088b348101192518c18008c20431557a02820e6d0d3132410b0004e42c2c03d01004080204010200810118b22c080222d1204001388100340a0408c8341c41834011c40800440810080d39032501326263020046aa9d41806409c8183407302165c119ec0869900aa9d42978161ec282c07a0600810b82c3d05008184081604503004081020b2e461ec1801c8285c48e87a020081c4185c5874bd140c0b0891a2818640517450303405a281828348c45030d00b3d050041802040203b0100b0f20402c3c81008c8d0e41c5c050fa0434010e21402c3c8100b0f2040043881170283d01251a04ca48ea041a026439070046468e41c03408e21c2c03d0300390300408684a0472061702c7b0200b1e408b8051e808cf94a05e8d1d808046468720a2e0287a023202c468730200a1e40865e8d03847502
private def p_x177 : Point := (69,⟨[47,1471,10651,16381,126943,131071,1048573],[1],162259354887223958391315402534153,108,1048574⟩)
private def t_x177 : Tree := unpackWide 134 0x1546b132040abfcea2c0d02188386a501323109190d62052988280348100409286bd3204c624011a4a630e32008c41402061020d31014a7206162e119e808119737030059a41805c59f00805a335810581a418058d60c010202349588c41c165c8dd9ac1802cd6140026102010308100834c98838165c8cd604010d326402008699318105970690200b3481068c8118828580d404340462620601196294c40c0b0690200a348100218419286808c60c010d18818092996231030581a408943408c40c4a1a04640232623402741a0d4a0464c40400861028e5578b1c9ec48342c427c0e008300218408310050414178b0ba2c18582e34810016890a220587a0205c0546031180d3d011701461b0182c0d20c010223016790216ec8c2e7d0a1716231e82816641e828699008c60c010388508c585cf6042c5c5e8cfe0400e40c01068e2040b4a1a81864173503034166b060101c418168c5c7b02465c58bc7a0e0b312e368500b1a8185c281e808d464b8da1446a468b1b01802341c40800944181a6404c6054cb8b62293e850d320118c18020710a0b8b07a02162e07c020089ec2801279020029e81800944830160f404f4b8b62bc6b06190b8d4140d0b1ac180407106059707a0206858d20c06858f604092e1a818058d2040010d010c9d02868083273060101a72061a020c9cc081a0231810d0232253983068119313a01094c8d02630a08858d4142e0a1a8185c5835810b5e228c6f060b82cd20c2c5d8979ac28c81a3183008184185a32e0d80405919ac188c173701032340990083a2c68d40c5c3a026b060b088d40c2c089a818014d40c01023516bc687a062e6a5e047a060b29462a7a064616525c7b02
private def p_x178 : Point := (71,⟨[47,1471,10651,16381,126943,131071],[1],154743022075929819279454461,88,131072⟩)
private def t_x178 : Tree := unpackWide 134 0x18e1021ffdb54099848157b12e350302e04b414050b204240b404c4946bd02399300045246044587022bc588a164a00141030b800a28182c0751c0c04039050080e40c010616011404020208080b82d140c2c01a8a0a00b1e818040408100228b060201c818046810404bc05462e8b0a0b05e35160c010a222c07c020b00ba640805e88b460100a8c2e8a0a2e02dc9ec0802c351404014b8f40c00b3c830b170bcfa0c34020e2040e9704a2c280505d141404034e204017128a02160888d160c471c0a2a8d06118344701075d9704a2c185845788d180c0162a890a00b2e651414015168a0e170167a060581160414b80f60c0a02281802035040c2c02e8a0223015169b02320bcb9f40919782c55180474a45c09a82874a4b813703044e8b1a818052235050029a82802042c0690200a350301018418582e35030585c6f0211058d20c5c754859a80800a462e4a04f414e45c5af323d050a82c3d090010e21402e3e010170f80c02c3d010240f41404680e4040102049707a0a2e0587b020161e408b849187b060b05c7b06462e0b1ec08bad08c09e8282d085c7a0a05a1171ec18b8121e8282c07a0a0581e40816079020b01e81802071025e16842e7c020b42171e819785a13b2e7c02170b5e647a064616d4bc69ec185c528c09ec18163a5c7a062e07459e8182c111e81800a7a060021c408643404c21c0546bc69ac18174604d40c540b1a428245d18d614018418b80da0402cb9a808245c350300118418b91858d804321a94098819286813231030132251a620a01320d31032501321a64026204c928d310131191a94098808940996234c40c05469469a80815798971e80894c988d02720606810c204340a50c988180a8c9469e8087431027a02
private def p_x179 : Point := (75,⟨[47,1471,2663,3967,8191],[1],4612487493035118597,63,8192⟩)
private def t_x179 : Tree := unpackWide 102 0x7a0435894c389408c9484808325216016590a016590a165c24830b0b924180b2501232e2d28b604034098828014d40c010d184185c1636810052e6a062e02968080694c4800204c928d2a030b01a6a0617163234832f1716ecc9a8080520202e5a02c249021ff1a640e00230850b1d3d2294f60c4615da5b234fc0c0e97023d87011163d090041858119fc0802979fc080147a0a0b01e80802040143d030038810222c3d0500a0f40c00138810b0443d830b80a3d83002cf604088b0f40c2c110f60c2e028f60c00139010b3a114a6a0201a31010522e6a021a1914808051021a02148285c045c0601a310506832630a0083081008184180a069e4180b2e64790a2a0047b0e090b87a120011c40802c79020011c418172f167b020021c41800869c828002710603a2e39ec18020c160b9a808001408300e8b8e8b060009c4182c17467a020101c8281207b021601e81804071020901e41858171e81802c790605c2c7c060171f0280214010200810058f20c00b2280978d4597327a020023083171d77240a53e01412e02d46c020685206008510623012f350125190229010680a5290519010a404040a4040102
private def p_x180 : Point := (75,⟨[47,1471,2663,3967,6143],[],1153074946881322327,61,6144⟩)
private def t_x180 : Tree := unpackWide 83 0x8d0530e3a162e59064645d82cd40c2e1579d9a818162e64d40c5c0b326a060b118d3501250b919a8380020b220f2240051d0b22bc7c0a0297869ec181d17167c0a00a2e7c020145c7a0a00b3601004080a17467a0e0742c7b061201e8097904b8b1f01908b0b87a0a15160d60c01060b918d60c0b171a81800471021684171ec182a0b1f41802c79061601e4086a5c2c7b062a0b0790e00534830d018818010c20c2c0690605836010481a418121135830029a8085a10b87a021d0b224a7b061622bc327b0a0943409c8297c220a7d022a07409f00918157b51a7c060745911e82808a30a7b0e00710200b1e82801a71060069cc18002710a00b2ebd140414089ac085807906007206150a4e9f4080147a060071061601e8081d16447f0246a45913bba7c0202c5cd21446a458b9a81858b9d179e8291c2c8a31ec28002790602c5c7c0a0009c80802c7b0200b2e790a00b1ec09782e2c7c0202c88c9e81802869e81803409c808b91a9059e8185c8d4c9167f020585a02
private def p_x181 : Point := (77,⟨[31,2161,2663],[1],137544112443,38,2664⟩)
private def t_x181 : Tree := unpackWide 135 0x1a94c8c82804310e1a162485008410a0b0896438648af17028041a64c20c540b466a062e118b35050b8166e060083058466b020b0b8d40c5e2c5cba04052e2c850c852e2d830b0d06902160b8d40c5c4a2c6a060b0d4635011ac75e14bc1416222c810462d831708cb40c2a0b1a4391911207a0a290b8b3a7b02170a23527c0600710211058d6043a54ec59b008640a5a0a0d25148280264520a2e7295196c2854243489230a0d0f4241674113d81088053c812d2e141d3d830008e4041a0119390302c0f20c2d0bb2e293d81088486b0606804c20c08829a80874a848d80c002620e00830810d008610202030830b2a06a022ea50848d80416172c850590972d030b21151a828048d40c00261060013101178a849ac18004c40c04061022e5a422cd40c16151a818024d40c002620612035010028c6a023202c52948188c05aaf3501034290300228831180579a8080434820c245ce9280858d0e968180094428170a5a065e0b16c286864520a0105106162a7a35810484469061d12111e81844c92851ec18026468720616b446347a062a42165e7b0a0482e7a0e0029e42800a7a02001514040a82cf404ec540b3d010b0a8bcf61446090f6142c0ba93e030044f8140053d010014f20c002a28080487a0276bc24467b06170167a06058b949e8185c0d8140b06a0205834830160f404340a2142e8c2d031d1516626b0a2e160c9e4190817027a0a1502c7a0a0a82c7b061601ec282c5c527a022e2c8cd47f02462a059f008540b1e81918aaf059f00814b979935810ba306a0212628c8968080468c8180990d22030340908180234840c059240808d1921030046908180234840464b84a02
private def p_x182 : Point := (78,⟨[37,31,47,827],[1],34373294853,36,828⟩)
private def t_x182 : Tree := unpackWide 140 0x66a812115011a64472a8a16b4960c14172d07088592808041440858649404010a058e418163a0202481312502420e058921404104185825810b11972e03004085c2c920c8c5c2cb60402c8508cb9280859791968080c8184839066a24849a04bc644a060b0920c0b212d0102d792c180c8180204341903019010188100464140640c064040d1901008d1100800204188b0104181624831185a92d81010620c2c8c76049409911838642c960c01020d092140211028021443814168080414408b9d010dc040d108180880c010602051020685968092c91a2283230b12c180414418445834830282a6a0606810c2040102020c40800a34124906aa0638b96c288c165a0a5e17260301649065246165c028e2eecc9703823025a120165a0604970d4140586a0a002510200b348100b2d03004180550205c940c0b0b21c22124a02110b168180a1641874b851740908497164180596408068c41402c690a4a220b34830b82519a428008c414010600c404010600c40c01060011c40848443507148b811a808e95028d80c020610215028d40c01060b35193681174176163d81496b1c2e6c0600b34830b2977ac5cfc0c02970f20c08858f40c0143d0306801388101a29030b08cb604058b40d34bc2d19b008bc8c96040110418592a32581013ff8127f814a298f1716128082c551974082c24810585cb404161240918b0a96809e4c8114c2808208100228810106204011a410200810024102
private def p_x183 : Point := (78,⟨[37,31,47,1471],[2,1],550263664521,40,1472⟩)
private def t_x183 : Tree := unpackWide 139 0x551a64864400904182502520a00452120218300a20c0188080840401a6202014808642101010d18850104106010c94818641a510601a520601a5302023234840c02108080c94a34862c34640908480020434410e323402520e4a05e8c954384816428252e8cd61402cb9a438220b35070b85069025e5c14427a0201434830051a40874165cd40c2c440f4140283c830222c3d0100a0f20c02c3c830014f4140103901004182c079060b2e2f1e81816231ec1802c790a0011c81801244810004820246520b2e7c0206459735032376a436c8b3f030580f2140b46443d030b17a3223e830028f2045c2c743d0117125eecb404043fe370a5013207198202bc6c0203464c20404324a620a00d20401a408c80a5148086810510615020d4041a05e9298c18020c2044a04c91028582485010c180204163a2d012506908186821010084102002808d10818020434086414342c4c0601442805a021264ec5e02023464860c011a4206004840c04102322c16418599054d40c7a34126c0600b348500a40cbd182d8315160b20c2ca84a6a061902c528d31032d0b46346a062eb44604d60c16845c6a062e210b3503058a86a060128cd40c024b9a80848173581013d1ac4a41c2e2c4902017a35895018161640804144080431024a32048224349264a60c020d2883794a05246994186649e813183034c40988280434550202aff0d310264021a0840c0210418021441834092948083204840c058bd1a2905008d1080868132148086a59264094c18042081192502410e325416808c8d0840434c92812903008d104092b10233061a08404641a94a404641a4202
private def p_x184 : Point := (78,⟨[23,31,47,887],[2],68752206441,37,888⟩)
private def t_x184 : Tree := unpackWide 132 0x2a8c81210f000404310a021a94883c05952d03011192c080b2483002410262011a521a0b092041a4a04a61c0c812985230166a02016590200b348100b2c81009e99290502c2c8100441020d920252121a05968080435294878059735030108cb80400904086804841c06908080d2101010410202c6974080b1a5d02320294880401020681144380b168086404510600b34810d0026102008510232db24094838c8165a0262251a540e0081004080094408009440802040b128180b250100868040090828020c0410428162481004410200484141612c080820c0d10408020c00904180120810c8d1a870086424191905032430203202032020210101881004640c042020310200292e102420e253204843c161d0301903018831d1712c09e868cc380c8284a32060c8880404202008c8280c80808404062040d1983004640c042020c812105004420e0165a0200486043410808009480864681218701240800948081a04840400904080590200492811903068642c4a04641c0410a0208300228830b3abe2971b0081a3252020310612992181010418082040b1d0102c4a02032061a0c8080c80801a0106008820caa052908180c409243409482808699218300469041bc808d220124813ff8d025502
private def p_x185 : Point := (78,⟨[37,23,31,751],[2,1],137476377009,38,752⟩)
private def t_x185 : Tree := unpackWide 119 0x340e12119034c908b835ec914c3858b85906014a8d41c3901826a061229465a022f2e0b3483210b172d0111804b20c0b12809880a57a3109058ba91a8082c5d7b91e8082c1640b08187f814ac463020085102000801401200d6192046948689408d148383a2d48d40c2c3a173d03230b856b1cf60c0588a33d050b05e5cf80c8c02cf60c2e23a33e81002973d030058f4142c05cf20c1602e8a0200c40c01060081064681188382e99d22a4de040d0264620a0046944180094408110a348101a04a404008a204320d29070b110b40c5c52166a0a0b0896c08b8b1d1740808157fa51ac4650a0b113a3501058e970f40401022532c4860c041a4106165ca4e96808cc97a34094c282c1734830b176a8c3d01011af4c92990282cb834810597119a4081a3d31050d55023d39050585c3c810585c22408010c20464358811883834c52813101068c862020daa652811c808c528d21050108081a148081a21030d04202008c8080d208306990a40406a52901194a044116021050b85928186858960434012883532216646b060163487210906a060905a0600830b11972d010b110b40c2c172d0300b2d0300b20c01024a6a542cd40c1a162d010b1a12c18c80a515018346453061622164080431060088404023441062502345202194a045202008805403201d02061fe352918080494820c0102008c4080820404188119017a4202
private def p_x186 : Point := (78,⟨[37,23,47,991],[2,1],275041330353,39,992⟩)
private def t_x186 : Tree := unpackWide 110 0x12b1da04844c05899190b0d32198d004420e02191a540a0b05a020b17164080204041040804320a020d2083002410200812502344316023528881c010a20c542c8cb4040434420e00810d0110c1804208100408143902010821c010a2040468410616092040410408042087004080834820c2c1240808208100128833100a529012501924206320120810d0118830084102010c4180204021883004080024a1987292e1f810c86414062141a104182e1680864948404042020320619084040419050b0740c0660c0620c042027a043302321a3302002802401a01125c204861c017be4a4340432420a020821402c4430662252105128c90828052060203083170a845e3d0106434a40c0188081914c080528860406904180d21010d1e81290300988d2983004420201192101008c90808c9240948186409ffe4812a01005ef929810d0119810d0090408046c914868086a521050d00908283404860c0110418092041a02420200992103004c90808c808694818340251060165902011a2101008d1080928086948189408694808046c9021ff29010d32046404021a4102
private def p_x187 : Point := (78,⟨[37,23,31,47,1151],[1],1100319509847,41,1152⟩)
private def t_x187 : Tree := unpackWide 99 0x554a04c954e80294c94898002041042804330602082040c8d29032317972d010c409084801210503408a2240046102010694c4805170086808880c2c12408b8045a021a4a0253060105102191a02550a00830b2e0b40417012d0100228810322cb404011043808208300409185894042c2e2d0101a42060a111680a4865e94c18ca506948286588694c186c932c5e8131850224a2cf40c02888f20c03404e40c54004f80434043261060d6204ca531010132c6ae11a63060b62742e7a0206814a55122a00968282424831d092d2f010485c6a060a11968180b968180596418580d20c165d79d1b8081921810024106190094808008d31051900463021a0094808c83409482884689a0442a63409ac080d210106458b8040d32420203fff190295e994082e2d29682832218301041806948081aa49a04005004803402201500ca50132420e1a196254021a1921810d324a04a614160b2040210408c8340a531030b3203c831716641a8080d0251062e944204d6046495e40988692993d0252061716164080414408041a64c204020d288100828810081a61024a026484040102
private def p_x188 : Point := (79,⟨[37,23,31,47],[2,1],8603714673,34,48⟩)
private def t_x188 : Tree := unpackWide 134 0x9ffc0b1324442610234841c0010310a031120310a0111830040802310202323216011a20832f72165cb40c2e842cb20c048b40c010200830b049026265e8d22870e975e2d810e9712c08a825010104080c40834210106864044a34660492046908382c39023d4a0484140d190103464040620400500480340223465290858043106020850f4690c180d2183190090818042e5a0a329408840c2c2e2c8302c88b214004a204ecb82a32e830222cb20c028b20c058b20c5c162d0300d2905008288302c1a408009441802cd2045c059a4191976b4c2cde0414124085824870124082c3a06020820c023229010b054b40c7a4624b40c05992d8500418082085004410600810b07204064a60c0410601480804348214940869081864f4094828076a532530e2216168181425030108180820c1a0a404011080802208100b2c8100434a40cc20648d29811504a020d0c80802a01906a521050190300862045c024906465c025c02190232161a64440c34190100740b132320a320528860464086404958811903191a108080820401108280c809182c940c2e644a060b0920c5d78b322d81317a646404c6a991a42124a34c8c82834c8c818c8b8940494c8d10809ea562348414948c34b40c004b20c8c94b809a80b0a5623488043234620c04902626494694808f468c818f468cc086e14a04840cc408c8a405876a51a4202
private def p_x189 : Point := (69,⟨[191,547,3967,9397,131071,524287,2096893],[2],1298074820439148950634624955526939,111,2096894⟩)
private def t_x189 : Tree := unpackWide 68 0x4a05e924c9c8881644467a065e16448c7c02162e743501011a644a398f0190384e81c01840802a51e828034c40c0166a02019127b062e00519e8185c00a345810009880800471061717859e818164634810023263121a004c2042c044f404008698828004c2040026102008131011a4a630e4a640434c6142c03d030b0193d810340261060081170903d0112808c98818020402343324e6148c241722808120d20412022408040c2040234c8620e008900a9a808054d404040620608c2cd4042c06902008d0c40c5c050f20434010e2041a6529881398b0050f20c05e2cf40c023168a0605c1679020046a5318719004698818029136811700a3d010011840a4808d32f4c614f58808d4a63062e0147a022e0147902f21a640b11d018028b9120464010d204082e74167a021902c524cc043205886202
private def p_x190 : Point := (70,⟨[191,547,3967,9397,131071,524287,1048447],[2],649037719742955124484664039007881,110,1048448⟩)
private def t_x190 : Tree := unpackWide 74 0x12d50099398f01c2358a48e634162e743d832305910fa0c2e050f604162e746a0602c88d40c014690202623494721a620294f47502008101a0462160d19013105128d7a6404ee0c004388100218408644a34c414034620201a310100408c86810c41416069020203081004080588d251d4280d011c4285805d140c2c02240894340472022e1208d140402321a390317090468a0209011204491a6588e62400a3d0103234098848010c41c018408080c2141606b060013083002cf2041606902160348119068118818099068c40c02061022e00a7b0200534810f408d4a390504a0468e40c5c0291a2808b80511205552588d323a01058b9d0f4043d02946306188d3231830323463020009d2f6a5c2cf80cb48918b763f031085171b409197852e36013d192a8139870c808620606b132318301a64630231da340e11d428422e167a020cbd02318102e0b3c81248d620464020c802720605c167902
private def p_x191 : Point := (72,⟨[191,547,3967,8191,9397,131071],[2],9671443354106929130946039,84,131072⟩)
private def t_x191 : Tree := unpackWide 110 0x94021a61162916762e7e0a2a08c59e818004c2040106102aa35280649d0685ce8bc59ec18050d204462e0b3d070b173a0f414010600d02710602c34450300b0f4040143c83002cf21401060009c40800b45010b8583d05150b03c850041840802c7a06017467e0a00b2e7b020011a7106008102c1a418028d404845c583d030161a418120d40c0102000a5920099398d011a9462f4e63416220f40c8c58883e810b2e3a1ac086bd12991d45801129c82801072024605989e808020401120d008c4242c46226c0206808c41400838850040802040102068047306008100408080c204010200810081a64e4145c24233d0117090468a020901e4080d194a721200a1e808008c21c010602034c4045c051ac08b8051ec080d4a6475060141e40868041c4082c0790200990c60c06862061a010c20474a4b82cf60c848858bcf60c2a141a809182970d604f4c89204e61c3204188181a19310300218408c468f409d02801679020c810c60400b3c8106a5026264021900272060009c4092b1010d1c838eaf052e1e808052e34813d32940239031e994a023901015185cf204220a1a408028d20c2cb9d765e6a0605914635031182971a8182e16350315058690600810cb12502620a0ca56204c40c7a34c8118818052e34810cb125026202
private def p_x192 : Point := (72,⟨[191,547,3967,16381,37591],[2],590313637093284146457,70,37592⟩)
private def t_x192 : Tree := unpackWide 140 0x9294c584816418591888d40c17051a8185c0b348302cb86a060165a06008100610e1a050d20d1c0d10bbb3d850bad760b3d050058f2142e8c093d070842e6f0a00b350500098408002710200830010e204ec2cb83d830b80b3c8702c223d07002cf404178148d02008102c0f20c059511a2c082eb43a2d1404165c2f3d830161ac188c113603004180b0790202ebc59e81802040b2a8c6a020b81679061746059e4182cba15e1e828a42caa33685170166b06165c0d4041d092e6d060442cde04bc2caa30f40c46125cbcf40c170b233d03230585cf60c02c3d0300c8d39030004e20c01116890200c40c1578b88cf404034390125311929870ca48d2985016296a8d19058a4b8b46358302c1a81805106008305c58690602c35030040815185cd404197a04621222048d78d60c0a2e1a41a0ad0a5d18d60c2a0b1a42919712bc3585004184085c5918d40cbc762c6d0602e350500b1a418068b1ec08058d20c0163d0111950b1b408b812316818043451060597164197a10b2e5a06232a165a060585a0a0b05c060085004080204160b814010a0081001184080214010200813daa3588098828c40a50c21c0ab4ba31a809558814a5306621a6409483894340948180a8b348101a04a2040a859a40aab10294310100218408086b10c4140a06902010d62520205034810282c810341ac08340130870881069062e0b461e828a8168c7a0a0059e80824171ec1802c7a0601a32730a00810004e20c00b224082c17348301116690600231030041803181149911473e81019234670b13903058c83c81068290101929033d49553264020193103006102
private def p_x193 : Point := (74,⟨[37,127,191,547,3967,8191],[2],36897836132818508103,66,8192⟩)
private def t_x193 : Tree := unpackWide 132 0x2a99188d318d611ac76992a8b494a0588d29890581a8181616409eb11a0231091197161a8185c5835030161a80bc991a02320b0d3204c4621e0052c93207001288306402620201a520200c20c0166906230167b0202c3481004c8a834040a2040419290331029464aa040102016348300d188080204008a204023494630a4a021a31830b0173d010100d388106811918c28004c2042c03c810040808069c408291970d20c0b8b1a818b82c3503008184185c583601172f462cb6040d02188281716348104a04a4141881298104a04a6040d021840928d004c624448c586b022e462c5a0219020c41405869020681150180114c08020c204008610200869440808685106165c8c590200086810a4140b172d010b1706a0616170d20c058b9a818004c2040d01288700218428050d20c8c02cf41416069021708c59ec1802042c5e44ecf6047a3648129030021a610a462cec88d405b6ab102f4698c080bd9236a993103058446902311a64f4c6044a15426c0a008520e320234510a010b968191809e97808599088d40c5c64146b060085cd6148c02626e06170b0d20c002610200b34830101a63060083010288101a29051123011a819785465c1e8285ce8ba6aa7d02111607a021605b02034c8c40c2d4c71d1b408321254d40c0c84953d8106b08132631e5e1676350317768c5a3eb3f0305c586a06048c4dc0c0166a0a00b35010059a4194c8e2cda040055a068d60c32011881842011e80816215a7d0205884d6040046988180abfc033ffaa0469d408024a1a730600494c4044a2c426a0202c468520a094a5c5a02094a5c3501006902
private def p_x194 : Point := (71,⟨[37,127,991,1093,6121],[2],72060500419613001,57,6122⟩)
private def t_x194 : Tree := unpackWide 81 0xcbdc292530e191a94842c542c94b60c0102010842c0468420a321a21030681104182e045a020081150b12418242483004085c2c94040119830190503466040102014a2181256205e8d29090eaf162a6a06760a5d7919f4185ca42c7a0a125c07a0601632790217163a4a7d060051a7c060009c408081a51060b3abc54d40c052e466a0a0e8b1735831517859b008058d40c046818418162e35030b0b86a0600c8140102008300408652c96204c41c34757849a828052e348705ce8b1ac18480d20c00461062e059d35030b2e462d0108d7852e6a0616170d414540b1a4180310302c1a418160d60402c6906005350300418580d6048cbc2971a808048a30d40c02971a418b8168cd40c160b9a81802cd20c092e1a418058d40c040610206994a04c414011a64620a014b8d2044a011a620612808d31010023461020d32f52813103004686102320b164081a325202020810b86a6b021905302
private def p_x195 : Point := (73,⟨[37,127,991,1093,1531],[2],18023954605853211,55,1532⟩)
private def t_x195 : Tree := unpackWide 120 0xc43408a4242cb82e051797472e0305c2d030501a81812164086a5020c4143234c4620a6a1a2cb47b0a115b04247c060e950b35810b5344212e8c0a08812450505c842d7a2819082ca845030a8123e03004080164483150482241854121f008b8e812450501417228381d2a167b0276052aa44581002c890642155216ed1a0416bc8b9233d8302e1508f40c4616a4a8f4042c8ce46c020d5e2c1e809e805294c580023201290725064a8040d1082824170080220831ea502c4a604018809299004c42c19624a63120225e7b0201a3103110123d010026434e41c4a0d0e40401a4a82021a06405040c02068810200c204020620a0d031051901034e414165cbe8cf6140a0b9ac28020401669020285cd61c0102008300b9ac0802cd60c2d882e6b06008510600431010b3a02e8b062f2202d14140b2e6b468b060142e7b0e0081004180b76467d020059ec185c9460b9ec181a46bcd80c00869060025c7b02230b1c17458302c0f20c02c8cf40c5e02cf4042c119ac08020720201094c40c01094e4043234290503418818020c40c008390106817a2903004c4620600431010680e4043210828582581011ac4420a1105c0200a514818029452021a0094808940452060c80b13105002288500229830d0c8a414024ac4a41401062060141e808024ac4c60422231a8092bd0114c081a0131030021840894046bd3105010d0a4140234290323052e2d010282c8112808d7a6402
private def p_x196 : Point := (72,⟨[37,127,547,991,1531,4603],[],4613342674469457623,63,4604⟩)
private def t_x196 : Tree := unpackWide 128 0x9a8281a013085490b96813f0525020d188285c9448d60c2c0d2d810b5e088f40c5ddaf028f60c1725123d850b01a6b0201a0271062380afaa7d020bc5509e828008c41c02061060581e4182e091e4280b0d20c2ebc586f02168c5c358119034620a5234051ec18b8581d4487000bb468b0e82bca2127b060b10af1ec28004c2140166a020059e408054d40c01269060049e808ec2a042ff645a38380e970b45050049d2282800a530810004810a01634810b01a808b81d16ed160c160c8f80c00a6a02011167a0a171785767f0600130830059a40815029140c02464f20c2c03c8300408162f3a7c02009112142cb80f4042d18173d0147110b19768a0a0b0425d14240095e8a06001327106005a34501230b0548a0a0b01e41802e7a060081cc0859701f0180167a022e0167a060b01e8180308300218408b8581e808ec281abd160c2f0051a3c19785c422d14145d182c3d83059706c06068318117460b0f604b45919888a2c18542c644585000a520838580a9e8182c0d60c0a06a060021c40802444850b00f4042c05cf4040122242859701e8085a302e7a024612069ec185c009e818160a9e8185c2c360300a1a81800471020d4a0ca040163d01004953d030024aa2c08285c5b021646069e8182b1170d60c0586a0602c350500d3239051a814a8f4142ca518228a025e74161e8291970a0d40c16171a4185c7458d20c0b22466b0600810b85074f40d4d7970a8cf4f8041a008e20c110248a0600868410300088106125c065160c0b01a8a064a03205060c005a241858b9187b021a194a31030281a4185888847c02
private def p_x197 : Point := (74,⟨[37,127,383,547,991,1151],[],288584928951767663,59,1152⟩)
private def t_x197 : Tree := unpackWide 73 0xb2e129a819780d358702d026d1201254d414bc2a8cb60401254f60408409b0182a3228e35070595231ac4858ec84b9e81802cd2040102422e2dcc7368911118b2d81025026a0209109735010a85a32f011d0b8b2d030282c830164b02171684bc7b1202435070041840828ba316c08020c204ee384a32e6b0a170b0d41c8c2c2a6a020585a06008102c2c810ba3059a818165c35010128cb8f41c740b2e6b0e00430830b0b8c9ac081415350100828810058f4140013881230163d830585c6a0208cb8b8e7c060161e818004c204d42c8cb9a818740b3503014b869060145c02052216c080c81310502316ecf61400b3d0b0059a4082f95167b02001308100098408008d30810522c5cf8140086102002308100a20c03462027a06409c828049431030346528e40c2c230f40401a64e40c2406b020008c80262062e5e45027e02
private def p_x198 : Point := (64,⟨[1093,1151,6121,75181,131071,253951,262111,524287],[],680565552823829143516370957635151282647,130,524288⟩)
private def t_x198 : Tree := unpackWide 126 0xec342a35e228382e742c95141c0102161d0951614120224380868102042c2e4a2281988046441031281a748d060680465040c0680465260409094f40c2c2e253d030008e20c2cbc463d010a800a28280014583010081060b2eed187d021a020408305462a0f40405910ca281801435140c0680283060201020c02068e40c11858f80c00838850010e40c1182cba2c08008d10404465ed459722c28a8161141c01020902346030020408240450300408b919a8591e0c2a163a22c2812089160400a2241801020432021a20829c9180971140c5a5c8c598a28285c1425c314585232a2412a28388ca87205181c2c5c2d22818c8b812bd161c5e3205a2818004c902140168c8a021605cbd1604005a24284602d14042c1d8ba2c08342d88469b0602034408502e02bc8b0602c1120c5c0b2f768e02165c191140c001204280165d140400b2e8a02008500224080b079060581e4281635187b02088b32bced1804090224180907a061601e8082c035160c010a01010204021a0e20c8c58b8c4f804168406a2c28090448705808902170925114042e46243d0323162e0f20c64034e41c1a004e41c0daa8e04fe1400838810020820602068408103466a813b030021a20818683202408300168906002102040d00283020d002720a0680273060041040c010a002102042d1808a020680141010c89708d3b8103400a0c18020c1403d010aa9120ca28283a240d458300a08a06007102049d035140c109100a2c1802844831123028f604bd08b1718a28188ca82c95140c17120ca28180b035140c341900a0c18020c145c0f60445780c146928d02
private def p_x199 : Point := (65,⟨[1093,1151,6121,8191,75181,131071,507901],[],81130040576852807564028294256411,107,507902⟩)
private def t_x199 : Tree := unpackWide 85 0xa4c81171e8283a341645070220422838460a5c450505c74592a2818480351414005a241816151e818004c9c81802cb9e8191978167c020005040c040204182c07b0200410214540b0ca28080b111945031700a328a060d062050614040204282d1c5e5d1604162e0f40401060071060041c4280d009c41802519f008058448100a5c2281802142401a89020a08865180423052e22818085c7447031502c2241888901140c000a08085c71d1aec458500a0890e03a2cb9140c24022808052e8c450301116328a0a01010204440028b061a0404103052e23313d83170b23313d030034e81c0013907004080214005a24085807b0200830b010a3008002720a0085000281021601ec08020c2c022c08002720600050604040b88a0600b1120c15082e4a8d0200a112142f052e8c8a0605c74591414540b08b06092e046011d058888a0a2e0144581068012081801020c1708c8d0605811404044617228180b859120c15688c5c8a020681251040c08812f238083a342c7a062e29322c7c02
private def p_x200 : Point := (66,⟨[31,1093,1151,6121,75181,131071,262111],[],158457441911130174131065706761,98,262112⟩)
private def t_x200 : Tree := unpackWide 99 0x188b2e1e4380d16348707468b1a829791852e927c060b153a4a7a0600a1a79060009c81808071060a5c4635810440989b428058d20c24069021a010c41c00869841834013183010184182c5c5b022e3a2c94da045408326a0601034c20c2c54326d023b1d1a2c7b0a0141e4481116327a020b82c7a062a0b07d021a8c161e8381622327c060d00273060201c4182c5c358117163a253d030584464f80c17004fe0c5c160f40c160690616035030062060083004090812e129f418542c327a06162a0c9f418002720a0071020201c4182c0d40404340e40c34020e20c1508b894f4045e22043d8308c14b8f40c0583c850090f40c01023a09111e80808e8d0d40c068118818887408da0482c45970f40c354a54588b0a471d1a0b45850026420838088b2f45830040802971e81800471020021041404020418c8101a95040c0012e8b0a462e38765d140c0b463b2e8a0605c5e2d140c0588c8b060161ec0800b4483002cf40c5c460b3d0300b0f40c118b0fc04040d1920818b850327b0200a1120c06802820a320084083055a1723a3008888c04460107468168a0a0440bb1160c014b8f40c0203885091703d01058223c831700a3d830580f40c2c03c81022043d01174d7a2d188a02
private def p_x201 : Point := (68,⟨[31,1093,1151,6121,8191,75181],[],37779630518574733902871,76,75182⟩)
private def t_x201 : Tree := unpackWide 121 0x2502c4310724992ebc3d0709468b463d07129d1a163d090140f2140e8b2e3d030900f40404170f40c02c3c83054217253e81068546bc3d0508c2cb8f41454160f41401020901f01801c408b8a42c7a060b0e87a06048447b020081e4296804b87a060ab48cb989e818bc14216627d064654484a7a0a232a009f03858b81e818680832720a0b0b87902010c855160c03412890602069910414004b88b025e2c0d467d0200850080e204058690605834830680b3d03004185807a020481e418090d40c2c06a020b01a7b0600850080e204021a1841918b1731368111016a8cf4f6040010c91021e8180d0a8c7a060021c82908011ec18e9502c7a0a00850040800140810b0233d810505c3d03170a148f8040051652642e450505b152645c8b0616253a3445050323408830a01a151914140045c8a0a00b2245012102e2c8a0616540450304808a062e1204501000992082908009160c74a80b2282805c7516140013885002cf404005a28080044083002c4534042c0468b020a05ce9140c5c2829230080d0264410301035298a0c18c8011040c456802628b020324409140c1d9922048e02462deb54a2e458100240928d323103171281463d031916d528b8f40c8c6d36a9458f80c2e054990f80c0b1d1a3d031107408fa0c0a11463d03010d0c8e6140403885151603d01058223c831746028f60c020388300398300418020434020e40c74a8083d830480f20c2e240f40c1603d010b25461a818598a35e3503094ba31a8180b2e348317128b463d0117aa05d86b02
private def p_x202 : Point := (71,⟨[37,31,127,1093,1151,6121],[],288282398864470399,59,6122⟩)
private def t_x202 : Tree := unpackWide 110 0x3409884858325b02637cc82c7e060d620131070051bb1ac28681635070580f20c2e0b0f20ca4b82c64f60c5c58bc64fa0cecb91d6813f83004181a0c404020620a058348500098c08004c204010610600810b1a06a0600918dc0c0b171a4180204068b0f2143a0b2e3d050058f214bc145d19ea2c0822462c7f02163a5eecb9160c028b8890a00b19450301006a0418020c0583d0105c0b22819085c164681230345af228080020d774c04f604004a40c4ac404a41c0b2e2c830b05c6a060b0b8dc05240528630a3a165c3487252275d8b1b0380a5c35012f1a0a8d24fa041a0a1a428020c40c34021841859503501170106a06422c5c94d40c2ca84a6a0609034d40c010610a00830b8b0b404142a2d0108858b21405221a8385c14350300a6469ac08050d2140b1d1a80858ba931368300418408028d20c2c8cb86a06120a8d21c01840802040246a06008300640a0081004080868520a01111701805164180834520a1205b02004510616111680918122625d022ea668b461f4085b5235e358135020b40c2daa35e2d0100b1a4280599358309434a814028850d058b40c8c58b929a8080b8d4041901290312868620662a4c8b8d80c0d0b1a4183a35d8b1ec1822041e818052e8c7a0600b1e428a80b1ec08088b1e818b80a8c7a022a8c165a02
private def p_x203 : Point := (64,⟨[37,127,1093,4603,16381,126943,524287,3135487,4194271],[],87112294807481812526584363150244643671849,137,4194272⟩)
private def t_x203 : Tree := unpackWide 140 0x155e6a2d4d1d382400b3d030004e20c2e01689020b94d78b26c291c05af769d0a0048fea6845bd4e07118585ced34240b1711a2808162e1140c0586a020b918b1160c0586a0205c168d1404161711a9aac58b80169b0e00b8b469c0600810016890200bc5a6808161711a68082e0b1da6c19780b17458108c5c164d07292e02c8b020161140c002388105c2c1340c0582e8a060005020c017168c021182cba9a74180165d14140505cf604005a240bbaf3b2316478302c5c3d0100408202774c172f0a9b1205f425c5a6c482c05d2a6c481605d14040b02e89020b81645030b170e8f40c0586a06008308108c1b7c8d0646d5782c7c020b0472e9556348c2c1c974e050580aa2c082c0450300168902058174699020580ba6428080350204005a28082e02c9a0a2e00b448100028102165e02e9b0a82bc2c46ed1a0401022385e2c6a6c180168d140c2cb9d06c0202312450308c2e2cf60c34021840805e24ca6c185e0b8b45830d008388105970228180b07a060069cc180027106000502042e8c0ba68c065e165c36010baf02c8a0205915f5e469b0e002c8a685817a8bb169c02460a22d1a040165a8c02005a34503008cba28180167a06002d1404048fe0ba2c8a7c0a39ac8c2c8a7058232eaf169c0e0162f1d140c005bb4d830be05974d8302f53128c020162a790623760b1546810160ba34c8500b0ba2818005a6818005a6808058e4ba35501232e0168a0a0b01ec28160d20c01020b81ec18020c008204088cb9ac59f8085c059140cec2c10a341834009c4180204463b09a68b06be1611af4705010184182c079020059e4282e059e4180b0d804005a2408bc0b232a9a0a0b816ed1604945c05a2818642c5e7a06068310301abc6e0202c891c7470105c8c168a0e02c5c450102c5c8c8a061702c7a02058b919140c0023903003883002173d030b846168a02
private def p_x204 : Point := (71,⟨[37,127,1093,1151,1531,7933],[],18452138210938085527,65,7934⟩)
private def t_x204 : Tree := unpackWide 108 0x17a3004d80c465c013d05128b461a838bc2a12e36032f17090f40c0b034f41c01669020021c418581d35810161b008648978d42405458f21cbc8812228482c88ed799450500b8b22c28b80b5a46050034e40c0053c83000a8a020b0747b020a01e818020c2c231b808050b9e4180167b06160467b02173a238b46010888eec5a28085ce80b4503005c0a2c1801645030580f20c1747462cfa0c1d85af3d012f3a15163d031191090f4140b3a173d83004085c28467b0605910c9e8188c17027a061702c7a0622160d4045d48845c93e811102c691200b3501028543d09170243c8905c0b3d830004e40408c2cf40c05c04f404168c5e5cfc042c8cec5cf60c172f0b3d8300d01390300b0f80c00262060029ec08582a1e8380167a020b8167a0216460b9e81802c7906118547a0602c34830484644f41c0b03d0300b8b3d010059a80802d19e808048790a0059e408580b9e81802c79060581e818021402061020101c408024790616460b9e819182c1a7b060b01f008448458d40c5d785421b0182d18a8d40c5c16466a06020308123225a2c6b02068546350500b1a818080c2042c0b8f414160b8f40c5d1af058f60c165c193d8123160b8f604115a8c6c06028b8d20c2c212e3d032305458f40c2e090f20c0b05cf6040d0620600431030014a39010b8b094f40c845c586b02
private def p_x205 : Point := (72,⟨[37,127,1093,1151,1531,3967],[],9227232104221780573,64,3968⟩)
private def t_x205 : Tree := unpackWide 109 0xc802620e0013487170b06b06122316c283214c280520622230d804028832932221ac081716c180b16818641635813117160f4140583d050160f80c44090890676157eb118123f974e836b46ecbc702d360c0010352841031485c768d02250b46350503418c28020c414321a18828ebb1a021f019d915e06284605118b8b5a228280b82d140c2cbbb2f08b0602c154485058e8b88a0a0222c7a060041c408088b1e81801069c4094ce45b5af2a9b02421615114142a2f12468c0a002d120c0b8ed0a2c280b05512142f82768c4a2c1817231645850040e20c008388100b2e3d0105f04ed1894d830172316bd34145c0168b060b0114040165c89020040d408300b055320405c1689061611845010a812228181205d140c005a2418b89230450105c58224281702d140c2cba37622a30181a005021c2e2304a2c08009448301781464e07290166a8d360c08c0abd380c5c125f25d9361c16230d3d010588c174d01058ec5d2a34d03002cb93a040162281800544810058b9340c2c0b88b0205404a64090858a845030a978911a301800b448301610a3028001408700b84a28080094481005c25340400aa2c180014083005c2534042c641b00894346472060c8447a060680471061652642245010021881928021cc08642e35830340462060342c7a0202c59063a16bc5e060505a0a0285c061a0318129051d1b40800a2c8c0d3d031116bd186c02
private def p_x206 : Point := (75,⟨[37,31,127,383,1093],[2],141046303099743,48,1094⟩)
private def t_x206 : Tree := unpackWide 126 0x64094829181af4d80cec05326e12010510a0585a0606434c40c0026106163a0b9e80858b94cd8040026a162e23813601017026a0a1a06459f4486934085fc2cfa0402e2cf40c140b9ac08020c01021601a8d141402038810bbe0351a301802e2d14140042fe077fe2d1a3808280b9ec0800948285c170094bb004da0400102051064a04193103000988280125320300d0e40c2206d0616440d2040013d010b04634f40c15882e6c0600b35030069a818160d204005191281310523170b8042c034f20c44591979a8086204520e011922012f004b40c46052d0505230b60c342c2d050d020a4142cb81a8286408310301a184280b0d40c3432043883170586a060203103000984180167b02074b87a0216c4bdf0d80c1ad5786b0a00a30d41405869062f4cec587d02822f2e1ec188a90587a06163a05d16140282241805c2d120c005a282800b4481001689060b2e179f01801a730a0009c428002710200050204010600050204857914716230182446a45d140c540b3a22418e8051745050880a468b06460a05d1404220168a06320a05d140c025c0f40c5c168c3d030585c3d850039870040802140102008100418020402c3d830039830041802040686106064687202170217c08b81035830581a818588c3503058b86a060643203006206007a02325c168197992e2701010d0a4140432298319068a60c1a0229030d62046462061a04c852061a046452060d026453024a04325302
private def p_x207 : Point := (75,⟨[37,127,383,547,557],[],140922345791651,48,558⟩)
private def t_x207 : Tree := unpackWide 83 0x1a510a002520616034d20c4459da32e8125034a60c004a414004a21c945c2509a4283578b17028345859120a05cd2042e052c8300a2d030102881068b0b214020b214002610600b348105c08b20c008a60c040a204011a64620a05c08d20c0b0690a2216233781170586a0201a14d20c028d1a818285c3505170a0b40c2c0b20c5c2dd8ba048c285c6c02469468b7a358106468620a194a3408c41411462c6a0a02c88d40c84051a818541635030b05cb40c8cb82cb404bc0b223d032d46028f40c425cec5af3e830b02e6a06465c0b3501171d010f40c1603c83170b1d5e3d810b1186a02251709427a0202483068420e2216945a065ed41468d60c84b8586a0a4654585b060b05c022e84583583059506d0623090dc040b1241800944180b1681858b8940444584a060340944382c1641858168180204051a2d0123761468b40402c85118aad2d8302c4a0a1a0840c165c4b023a0b170084975e25010b01a6a060a948c5c0605c5a02
private def p_x208 : Point := (77,⟨[37,31,127,137,191],[2],8816510032299,44,192⟩)
private def t_x208 : Tree := unpackWide 114 0xaa9768d0253164a046b1148780d21070106904182c3906222c3c024a0d21810152d0100b20c048d2d8500d29030b0490616341681978b1917408008c41402903004283408510600230830058f2042d2a322f46b02160350323160b604c46804a42c128d290d0680904280a1641858b88cd40c058b9a4182c0d4140166a0200810d7a064a529830b828b2040aa12d850104280854940c2cb84b023a1116c08092a5a06009350300a40416212d010d0430a1516250100842060485a020b05902094694c080023204420a024830344206028940c009040988d5522030e8b1280834940948080204240d2c8501902620e0d3214c08034853b024a9a8280814428b88c2cd60c058b9a81802cd604168c5cb60565d81254f80424642d015f6221026f0222242581191a0442060d02144282cb85a020d024a520219014af4c41c043464a614222c8cb604010d290331010d2a010581a690219014af4c40434c814a42026206950080a59264520e0013107000984380c8131811904a04e60c01a390301a18828081735830b81669060588cd40ca4b8166a0611160d20c05069060013083170166c0202a1e8082816c08004c60c2c034f40c018428110d80414683a6a06051a3a1f008b855027c02016408043252024606bd35810044102
private def p_x209 : Point := (77,⟨[37,31,127,137,383],[2],17679179802987,45,384⟩)
private def t_x209 : Tree := unpackWide 112 0x40d288903204a42c0011a00948380464520e06404c61c0b809ac080d0131052502c64f4140b17763d030b0b90af928b0a0b8e154a7c0600830810585c8cf804328e166d0601250c41462049463066a4a348c7b060342c790a1d0d0b1e819788808f51a14110b0ca281848118d45810b81622828080c90404542c08a060901140c01021652322e460100494c4e40402c83112f392f830282d0300d1881888163483089d058f60c0a440f60c0283c8300a0f2042c034f40c01a428460d60c068c988180b909e80808d03105028d761ac18015e727b0653043519c9f41844161e42845485909f019d84409458700a192e8a020b08845030028f20c01061601ec082c444a8d14140b110f60402864ba281808c68b46032302e048c060101c40a988a90b214603014e82a8c0602209458317074168b06120114040a35d83d81001518585a02004808c8a41402c83118b0b40c64b82e03068b0b40c5c041a8182c0d20c5c2c726b02011914818ca50d1481865e8d14c0801a03469061700b1350502c2c830102983008b4be0434587589b018881094da0c0a0c9ac1868013105251a0098c18baf020c9ec1888b03503170a461a8182c5c35032917161a81844a435830141a81801c8182807906052204503014089062e0a46ed2516048c69da8813e010d553204a60c02108080414809281321a52061a6408c4c4049408346202
private def p_x210 : Point := (67,⟨[37,127,191,733,991,4603,8191,48991,131071,524287],[],21267648406789193594389883615166143029,125,524288⟩)
private def t_x210 : Tree := unpackWide 89 0x16bfafa30217f0b558900075fe2cbaf55950b046448a0a05e16469a0a1d83a04ba70680b0b91a6c18b978ec15180c162e0f8040b81489020041c40801071020340271020041c408680b474581002cf20c02c3d01023948b4d8305f3b1d16ae06248b05c9b060171645050058f21400b3c810040858171140c0163d816b17c742d341c16170f60c02c6a025f1dd31147558500584d030118b765d3604231d9704ab4280b0b91404341623474e811d85e168a0205f3b169c0a0ec8d4c5a6c3807459ec080b82d140c02c8cfa0405c58f404005a2418005a680800d4107000481020170a7a0605c0a4481000281060022990201a8b458701785a28182f02cba681802d1af1a9e06000491028e1191167d062305e35160401d1689060531d169a020b0234583005cf404005c72eaa0a0472f169c0a01731169a0a162e07a06004308105c0b8ebd360400b2241800b2e9a02014dd8b558300465d360400bd65d340c0ca8e38b4d87008cba2c0802e7a020059ec080037ff2e2d1aac180462d140401716bd340c00b2281801040c0083c83178b88c5a2c1859182e46050160f20c02038810160890600050204023164d010b017468a02
private def p_x211 : Point := (68,⟨[37,127,191,733,991,4603,8191,48991,131071],[],40564897483228067059434782123467,106,131072⟩)
private def t_x211 : Tree := unpackWide 74 0xa62814214e09000414a81140c8efa9121da3008b8542045033b168ca8a68b06177605d34785091185c8a02465e0b8b45830016890e08c5c5d34501008c5a281805808bfced360c00b3c8100bd18b4d01088025341d045c48768a060235e2d1814531a97468b0e0582e8d14240b82cf404149705a2c0868059e4285af05cd6140166a0222162335830282d030145cbc0402c88f41417029ac0801519ec28020400b3c8300218408010710a2f0b07a0202c1e41919a8b3b9f00823059e4181182d14040b86b02005bb45030bc05a242811a62d19ec28004c20c17059a818160d20c020610600b3481002cf21423044f80c01023a5e029e818140d20417a382d34040a8462d341c002bff2e251a6c48178b8b4505017762cf80402ef8bc74e010044f4051c3b093e81002e3974d833b0bc2e8b0a0d00471060b82d7916041a008e20c1702c8902012174481150481320c2abc243e01054118b4d050120ba240908a83b169c02
private def p_x212 : Point := (70,⟨[37,127,191,733,991,1531,4603,8191],[],9671696420823849310020457,84,8192⟩)
private def t_x212 : Tree := unpackWide 140 0x642c252e8b0e02a16790a2f10891141c2e2c08a1202c46ed140c0165cf60c2f0e973d83002184180587902008563eb458102c0f4045c2c08a020b01141c0b08dda28282e059e83802cd41401020081014973d8500428020c01020009c40804459e4180222d14040b82cfa042305973d8302c6a8cf80c01a64060083004080204040204085c581e818b8581e8091c70b2a1ec0895142e751a2400100868720e0121e80868093487010683883058a83d810049a818090d2042c681ac18c80868c60c00461060b848d2042c0a88a06462ce4554d1e041682c8a283928420a7b0e01420a9ec381a2435010501a418442435010024f40c2c2a0f40c02469024604e4154589034243d030040e20c8494583d030020e414010e02030810040800240810160f60c45181b4081502d120cec04173d8308c0b3d030b17250fc0c0586c020a5c421e81844121e8180a0b9e8085c5a0945030b172d11a28197918b151ec0802909ec18580d20c8c5af151b0082d059146033b014214d87008682041918122f450305a30bcba30180b089ec08580448302c5422418bc58aa3bb46010b424154e0329048468a0600b4645051180b5fd1dd8b470700168a120021c408059191204016464c810004e20c05c58f4040222cf41400138830d02d49b80801644830d016d4fc040b5346bcfc0c0586c020b8167a022e1680a9b060b04445810b1939113d0317637408ea2a34282c112d4505230b054f40c5d18093d0305975e843e832305af2a3e012300a5a8a061702485140c442c0f4041664153c8323762d2d1153e01009a54c6b54d850c400a94d050d4c9680a301858a4844583170d484fa0c16054f20c0d0e84a28288c11094583068022040802111140c8c021123808bb2a8805aa780832314a05040c5c1caf028b02
private def p_x213 : Point := (69,⟨[191,733,1151,1531,7927,8191,9397],[],38686192680237901965050579,86,9398⟩)
private def t_x213 : Tree := unpackWide 132 0x35812f761f028022317450714bb0588a0a01785c91a70580b5e9a469a0a0bf582d1a14016690201634810bfdcbd30b4d8505305a2c081d9785a681802c35140c010202c112041d8e95128d0e0029e82802040022041805c59e808024b9e82800b450100418b8b461680800a2e9a0a0083232e0b0f804940d00a0818580790646161736030582e69020171646010168ba2c08228c164587002081020161e818480790202c11414008388101008106000a541030b1854cba2c3806425181400b3d030b01b4080042fe072a34e83000481020059e41800b4501002cf60c0093d0500408009458120d30b2e22828757848b9181c0583d0500218408080710202c11414028224080804081014b83d0300b0f40c2403c813b1d5e122e4e0904458324d8723800a34d8505c02d362403a5c2d380c2c0448a0600d014083016232e8b060059ec18002710600810028ba24185807902082eced3169b0e011164485017052280805c149a0202305a70181d85a097568100e972f16aa0e03b222c9e02005899025e02e169a020088b448700428020c01020005020408c2e8f0201491169a023b00b2e9c060082541050004e2140023881005c2a280888a6d578b4605005c5a2818582e2345030591bb2ebe8d0200e97169a0a08c5c2d16042c118baf4d0505919d9713a0c2c17462282800241030002810200b2e79060059f00978b23a65e091c040288cba2808480349a0217058450502c443d01150b0228085c1609a0a46162209b022a160268088c14b8458305c1622818aa30b045010b9a0ba31340cec5d9d62e8c4d810348c3d030ec5c3d8300b0f20c178588a0605c164505004080587a02
private def p_x214 : Point := (63,⟨[733,991,10651,12241,16381,131071,388111,524287],[],10633839458833048684255183679390687027,124,524288⟩)
private def t_x214 : Tree := unpackWide 122 0x4889445090445822428bc88b461140c230a2e228291c5c2cbd1814089185a282802c5d140c0222cf604000a04180462c9a0a0b816ed1e0c0583d012f023168c02460882d121c162e0fa0c5c03d05058113d010580f40c2e2c0ea30085c8cbc2d18042e460a23018162e1160c8c0588b06172d04603170243a8a020b82cbd140cbc3a162e8a0a170287a060073021700b448302c08a060041030041801024408bbb1d16bc45010151869da2c282e210b450551068914a30285416e4450700b2e8cf40c02cb9ac080b918b460300b173d810b0153d030004e2042a05b9134240168d7a28182f462c7c0208e5cbc5a70182f462c46010b0232a8b0600050204016548a0a0049e4080124483068190282061a02073060b035010b2f5d2a048ffc51c0c11a889230180165d141c01020011c40800471020e975e044583298083fc59da346830bc245c8a0a05c2c45870008821202c2e790200810461623008230589c023a0587c02016467b060073060083004085e122f651c042e0a3222828166a8c6914140321a82060155eed1a0424b8642283800835040c05c1689062e00b458102c1a468a0e170462d140c2c5c17a2c180b0450300208180204bcb846168a06168cb83b460305c5822c18010414000a0408020c000522040022e8b0600b234583000481060004ca4808160d1140c940086a081805c2d120c5c8c05a340858b97991140cb4168c688b06150584505024232e8d0600b8b45010b00ba282800b4481001689020d014a3241030b170648a0602c1a448310af1701768a060a8584483230aaf16ec8b02
private def p_x215 : Point := (64,⟨[127,191,733,991,10651,16381,131071,391711],[],40564956638792084173488435465517,106,391712⟩)
private def t_x215 : Tree := unpackWide 112 0xa742a114141125121341c088b0890a04458450305c1422828058460325188d32f48402059704501175e1d1622c082e8c08a69b0a520a1d8ba6c48142f2e4501028a65cbd3614c45317168e020282e45810281722818b8059160c00ba301800b450305e02d3a04220a768c8f0205970469a062e2916a6769b0617059191604055e341360c0230b4d0d05c585e8b0602d68460300418020423167d765d381405dda62f4e85000881060059e818002710200169a0e00119248080165e8d5404016228080b08d140c00ba2c1800b4503000b4d0102e0b228094dd846169b0a0b8b0bd160c005a2428020c01a044881000b4d0105c178b4d0900165d341c006814881025005240c05a05aac080e4165d56040592e8d38240e48c5a2c280a82d1204042164d010104b8b4e8700745af4e83000aed380400e8b5eae0a0162f2e9f02000b1d5804005a2c0801ec18020c002204080822cba6818041165d5604058468b06002d1414005a2818000a4408023169a0202cca8d7a6c180587b020059120c0b8b17a2828058460300168b0202c828d160c029168a0a00e8b45830002490300408029169b025ebf1c46169c020882479062a0a321e818c8946811c8282c5c1e8280587a022e0b07a02171d161e8185a92eece87c060891851e8280a2e1e82801c80858231f81802040283c831711858f40c8c585c3e030580f41400d3a830040801cc18020c0102
private def p_x216 : Point := (72,⟨[127,191,733,991,1531,2663],[],18462656845850993591,65,2664⟩)
private def t_x216 : Tree := unpackWide 108 0x46160d40c462c1b01868b0358500818c2858129ec2804c41a720600988350604946a3864f6140462cf41c76471c2cf40416111a8085c0b1e82846143501238288cf404024a0d3903004bc1a8a0200830b04a6d021601e4282c07a060232129c82804e4467b0e054167a0a00850011a4085918d0d4040c8908a0a0b8b07a0a171607a0a1601ec18020401038810b462e0f60c465c2c3d830040e4040d02081062f11a38b450505c16768d060059e828020402e168c020b8167c020b80b44870b6a2e423d85004c8d0e4140023c83092e320f414bc2e38d233e07017163d850034e41c00138830b88c248a020083000281020009c41803405040402cc8f60c00e40c0106004102048c2e2c3f050068e42400238830b812428a0a008100408020c001204080047106000904040023883000481020b01e82801c828020c00820408020c010201a1c81800871060011040411970b3c830b05c3d830058f40c01a39830010e2040b0d0f40c1781173d03118b8b0f61405414f4040b0c8f61401a398500408020401a39830008e4042c46343d03210b810f40c2a160f40c2c05cf41400b3c81002cf2040010029783dd1d55a0b4f01230192e46e0206d10c9f408b8b07a7b02
private def p_x217 : Point := (65,⟨[191,733,4603,6121,7933,8191,18793],[],1237953447456773100226260067,91,18794⟩)
private def t_x217 : Tree := unpackWide 126 0x94e9707a0e22020450702804c890472f16353a1411c6a2d361c016bcb9340c2c05cea3428170b1e80802040be9bb3a35360c02eed1852a8280168cba70085817768c9b064a5c05a3458306805a300811af1747810b00ba24085ce82c26828483b11329b06017462d4a6c2802c4587170023d83008082061608c45830582e2240800435041c0b82cf20401020bc022e9d020009c8180c805080444059aa3018140c91c0c00e40416440ea54d0302c891cea54e8111b50b859340c2402ec5341c017028a020178b1a9b0a0b170448505e2c2e4d830c519105934042c17233d031182c5cf40c0442cf40c068b0f204008902047a62d2a6c19d817462c9a0e0b3b171161c00438850bc165cf404016224082f0b1161403404e41402c3d030b23088fa0402e028d0203404410500b0f20c016230080b8089b020069e81806809c81805c05160446178b928a060597991f018582e1e82802c45010b02e3d830081a38811146a616828c06052e764a46830160f40c2c0b8f40c1605dda3c08a4170b268184805d8a68288e174605160402f163536144601a8b0a0581745030b05c3d0102c05d341400434810216322e11404008902010102145c1408a0216221191804340808106168c89784501110203d0902e163d010b222f23234383400902240722c8a2818b80e9e80801655160400b2a8b020b8171d1a0c00b2281823088b45830170293404040d0810e0b462e2d45810585c22808b8b5e46116042c2317228280b85914042cbc8c5c8a0602e168d140c0942cf40402068e4145c140f40c2cb80f40c2c03d83005973d011705118f6048c8815e0fc041d2e0f80c11160f40c5c0a08a060b01140c043408102
private def p_x218 : Point := (62,⟨[37,127,191,733,4603,16381,63463,131071,391711],[],41538448761956632255044624285695641,116,391712⟩)
private def t_x218 : Tree := unpackWide 117 0x1a001490700d00a0429082e0b4501090e970f404247617974d0701705a2419aaf22470b4605088b118f404222c08a0a1602e4487004185c23167d0600810016890a0009c408005a6808b88c164503058b85e8a06016467b0600b9ec180167906002d14040503d030038830040e214010d0e40400820409688c47169b0a02f0b4505011af168a0205e8c2d140c4605973e01592a160217f2f769b06290ec2d14141105af22818050b9f008225e2c4505118165cf80c0222cf22401020011c82802e2d16040102011167b0600291404011168a022305c59e81918b82c7a06170b07a0605990d60c03464060023083004185807c02122e8c1140c0b2e1da28191911d8b1141c160ba33f031706a2cf61400b3c8300b2e6a060462cd4140102002308300b2e810004e2140583d0100168a022e118b6b4587005af3d85002cf20400d3983004091865171d182400a2e8b0a0178b4501004080462d12141197c5a3c08118169b02035165d142c0885bb3d01002cf414460aa63f0101105a280802140102008101a8b2e8b060bc3a169b0a002d120c002208080167a0201a8b2e9b02017467b0a01a54060081005973d0301a8b2e8b02016768d161400b468c0a002d120c002d360400b3c8300168a0205916ed160c0bcba33f830041802041611973d032302e2cf40c2e058f40c0b4a423d8300118428008d31010008d390117052f08b02
private def p_x219 : Point := (65,⟨[37,127,191,733,4603,7933,12241,16381],[],1237974353398438406970564691,91,16382⟩)
private def t_x219 : Tree := unpackWide 133 0x64068b4509175e2c463d8302c0f20c1797163d050462c6b0208c59d9e818f42e167f060c8baf37830041800869cc080211a94709000a8b0603402710612465c35814d1781645361c04e812a2c480d005021c02c3c81210b8ec5a281822059e4380310300418b88c5978080b8b1e81802c7a0601736030041802040163d05002cf80c2c03d0317848b91a2c09180b1f40848e97179e808b829187b060b3a2e1e82802c790a08c2c7d020059e4182c5c1f018340c814010610200830120f404110b0f2045c140f40c16745c3d051502c3d0100b0f20c0511973d830014f404110328a062e178051614160b8f40c8578b0b8f604b4588c2e8a061201e4182508b979f808002520b062aa12230a7606a6c294ce8baf05a70081602e990a5a0b230ba6c080b3a5c45032f3b1674b88c025eecea98b09c060b2e4609a06120bc2e9b0601705a6819180b172681804321a4083190201a820a00050204000522045c1404c8305972304d031502c2f4d0114b58b004efec55a040b83d050b05c690a01030870b00f20401022a044635810b320b8f60c0163d030040828079062e1404601171d874f40c44581d3d03230a9408a30185c015140cb42c0ca2818b8901e4182c171e818e85c2c7a022081a2d160d04520b9d4d850050890a1a3a051ec28b8141140c2cb8462281908597971140c12173b468c0a05c1645850762c94fc0402c3d8300630600830020d388100588b06160b845830058f60c00f60c0106002d12040503c830b00f20c5423163c8305c2c3d050160f40c014b8f4040b08cf40c2e230b3d034717230b3e01171d0284d810b074228a065e2e68123ff73a114f010366802d5360c009d08a06469a02a47c02
private def p_x220 : Point := (70,⟨[37,127,191,733,3061,3967,4603],[],9450230798540037512569,74,4604⟩)
private def t_x220 : Tree := unpackWide 131 0x34e61434bc9204fa148c080d3d850b461246a302864581e8288c88b07c06058112140b232e2282802cba94501017168c8a060162e751a0c0c69853f030008d3a83004082c5e8cb9141405c58f40c02c5cf40c002610201716450302f165c8b0605c167a0200097622c3d5e8a0e0028cd50946a0c2802641c83834041c82802071022e46021160496999220fc14168c1722818a85847ad1a142302c8a0676160baf4703118585cf40c010600050204122e0f4041a020e4141aec283e032f0b461723008586bb179160c5dd80af08b060b174611804d63809d08d02068322d140d941a0c8b4e01092e940f60c0b320f60d2464683b030020e40cc4940420c08297035030b1706a063a2c0d4140d0620a220507a065e15182e4501110506a060501e82858079020680471060b82c790602c5cd20c0586b06008500408020422641b018020c40c0283d81010c81a820a222c461ec185989187a0a0b0b87b060c8687302522d88b87d06009487b0e4a64341d01802141a040e20405822408010448702a302a8a0211014448502a302e8a06460a5c6b251804bc1518174d0502ebf042a54d832f2fa39d2e05361cecb8bc163a28285c5af119e8088c5bb2995450302c8c2e8a063b0b82d140c2f0b08a0605c1ec18058790600b11404471c5e5c0a38088c3b222c9a06225eec3a2d16045d182c1320c8459701340c2a160ea54d03054591cea54f011752011d136047638d290fa0c0a110f2140abc443d830012890605e2cb9182400aecf60464008e214160a9a8082c5c35030482d0300408ee0247f2f7d68b4f07000281060161e808012ed1404016228085e17167e02760abc4446030460a22818170b77ad1a0c00820408b8b3b065160464004e40c5d7855028d02
private def p_x221 : Point := (74,⟨[37,127,191,383,733,991],[2],577551675551676633,60,992⟩)
private def t_x221 : Tree := unpackWide 124 0x34632409882859704a7b06460027a120251a7b0600c214942aec59a8297a30b8b1ec485c588cd6042e2c463d030581a8085c58348502c2d013b17168cba04160b8f21c0b06a02058b8d40416232e3d032305c58f60c2e0b337cfa043212ecb9b808175a1e8085c009e83816192e7a0a00b227a0e00b35010b727a226d060049e42834025e7a068a76128cb9e82816c48cd414016690a00b350301a0138830161a40808c59e808190b348501a166a060ba3021e818058dc040642cf4045d691c58f4141655186a0a0245a0a0685206004510617058d6040d0a40c008a20c2e0b1a808092e350300b1a819788c5cd80c004610600b1e4082d0979735830122e6a0600b350300d18818020c01061022e8d698849ec08b8118545830580f40408e345a2c18002a5160c19034e40c5c521b0080020b06c020009e42a48b8aa051614005118623514140b83d8500d0e40cd68c7be2e238080b07a063d05af1160401902820600640a680828b835810b4601a8a060ac4b81ec181607a060a2e07a0a05d687b0202c1140cd7e85afa223408064a5323105002495e991a31850132c46a5188380528d323105010c868e41c340864630a02068c41c4644586a0201068c60cc46404620625008c604f40c90d18c08445834810d0c80bd39050b8b064f2041a3202f4e80416034f204343204a40c3408c8a40c050b204043528c8e41c64086a518c28c8daa0528c81411161a4083408c8c40c170a1a4084458348119014a1a390502c193c810c814a1b24e6040203881190d012883191a0528a20c1a0428810c4c8daa6402
private def p_x222 : Point := (75,⟨[37,127,191,367,383,557],[],18058928104126801,55,558⟩)
private def t_x222 : Tree := unpackWide 116 0x52864c40c01a620632004c414190098828084519c9ec583b84167b1216119681802140102008102c8c6a0a008302c2d01090490200830104106010520205cc8b350101598ec4a9b43811165906171616809245c0af368700434a40c0d0128830b034b604011a288111190b2d011702cb40c2cb8e8b40c0102ee010bf852e5a8b122f0287a0e058350300098418024d40c04458f4040b0690632340851020b808d8045d782c3d0305c046b0605834830b01a8180204bed62c2a8a12077082d162c2cb85e6a0600b348702e8c59b028010d30810010d38830052e6d02004308300b0f40405c2cf4048e16463d850d05a31a818042e350300b1a418b91858da04245c2d01004180114428342c590600868c60c010600810682c69026b054a0277f3e8300690a190b0d404058b40c5cc8bcb80c0234288302c686a0202e6459e80858b81e4180b1735830b8166b023b170a0217fd68e1202f127a0605cb459ec18059641802cd6040b17233d03004185c585a02058b87a06168c0b9e8182e059e40816079061602e7a060059e4180bc49ec2808cb9e81858173501047462cfa0c5c23166c060b05d79f0085e0a2e7b0602c348317460b1ac085f161545050b00f20c00261061702cd6040975893e8100b1a4185924baf3601001184185af312e35010162d0300d3262061d5e765cde042c034f20c445a306a02
private def p_x223 : Point := (78,⟨[37,23,31,127,191],[2,1],4440432060063,43,192⟩)
private def t_x223 : Tree := unpackWide 82 0x1e811b84a444aa646b129110109469884800206409883800a8c06bd3d030b802c4f6140b06a0602094ca0c018c18080c60c2c094f60c64080d39050087a34e60d349431028c06170412a34603172903d830580f20c5c2d4c729a34083588014103230d1240a2c0808114a7c0a0a0327b0a0048d0013905251a004e60c5d7810328b06222d181e818b852307a060b1707a06522e2c1e8184407a0653225e1fc0918d76005180400a64f60c64797634fc0c646818c080a486bd3105008c8a404c4081a63023205ec9c234c60c5d1818e313d812f020cc93d0124d5c204a8140b0b4043d9234a60c0106160348124991a04a61434640b129050040808144080204f6a8d0294a42c652434a604128d2903001288301018408683252063234c6494c0a4994a04694818c808d0c20c02061027a958811b54c40c010201a5102005294c08c8025202128d32520232491a94c41c1a0b1a408340a348131335768d4a6402034094c1800944084a34094818011440988052948081a05e94809e928d0252026201325202
private def p_x224 : Point := (79,⟨[37,23,31,127],[2,1,1],69745006179,37,128⟩)
private def t_x224 : Tree := unpackWide 79 0x190295890858940bd2113000400a6202420a034841c16128080214021041816645a060345306004510616068d6042c0b204009041868025202008106814a421e008821c0b12408162481004c90808c834840c1a0241061a02144084a3484146588690c1801208300b2041902410603459021a1921050684206008820c058b2041a324202008d208518811a42061a62052950086bd4a05894808340a5210325011af4a40c01026324681148081a0484140102008101040802948404014a42023201210100243409921093d311a04a62c3201290503458b20419aa04a8044a0234a60cc46468129830022881614a646c9290903428810640b1298125190129011e991ac4a4041a0a2043202c4a40524340908289408d21011e811a420602081008d324202f234099218161aa6408d29091e808d29811e813234a404008a2040d0228810c814a4202
set_option maxHeartbeats 4000000 in
private theorem ok_x0 : check [] p_x0.1 p_x0.2 t_x0 = true := by decide +kernel
private theorem h_x0 : Closed p_x0 := join p_x0 [] t_x0 ok_x0
set_option maxHeartbeats 4000000 in
private theorem ok_x1 : check [p_x0] p_x1.1 p_x1.2 t_x1 = true := by decide +kernel
private theorem h_x1 : Closed p_x1 := join p_x1 [⟨p_x0,h_x0⟩] t_x1 ok_x1
set_option maxHeartbeats 4000000 in
private theorem ok_x2 : check [] p_x2.1 p_x2.2 t_x2 = true := by decide +kernel
private theorem h_x2 : Closed p_x2 := join p_x2 [] t_x2 ok_x2
set_option maxHeartbeats 4000000 in
private theorem ok_x3 : check [p_x2,p_x1] p_x3.1 p_x3.2 t_x3 = true := by decide +kernel
private theorem h_x3 : Closed p_x3 := join p_x3 [⟨p_x2,h_x2⟩,⟨p_x1,h_x1⟩] t_x3 ok_x3
set_option maxHeartbeats 4000000 in
private theorem ok_x4 : check [p_x3] p_x4.1 p_x4.2 t_x4 = true := by decide +kernel
private theorem h_x4 : Closed p_x4 := join p_x4 [⟨p_x3,h_x3⟩] t_x4 ok_x4
set_option maxHeartbeats 4000000 in
private theorem ok_x5 : check [] p_x5.1 p_x5.2 t_x5 = true := by decide +kernel
private theorem h_x5 : Closed p_x5 := join p_x5 [] t_x5 ok_x5
set_option maxHeartbeats 4000000 in
private theorem ok_x6 : check [] p_x6.1 p_x6.2 t_x6 = true := by decide +kernel
private theorem h_x6 : Closed p_x6 := join p_x6 [] t_x6 ok_x6
set_option maxHeartbeats 4000000 in
private theorem ok_x7 : check [] p_x7.1 p_x7.2 t_x7 = true := by decide +kernel
private theorem h_x7 : Closed p_x7 := join p_x7 [] t_x7 ok_x7
set_option maxHeartbeats 4000000 in
private theorem ok_x8 : check [] p_x8.1 p_x8.2 t_x8 = true := by decide +kernel
private theorem h_x8 : Closed p_x8 := join p_x8 [] t_x8 ok_x8
set_option maxHeartbeats 4000000 in
private theorem ok_x9 : check [p_x8,p_x4,p_x5,p_x6,p_x7] p_x9.1 p_x9.2 t_x9 = true := by decide +kernel
private theorem h_x9 : Closed p_x9 := join p_x9 [⟨p_x8,h_x8⟩,⟨p_x4,h_x4⟩,⟨p_x5,h_x5⟩,⟨p_x6,h_x6⟩,⟨p_x7,h_x7⟩] t_x9 ok_x9
set_option maxHeartbeats 4000000 in
private theorem ok_x10 : check [] p_x10.1 p_x10.2 t_x10 = true := by decide +kernel
private theorem h_x10 : Closed p_x10 := join p_x10 [] t_x10 ok_x10
set_option maxHeartbeats 4000000 in
private theorem ok_x11 : check [p_x10] p_x11.1 p_x11.2 t_x11 = true := by decide +kernel
private theorem h_x11 : Closed p_x11 := join p_x11 [⟨p_x10,h_x10⟩] t_x11 ok_x11
set_option maxHeartbeats 4000000 in
private theorem ok_x12 : check [p_x11] p_x12.1 p_x12.2 t_x12 = true := by decide +kernel
private theorem h_x12 : Closed p_x12 := join p_x12 [⟨p_x11,h_x11⟩] t_x12 ok_x12
set_option maxHeartbeats 4000000 in
private theorem ok_x13 : check [] p_x13.1 p_x13.2 t_x13 = true := by decide +kernel
private theorem h_x13 : Closed p_x13 := join p_x13 [] t_x13 ok_x13
set_option maxHeartbeats 4000000 in
private theorem ok_x14 : check [p_x13] p_x14.1 p_x14.2 t_x14 = true := by decide +kernel
private theorem h_x14 : Closed p_x14 := join p_x14 [⟨p_x13,h_x13⟩] t_x14 ok_x14
set_option maxHeartbeats 4000000 in
private theorem ok_x15 : check [p_x14] p_x15.1 p_x15.2 t_x15 = true := by decide +kernel
private theorem h_x15 : Closed p_x15 := join p_x15 [⟨p_x14,h_x14⟩] t_x15 ok_x15
set_option maxHeartbeats 4000000 in
private theorem ok_x16 : check [] p_x16.1 p_x16.2 t_x16 = true := by decide +kernel
private theorem h_x16 : Closed p_x16 := join p_x16 [] t_x16 ok_x16
set_option maxHeartbeats 4000000 in
private theorem ok_x17 : check [] p_x17.1 p_x17.2 t_x17 = true := by decide +kernel
private theorem h_x17 : Closed p_x17 := join p_x17 [] t_x17 ok_x17
set_option maxHeartbeats 4000000 in
private theorem ok_x18 : check [p_x17,p_x16] p_x18.1 p_x18.2 t_x18 = true := by decide +kernel
private theorem h_x18 : Closed p_x18 := join p_x18 [⟨p_x17,h_x17⟩,⟨p_x16,h_x16⟩] t_x18 ok_x18
set_option maxHeartbeats 4000000 in
private theorem ok_x19 : check [p_x15] p_x19.1 p_x19.2 t_x19 = true := by decide +kernel
private theorem h_x19 : Closed p_x19 := join p_x19 [⟨p_x15,h_x15⟩] t_x19 ok_x19
set_option maxHeartbeats 4000000 in
private theorem ok_x20 : check [p_x12] p_x20.1 p_x20.2 t_x20 = true := by decide +kernel
private theorem h_x20 : Closed p_x20 := join p_x20 [⟨p_x12,h_x12⟩] t_x20 ok_x20
set_option maxHeartbeats 4000000 in
private theorem ok_x21 : check [] p_x21.1 p_x21.2 t_x21 = true := by decide +kernel
private theorem h_x21 : Closed p_x21 := join p_x21 [] t_x21 ok_x21
set_option maxHeartbeats 4000000 in
private theorem ok_x22 : check [p_x18] p_x22.1 p_x22.2 t_x22 = true := by decide +kernel
private theorem h_x22 : Closed p_x22 := join p_x22 [⟨p_x18,h_x18⟩] t_x22 ok_x22
set_option maxHeartbeats 4000000 in
private theorem ok_x23 : check [] p_x23.1 p_x23.2 t_x23 = true := by decide +kernel
private theorem h_x23 : Closed p_x23 := join p_x23 [] t_x23 ok_x23
set_option maxHeartbeats 4000000 in
private theorem ok_x24 : check [] p_x24.1 p_x24.2 t_x24 = true := by decide +kernel
private theorem h_x24 : Closed p_x24 := join p_x24 [] t_x24 ok_x24
set_option maxHeartbeats 4000000 in
private theorem ok_x25 : check [] p_x25.1 p_x25.2 t_x25 = true := by decide +kernel
private theorem h_x25 : Closed p_x25 := join p_x25 [] t_x25 ok_x25
set_option maxHeartbeats 4000000 in
private theorem ok_x26 : check [] p_x26.1 p_x26.2 t_x26 = true := by decide +kernel
private theorem h_x26 : Closed p_x26 := join p_x26 [] t_x26 ok_x26
set_option maxHeartbeats 4000000 in
private theorem ok_x27 : check [] p_x27.1 p_x27.2 t_x27 = true := by decide +kernel
private theorem h_x27 : Closed p_x27 := join p_x27 [] t_x27 ok_x27
set_option maxHeartbeats 4000000 in
private theorem ok_x28 : check [] p_x28.1 p_x28.2 t_x28 = true := by decide +kernel
private theorem h_x28 : Closed p_x28 := join p_x28 [] t_x28 ok_x28
set_option maxHeartbeats 4000000 in
private theorem ok_x29 : check [p_x28] p_x29.1 p_x29.2 t_x29 = true := by decide +kernel
private theorem h_x29 : Closed p_x29 := join p_x29 [⟨p_x28,h_x28⟩] t_x29 ok_x29
set_option maxHeartbeats 4000000 in
private theorem ok_x30 : check [] p_x30.1 p_x30.2 t_x30 = true := by decide +kernel
private theorem h_x30 : Closed p_x30 := join p_x30 [] t_x30 ok_x30
set_option maxHeartbeats 4000000 in
private theorem ok_x31 : check [p_x29,p_x30] p_x31.1 p_x31.2 t_x31 = true := by decide +kernel
private theorem h_x31 : Closed p_x31 := join p_x31 [⟨p_x29,h_x29⟩,⟨p_x30,h_x30⟩] t_x31 ok_x31
set_option maxHeartbeats 4000000 in
private theorem ok_x32 : check [] p_x32.1 p_x32.2 t_x32 = true := by decide +kernel
private theorem h_x32 : Closed p_x32 := join p_x32 [] t_x32 ok_x32
set_option maxHeartbeats 4000000 in
private theorem ok_x33 : check [] p_x33.1 p_x33.2 t_x33 = true := by decide +kernel
private theorem h_x33 : Closed p_x33 := join p_x33 [] t_x33 ok_x33
set_option maxHeartbeats 4000000 in
private theorem ok_x34 : check [] p_x34.1 p_x34.2 t_x34 = true := by decide +kernel
private theorem h_x34 : Closed p_x34 := join p_x34 [] t_x34 ok_x34
set_option maxHeartbeats 4000000 in
private theorem ok_x35 : check [p_x32] p_x35.1 p_x35.2 t_x35 = true := by decide +kernel
private theorem h_x35 : Closed p_x35 := join p_x35 [⟨p_x32,h_x32⟩] t_x35 ok_x35
set_option maxHeartbeats 4000000 in
private theorem ok_x36 : check [] p_x36.1 p_x36.2 t_x36 = true := by decide +kernel
private theorem h_x36 : Closed p_x36 := join p_x36 [] t_x36 ok_x36
set_option maxHeartbeats 4000000 in
private theorem ok_x37 : check [] p_x37.1 p_x37.2 t_x37 = true := by decide +kernel
private theorem h_x37 : Closed p_x37 := join p_x37 [] t_x37 ok_x37
set_option maxHeartbeats 4000000 in
private theorem ok_x38 : check [p_x36] p_x38.1 p_x38.2 t_x38 = true := by decide +kernel
private theorem h_x38 : Closed p_x38 := join p_x38 [⟨p_x36,h_x36⟩] t_x38 ok_x38
set_option maxHeartbeats 4000000 in
private theorem ok_x39 : check [] p_x39.1 p_x39.2 t_x39 = true := by decide +kernel
private theorem h_x39 : Closed p_x39 := join p_x39 [] t_x39 ok_x39
set_option maxHeartbeats 4000000 in
private theorem ok_x40 : check [p_x38,p_x37] p_x40.1 p_x40.2 t_x40 = true := by decide +kernel
private theorem h_x40 : Closed p_x40 := join p_x40 [⟨p_x38,h_x38⟩,⟨p_x37,h_x37⟩] t_x40 ok_x40
set_option maxHeartbeats 4000000 in
private theorem ok_x41 : check [p_x31] p_x41.1 p_x41.2 t_x41 = true := by decide +kernel
private theorem h_x41 : Closed p_x41 := join p_x41 [⟨p_x31,h_x31⟩] t_x41 ok_x41
set_option maxHeartbeats 4000000 in
private theorem ok_x42 : check [p_x40,p_x39] p_x42.1 p_x42.2 t_x42 = true := by decide +kernel
private theorem h_x42 : Closed p_x42 := join p_x42 [⟨p_x40,h_x40⟩,⟨p_x39,h_x39⟩] t_x42 ok_x42
set_option maxHeartbeats 4000000 in
private theorem ok_x43 : check [p_x33,p_x35,p_x34] p_x43.1 p_x43.2 t_x43 = true := by decide +kernel
private theorem h_x43 : Closed p_x43 := join p_x43 [⟨p_x33,h_x33⟩,⟨p_x35,h_x35⟩,⟨p_x34,h_x34⟩] t_x43 ok_x43
set_option maxHeartbeats 4000000 in
private theorem ok_x44 : check [p_x25,p_x27,p_x26] p_x44.1 p_x44.2 t_x44 = true := by decide +kernel
private theorem h_x44 : Closed p_x44 := join p_x44 [⟨p_x25,h_x25⟩,⟨p_x27,h_x27⟩,⟨p_x26,h_x26⟩] t_x44 ok_x44
set_option maxHeartbeats 4000000 in
private theorem ok_x45 : check [] p_x45.1 p_x45.2 t_x45 = true := by decide +kernel
private theorem h_x45 : Closed p_x45 := join p_x45 [] t_x45 ok_x45
set_option maxHeartbeats 4000000 in
private theorem ok_x46 : check [p_x41,p_x43,p_x42] p_x46.1 p_x46.2 t_x46 = true := by decide +kernel
private theorem h_x46 : Closed p_x46 := join p_x46 [⟨p_x41,h_x41⟩,⟨p_x43,h_x43⟩,⟨p_x42,h_x42⟩] t_x46 ok_x46
set_option maxHeartbeats 4000000 in
private theorem ok_x47 : check [p_x24,p_x23] p_x47.1 p_x47.2 t_x47 = true := by decide +kernel
private theorem h_x47 : Closed p_x47 := join p_x47 [⟨p_x24,h_x24⟩,⟨p_x23,h_x23⟩] t_x47 ok_x47
set_option maxHeartbeats 4000000 in
private theorem ok_x48 : check [] p_x48.1 p_x48.2 t_x48 = true := by decide +kernel
private theorem h_x48 : Closed p_x48 := join p_x48 [] t_x48 ok_x48
set_option maxHeartbeats 4000000 in
private theorem ok_x49 : check [p_x48] p_x49.1 p_x49.2 t_x49 = true := by decide +kernel
private theorem h_x49 : Closed p_x49 := join p_x49 [⟨p_x48,h_x48⟩] t_x49 ok_x49
set_option maxHeartbeats 4000000 in
private theorem ok_x50 : check [] p_x50.1 p_x50.2 t_x50 = true := by decide +kernel
private theorem h_x50 : Closed p_x50 := join p_x50 [] t_x50 ok_x50
set_option maxHeartbeats 4000000 in
private theorem ok_x51 : check [p_x50] p_x51.1 p_x51.2 t_x51 = true := by decide +kernel
private theorem h_x51 : Closed p_x51 := join p_x51 [⟨p_x50,h_x50⟩] t_x51 ok_x51
set_option maxHeartbeats 4000000 in
private theorem ok_x52 : check [] p_x52.1 p_x52.2 t_x52 = true := by decide +kernel
private theorem h_x52 : Closed p_x52 := join p_x52 [] t_x52 ok_x52
set_option maxHeartbeats 4000000 in
private theorem ok_x53 : check [p_x51] p_x53.1 p_x53.2 t_x53 = true := by decide +kernel
private theorem h_x53 : Closed p_x53 := join p_x53 [⟨p_x51,h_x51⟩] t_x53 ok_x53
set_option maxHeartbeats 4000000 in
private theorem ok_x54 : check [p_x49] p_x54.1 p_x54.2 t_x54 = true := by decide +kernel
private theorem h_x54 : Closed p_x54 := join p_x54 [⟨p_x49,h_x49⟩] t_x54 ok_x54
set_option maxHeartbeats 4000000 in
private theorem ok_x55 : check [p_x52,p_x53] p_x55.1 p_x55.2 t_x55 = true := by decide +kernel
private theorem h_x55 : Closed p_x55 := join p_x55 [⟨p_x52,h_x52⟩,⟨p_x53,h_x53⟩] t_x55 ok_x55
set_option maxHeartbeats 4000000 in
private theorem ok_x56 : check [] p_x56.1 p_x56.2 t_x56 = true := by decide +kernel
private theorem h_x56 : Closed p_x56 := join p_x56 [] t_x56 ok_x56
set_option maxHeartbeats 4000000 in
private theorem ok_x57 : check [] p_x57.1 p_x57.2 t_x57 = true := by decide +kernel
private theorem h_x57 : Closed p_x57 := join p_x57 [] t_x57 ok_x57
set_option maxHeartbeats 4000000 in
private theorem ok_x58 : check [p_x57] p_x58.1 p_x58.2 t_x58 = true := by decide +kernel
private theorem h_x58 : Closed p_x58 := join p_x58 [⟨p_x57,h_x57⟩] t_x58 ok_x58
set_option maxHeartbeats 4000000 in
private theorem ok_x59 : check [p_x56,p_x54,p_x55] p_x59.1 p_x59.2 t_x59 = true := by decide +kernel
private theorem h_x59 : Closed p_x59 := join p_x59 [⟨p_x56,h_x56⟩,⟨p_x54,h_x54⟩,⟨p_x55,h_x55⟩] t_x59 ok_x59
set_option maxHeartbeats 4000000 in
private theorem ok_x60 : check [] p_x60.1 p_x60.2 t_x60 = true := by decide +kernel
private theorem h_x60 : Closed p_x60 := join p_x60 [] t_x60 ok_x60
set_option maxHeartbeats 4000000 in
private theorem ok_x61 : check [] p_x61.1 p_x61.2 t_x61 = true := by decide +kernel
private theorem h_x61 : Closed p_x61 := join p_x61 [] t_x61 ok_x61
set_option maxHeartbeats 4000000 in
private theorem ok_x62 : check [p_x60] p_x62.1 p_x62.2 t_x62 = true := by decide +kernel
private theorem h_x62 : Closed p_x62 := join p_x62 [⟨p_x60,h_x60⟩] t_x62 ok_x62
set_option maxHeartbeats 4000000 in
private theorem ok_x63 : check [p_x61,p_x62] p_x63.1 p_x63.2 t_x63 = true := by decide +kernel
private theorem h_x63 : Closed p_x63 := join p_x63 [⟨p_x61,h_x61⟩,⟨p_x62,h_x62⟩] t_x63 ok_x63
set_option maxHeartbeats 4000000 in
private theorem ok_x64 : check [] p_x64.1 p_x64.2 t_x64 = true := by decide +kernel
private theorem h_x64 : Closed p_x64 := join p_x64 [] t_x64 ok_x64
set_option maxHeartbeats 4000000 in
private theorem ok_x65 : check [] p_x65.1 p_x65.2 t_x65 = true := by decide +kernel
private theorem h_x65 : Closed p_x65 := join p_x65 [] t_x65 ok_x65
set_option maxHeartbeats 4000000 in
private theorem ok_x66 : check [p_x64,p_x63] p_x66.1 p_x66.2 t_x66 = true := by decide +kernel
private theorem h_x66 : Closed p_x66 := join p_x66 [⟨p_x64,h_x64⟩,⟨p_x63,h_x63⟩] t_x66 ok_x66
set_option maxHeartbeats 4000000 in
private theorem ok_x67 : check [] p_x67.1 p_x67.2 t_x67 = true := by decide +kernel
private theorem h_x67 : Closed p_x67 := join p_x67 [] t_x67 ok_x67
set_option maxHeartbeats 4000000 in
private theorem ok_x68 : check [p_x67] p_x68.1 p_x68.2 t_x68 = true := by decide +kernel
private theorem h_x68 : Closed p_x68 := join p_x68 [⟨p_x67,h_x67⟩] t_x68 ok_x68
set_option maxHeartbeats 4000000 in
private theorem ok_x69 : check [p_x66,p_x65,p_x68] p_x69.1 p_x69.2 t_x69 = true := by decide +kernel
private theorem h_x69 : Closed p_x69 := join p_x69 [⟨p_x66,h_x66⟩,⟨p_x65,h_x65⟩,⟨p_x68,h_x68⟩] t_x69 ok_x69
set_option maxHeartbeats 4000000 in
private theorem ok_x70 : check [] p_x70.1 p_x70.2 t_x70 = true := by decide +kernel
private theorem h_x70 : Closed p_x70 := join p_x70 [] t_x70 ok_x70
set_option maxHeartbeats 4000000 in
private theorem ok_x71 : check [p_x70] p_x71.1 p_x71.2 t_x71 = true := by decide +kernel
private theorem h_x71 : Closed p_x71 := join p_x71 [⟨p_x70,h_x70⟩] t_x71 ok_x71
set_option maxHeartbeats 4000000 in
private theorem ok_x72 : check [] p_x72.1 p_x72.2 t_x72 = true := by decide +kernel
private theorem h_x72 : Closed p_x72 := join p_x72 [] t_x72 ok_x72
set_option maxHeartbeats 4000000 in
private theorem ok_x73 : check [p_x72,p_x71] p_x73.1 p_x73.2 t_x73 = true := by decide +kernel
private theorem h_x73 : Closed p_x73 := join p_x73 [⟨p_x72,h_x72⟩,⟨p_x71,h_x71⟩] t_x73 ok_x73
set_option maxHeartbeats 4000000 in
private theorem ok_x74 : check [] p_x74.1 p_x74.2 t_x74 = true := by decide +kernel
private theorem h_x74 : Closed p_x74 := join p_x74 [] t_x74 ok_x74
set_option maxHeartbeats 4000000 in
private theorem ok_x75 : check [] p_x75.1 p_x75.2 t_x75 = true := by decide +kernel
private theorem h_x75 : Closed p_x75 := join p_x75 [] t_x75 ok_x75
set_option maxHeartbeats 4000000 in
private theorem ok_x76 : check [p_x69] p_x76.1 p_x76.2 t_x76 = true := by decide +kernel
private theorem h_x76 : Closed p_x76 := join p_x76 [⟨p_x69,h_x69⟩] t_x76 ok_x76
set_option maxHeartbeats 4000000 in
private theorem ok_x77 : check [] p_x77.1 p_x77.2 t_x77 = true := by decide +kernel
private theorem h_x77 : Closed p_x77 := join p_x77 [] t_x77 ok_x77
set_option maxHeartbeats 4000000 in
private theorem ok_x78 : check [] p_x78.1 p_x78.2 t_x78 = true := by decide +kernel
private theorem h_x78 : Closed p_x78 := join p_x78 [] t_x78 ok_x78
set_option maxHeartbeats 4000000 in
private theorem ok_x79 : check [] p_x79.1 p_x79.2 t_x79 = true := by decide +kernel
private theorem h_x79 : Closed p_x79 := join p_x79 [] t_x79 ok_x79
set_option maxHeartbeats 4000000 in
private theorem ok_x80 : check [p_x79] p_x80.1 p_x80.2 t_x80 = true := by decide +kernel
private theorem h_x80 : Closed p_x80 := join p_x80 [⟨p_x79,h_x79⟩] t_x80 ok_x80
set_option maxHeartbeats 4000000 in
private theorem ok_x81 : check [p_x78,p_x77] p_x81.1 p_x81.2 t_x81 = true := by decide +kernel
private theorem h_x81 : Closed p_x81 := join p_x81 [⟨p_x78,h_x78⟩,⟨p_x77,h_x77⟩] t_x81 ok_x81
set_option maxHeartbeats 4000000 in
private theorem ok_x82 : check [] p_x82.1 p_x82.2 t_x82 = true := by decide +kernel
private theorem h_x82 : Closed p_x82 := join p_x82 [] t_x82 ok_x82
set_option maxHeartbeats 4000000 in
private theorem ok_x83 : check [p_x81,p_x80] p_x83.1 p_x83.2 t_x83 = true := by decide +kernel
private theorem h_x83 : Closed p_x83 := join p_x83 [⟨p_x81,h_x81⟩,⟨p_x80,h_x80⟩] t_x83 ok_x83
set_option maxHeartbeats 4000000 in
private theorem ok_x84 : check [p_x82] p_x84.1 p_x84.2 t_x84 = true := by decide +kernel
private theorem h_x84 : Closed p_x84 := join p_x84 [⟨p_x82,h_x82⟩] t_x84 ok_x84
set_option maxHeartbeats 4000000 in
private theorem ok_x85 : check [p_x83,p_x84] p_x85.1 p_x85.2 t_x85 = true := by decide +kernel
private theorem h_x85 : Closed p_x85 := join p_x85 [⟨p_x83,h_x83⟩,⟨p_x84,h_x84⟩] t_x85 ok_x85
set_option maxHeartbeats 4000000 in
private theorem ok_x86 : check [] p_x86.1 p_x86.2 t_x86 = true := by decide +kernel
private theorem h_x86 : Closed p_x86 := join p_x86 [] t_x86 ok_x86
set_option maxHeartbeats 4000000 in
private theorem ok_x87 : check [] p_x87.1 p_x87.2 t_x87 = true := by decide +kernel
private theorem h_x87 : Closed p_x87 := join p_x87 [] t_x87 ok_x87
set_option maxHeartbeats 4000000 in
private theorem ok_x88 : check [] p_x88.1 p_x88.2 t_x88 = true := by decide +kernel
private theorem h_x88 : Closed p_x88 := join p_x88 [] t_x88 ok_x88
set_option maxHeartbeats 4000000 in
private theorem ok_x89 : check [p_x86] p_x89.1 p_x89.2 t_x89 = true := by decide +kernel
private theorem h_x89 : Closed p_x89 := join p_x89 [⟨p_x86,h_x86⟩] t_x89 ok_x89
set_option maxHeartbeats 4000000 in
private theorem ok_x90 : check [p_x89,p_x88,p_x87] p_x90.1 p_x90.2 t_x90 = true := by decide +kernel
private theorem h_x90 : Closed p_x90 := join p_x90 [⟨p_x89,h_x89⟩,⟨p_x88,h_x88⟩,⟨p_x87,h_x87⟩] t_x90 ok_x90
set_option maxHeartbeats 4000000 in
private theorem ok_x91 : check [] p_x91.1 p_x91.2 t_x91 = true := by decide +kernel
private theorem h_x91 : Closed p_x91 := join p_x91 [] t_x91 ok_x91
set_option maxHeartbeats 4000000 in
private theorem ok_x92 : check [p_x91,p_x90] p_x92.1 p_x92.2 t_x92 = true := by decide +kernel
private theorem h_x92 : Closed p_x92 := join p_x92 [⟨p_x91,h_x91⟩,⟨p_x90,h_x90⟩] t_x92 ok_x92
set_option maxHeartbeats 4000000 in
private theorem ok_x93 : check [] p_x93.1 p_x93.2 t_x93 = true := by decide +kernel
private theorem h_x93 : Closed p_x93 := join p_x93 [] t_x93 ok_x93
set_option maxHeartbeats 4000000 in
private theorem ok_x94 : check [p_x93] p_x94.1 p_x94.2 t_x94 = true := by decide +kernel
private theorem h_x94 : Closed p_x94 := join p_x94 [⟨p_x93,h_x93⟩] t_x94 ok_x94
set_option maxHeartbeats 4000000 in
private theorem ok_x95 : check [p_x94] p_x95.1 p_x95.2 t_x95 = true := by decide +kernel
private theorem h_x95 : Closed p_x95 := join p_x95 [⟨p_x94,h_x94⟩] t_x95 ok_x95
set_option maxHeartbeats 4000000 in
private theorem ok_x96 : check [] p_x96.1 p_x96.2 t_x96 = true := by decide +kernel
private theorem h_x96 : Closed p_x96 := join p_x96 [] t_x96 ok_x96
set_option maxHeartbeats 4000000 in
private theorem ok_x97 : check [] p_x97.1 p_x97.2 t_x97 = true := by decide +kernel
private theorem h_x97 : Closed p_x97 := join p_x97 [] t_x97 ok_x97
set_option maxHeartbeats 4000000 in
private theorem ok_x98 : check [p_x96,p_x97] p_x98.1 p_x98.2 t_x98 = true := by decide +kernel
private theorem h_x98 : Closed p_x98 := join p_x98 [⟨p_x96,h_x96⟩,⟨p_x97,h_x97⟩] t_x98 ok_x98
set_option maxHeartbeats 4000000 in
private theorem ok_x99 : check [] p_x99.1 p_x99.2 t_x99 = true := by decide +kernel
private theorem h_x99 : Closed p_x99 := join p_x99 [] t_x99 ok_x99
set_option maxHeartbeats 4000000 in
private theorem ok_x100 : check [p_x98,p_x99] p_x100.1 p_x100.2 t_x100 = true := by decide +kernel
private theorem h_x100 : Closed p_x100 := join p_x100 [⟨p_x98,h_x98⟩,⟨p_x99,h_x99⟩] t_x100 ok_x100
set_option maxHeartbeats 4000000 in
private theorem ok_x101 : check [p_x95] p_x101.1 p_x101.2 t_x101 = true := by decide +kernel
private theorem h_x101 : Closed p_x101 := join p_x101 [⟨p_x95,h_x95⟩] t_x101 ok_x101
set_option maxHeartbeats 4000000 in
private theorem ok_x102 : check [p_x92] p_x102.1 p_x102.2 t_x102 = true := by decide +kernel
private theorem h_x102 : Closed p_x102 := join p_x102 [⟨p_x92,h_x92⟩] t_x102 ok_x102
set_option maxHeartbeats 4000000 in
private theorem ok_x103 : check [] p_x103.1 p_x103.2 t_x103 = true := by decide +kernel
private theorem h_x103 : Closed p_x103 := join p_x103 [] t_x103 ok_x103
set_option maxHeartbeats 4000000 in
private theorem ok_x104 : check [] p_x104.1 p_x104.2 t_x104 = true := by decide +kernel
private theorem h_x104 : Closed p_x104 := join p_x104 [] t_x104 ok_x104
set_option maxHeartbeats 4000000 in
private theorem ok_x105 : check [p_x104] p_x105.1 p_x105.2 t_x105 = true := by decide +kernel
private theorem h_x105 : Closed p_x105 := join p_x105 [⟨p_x104,h_x104⟩] t_x105 ok_x105
set_option maxHeartbeats 4000000 in
private theorem ok_x106 : check [] p_x106.1 p_x106.2 t_x106 = true := by decide +kernel
private theorem h_x106 : Closed p_x106 := join p_x106 [] t_x106 ok_x106
set_option maxHeartbeats 4000000 in
private theorem ok_x107 : check [] p_x107.1 p_x107.2 t_x107 = true := by decide +kernel
private theorem h_x107 : Closed p_x107 := join p_x107 [] t_x107 ok_x107
set_option maxHeartbeats 4000000 in
private theorem ok_x108 : check [] p_x108.1 p_x108.2 t_x108 = true := by decide +kernel
private theorem h_x108 : Closed p_x108 := join p_x108 [] t_x108 ok_x108
set_option maxHeartbeats 4000000 in
private theorem ok_x109 : check [] p_x109.1 p_x109.2 t_x109 = true := by decide +kernel
private theorem h_x109 : Closed p_x109 := join p_x109 [] t_x109 ok_x109
set_option maxHeartbeats 4000000 in
private theorem ok_x110 : check [p_x109] p_x110.1 p_x110.2 t_x110 = true := by decide +kernel
private theorem h_x110 : Closed p_x110 := join p_x110 [⟨p_x109,h_x109⟩] t_x110 ok_x110
set_option maxHeartbeats 4000000 in
private theorem ok_x111 : check [] p_x111.1 p_x111.2 t_x111 = true := by decide +kernel
private theorem h_x111 : Closed p_x111 := join p_x111 [] t_x111 ok_x111
set_option maxHeartbeats 4000000 in
private theorem ok_x112 : check [] p_x112.1 p_x112.2 t_x112 = true := by decide +kernel
private theorem h_x112 : Closed p_x112 := join p_x112 [] t_x112 ok_x112
set_option maxHeartbeats 4000000 in
private theorem ok_x113 : check [p_x112,p_x111] p_x113.1 p_x113.2 t_x113 = true := by decide +kernel
private theorem h_x113 : Closed p_x113 := join p_x113 [⟨p_x112,h_x112⟩,⟨p_x111,h_x111⟩] t_x113 ok_x113
set_option maxHeartbeats 4000000 in
private theorem ok_x114 : check [] p_x114.1 p_x114.2 t_x114 = true := by decide +kernel
private theorem h_x114 : Closed p_x114 := join p_x114 [] t_x114 ok_x114
set_option maxHeartbeats 4000000 in
private theorem ok_x115 : check [] p_x115.1 p_x115.2 t_x115 = true := by decide +kernel
private theorem h_x115 : Closed p_x115 := join p_x115 [] t_x115 ok_x115
set_option maxHeartbeats 4000000 in
private theorem ok_x116 : check [] p_x116.1 p_x116.2 t_x116 = true := by decide +kernel
private theorem h_x116 : Closed p_x116 := join p_x116 [] t_x116 ok_x116
set_option maxHeartbeats 4000000 in
private theorem ok_x117 : check [p_x115] p_x117.1 p_x117.2 t_x117 = true := by decide +kernel
private theorem h_x117 : Closed p_x117 := join p_x117 [⟨p_x115,h_x115⟩] t_x117 ok_x117
set_option maxHeartbeats 4000000 in
private theorem ok_x118 : check [] p_x118.1 p_x118.2 t_x118 = true := by decide +kernel
private theorem h_x118 : Closed p_x118 := join p_x118 [] t_x118 ok_x118
set_option maxHeartbeats 4000000 in
private theorem ok_x119 : check [] p_x119.1 p_x119.2 t_x119 = true := by decide +kernel
private theorem h_x119 : Closed p_x119 := join p_x119 [] t_x119 ok_x119
set_option maxHeartbeats 4000000 in
private theorem ok_x120 : check [] p_x120.1 p_x120.2 t_x120 = true := by decide +kernel
private theorem h_x120 : Closed p_x120 := join p_x120 [] t_x120 ok_x120
set_option maxHeartbeats 4000000 in
private theorem ok_x121 : check [p_x119,p_x120] p_x121.1 p_x121.2 t_x121 = true := by decide +kernel
private theorem h_x121 : Closed p_x121 := join p_x121 [⟨p_x119,h_x119⟩,⟨p_x120,h_x120⟩] t_x121 ok_x121
set_option maxHeartbeats 4000000 in
private theorem ok_x122 : check [] p_x122.1 p_x122.2 t_x122 = true := by decide +kernel
private theorem h_x122 : Closed p_x122 := join p_x122 [] t_x122 ok_x122
set_option maxHeartbeats 4000000 in
private theorem ok_x123 : check [] p_x123.1 p_x123.2 t_x123 = true := by decide +kernel
private theorem h_x123 : Closed p_x123 := join p_x123 [] t_x123 ok_x123
set_option maxHeartbeats 4000000 in
private theorem ok_x124 : check [p_x122] p_x124.1 p_x124.2 t_x124 = true := by decide +kernel
private theorem h_x124 : Closed p_x124 := join p_x124 [⟨p_x122,h_x122⟩] t_x124 ok_x124
set_option maxHeartbeats 4000000 in
private theorem ok_x125 : check [p_x121] p_x125.1 p_x125.2 t_x125 = true := by decide +kernel
private theorem h_x125 : Closed p_x125 := join p_x125 [⟨p_x121,h_x121⟩] t_x125 ok_x125
set_option maxHeartbeats 4000000 in
private theorem ok_x126 : check [p_x123] p_x126.1 p_x126.2 t_x126 = true := by decide +kernel
private theorem h_x126 : Closed p_x126 := join p_x126 [⟨p_x123,h_x123⟩] t_x126 ok_x126
set_option maxHeartbeats 4000000 in
private theorem ok_x127 : check [p_x125,p_x124,p_x126] p_x127.1 p_x127.2 t_x127 = true := by decide +kernel
private theorem h_x127 : Closed p_x127 := join p_x127 [⟨p_x125,h_x125⟩,⟨p_x124,h_x124⟩,⟨p_x126,h_x126⟩] t_x127 ok_x127
set_option maxHeartbeats 4000000 in
private theorem ok_x128 : check [] p_x128.1 p_x128.2 t_x128 = true := by decide +kernel
private theorem h_x128 : Closed p_x128 := join p_x128 [] t_x128 ok_x128
set_option maxHeartbeats 4000000 in
private theorem ok_x129 : check [] p_x129.1 p_x129.2 t_x129 = true := by decide +kernel
private theorem h_x129 : Closed p_x129 := join p_x129 [] t_x129 ok_x129
set_option maxHeartbeats 4000000 in
private theorem ok_x130 : check [] p_x130.1 p_x130.2 t_x130 = true := by decide +kernel
private theorem h_x130 : Closed p_x130 := join p_x130 [] t_x130 ok_x130
set_option maxHeartbeats 4000000 in
private theorem ok_x131 : check [p_x129,p_x130,p_x127,p_x128] p_x131.1 p_x131.2 t_x131 = true := by decide +kernel
private theorem h_x131 : Closed p_x131 := join p_x131 [⟨p_x129,h_x129⟩,⟨p_x130,h_x130⟩,⟨p_x127,h_x127⟩,⟨p_x128,h_x128⟩] t_x131 ok_x131
set_option maxHeartbeats 4000000 in
private theorem ok_x132 : check [p_x116,p_x118,p_x117] p_x132.1 p_x132.2 t_x132 = true := by decide +kernel
private theorem h_x132 : Closed p_x132 := join p_x132 [⟨p_x116,h_x116⟩,⟨p_x118,h_x118⟩,⟨p_x117,h_x117⟩] t_x132 ok_x132
set_option maxHeartbeats 4000000 in
private theorem ok_x133 : check [] p_x133.1 p_x133.2 t_x133 = true := by decide +kernel
private theorem h_x133 : Closed p_x133 := join p_x133 [] t_x133 ok_x133
set_option maxHeartbeats 4000000 in
private theorem ok_x134 : check [] p_x134.1 p_x134.2 t_x134 = true := by decide +kernel
private theorem h_x134 : Closed p_x134 := join p_x134 [] t_x134 ok_x134
set_option maxHeartbeats 4000000 in
private theorem ok_x135 : check [p_x133,p_x132,p_x131] p_x135.1 p_x135.2 t_x135 = true := by decide +kernel
private theorem h_x135 : Closed p_x135 := join p_x135 [⟨p_x133,h_x133⟩,⟨p_x132,h_x132⟩,⟨p_x131,h_x131⟩] t_x135 ok_x135
set_option maxHeartbeats 4000000 in
private theorem ok_x136 : check [p_x134] p_x136.1 p_x136.2 t_x136 = true := by decide +kernel
private theorem h_x136 : Closed p_x136 := join p_x136 [⟨p_x134,h_x134⟩] t_x136 ok_x136
set_option maxHeartbeats 4000000 in
private theorem ok_x137 : check [] p_x137.1 p_x137.2 t_x137 = true := by decide +kernel
private theorem h_x137 : Closed p_x137 := join p_x137 [] t_x137 ok_x137
set_option maxHeartbeats 4000000 in
private theorem ok_x138 : check [p_x137] p_x138.1 p_x138.2 t_x138 = true := by decide +kernel
private theorem h_x138 : Closed p_x138 := join p_x138 [⟨p_x137,h_x137⟩] t_x138 ok_x138
set_option maxHeartbeats 4000000 in
private theorem ok_x139 : check [] p_x139.1 p_x139.2 t_x139 = true := by decide +kernel
private theorem h_x139 : Closed p_x139 := join p_x139 [] t_x139 ok_x139
set_option maxHeartbeats 4000000 in
private theorem ok_x140 : check [] p_x140.1 p_x140.2 t_x140 = true := by decide +kernel
private theorem h_x140 : Closed p_x140 := join p_x140 [] t_x140 ok_x140
set_option maxHeartbeats 4000000 in
private theorem ok_x141 : check [p_x138,p_x140,p_x139] p_x141.1 p_x141.2 t_x141 = true := by decide +kernel
private theorem h_x141 : Closed p_x141 := join p_x141 [⟨p_x138,h_x138⟩,⟨p_x140,h_x140⟩,⟨p_x139,h_x139⟩] t_x141 ok_x141
set_option maxHeartbeats 4000000 in
private theorem ok_x142 : check [] p_x142.1 p_x142.2 t_x142 = true := by decide +kernel
private theorem h_x142 : Closed p_x142 := join p_x142 [] t_x142 ok_x142
set_option maxHeartbeats 4000000 in
private theorem ok_x143 : check [] p_x143.1 p_x143.2 t_x143 = true := by decide +kernel
private theorem h_x143 : Closed p_x143 := join p_x143 [] t_x143 ok_x143
set_option maxHeartbeats 4000000 in
private theorem ok_x144 : check [p_x143] p_x144.1 p_x144.2 t_x144 = true := by decide +kernel
private theorem h_x144 : Closed p_x144 := join p_x144 [⟨p_x143,h_x143⟩] t_x144 ok_x144
set_option maxHeartbeats 4000000 in
private theorem ok_x145 : check [p_x142] p_x145.1 p_x145.2 t_x145 = true := by decide +kernel
private theorem h_x145 : Closed p_x145 := join p_x145 [⟨p_x142,h_x142⟩] t_x145 ok_x145
set_option maxHeartbeats 4000000 in
private theorem ok_x146 : check [] p_x146.1 p_x146.2 t_x146 = true := by decide +kernel
private theorem h_x146 : Closed p_x146 := join p_x146 [] t_x146 ok_x146
set_option maxHeartbeats 4000000 in
private theorem ok_x147 : check [p_x145,p_x144] p_x147.1 p_x147.2 t_x147 = true := by decide +kernel
private theorem h_x147 : Closed p_x147 := join p_x147 [⟨p_x145,h_x145⟩,⟨p_x144,h_x144⟩] t_x147 ok_x147
set_option maxHeartbeats 4000000 in
private theorem ok_x148 : check [p_x147,p_x146] p_x148.1 p_x148.2 t_x148 = true := by decide +kernel
private theorem h_x148 : Closed p_x148 := join p_x148 [⟨p_x147,h_x147⟩,⟨p_x146,h_x146⟩] t_x148 ok_x148
set_option maxHeartbeats 4000000 in
private theorem ok_x149 : check [] p_x149.1 p_x149.2 t_x149 = true := by decide +kernel
private theorem h_x149 : Closed p_x149 := join p_x149 [] t_x149 ok_x149
set_option maxHeartbeats 4000000 in
private theorem ok_x150 : check [] p_x150.1 p_x150.2 t_x150 = true := by decide +kernel
private theorem h_x150 : Closed p_x150 := join p_x150 [] t_x150 ok_x150
set_option maxHeartbeats 4000000 in
private theorem ok_x151 : check [p_x150] p_x151.1 p_x151.2 t_x151 = true := by decide +kernel
private theorem h_x151 : Closed p_x151 := join p_x151 [⟨p_x150,h_x150⟩] t_x151 ok_x151
set_option maxHeartbeats 4000000 in
private theorem ok_x152 : check [] p_x152.1 p_x152.2 t_x152 = true := by decide +kernel
private theorem h_x152 : Closed p_x152 := join p_x152 [] t_x152 ok_x152
set_option maxHeartbeats 4000000 in
private theorem ok_x153 : check [p_x151] p_x153.1 p_x153.2 t_x153 = true := by decide +kernel
private theorem h_x153 : Closed p_x153 := join p_x153 [⟨p_x151,h_x151⟩] t_x153 ok_x153
set_option maxHeartbeats 4000000 in
private theorem ok_x154 : check [p_x148,p_x149] p_x154.1 p_x154.2 t_x154 = true := by decide +kernel
private theorem h_x154 : Closed p_x154 := join p_x154 [⟨p_x148,h_x148⟩,⟨p_x149,h_x149⟩] t_x154 ok_x154
set_option maxHeartbeats 4000000 in
private theorem ok_x155 : check [p_x141] p_x155.1 p_x155.2 t_x155 = true := by decide +kernel
private theorem h_x155 : Closed p_x155 := join p_x155 [⟨p_x141,h_x141⟩] t_x155 ok_x155
set_option maxHeartbeats 4000000 in
private theorem ok_x156 : check [p_x155,p_x154,p_x153,p_x152] p_x156.1 p_x156.2 t_x156 = true := by decide +kernel
private theorem h_x156 : Closed p_x156 := join p_x156 [⟨p_x155,h_x155⟩,⟨p_x154,h_x154⟩,⟨p_x153,h_x153⟩,⟨p_x152,h_x152⟩] t_x156 ok_x156
set_option maxHeartbeats 4000000 in
private theorem ok_x157 : check [] p_x157.1 p_x157.2 t_x157 = true := by decide +kernel
private theorem h_x157 : Closed p_x157 := join p_x157 [] t_x157 ok_x157
set_option maxHeartbeats 4000000 in
private theorem ok_x158 : check [] p_x158.1 p_x158.2 t_x158 = true := by decide +kernel
private theorem h_x158 : Closed p_x158 := join p_x158 [] t_x158 ok_x158
set_option maxHeartbeats 4000000 in
private theorem ok_x159 : check [p_x158] p_x159.1 p_x159.2 t_x159 = true := by decide +kernel
private theorem h_x159 : Closed p_x159 := join p_x159 [⟨p_x158,h_x158⟩] t_x159 ok_x159
set_option maxHeartbeats 4000000 in
private theorem ok_x160 : check [] p_x160.1 p_x160.2 t_x160 = true := by decide +kernel
private theorem h_x160 : Closed p_x160 := join p_x160 [] t_x160 ok_x160
set_option maxHeartbeats 4000000 in
private theorem ok_x161 : check [p_x160,p_x157,p_x159] p_x161.1 p_x161.2 t_x161 = true := by decide +kernel
private theorem h_x161 : Closed p_x161 := join p_x161 [⟨p_x160,h_x160⟩,⟨p_x157,h_x157⟩,⟨p_x159,h_x159⟩] t_x161 ok_x161
set_option maxHeartbeats 4000000 in
private theorem ok_x162 : check [] p_x162.1 p_x162.2 t_x162 = true := by decide +kernel
private theorem h_x162 : Closed p_x162 := join p_x162 [] t_x162 ok_x162
set_option maxHeartbeats 4000000 in
private theorem ok_x163 : check [p_x162] p_x163.1 p_x163.2 t_x163 = true := by decide +kernel
private theorem h_x163 : Closed p_x163 := join p_x163 [⟨p_x162,h_x162⟩] t_x163 ok_x163
set_option maxHeartbeats 4000000 in
private theorem ok_x164 : check [p_x156,p_x161] p_x164.1 p_x164.2 t_x164 = true := by decide +kernel
private theorem h_x164 : Closed p_x164 := join p_x164 [⟨p_x156,h_x156⟩,⟨p_x161,h_x161⟩] t_x164 ok_x164
set_option maxHeartbeats 4000000 in
private theorem ok_x165 : check [] p_x165.1 p_x165.2 t_x165 = true := by decide +kernel
private theorem h_x165 : Closed p_x165 := join p_x165 [] t_x165 ok_x165
set_option maxHeartbeats 4000000 in
private theorem ok_x166 : check [p_x113,p_x114] p_x166.1 p_x166.2 t_x166 = true := by decide +kernel
private theorem h_x166 : Closed p_x166 := join p_x166 [⟨p_x113,h_x113⟩,⟨p_x114,h_x114⟩] t_x166 ok_x166
set_option maxHeartbeats 4000000 in
private theorem ok_x167 : check [p_x108] p_x167.1 p_x167.2 t_x167 = true := by decide +kernel
private theorem h_x167 : Closed p_x167 := join p_x167 [⟨p_x108,h_x108⟩] t_x167 ok_x167
set_option maxHeartbeats 4000000 in
private theorem ok_x168 : check [p_x110] p_x168.1 p_x168.2 t_x168 = true := by decide +kernel
private theorem h_x168 : Closed p_x168 := join p_x168 [⟨p_x110,h_x110⟩] t_x168 ok_x168
set_option maxHeartbeats 4000000 in
private theorem ok_x169 : check [p_x135,p_x136,p_x164,p_x163] p_x169.1 p_x169.2 t_x169 = true := by decide +kernel
private theorem h_x169 : Closed p_x169 := join p_x169 [⟨p_x135,h_x135⟩,⟨p_x136,h_x136⟩,⟨p_x164,h_x164⟩,⟨p_x163,h_x163⟩] t_x169 ok_x169
set_option maxHeartbeats 4000000 in
private theorem ok_x170 : check [p_x165] p_x170.1 p_x170.2 t_x170 = true := by decide +kernel
private theorem h_x170 : Closed p_x170 := join p_x170 [⟨p_x165,h_x165⟩] t_x170 ok_x170
set_option maxHeartbeats 4000000 in
private theorem ok_x171 : check [p_x106,p_x107] p_x171.1 p_x171.2 t_x171 = true := by decide +kernel
private theorem h_x171 : Closed p_x171 := join p_x171 [⟨p_x106,h_x106⟩,⟨p_x107,h_x107⟩] t_x171 ok_x171
set_option maxHeartbeats 4000000 in
private theorem ok_x172 : check [] p_x172.1 p_x172.2 t_x172 = true := by decide +kernel
private theorem h_x172 : Closed p_x172 := join p_x172 [] t_x172 ok_x172
set_option maxHeartbeats 4000000 in
private theorem ok_x173 : check [p_x172] p_x173.1 p_x173.2 t_x173 = true := by decide +kernel
private theorem h_x173 : Closed p_x173 := join p_x173 [⟨p_x172,h_x172⟩] t_x173 ok_x173
set_option maxHeartbeats 4000000 in
private theorem ok_x174 : check [] p_x174.1 p_x174.2 t_x174 = true := by decide +kernel
private theorem h_x174 : Closed p_x174 := join p_x174 [] t_x174 ok_x174
set_option maxHeartbeats 4000000 in
private theorem ok_x175 : check [] p_x175.1 p_x175.2 t_x175 = true := by decide +kernel
private theorem h_x175 : Closed p_x175 := join p_x175 [] t_x175 ok_x175
set_option maxHeartbeats 4000000 in
private theorem ok_x176 : check [] p_x176.1 p_x176.2 t_x176 = true := by decide +kernel
private theorem h_x176 : Closed p_x176 := join p_x176 [] t_x176 ok_x176
set_option maxHeartbeats 4000000 in
private theorem ok_x177 : check [p_x175] p_x177.1 p_x177.2 t_x177 = true := by decide +kernel
private theorem h_x177 : Closed p_x177 := join p_x177 [⟨p_x175,h_x175⟩] t_x177 ok_x177
set_option maxHeartbeats 4000000 in
private theorem ok_x178 : check [p_x176,p_x177] p_x178.1 p_x178.2 t_x178 = true := by decide +kernel
private theorem h_x178 : Closed p_x178 := join p_x178 [⟨p_x176,h_x176⟩,⟨p_x177,h_x177⟩] t_x178 ok_x178
set_option maxHeartbeats 4000000 in
private theorem ok_x179 : check [p_x178] p_x179.1 p_x179.2 t_x179 = true := by decide +kernel
private theorem h_x179 : Closed p_x179 := join p_x179 [⟨p_x178,h_x178⟩] t_x179 ok_x179
set_option maxHeartbeats 4000000 in
private theorem ok_x180 : check [p_x174,p_x173] p_x180.1 p_x180.2 t_x180 = true := by decide +kernel
private theorem h_x180 : Closed p_x180 := join p_x180 [⟨p_x174,h_x174⟩,⟨p_x173,h_x173⟩] t_x180 ok_x180
set_option maxHeartbeats 4000000 in
private theorem ok_x181 : check [] p_x181.1 p_x181.2 t_x181 = true := by decide +kernel
private theorem h_x181 : Closed p_x181 := join p_x181 [] t_x181 ok_x181
set_option maxHeartbeats 4000000 in
private theorem ok_x182 : check [p_x59,p_x58] p_x182.1 p_x182.2 t_x182 = true := by decide +kernel
private theorem h_x182 : Closed p_x182 := join p_x182 [⟨p_x59,h_x59⟩,⟨p_x58,h_x58⟩] t_x182 ok_x182
set_option maxHeartbeats 4000000 in
private theorem ok_x183 : check [p_x180,p_x179] p_x183.1 p_x183.2 t_x183 = true := by decide +kernel
private theorem h_x183 : Closed p_x183 := join p_x183 [⟨p_x180,h_x180⟩,⟨p_x179,h_x179⟩] t_x183 ok_x183
set_option maxHeartbeats 4000000 in
private theorem ok_x184 : check [p_x75,p_x76,p_x73,p_x74] p_x184.1 p_x184.2 t_x184 = true := by decide +kernel
private theorem h_x184 : Closed p_x184 := join p_x184 [⟨p_x75,h_x75⟩,⟨p_x76,h_x76⟩,⟨p_x73,h_x73⟩,⟨p_x74,h_x74⟩] t_x184 ok_x184
set_option maxHeartbeats 4000000 in
private theorem ok_x185 : check [p_x21,p_x20,p_x19,p_x22,p_x47,p_x45,p_x44,p_x46] p_x185.1 p_x185.2 t_x185 = true := by decide +kernel
private theorem h_x185 : Closed p_x185 := join p_x185 [⟨p_x21,h_x21⟩,⟨p_x20,h_x20⟩,⟨p_x19,h_x19⟩,⟨p_x22,h_x22⟩,⟨p_x47,h_x47⟩,⟨p_x45,h_x45⟩,⟨p_x44,h_x44⟩,⟨p_x46,h_x46⟩] t_x185 ok_x185
set_option maxHeartbeats 4000000 in
private theorem ok_x186 : check [p_x85,p_x102,p_x101,p_x100,p_x103] p_x186.1 p_x186.2 t_x186 = true := by decide +kernel
private theorem h_x186 : Closed p_x186 := join p_x186 [⟨p_x85,h_x85⟩,⟨p_x102,h_x102⟩,⟨p_x101,h_x101⟩,⟨p_x100,h_x100⟩,⟨p_x103,h_x103⟩] t_x186 ok_x186
set_option maxHeartbeats 4000000 in
private theorem ok_x187 : check [p_x105,p_x171,p_x167,p_x168,p_x166,p_x169,p_x170] p_x187.1 p_x187.2 t_x187 = true := by decide +kernel
private theorem h_x187 : Closed p_x187 := join p_x187 [⟨p_x105,h_x105⟩,⟨p_x171,h_x171⟩,⟨p_x167,h_x167⟩,⟨p_x168,h_x168⟩,⟨p_x166,h_x166⟩,⟨p_x169,h_x169⟩,⟨p_x170,h_x170⟩] t_x187 ok_x187
set_option maxHeartbeats 4000000 in
private theorem ok_x188 : check [p_x9,p_x185,p_x182,p_x184,p_x186,p_x187,p_x183,p_x181] p_x188.1 p_x188.2 t_x188 = true := by decide +kernel
private theorem h_x188 : Closed p_x188 := join p_x188 [⟨p_x9,h_x9⟩,⟨p_x185,h_x185⟩,⟨p_x182,h_x182⟩,⟨p_x184,h_x184⟩,⟨p_x186,h_x186⟩,⟨p_x187,h_x187⟩,⟨p_x183,h_x183⟩,⟨p_x181,h_x181⟩] t_x188 ok_x188
set_option maxHeartbeats 4000000 in
private theorem ok_x189 : check [] p_x189.1 p_x189.2 t_x189 = true := by decide +kernel
private theorem h_x189 : Closed p_x189 := join p_x189 [] t_x189 ok_x189
set_option maxHeartbeats 4000000 in
private theorem ok_x190 : check [p_x189] p_x190.1 p_x190.2 t_x190 = true := by decide +kernel
private theorem h_x190 : Closed p_x190 := join p_x190 [⟨p_x189,h_x189⟩] t_x190 ok_x190
set_option maxHeartbeats 4000000 in
private theorem ok_x191 : check [p_x190] p_x191.1 p_x191.2 t_x191 = true := by decide +kernel
private theorem h_x191 : Closed p_x191 := join p_x191 [⟨p_x190,h_x190⟩] t_x191 ok_x191
set_option maxHeartbeats 4000000 in
private theorem ok_x192 : check [] p_x192.1 p_x192.2 t_x192 = true := by decide +kernel
private theorem h_x192 : Closed p_x192 := join p_x192 [] t_x192 ok_x192
set_option maxHeartbeats 4000000 in
private theorem ok_x193 : check [p_x191,p_x192] p_x193.1 p_x193.2 t_x193 = true := by decide +kernel
private theorem h_x193 : Closed p_x193 := join p_x193 [⟨p_x191,h_x191⟩,⟨p_x192,h_x192⟩] t_x193 ok_x193
set_option maxHeartbeats 4000000 in
private theorem ok_x194 : check [] p_x194.1 p_x194.2 t_x194 = true := by decide +kernel
private theorem h_x194 : Closed p_x194 := join p_x194 [] t_x194 ok_x194
set_option maxHeartbeats 4000000 in
private theorem ok_x195 : check [p_x194] p_x195.1 p_x195.2 t_x195 = true := by decide +kernel
private theorem h_x195 : Closed p_x195 := join p_x195 [⟨p_x194,h_x194⟩] t_x195 ok_x195
set_option maxHeartbeats 4000000 in
private theorem ok_x196 : check [] p_x196.1 p_x196.2 t_x196 = true := by decide +kernel
private theorem h_x196 : Closed p_x196 := join p_x196 [] t_x196 ok_x196
set_option maxHeartbeats 4000000 in
private theorem ok_x197 : check [p_x196] p_x197.1 p_x197.2 t_x197 = true := by decide +kernel
private theorem h_x197 : Closed p_x197 := join p_x197 [⟨p_x196,h_x196⟩] t_x197 ok_x197
set_option maxHeartbeats 4000000 in
private theorem ok_x198 : check [] p_x198.1 p_x198.2 t_x198 = true := by decide +kernel
private theorem h_x198 : Closed p_x198 := join p_x198 [] t_x198 ok_x198
set_option maxHeartbeats 4000000 in
private theorem ok_x199 : check [] p_x199.1 p_x199.2 t_x199 = true := by decide +kernel
private theorem h_x199 : Closed p_x199 := join p_x199 [] t_x199 ok_x199
set_option maxHeartbeats 4000000 in
private theorem ok_x200 : check [] p_x200.1 p_x200.2 t_x200 = true := by decide +kernel
private theorem h_x200 : Closed p_x200 := join p_x200 [] t_x200 ok_x200
set_option maxHeartbeats 4000000 in
private theorem ok_x201 : check [p_x198,p_x199,p_x200] p_x201.1 p_x201.2 t_x201 = true := by decide +kernel
private theorem h_x201 : Closed p_x201 := join p_x201 [⟨p_x198,h_x198⟩,⟨p_x199,h_x199⟩,⟨p_x200,h_x200⟩] t_x201 ok_x201
set_option maxHeartbeats 4000000 in
private theorem ok_x202 : check [p_x201] p_x202.1 p_x202.2 t_x202 = true := by decide +kernel
private theorem h_x202 : Closed p_x202 := join p_x202 [⟨p_x201,h_x201⟩] t_x202 ok_x202
set_option maxHeartbeats 4000000 in
private theorem ok_x203 : check [] p_x203.1 p_x203.2 t_x203 = true := by decide +kernel
private theorem h_x203 : Closed p_x203 := join p_x203 [] t_x203 ok_x203
set_option maxHeartbeats 4000000 in
private theorem ok_x204 : check [] p_x204.1 p_x204.2 t_x204 = true := by decide +kernel
private theorem h_x204 : Closed p_x204 := join p_x204 [] t_x204 ok_x204
set_option maxHeartbeats 4000000 in
private theorem ok_x205 : check [p_x203,p_x204] p_x205.1 p_x205.2 t_x205 = true := by decide +kernel
private theorem h_x205 : Closed p_x205 := join p_x205 [⟨p_x203,h_x203⟩,⟨p_x204,h_x204⟩] t_x205 ok_x205
set_option maxHeartbeats 4000000 in
private theorem ok_x206 : check [p_x202,p_x205] p_x206.1 p_x206.2 t_x206 = true := by decide +kernel
private theorem h_x206 : Closed p_x206 := join p_x206 [⟨p_x202,h_x202⟩,⟨p_x205,h_x205⟩] t_x206 ok_x206
set_option maxHeartbeats 4000000 in
private theorem ok_x207 : check [] p_x207.1 p_x207.2 t_x207 = true := by decide +kernel
private theorem h_x207 : Closed p_x207 := join p_x207 [] t_x207 ok_x207
set_option maxHeartbeats 4000000 in
private theorem ok_x208 : check [p_x193] p_x208.1 p_x208.2 t_x208 = true := by decide +kernel
private theorem h_x208 : Closed p_x208 := join p_x208 [⟨p_x193,h_x193⟩] t_x208 ok_x208
set_option maxHeartbeats 4000000 in
private theorem ok_x209 : check [p_x207,p_x195,p_x197,p_x206] p_x209.1 p_x209.2 t_x209 = true := by decide +kernel
private theorem h_x209 : Closed p_x209 := join p_x209 [⟨p_x207,h_x207⟩,⟨p_x195,h_x195⟩,⟨p_x197,h_x197⟩,⟨p_x206,h_x206⟩] t_x209 ok_x209
set_option maxHeartbeats 4000000 in
private theorem ok_x210 : check [] p_x210.1 p_x210.2 t_x210 = true := by decide +kernel
private theorem h_x210 : Closed p_x210 := join p_x210 [] t_x210 ok_x210
set_option maxHeartbeats 4000000 in
private theorem ok_x211 : check [p_x210] p_x211.1 p_x211.2 t_x211 = true := by decide +kernel
private theorem h_x211 : Closed p_x211 := join p_x211 [⟨p_x210,h_x210⟩] t_x211 ok_x211
set_option maxHeartbeats 4000000 in
private theorem ok_x212 : check [p_x211] p_x212.1 p_x212.2 t_x212 = true := by decide +kernel
private theorem h_x212 : Closed p_x212 := join p_x212 [⟨p_x211,h_x211⟩] t_x212 ok_x212
set_option maxHeartbeats 4000000 in
private theorem ok_x213 : check [] p_x213.1 p_x213.2 t_x213 = true := by decide +kernel
private theorem h_x213 : Closed p_x213 := join p_x213 [] t_x213 ok_x213
set_option maxHeartbeats 4000000 in
private theorem ok_x214 : check [] p_x214.1 p_x214.2 t_x214 = true := by decide +kernel
private theorem h_x214 : Closed p_x214 := join p_x214 [] t_x214 ok_x214
set_option maxHeartbeats 4000000 in
private theorem ok_x215 : check [] p_x215.1 p_x215.2 t_x215 = true := by decide +kernel
private theorem h_x215 : Closed p_x215 := join p_x215 [] t_x215 ok_x215
set_option maxHeartbeats 4000000 in
private theorem ok_x216 : check [p_x214,p_x215] p_x216.1 p_x216.2 t_x216 = true := by decide +kernel
private theorem h_x216 : Closed p_x216 := join p_x216 [⟨p_x214,h_x214⟩,⟨p_x215,h_x215⟩] t_x216 ok_x216
set_option maxHeartbeats 4000000 in
private theorem ok_x217 : check [] p_x217.1 p_x217.2 t_x217 = true := by decide +kernel
private theorem h_x217 : Closed p_x217 := join p_x217 [] t_x217 ok_x217
set_option maxHeartbeats 4000000 in
private theorem ok_x218 : check [] p_x218.1 p_x218.2 t_x218 = true := by decide +kernel
private theorem h_x218 : Closed p_x218 := join p_x218 [] t_x218 ok_x218
set_option maxHeartbeats 4000000 in
private theorem ok_x219 : check [p_x218] p_x219.1 p_x219.2 t_x219 = true := by decide +kernel
private theorem h_x219 : Closed p_x219 := join p_x219 [⟨p_x218,h_x218⟩] t_x219 ok_x219
set_option maxHeartbeats 4000000 in
private theorem ok_x220 : check [p_x217,p_x219] p_x220.1 p_x220.2 t_x220 = true := by decide +kernel
private theorem h_x220 : Closed p_x220 := join p_x220 [⟨p_x217,h_x217⟩,⟨p_x219,h_x219⟩] t_x220 ok_x220
set_option maxHeartbeats 4000000 in
private theorem ok_x221 : check [p_x212,p_x213,p_x216] p_x221.1 p_x221.2 t_x221 = true := by decide +kernel
private theorem h_x221 : Closed p_x221 := join p_x221 [⟨p_x212,h_x212⟩,⟨p_x213,h_x213⟩,⟨p_x216,h_x216⟩] t_x221 ok_x221
set_option maxHeartbeats 4000000 in
private theorem ok_x222 : check [] p_x222.1 p_x222.2 t_x222 = true := by decide +kernel
private theorem h_x222 : Closed p_x222 := join p_x222 [] t_x222 ok_x222
set_option maxHeartbeats 4000000 in
private theorem ok_x223 : check [p_x222,p_x221,p_x220] p_x223.1 p_x223.2 t_x223 = true := by decide +kernel
private theorem h_x223 : Closed p_x223 := join p_x223 [⟨p_x222,h_x222⟩,⟨p_x221,h_x221⟩,⟨p_x220,h_x220⟩] t_x223 ok_x223
set_option maxHeartbeats 4000000 in
private theorem ok_x224 : check [p_x208,p_x209,p_x223] p_x224.1 p_x224.2 t_x224 = true := by decide +kernel
private theorem h_x224 : Closed p_x224 := join p_x224 [⟨p_x208,h_x208⟩,⟨p_x209,h_x209⟩,⟨p_x223,h_x223⟩] t_x224 ok_x224
end OMA.ElevenGuidedChunks

namespace OMA.Eleven2331TwoOneOne
open Finset ElevenPartitionBridge ElevenCensusReplay ElevenReplaySound

def root (parts : List ℕ) : Node :=
  ⟨[37,23,31],parts,257*3^4*37*23*31,30,32⟩

def checkRoot : Bool :=
  let s := root [2,1,1]
  decide (ElevenFirstPairs.validWindow s) &&
    (choices true s (floor s) (ceiling s)).all
      (fun p => p == 47 || p == 127 || p == 61 || p == 71 || p == 73 || run true 22 (after s p))

set_option maxHeartbeats 12000000 in
private theorem chk211 : checkRoot = true := by decide +kernel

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
    obtain ⟨mem, _⟩ := Finset.mem_filter.mp hr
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

theorem two_one_one_first :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H2_R1_H3_R1.H1 := by
  intro a R ha pr bal _blocked total small one2
  let O := ([37,23,31] : List ℕ).toFinset
  have hden : denominator 4 O = 3^4*257*37*23*31 := by decide
  have hstate : State a 30 4 O R := by
    refine ⟨?_,fun r hr => ⟨(pr r hr).2.1,by have := (pr r hr).1; omega⟩,?_,
      fun r hr => (_blocked r hr).2.2,total,?_⟩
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
    · simpa only [hden] using bal
  have hexc : Disjoint (excluded true).toFinset R := by
    apply disjoint_left.mpr
    intro r hr hR
    exact (pr r hR).2.2.2 ((show (excluded true).toFinset ⊆
      ({3,5,7,11,17,19,37,43,67,83,257,331,661}:Finset ℕ) by decide) hr)
  have hr0 : Realizes true a (root [2,1,1]) R :=
    ⟨hstate,(by decide),(by decide),(by decide),two_one_one_counts total small one2,(by decide),
      fun r hr => (pr r hr).1,hexc,(by decide)⟩
  have hok := chk211
  unfold checkRoot at hok
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hok
  obtain ⟨⟨upper,gap,bound⟩,hall⟩ := hok
  obtain ⟨p,hpC,hpR,hpLeast,hpShort⟩ := next_live hr0 ha upper gap bound
  have hnext := after_realizes hr0 hpR hpLeast hpShort
  have hgood := List.all_eq_true.mp hall p hpC
  simp only [Bool.or_eq_true,beq_iff_eq] at hgood
  rcases hgood with ((((rfl | rfl) | rfl) | rfl) | rfl) | hclosed
  · obtain ⟨t, ht⟩ := OMA.ElevenGuidedChunks.h_x188
    exact False.elim (ElevenRapid.Guided.run_sound ha 79 (after (root [2,1,1]) 47) t (R.erase 47) hnext ht)
  · obtain ⟨t, ht⟩ := OMA.ElevenGuidedChunks.h_x224
    exact False.elim (ElevenRapid.Guided.run_sound ha 79 (after (root [2,1,1]) 127) t (R.erase 127) hnext ht)
  · exact ⟨61, by decide, hpR, hpLeast⟩
  · exact ⟨71, by decide, hpR, hpLeast⟩
  · exact ⟨73, by decide, hpR, hpLeast⟩
  · exact False.elim (ElevenReplayCap.closed_of_replay ha 22 _ _ hclosed hnext)

end OMA.Eleven2331TwoOneOne

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H2_R1_H3_R1.H1 :=
  OMA.Eleven2331TwoOneOne.two_one_one_first
